module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Distributional.Search
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2605_10056.DirectProduct
public import Papers.arxiv_2605_10056.Prelims

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Data.ZMod.Basic

/-!
# LPN Variants and Decodability of Dense LPN

This module formalizes Sections 2.3–2.4 (`prelims.tex:200-368`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`).

## Main definitions

* `Papers.arxiv_2605_10056.lpnMatrixPMF`: i.i.d. row matrix law `PMF (Matrix (Fin m) (Fin n) F)`.
* `Papers.arxiv_2605_10056.lpnProblem`: general Search-LPN distributional search problem over
  a finite commutative ring `F`, reusing `Cslib.Probability.DistributionalSearchProblem`.
* `Papers.arxiv_2605_10056.lpnBinary`, `Papers.arxiv_2605_10056.lpnField`,
  `Papers.arxiv_2605_10056.lpnBinaryExactSparse`,
  `Papers.arxiv_2605_10056.lpnFieldExactSparse`,
  `Papers.arxiv_2605_10056.lpnBinaryApproxSparse`,
  `Papers.arxiv_2605_10056.lpnFieldApproxSparse`: all six Search-LPN variants defined in
  Section 2.3 (`prelims.tex:213-303`).

## Main results

* `Papers.arxiv_2605_10056.gv_bound`: Gilbert–Varshamov random code distance bound
  (`prelims.tex:321-335`, Lemma `lemma:GV`).
* `Papers.arxiv_2605_10056.error_weight_bound_binary`,
  `Papers.arxiv_2605_10056.error_weight_bound_field`: noise Hamming weight bounds
  (`prelims.tex:337-356`, Lemma `lemma:error`).
* `Papers.arxiv_2605_10056.lpn_unique_decode_field`,
  `Papers.arxiv_2605_10056.lpn_unique_decode_binary`: unique decoding for dense LPN
  (`prelims.tex:358-363`, Corollary `corollary:decode`).
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Section 2.3: LPN Distributions and Distributional Search Problems -/

/-- Distribution on `m × n` matrices over `F` obtained by sampling `m` independent rows from
`rowDist`. -/
noncomputable def lpnMatrixPMF {F : Type} {n : ℕ}
    (rowDist : PMF (Fin n → F)) (m : ℕ) : PMF (Matrix (Fin m) (Fin n) F) :=
  (PMF.iid rowDist m).map Matrix.of

/-- Pointwise mass of `lpnMatrixPMF`. -/
theorem lpnMatrixPMF_apply {F : Type} [Finite F] {n : ℕ}
    (rowDist : PMF (Fin n → F)) (m : ℕ) (A : Matrix (Fin m) (Fin n) F) :
    lpnMatrixPMF rowDist m A = ∏ i : Fin m, rowDist (A i) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [lpnMatrixPMF, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i ↦ A i)]
  · split_ifs with h
    · exact PMF.iid_apply rowDist (fun i ↦ A i)
    · exact absurd rfl h
  · intro f _ hf
    have hne : ¬(A = Matrix.of f) := fun h ↦ hf (by rw [h]; rfl)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- When `rowDist` is uniform over `Fin n → F`, `lpnMatrixPMF rowDist m` assigns uniform mass
`(|F|^(m * n))⁻¹` to every `m × n` matrix. -/
theorem lpnMatrixPMF_uniform_apply {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) F) :
    lpnMatrixPMF (PMF.uniformOfFintype (Fin n → F)) m A =
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ≥0∞)⁻¹ := by
  rw [lpnMatrixPMF_apply]
  simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Matrix (Fin m) (Fin n) F) = Fintype.card (Fin n → F) ^ m := by
    change Fintype.card (Fin m → Fin n → F) = Fintype.card (Fin n → F) ^ m
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow]

/-- Joint distribution of `(A, s, e)` for an LPN instance with row distribution `rowDist`,
uniform secret `s : Fin n → F`, and i.i.d. error coordinates `e ~ errDist^m`. -/
noncomputable def lpnSampleDist {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    PMF (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
  (lpnMatrixPMF rowDist m).bind fun A ↦
    (PMF.uniformOfFintype (Fin n → F)).bind fun s ↦
      (PMF.iid errDist m).map fun e ↦ (A, s, e)

/-- Pointwise mass of `lpnSampleDist`. -/
theorem lpnSampleDist_apply {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (A : Matrix (Fin m) (Fin n) F) (s : Fin n → F) (e : Fin m → F) :
    lpnSampleDist m n rowDist errDist (A, s, e) =
      lpnMatrixPMF rowDist m A * PMF.uniformOfFintype (Fin n → F) s *
        PMF.iid errDist m e := by
  classical
  rw [lpnSampleDist, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single A]
  · rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single e]
      · simp [mul_assoc]
      · intro e' _ he'
        have hne : ¬((A, s, e) = (A, s, e')) := fun h ↦
          he' (by injection h with _ h2; injection h2 with _ heq; exact heq.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hs'
      have hzero : ((PMF.iid errDist m).map fun e' ↦ (A, s', e')) (A, s, e) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        have hne : ¬((A, s, e) = (A, s', e')) := fun h ↦
          hs' (by injection h with _ h2; injection h2 with hs_eq; exact hs_eq.symm)
        simp [hne]
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro A' _ hA'
    have hzero : ((PMF.uniformOfFintype (Fin n → F)).bind fun s' ↦
        (PMF.iid errDist m).map fun e' ↦ (A', s', e')) (A, s, e) = 0 := by
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hzero2 : ((PMF.iid errDist m).map fun e' ↦ (A', s', e')) (A, s, e) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        have hne : ¬((A, s, e) = (A', s', e')) := fun h ↦
          hA' (by injection h with hA_eq; exact hA_eq.symm)
        simp [hne]
      simp [hzero2]
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal distribution of the observable LPN pair `(A, A *ᵥ s + e)`. -/
noncomputable def lpnInputDist {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    PMF (Matrix (Fin m) (Fin n) F × (Fin m → F)) :=
  (lpnSampleDist m n rowDist errDist).map fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2)

/-- Characterization of `lpnInputDist` as the pushforward of `lpnSampleDist`. -/
theorem lpnInputDist_eq {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    lpnInputDist m n rowDist errDist =
      (lpnSampleDist m n rowDist errDist).map fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2) := by
  rfl

/-- General Search-LPN distributional search problem (`prelims.tex:213-308`): sample
`(A, s, e) ~ lpnSampleDist m n rowDist errDist`, observe `(A, A *ᵥ s + e)`, and accept `s' = s`. -/
@[expose] noncomputable def lpnProblem {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) where
  distribution := lpnSampleDist m n rowDist errDist
  observe := fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2)
  accepts := fun t s' ↦ s' = t.2.1

/-- State distribution of `lpnProblem`. -/
@[simp]
theorem lpnProblem_distribution {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    (lpnProblem m n rowDist errDist).distribution = lpnSampleDist m n rowDist errDist := rfl

/-- Observation map of `lpnProblem`. -/
@[simp]
theorem lpnProblem_observe {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :
    (lpnProblem m n rowDist errDist).observe t = (t.1, t.1 *ᵥ t.2.1 + t.2.2) := rfl

/-- Acceptance predicate of `lpnProblem`. -/
@[simp]
theorem lpnProblem_accepts {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) (s' : Fin n → F) :
    (lpnProblem m n rowDist errDist).accepts t s' ↔ s' = t.2.1 := Iff.rfl

/-- Explicit formula for the success probability of a solver on `lpnProblem`. -/
theorem successProb_lpnProblem {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    successProb (lpnProblem m n rowDist errDist) alg =
      ∑ A : Matrix (Fin m) (Fin n) F, ∑ s : Fin n → F, ∑ e : Fin m → F,
        (lpnMatrixPMF rowDist m A).toReal * (PMF.uniformOfFintype (Fin n → F) s).toReal *
          (PMF.iid errDist m e).toReal *
          (alg (A, A *ᵥ s + e) s).toReal := by
  classical
  rw [successProb_eq_experiment_toReal, DistributionalSearchProblem.experiment, PMF.bind_apply,
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  have hmap : ((alg ((lpnProblem m n rowDist errDist).observe (A, s, e))).map
      (fun s' ↦ @decide ((lpnProblem m n rowDist errDist).accepts (A, s, e) s')
        (Classical.propDecidable _))) true = alg (A, A *ᵥ s + e) s := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
    · simp [lpnProblem]
    · intro s' _ hs'; simp [lpnProblem, hs']
    · intro h; exact absurd (Finset.mem_univ _) h
  change ((lpnSampleDist m n rowDist errDist (A, s, e) *
    ((alg ((lpnProblem m n rowDist errDist).observe (A, s, e))).map
      (fun s' ↦ @decide ((lpnProblem m n rowDist errDist).accepts (A, s, e) s')
        (Classical.propDecidable _))) true)).toReal = _
  rw [hmap, lpnSampleDist_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- The finite set $X_{q, n, \sigma}$ of vectors in `Fin n → F` of exact Hamming weight `σ`
(`prelims.tex:287`). -/
noncomputable def exactWeightFinset (F : Type) [Fintype F] [Zero F] (n σ : ℕ) :
    Finset (Fin n → F) := by
  classical
  exact Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v = σ

/-- `exactWeightFinset F n σ` is nonempty whenever `σ ≤ n` and `2 ≤ Fintype.card F`. -/
theorem exactWeightFinset_nonempty {F : Type} [Fintype F] [Zero F]
    {n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) :
    (exactWeightFinset F n σ).Nonempty := by
  classical
  have h1 : 1 < Fintype.card F := by omega
  obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card h1 (0 : F)
  refine ⟨fun i : Fin n ↦ if (i : ℕ) < σ then c else 0, ?_⟩
  simp only [exactWeightFinset, Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (if (i : ℕ) < σ then c else 0) ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < σ := by
    ext i
    by_cases hi : (i : ℕ) < σ <;> simp [hi, hc]
  rw [hfilt]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < σ).card = (Finset.range σ).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro k hk
      have hk_lt : k < σ := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk_lt hσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Membership characterization for `exactWeightFinset`. -/
theorem mem_exactWeightFinset {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ : ℕ} {v : Fin n → F} :
    v ∈ exactWeightFinset F n σ ↔ hammingNorm v = σ := by
  classical
  simp only [exactWeightFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  convert Iff.rfl

/-- Cardinality of `exactWeightFinset F n σ` equals `hammingSphereCard F n σ`. -/
theorem card_exactWeightFinset (F : Type) [Fintype F] [Zero F] (n σ : ℕ) :
    (exactWeightFinset F n σ).card = hammingSphereCard F n σ := by
  rfl

/-- Uniform distribution on vectors in `Fin n → F` of exact Hamming weight `σ`. -/
noncomputable def exactWeightRowDist (F : Type) [Fintype F] [Zero F]
    (n σ : ℕ) (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) : PMF (Fin n → F) :=
  PMF.uniformOfFinset (exactWeightFinset F n σ) (exactWeightFinset_nonempty hσ hq)

/-- Pointwise mass of `exactWeightRowDist`. -/
theorem exactWeightRowDist_apply {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n σ : ℕ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) (v : Fin n → F) :
    exactWeightRowDist F n σ hσ hq v =
      if hammingNorm v = σ then ((hammingSphereCard F n σ : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [exactWeightRowDist, PMF.uniformOfFinset_apply, card_exactWeightFinset]
  by_cases hv : hammingNorm v = σ
  · have hm : v ∈ exactWeightFinset F n σ := mem_exactWeightFinset.mpr hv
    simp [hv, hm]
  · have hm : v ∉ exactWeightFinset F n σ := fun h ↦ hv (mem_exactWeightFinset.mp h)
    simp [hv, hm]

/-- Row distribution $(\mathrm{Ber}(\sigma / n))^n$ for binary approximate-sparse LPN
(`prelims.tex:276`). -/
@[expose] noncomputable def approxSparseRowDistBinary (n σ : ℕ) (hn : 0 < n) (hσ : σ ≤ n) :
    PMF (Fin n → ZMod 2) :=
  PMF.iid
    (bernoulliZMod2 ((σ : ℝ) / n) (by positivity)
      ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hσ))) n

/-- Pointwise mass of `approxSparseRowDistBinary` as a product over coordinates. -/
theorem approxSparseRowDistBinary_apply {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n)
    (v : Fin n → ZMod 2) :
    approxSparseRowDistBinary n σ hn hσ v =
      ∏ i : Fin n, bernoulliZMod2 ((σ : ℝ) / n) (by positivity)
        ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hσ)) (v i) :=
  PMF.iid_apply _ v

/-- Pushforward characterization of `approxSparseRowDistBinary`. -/
theorem approxSparseRowDistBinary_map {α : Type*} {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n)
    (g : (Fin n → ZMod 2) → α) :
    (approxSparseRowDistBinary n σ hn hσ).map g =
      (PMF.iid (bernoulliZMod2 ((σ : ℝ) / n) (by positivity)
        ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hσ))) n).map g := rfl

/-- Scaling invariance of the binary approximate-sparse coordinate rate
`(k * σ) / (k * n) = σ / n`. -/
theorem approxSparseRowDistBinary_mul {n k σ : ℕ} (hn : 0 < n) (hk : 0 < k) (hσ : σ ≤ n) :
    approxSparseRowDistBinary (k * n) (k * σ) (Nat.mul_pos hk hn) (Nat.mul_le_mul_left k hσ) =
      PMF.iid (bernoulliZMod2 ((σ : ℝ) / n) (by positivity)
        ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hσ))) (k * n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrate : ((k * σ : ℕ) : ℝ) / ((k * n : ℕ) : ℝ) = (σ : ℝ) / (n : ℝ) := by
    push_cast; field_simp [hn0.ne', hk0.ne']
  simp only [approxSparseRowDistBinary]
  congr 1
  simp only [hrate]

/-- Row distribution $(\mathrm{Ber}_q(q\sigma / ((q - 1) n)))^n$ for $q$-ary approximate-sparse LPN
(`prelims.tex:298`). -/
@[expose] noncomputable def approxSparseRowDistField (F : Type) [Fintype F] [Zero F]
    (n σ : ℕ) (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) : PMF (Fin n → F) :=
  PMF.iid
    (bernoulliField F
      ((Fintype.card F : ℝ) * (σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)))
      (by
        have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
        have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
        positivity)
      (by
        have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
        have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_one (mul_pos hsub hn0)]
        have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hσ)) n

/-- Pointwise mass of `approxSparseRowDistField` as a product over coordinates. -/
theorem approxSparseRowDistField_apply {F : Type} [Fintype F] [Zero F]
    {n σ : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (v : Fin n → F) :
    approxSparseRowDistField F n σ hq hn hσ v =
      ∏ i : Fin n, bernoulliField F
        ((Fintype.card F : ℝ) * (σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)))
        (by
          have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
          have _ : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
          positivity)
        (by
          have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
          have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [div_le_one (mul_pos hsub hn0)]
          have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hcast]
          exact_mod_cast hσ) (v i) :=
  PMF.iid_apply _ v

/-- Pushforward characterization of `approxSparseRowDistField`. -/
theorem approxSparseRowDistField_map {F : Type} {α : Type*} [Fintype F] [Zero F]
    {n σ : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (g : (Fin n → F) → α) :
    (approxSparseRowDistField F n σ hq hn hσ).map g =
      (PMF.iid (bernoulliField F
        ((Fintype.card F : ℝ) * (σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)))
        (by
          have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
          have _ : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
          positivity)
        (by
          have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
          have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [div_le_one (mul_pos hsub hn0)]
          have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hcast]
          exact_mod_cast hσ)) n).map g := rfl

/-- Scaling invariance of the $q$-ary approximate-sparse coordinate rate. -/
theorem approxSparseRowDistField_mul {F : Type} [Fintype F] [Zero F]
    {n k σ : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n) (hk : 0 < k)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) :
    have hkn : 0 < k * n := Nat.mul_pos hk hn
    have hkσ : Fintype.card F * (k * σ) ≤ (Fintype.card F - 1) * (k * n) := by
      calc Fintype.card F * (k * σ) = k * (Fintype.card F * σ) := by ring
        _ ≤ k * ((Fintype.card F - 1) * n) := Nat.mul_le_mul_left k hσ
        _ = (Fintype.card F - 1) * (k * n) := by ring
    approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ =
      PMF.iid (bernoulliField F
        ((Fintype.card F : ℝ) * (σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)))
        (by
          have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
          have _ : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
          positivity)
        (by
          have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
          have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [div_le_one (mul_pos hsub hn0)]
          have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hcast]
          exact_mod_cast hσ)) (k * n) := by
  intro hkn hkσ
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 1 < Fintype.card F)
  have hsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrate : (Fintype.card F : ℝ) * ((k * σ : ℕ) : ℝ) /
      (((Fintype.card F : ℝ) - 1) * ((k * n : ℕ) : ℝ)) =
      (Fintype.card F : ℝ) * (σ : ℝ) / (((Fintype.card F : ℝ) - 1) * (n : ℝ)) := by
    push_cast; field_simp [hsub.ne', hn0.ne', hk0.ne']
  simp only [approxSparseRowDistField]
  congr 1
  simp only [hrate]

/-- Over `ZMod 2`, `approxSparseRowDistField` coincides with `approxSparseRowDistBinary`. -/
theorem approxSparseRowDistField_zmod2_eq_binary {n σ : ℕ} (hn : 0 < n) (h2σ : 2 * σ ≤ n) :
    approxSparseRowDistField (ZMod 2) n σ (by decide) hn (by simpa [ZMod.card] using h2σ) =
      approxSparseRowDistBinary n σ hn (by omega) := by
  simp only [approxSparseRowDistField, approxSparseRowDistBinary]
  congr 1
  have hα : ((Fintype.card (ZMod 2) : ℝ) * (σ : ℝ) /
      (((Fintype.card (ZMod 2) : ℝ) - 1) * (n : ℝ))) = 2 * ((σ : ℝ) / n) := by
    simp only [ZMod.card, Nat.cast_ofNat]
    ring
  have hσ_le : (σ : ℝ) / n ≤ 1 / 2 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
    have h2σ' : (2 : ℝ) * σ ≤ n := by exact_mod_cast h2σ
    linarith
  convert bernoulliField_zmod2_eq_bernoulliZMod2 (by positivity : 0 ≤ (σ : ℝ) / n) hσ_le

/-- Binary dense Search-$\mathrm{LPN}_{\eta, n, m}$ (`prelims.tex:213-220`). -/
@[expose] noncomputable def lpnBinary (m n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2))
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) (Fin n → ZMod 2) :=
  lpnProblem m n (PMF.uniformOfFintype (Fin n → ZMod 2)) (bernoulliZMod2 η h0 h1)

/-- General $q$-ary dense Search-$\mathrm{LPN}_{q, \eta, n, m}$ (`prelims.tex:224-230`). -/
@[expose] noncomputable def lpnField (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) :=
  lpnProblem m n (PMF.uniformOfFintype (Fin n → F)) (bernoulliField F η h0 h1)

/-- Binary exact-sparse Search-$\mathrm{LPN}_{\eta, n, m}^{= \sigma}$ (`prelims.tex:265-273`). -/
@[expose] noncomputable def lpnBinaryExactSparse (m n σ : ℕ) (η : ℝ)
    (hσ : σ ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2))
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) (Fin n → ZMod 2) :=
  lpnProblem m n (exactWeightRowDist (ZMod 2) n σ hσ (by decide)) (bernoulliZMod2 η h0 h1)

/-- Binary approximate-sparse Search-$\mathrm{LPN}_{\eta, n, m}^{\approx \sigma}$
(`prelims.tex:274-284`). -/
@[expose] noncomputable def lpnBinaryApproxSparse (m n σ : ℕ) (η : ℝ)
    (hn : 0 < n) (hσ : σ ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2))
      (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) (Fin n → ZMod 2) :=
  lpnProblem m n (approxSparseRowDistBinary n σ hn hσ) (bernoulliZMod2 η h0 h1)

/-- General $q$-ary exact-sparse Search-$\mathrm{LPN}_{q, \eta, n, m}^{= \sigma}$
(`prelims.tex:286-295`). -/
@[expose] noncomputable def lpnFieldExactSparse (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m n σ : ℕ) (η : ℝ) (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) :=
  lpnProblem m n (exactWeightRowDist F n σ hσ hq) (bernoulliField F η h0 h1)

/-- General $q$-ary approximate-sparse Search-$\mathrm{LPN}_{q, \eta, n, m}^{\approx \sigma}$
(`prelims.tex:296-301`). -/
@[expose] noncomputable def lpnFieldApproxSparse (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m n σ : ℕ) (η : ℝ) (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    DistributionalSearchProblem
      (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Matrix (Fin m) (Fin n) F × (Fin m → F)) (Fin n → F) :=
  lpnProblem m n (approxSparseRowDistField F n σ hq hn hσ) (bernoulliField F η h0 h1)

/-- Success probability characterization for `lpnBinary`. -/
theorem successProb_lpnBinary (m n : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) → PMF (Fin n → ZMod 2)) :
    successProb (lpnBinary m n η h0 h1) alg =
      successProb (lpnProblem m n (PMF.uniformOfFintype (Fin n → ZMod 2))
        (bernoulliZMod2 η h0 h1)) alg := rfl

/-- Success probability characterization for `lpnField`. -/
theorem successProb_lpnField {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    successProb (lpnField F m n η h0 h1) alg =
      successProb (lpnProblem m n (PMF.uniformOfFintype (Fin n → F))
        (bernoulliField F η h0 h1)) alg := rfl

/-- Success probability characterization for `lpnBinaryExactSparse`. -/
theorem successProb_lpnBinaryExactSparse (m n σ : ℕ) {η : ℝ} (hσ : σ ≤ n)
    (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) → PMF (Fin n → ZMod 2)) :
    successProb (lpnBinaryExactSparse m n σ η hσ h0 h1) alg =
      successProb (lpnProblem m n (exactWeightRowDist (ZMod 2) n σ hσ (by decide))
        (bernoulliZMod2 η h0 h1)) alg := rfl

/-- Success probability characterization for `lpnBinaryApproxSparse`. -/
theorem successProb_lpnBinaryApproxSparse (m n σ : ℕ) {η : ℝ} (hn : 0 < n) (hσ : σ ≤ n)
    (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)) → PMF (Fin n → ZMod 2)) :
    successProb (lpnBinaryApproxSparse m n σ η hn hσ h0 h1) alg =
      successProb (lpnProblem m n (approxSparseRowDistBinary n σ hn hσ)
        (bernoulliZMod2 η h0 h1)) alg := rfl

/-- Success probability characterization for `lpnFieldExactSparse`. -/
theorem successProb_lpnFieldExactSparse {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n σ : ℕ) {η : ℝ} (hσ : σ ≤ n) (hq : 2 ≤ Fintype.card F) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    successProb (lpnFieldExactSparse F m n σ η hσ hq h0 h1) alg =
      successProb (lpnProblem m n (exactWeightRowDist F n σ hσ hq)
        (bernoulliField F η h0 h1)) alg := rfl

/-- Success probability characterization for `lpnFieldApproxSparse`. -/
theorem successProb_lpnFieldApproxSparse {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n σ : ℕ) {η : ℝ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F)) :
    successProb (lpnFieldApproxSparse F m n σ η hq hn hσ h0 h1) alg =
      successProb (lpnProblem m n (approxSparseRowDistField F n σ hq hn hσ)
        (bernoulliField F η h0 h1)) alg := rfl

/-- Over $\mathbb{F}_2$, $\mathrm{LPN}_{2, 2\eta, n, m}$ coincides with $\mathrm{LPN}_{\eta, n, m}$
for $\eta \in [0, 1/2]$ (`general_lpn.tex:72`). -/
theorem lpnField_zmod2_eq_lpnBinary (m n : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    lpnField (ZMod 2) m n (2 * η) (by linarith) (by linarith) =
      lpnBinary m n η h0 (by linarith) := by
  simp only [lpnField, lpnBinary, bernoulliField_zmod2_eq_bernoulliZMod2 h0 h1]

/-- Over $\mathbb{F}_2$, $\mathrm{LPN}_{2, 2\eta, n, m}^{\approx \sigma}$ coincides with
$\mathrm{LPN}_{\eta, n, m}^{\approx \sigma}$ for $\eta \in [0, 1/2]$ and $2\sigma \le n$
(`sparse.tex:85`). -/
theorem lpnFieldApproxSparse_zmod2_eq_lpnBinaryApproxSparse (m n σ : ℕ) {η : ℝ}
    (hn : 0 < n) (h2σ : 2 * σ ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    lpnFieldApproxSparse (ZMod 2) m n σ (2 * η) (by decide) hn
        (by simpa [ZMod.card] using h2σ) (by linarith) (by linarith) =
      lpnBinaryApproxSparse m n σ η hn (by omega) h0 (by linarith) := by
  have hrow : approxSparseRowDistField (ZMod 2) n σ (by decide) hn
      (by simpa [ZMod.card] using h2σ) = approxSparseRowDistBinary n σ hn (by omega) := by
    simp only [approxSparseRowDistField, approxSparseRowDistBinary]
    congr 1
    have hα : ((Fintype.card (ZMod 2) : ℝ) * (σ : ℝ) /
        (((Fintype.card (ZMod 2) : ℝ) - 1) * (n : ℝ))) = 2 * ((σ : ℝ) / n) := by
      simp only [ZMod.card, Nat.cast_ofNat]
      ring
    have hσ_le : (σ : ℝ) / n ≤ 1 / 2 := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
      have h2σ' : (2 : ℝ) * σ ≤ n := by exact_mod_cast h2σ
      linarith
    convert bernoulliField_zmod2_eq_bernoulliZMod2 (by positivity : 0 ≤ (σ : ℝ) / n) hσ_le
  simp only [lpnFieldApproxSparse, lpnBinaryApproxSparse, hrow,
    bernoulliField_zmod2_eq_bernoulliZMod2 h0 h1]

/-! ### Marginals of `lpnSampleDist` -/

/-- Marginal probability of an event depending only on `A` under `lpnSampleDist`. -/
theorem lpnSampleDist_measure_fst {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (S : Set (Matrix (Fin m) (Fin n) F)) :
    (lpnSampleDist m n rowDist errDist).toOuterMeasure {t | t.1 ∈ S} =
      (lpnMatrixPMF rowDist m).toOuterMeasure S := by
  have hmap : (lpnSampleDist m n rowDist errDist).map Prod.fst = lpnMatrixPMF rowDist m := by
    simp only [lpnSampleDist, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    have hconst : ∀ a : Matrix (Fin m) (Fin n) F,
        (PMF.iid errDist m).map (fun _ ↦ a) = PMF.pure a := fun a ↦
      PMF.map_const (PMF.iid errDist m) a
    simp_rw [hconst]
    exact PMF.bind_pure _
  have hpre : {t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F) | t.1 ∈ S} =
      Prod.fst ⁻¹' S := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]

/-- Marginal probability of an event depending only on `e` under `lpnSampleDist`. -/
theorem lpnSampleDist_measure_err {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (S : Set (Fin m → F)) :
    (lpnSampleDist m n rowDist errDist).toOuterMeasure {t | t.2.2 ∈ S} =
      (PMF.iid errDist m).toOuterMeasure S := by
  have hmap : (lpnSampleDist m n rowDist errDist).map (fun t ↦ t.2.2) =
      PMF.iid errDist m := by
    simp only [lpnSampleDist, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id _
  have hpre : {t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F) | t.2.2 ∈ S} =
      (fun t ↦ t.2.2) ⁻¹' S := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]

/-- Marginal distribution of `(A, e)` under `lpnSampleDist` is the independent product of
`lpnMatrixPMF` and `iid errDist`. -/
theorem lpnSampleDist_map_A_e {F : Type} [Fintype F] [Nonempty F]
    (m n : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    (lpnSampleDist m n rowDist errDist).map (fun t ↦ (t.1, t.2.2)) =
      (lpnMatrixPMF rowDist m).bind fun A ↦
        (PMF.iid errDist m).map fun e ↦ (A, e) := by
  simp only [lpnSampleDist, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

/-! ### Section 2.4: Decodability of Dense LPN -/

/-- For any nonzero vector `u : Fin n → F` over a finite field `F`, multiplying a uniform random
matrix `A` by `u` produces a uniformly random vector `A *ᵥ u : Fin m → F`. -/
private theorem uniformMatrix_map_mulVec {F : Type} [Field F] [Fintype F]
    {m n : ℕ} {u : Fin n → F} (hu : u ≠ 0) :
    (lpnMatrixPMF (PMF.uniformOfFintype (Fin n → F)) m).map (fun A ↦ A *ᵥ u) =
      PMF.uniformOfFintype (Fin m → F) := by
  classical
  have hex : ∃ j₀ : Fin n, u j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  ext w
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hfib : (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) F ↦ w = A *ᵥ u).card =
      Fintype.card F ^ (m * (n - 1)) := by
    let e : {A : Matrix (Fin m) (Fin n) F // w = A *ᵥ u} ≃
        (Fin m → {j : Fin n // j ≠ j₀} → F) :=
      { toFun := fun A i j ↦ A.1 i j.1
        invFun := fun g ↦
          ⟨Matrix.of fun i j ↦
            if h : j = j₀ then
              (w i - ∑ k : {j : Fin n // j ≠ j₀}, g i k * u k.1) * (u j₀)⁻¹
            else g i ⟨j, h⟩, by
            funext i
            rw [Matrix.mulVec, dotProduct]
            have hsum :
                (∑ j : Fin n,
                  (if h : j = j₀ then
                    (w i - ∑ k : {j : Fin n // j ≠ j₀}, g i k * u k.1) * (u j₀)⁻¹
                  else g i ⟨j, h⟩) * u j) =
                (w i - ∑ k : {j : Fin n // j ≠ j₀}, g i k * u k.1) * (u j₀)⁻¹ * u j₀ +
                  ∑ j ∈ Finset.univ.erase j₀,
                    (if h : j = j₀ then
                      (w i - ∑ k : {j : Fin n // j ≠ j₀}, g i k * u k.1) * (u j₀)⁻¹
                    else g i ⟨j, h⟩) * u j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              simp only [↓reduceDIte]
            have herase :
                (∑ j ∈ Finset.univ.erase j₀,
                  (if h : j = j₀ then
                    (w i - ∑ k : {j : Fin n // j ≠ j₀}, g i k * u k.1) * (u j₀)⁻¹
                  else g i ⟨j, h⟩) * u j) =
                ∑ k : {j : Fin n // j ≠ j₀}, g i k * u k.1 := by
              refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
                (fun j hj ↦ ?_)
              simp [Finset.ne_of_mem_erase hj]
            simp only [Matrix.of_apply]
            rw [hsum, herase, mul_assoc, inv_mul_cancel₀ hj₀, mul_one, sub_add_cancel]⟩
        left_inv := fun A ↦ by
          apply Subtype.ext
          ext i j
          by_cases h : j = j₀
          · subst j
            simp only [Matrix.of_apply, ↓reduceDIte]
            have hrow : w i = (A.1 *ᵥ u) i := congrFun A.2 i
            rw [hrow, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have herase :
                (∑ k : {j : Fin n // j ≠ j₀}, A.1 i k.1 * u k.1) =
                  ∑ k ∈ Finset.univ.erase j₀, A.1 i k * u k := by
              refine (Finset.sum_bij (fun k hj ↦ ⟨k, Finset.ne_of_mem_erase hj⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
                (fun _ _ ↦ rfl)).symm
            rw [herase, add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
          · simp [h]
        right_inv := fun g ↦ by
          funext i j
          simp [j.2] }
    have hcard_ne : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [Fintype.card_subtype_compl, show Fintype.card {j : Fin n // j = j₀} = 1 from
        Fintype.card_unique, Fintype.card_fin]
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, hcard_ne, ← pow_mul, mul_comm]
  trans ((Finset.univ.filter fun A : Matrix (Fin m) (Fin n) F ↦ w = A *ᵥ u).card *
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ≥0∞)⁻¹)
  · trans (∑ A : Matrix (Fin m) (Fin n) F,
        if w = A *ᵥ u then (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases h : w = A *ᵥ u <;> simp [h, lpnMatrixPMF_uniform_apply]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hcardA : Fintype.card (Matrix (Fin m) (Fin n) F) = Fintype.card F ^ (m * n) := by
    change Fintype.card (Fin m → Fin n → F) = Fintype.card F ^ (m * n)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      mul_comm]
  have hcardW : Fintype.card (Fin m → F) = Fintype.card F ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun hn0 ↦ Fin.elim0 (hn0 ▸ j₀))
  have hexp : m * n = m * (n - 1) + m := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right m hn1)]
  rw [hcardA, hcardW, hexp, pow_add, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
    (Or.inl (by simp)), ← mul_assoc]
  rw [Nat.cast_pow, Nat.cast_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- Strengthened Gilbert–Varshamov distance + injectivity bound: for a uniform $m \times n$ matrix
`A` over a finite field `F` with $\eta < \frac{1}{4}(1 - 1/q)$ and
$m > \frac{2}{1 - H_q(4\eta)} n$, the event $\exists u \neq 0,\ \|A u\|_0 \le 4\eta m$ has
probability at most $q^{-n}$. -/
theorem gv_bound_injective {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη_lt : η < (1 - 1 / (Fintype.card F : ℝ)) / 4)
    (hm : 2 / (1 - qaryEntropy (Fintype.card F) (4 * η)) * (n : ℝ) < m) :
    ((lpnMatrixPMF (PMF.uniformOfFintype (Fin n → F)) m).toOuterMeasure
        {A | ∃ u : Fin n → F, u ≠ 0 ∧ (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m}).toReal ≤
      ((Fintype.card F : ℝ) ^ n)⁻¹ := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  set μA := lpnMatrixPMF (PMF.uniformOfFintype (Fin n → F)) m
  set E : (Fin n → F) → Set (Matrix (Fin m) (Fin n) F) :=
    fun u ↦ {A | (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m}
  have hunion :
      {A : Matrix (Fin m) (Fin n) F | ∃ u, u ≠ 0 ∧ (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m} =
        ⋃ u ∈ (Finset.univ.erase (0 : Fin n → F) : Finset (Fin n → F)), E u := by
    ext A
    simp [E]
  have hsub :
      (μA.toOuterMeasure
          {A | ∃ u, u ≠ 0 ∧ (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m}).toReal ≤
        ∑ u ∈ Finset.univ.erase (0 : Fin n → F), (μA.toOuterMeasure (E u)).toReal := by
    rw [hunion]
    have hle := MeasureTheory.measure_biUnion_finset_le (μ := μA.toOuterMeasure)
      (Finset.univ.erase (0 : Fin n → F)) E
    have hto := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun u _ ↦ PMF.toOuterMeasure_ne_top _ _) hle
    rwa [ENNReal.toReal_sum (fun u _ ↦ PMF.toOuterMeasure_ne_top _ _)] at hto
  have heach : ∀ u ∈ Finset.univ.erase (0 : Fin n → F),
      (μA.toOuterMeasure (E u)).toReal =
        (hammingBallCard F m ⌊4 * η * m⌋₊ : ℝ) / (q : ℝ) ^ m := by
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hball_eq : E u = (fun A ↦ A *ᵥ u) ⁻¹' {w : Fin m → F | hammingNorm w ≤ ⌊4 * η * m⌋₊} := by
      ext A
      simp only [E, Set.mem_ofPred_eq, Set.mem_preimage]
      exact (Nat.le_floor_iff (by positivity)).symm
    rw [hball_eq, ← PMF.toOuterMeasure_map_apply, uniformMatrix_map_mulVec hu0,
      PMF.toOuterMeasure_apply_toReal]
    trans (∑ a : Fin m → F, if hammingNorm a ≤ ⌊4 * η * m⌋₊ then ((q : ℝ) ^ m)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hcard : Fintype.card (Fin m → F) = q ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin]
      by_cases ha : hammingNorm a ≤ ⌊4 * η * m⌋₊
      · simp [ha, PMF.uniformOfFintype_apply, hcard]
      · simp [ha]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    congr 1
    rw [hammingBallCard_eq_card_filter]
  have hball_le :
      (hammingBallCard F m ⌊4 * η * m⌋₊ : ℝ) ≤
        (q : ℝ) ^ ((m : ℝ) * qaryEntropy q (4 * η)) :=
    entropy_bound_upper hq2 (by linarith) (by linarith) (Nat.floor_le (by positivity))
  have h1mH_pos : 0 < 1 - qaryEntropy q (4 * η) := by
    have hlt : qaryEntropy q (4 * η) < 1 := by
      have hlt_inv : 4 * η < 1 - 1 / (q : ℝ) := by linarith
      have hle1 : 4 * η ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
        linarith
      exact qaryEntropy_lt_one hq2 (by linarith) hle1 hlt_inv.ne
    linarith
  have hm_ineq : 2 * (n : ℝ) ≤ (m : ℝ) * (1 - qaryEntropy q (4 * η)) := by
    have hmul := mul_lt_mul_of_pos_right hm h1mH_pos
    have hsimp : 2 / (1 - qaryEntropy q (4 * η)) * (n : ℝ) * (1 - qaryEntropy q (4 * η)) =
        2 * (n : ℝ) := by
      field_simp [h1mH_pos.ne']
    linarith
  have hcard_erase : ((Finset.univ.erase (0 : Fin n → F)).card : ℝ) ≤ (q : ℝ) ^ n := by
    have hle : (Finset.univ.erase (0 : Fin n → F)).card ≤ Fintype.card (Fin n → F) :=
      Finset.card_le_univ _
    have hcf : Fintype.card (Fin n → F) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
    rw [hcf] at hle
    exact_mod_cast hle
  calc (μA.toOuterMeasure
          {A | ∃ u, u ≠ 0 ∧ (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m}).toReal
      ≤ ∑ u ∈ Finset.univ.erase (0 : Fin n → F), (μA.toOuterMeasure (E u)).toReal := hsub
    _ = ((Finset.univ.erase (0 : Fin n → F)).card : ℝ) *
          ((hammingBallCard F m ⌊4 * η * m⌋₊ : ℝ) / (q : ℝ) ^ m) := by
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ n * ((q : ℝ) ^ ((m : ℝ) * qaryEntropy q (4 * η)) / (q : ℝ) ^ m) := by
        gcongr
    _ = (q : ℝ) ^ ((n : ℝ) + (m : ℝ) * qaryEntropy q (4 * η) - (m : ℝ)) := by
        rw [← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_natCast (q : ℝ) m, mul_div_assoc',
          ← Real.rpow_add hq_pos, ← Real.rpow_sub hq_pos]
    _ ≤ (q : ℝ) ^ (-(n : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        linarith
    _ = ((q : ℝ) ^ n)⁻¹ := by
        rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast]

/-- Lemma `lemma:GV` (`prelims.tex:321-335`, Gilbert–Varshamov bound): for a uniform random
$m \times n$ matrix `A` over a finite field `F` with $\eta < \frac{1}{4}(1 - 1/q)$ and
$m > \frac{2}{1 - H_q(4\eta)} n$, the probability that $\mathrm{Im}(A)$ contains a nonzero
codeword of Hamming weight at most $4\eta m$ is at most $q^{-n}$. -/
theorem gv_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη_lt : η < (1 - 1 / (Fintype.card F : ℝ)) / 4)
    (hm : 2 / (1 - qaryEntropy (Fintype.card F) (4 * η)) * (n : ℝ) < m) :
    ((lpnMatrixPMF (PMF.uniformOfFintype (Fin n → F)) m).toOuterMeasure
        {A | ∃ w : Fin m → F, (∃ u : Fin n → F, A *ᵥ u = w) ∧ w ≠ 0 ∧
          (hammingNorm w : ℝ) ≤ 4 * η * m}).toReal ≤
      ((Fintype.card F : ℝ) ^ n)⁻¹ := by
  refine le_trans ?_ (gv_bound_injective hη0 hη_lt hm)
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  rintro A ⟨w, ⟨u, rfl⟩, hw0, hwt⟩
  refine ⟨u, ?_, hwt⟩
  intro hu0
  apply hw0
  simp [hu0]

/-- Lemma `lemma:error` (binary, `prelims.tex:337-356`): for $e \sim \mathrm{Ber}(\eta)^m$,
$\Pr[\|e\|_0 \ge 2\eta m] \le e^{-\eta m / 3}$ (and hence also $\Pr[\|e\|_0 > 2\eta m] \le
e^{-\eta m / 3}$). -/
theorem error_weight_bound_binary (m : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((PMF.iid (bernoulliZMod2 η h0 h1) m).toOuterMeasure
        {e | 2 * η * (m : ℝ) ≤ (hammingNorm e : ℝ)}).toReal ≤
      Real.exp (-(η * (m : ℝ) / 3)) := by
  classical
  have hpi : PMF.iid (bernoulliZMod2 η h0 h1) m =
      PMF.pi (fun _ : Fin m ↦ bernoulliZMod2 η h0 h1) := PMF.iid_eq_pi _ m
  let X : Fin m → ZMod 2 → ℝ := fun _ a ↦ if a ≠ 0 then 1 else 0
  have hX : ∀ i a, a ∈ (bernoulliZMod2 η h0 h1).support → X i a ∈ Set.Icc 0 1 := by
    intro _ a _; by_cases ha : a = 0 <;> simp [X, ha]
  have hμ : ∑ i : Fin m, ∑ a : ZMod 2, (bernoulliZMod2 η h0 h1 a).toReal * X i a ≤ η * m := by
    have hinner : ∀ i : Fin m,
        ∑ a : ZMod 2, (bernoulliZMod2 η h0 h1 a).toReal * X i a = η := fun _ ↦ by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [X, h10, h0]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm]
  have hch := chernoff_upper (fun _ : Fin m ↦ bernoulliZMod2 η h0 h1) X hX hμ
    (by norm_num : (0 : ℝ) ≤ 1)
  have hset : {e : Fin m → ZMod 2 | 2 * η * (m : ℝ) ≤ (hammingNorm e : ℝ)} =
      {e : Fin m → ZMod 2 | (1 + 1) * (η * (m : ℝ)) ≤ ∑ i : Fin m, X i (e i)} := by
    ext e
    simp only [Set.mem_ofPred_eq, X, hammingNorm, Finset.sum_boole]
    ring_nf
  rw [hpi, hset]
  refine hch.trans_eq ?_
  congr 1
  ring

/-- Lemma `lemma:error` ($q$-ary, `prelims.tex:337-356`): for $e \sim \mathrm{Ber}_q(\eta)^m$,
$\Pr[\|e\|_0 \ge 2\eta m] \le e^{-\eta m / 3}$. -/
theorem error_weight_bound_field (F : Type) [Fintype F] [Zero F] [DecidableEq F]
    (m : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((PMF.iid (bernoulliField F η h0 h1) m).toOuterMeasure
        {e | 2 * η * (m : ℝ) ≤ (hammingNorm e : ℝ)}).toReal ≤
      Real.exp (-(η * (m : ℝ) / 3)) := by
  classical
  have hpi : PMF.iid (bernoulliField F η h0 h1) m =
      PMF.pi (fun _ : Fin m ↦ bernoulliField F η h0 h1) := PMF.iid_eq_pi _ m
  let X : Fin m → F → ℝ := fun _ a ↦ if a ≠ 0 then 1 else 0
  have hX : ∀ i a, a ∈ (bernoulliField F η h0 h1).support → X i a ∈ Set.Icc 0 1 := by
    intro _ a _; by_cases ha : a = 0 <;> simp [X, ha]
  have hμ : ∑ i : Fin m, ∑ a : F, (bernoulliField F η h0 h1 a).toReal * X i a ≤ η * m := by
    have hinner : ∀ i : Fin m,
        ∑ a : F, (bernoulliField F η h0 h1 a).toReal * X i a ≤ η := fun i ↦ by
      have heq : ∑ a : F, (bernoulliField F η h0 h1 a).toReal * X i a =
          ((bernoulliField F η h0 h1).toOuterMeasure {x | x ≠ 0}).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = 0 <;> simp [X, ha]
      rw [heq, bernoulliField_prob_ne_zero]
      have hq0 : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by positivity
      nlinarith
    calc ∑ i : Fin m, ∑ a : F, (bernoulliField F η h0 h1 a).toReal * X i a
        ≤ ∑ _i : Fin m, η := Finset.sum_le_sum fun i _ ↦ hinner i
      _ = η * m := by simp [mul_comm]
  have hch := chernoff_upper (fun _ : Fin m ↦ bernoulliField F η h0 h1) X hX hμ
    (by norm_num : (0 : ℝ) ≤ 1)
  have hset : {e : Fin m → F | 2 * η * (m : ℝ) ≤ (hammingNorm e : ℝ)} =
      {e : Fin m → F | (1 + 1) * (η * (m : ℝ)) ≤ ∑ i : Fin m, X i (e i)} := by
    ext e
    simp only [Set.mem_ofPred_eq, X, hammingNorm, Finset.sum_boole]
    ring_nf
  rw [hpi, hset]
  refine hch.trans_eq ?_
  congr 1
  ring

/-- Helper: triangle inequality for Hamming norm on `Fin m → F`. -/
private lemma hammingNorm_sub_le_add {F : Type} [AddCommGroup F] [DecidableEq F] {m : ℕ}
    (x y : Fin m → F) : hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y := by
  have hsub : (Finset.univ.filter fun i : Fin m ↦ (x - y) i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin m ↦ x i ≠ 0) ∪
      (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Corollary `corollary:decode` ($q$-ary, `prelims.tex:358-363`): for a dense
$\mathrm{LPN}_{q,\eta,n,m}$ instance with $\eta < \frac{1}{4}(1 - 1/q)$ and
$m > \frac{2}{1 - H_q(4\eta)} n$, the true secret `s` is the unique vector `v` satisfying
$\|b - A v\|_0 \le 2\eta m$ with probability at least $1 - q^{-n} - e^{-\eta m / 3}$. -/
theorem lpn_unique_decode_field {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη_lt : η < (1 - 1 / (Fintype.card F : ℝ)) / 4)
    (hm : 2 / (1 - qaryEntropy (Fintype.card F) (4 * η)) * (n : ℝ) < m) :
    1 - ((Fintype.card F : ℝ) ^ n)⁻¹ - Real.exp (-(η * (m : ℝ) / 3)) ≤
      ((lpnSampleDist m n (PMF.uniformOfFintype (Fin n → F))
          (bernoulliField F η hη0 hη1)).toOuterMeasure
        {t | ∀ v : Fin n → F,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ 2 * η * (m : ℝ) ↔
            v = t.2.1}).toReal := by
  set μ := lpnSampleDist m n (PMF.uniformOfFintype (Fin n → F)) (bernoulliField F η hη0 hη1)
  set G : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | ∀ v : Fin n → F,
      (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ 2 * η * (m : ℝ) ↔ v = t.2.1}
  set B₁ : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | ∃ u : Fin n → F, u ≠ 0 ∧ (hammingNorm (t.1 *ᵥ u) : ℝ) ≤ 4 * η * m}
  set B₂ : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | 2 * η * (m : ℝ) ≤ (hammingNorm t.2.2 : ℝ)}
  have hsub : Gᶜ ⊆ B₁ ∪ B₂ := by
    intro ⟨A, s, e⟩ hmem
    by_contra hnot
    have hA : ∀ u : Fin n → F, u ≠ 0 → 4 * η * m < (hammingNorm (A *ᵥ u) : ℝ) := by
      intro u hu
      by_contra hle
      push Not at hle
      exact hnot (Or.inl ⟨u, hu, hle⟩)
    have he : (hammingNorm e : ℝ) < 2 * η * m := by
      by_contra hle
      push Not at hle
      exact hnot (Or.inr hle)
    apply hmem
    intro v
    constructor
    · intro hv
      by_contra hvs
      have hne : s - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvs)
      have hAu := hA (s - v) hne
      have htri : (hammingNorm (A *ᵥ (s - v)) : ℝ) ≤
          (hammingNorm ((A *ᵥ s + e) - A *ᵥ v) : ℝ) + (hammingNorm e : ℝ) := by
        have hid : A *ᵥ (s - v) = ((A *ᵥ s + e) - A *ᵥ v) - e := by
          rw [Matrix.mulVec_sub]
          abel
        rw [hid]
        exact_mod_cast hammingNorm_sub_le_add ((A *ᵥ s + e) - A *ᵥ v) e
      linarith
    · intro hv
      subst hv
      have hid : (A *ᵥ v + e) - A *ᵥ v = e := by abel
      rw [hid]
      exact he.le
  have hcompl : (μ.toOuterMeasure Gᶜ).toReal ≤
      ((Fintype.card F : ℝ) ^ n)⁻¹ + Real.exp (-(η * (m : ℝ) / 3)) := by
    have h1 := MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub
    have h2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) B₁ B₂
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
      (h1.trans h2)
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at h3
    have hB1 : (μ.toOuterMeasure B₁).toReal ≤ ((Fintype.card F : ℝ) ^ n)⁻¹ := by
      have hB1_eq : B₁ = {t | t.1 ∈
          {A | ∃ u : Fin n → F, u ≠ 0 ∧ (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m}} := rfl
      rw [hB1_eq, lpnSampleDist_measure_fst]
      exact gv_bound_injective hη0 hη_lt hm
    have hB2 : (μ.toOuterMeasure B₂).toReal ≤ Real.exp (-(η * (m : ℝ) / 3)) := by
      have hB2_eq : B₂ = {t | t.2.2 ∈ {e | 2 * η * (m : ℝ) ≤ (hammingNorm e : ℝ)}} := rfl
      rw [hB2_eq, lpnSampleDist_measure_err]
      exact error_weight_bound_field F m hη0 hη1
    linarith
  have hadd := PMF.toOuterMeasure_toReal_add_compl μ G
  linarith

/-- Binary unique decoding for dense $\mathrm{LPN}_{\eta, n, m}$ (`prelims.tex:358-363`):
holds for all $\eta \in [0, 1/8)$ and $m > \frac{2}{1 - H_2(4\eta)} n$. -/
theorem lpn_unique_decode_binary {m n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη8 : η < 1 / 8)
    (hm : 2 / (1 - qaryEntropy 2 (4 * η)) * (n : ℝ) < m) :
    1 - ((2 : ℝ) ^ n)⁻¹ - Real.exp (-(η * (m : ℝ) / 3)) ≤
      ((lpnSampleDist m n (PMF.uniformOfFintype (Fin n → ZMod 2))
          (bernoulliZMod2 η hη0 (by linarith))).toOuterMeasure
        {t | ∀ v : Fin n → ZMod 2,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ 2 * η * (m : ℝ) ↔
            v = t.2.1}).toReal := by
  set μ := lpnSampleDist m n (PMF.uniformOfFintype (Fin n → ZMod 2))
    (bernoulliZMod2 η hη0 (by linarith))
  set G : Set (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    {t | ∀ v : Fin n → ZMod 2,
      (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ 2 * η * (m : ℝ) ↔ v = t.2.1}
  set B₁ : Set (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    {t | ∃ u : Fin n → ZMod 2, u ≠ 0 ∧ (hammingNorm (t.1 *ᵥ u) : ℝ) ≤ 4 * η * m}
  set B₂ : Set (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    {t | 2 * η * (m : ℝ) ≤ (hammingNorm t.2.2 : ℝ)}
  have hsub : Gᶜ ⊆ B₁ ∪ B₂ := by
    intro ⟨A, s, e⟩ hmem
    by_contra hnot
    have hA : ∀ u : Fin n → ZMod 2, u ≠ 0 → 4 * η * m < (hammingNorm (A *ᵥ u) : ℝ) := by
      intro u hu
      by_contra hle
      push Not at hle
      exact hnot (Or.inl ⟨u, hu, hle⟩)
    have he : (hammingNorm e : ℝ) < 2 * η * m := by
      by_contra hle
      push Not at hle
      exact hnot (Or.inr hle)
    apply hmem
    intro v
    constructor
    · intro hv
      by_contra hvs
      have hne : s - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvs)
      have hAu := hA (s - v) hne
      have htri : (hammingNorm (A *ᵥ (s - v)) : ℝ) ≤
          (hammingNorm ((A *ᵥ s + e) - A *ᵥ v) : ℝ) + (hammingNorm e : ℝ) := by
        have hid : A *ᵥ (s - v) = ((A *ᵥ s + e) - A *ᵥ v) - e := by
          rw [Matrix.mulVec_sub]
          abel
        rw [hid]
        exact_mod_cast hammingNorm_sub_le_add ((A *ᵥ s + e) - A *ᵥ v) e
      linarith
    · intro hv
      subst hv
      have hid : (A *ᵥ v + e) - A *ᵥ v = e := by abel
      rw [hid]
      exact he.le
  have hcompl : (μ.toOuterMeasure Gᶜ).toReal ≤
      ((2 : ℝ) ^ n)⁻¹ + Real.exp (-(η * (m : ℝ) / 3)) := by
    have h1 := MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub
    have h2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) B₁ B₂
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
      (h1.trans h2)
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at h3
    have hB1 : (μ.toOuterMeasure B₁).toReal ≤ ((2 : ℝ) ^ n)⁻¹ := by
      have hB1_eq : B₁ = {t | t.1 ∈
          {A | ∃ u : Fin n → ZMod 2, u ≠ 0 ∧ (hammingNorm (A *ᵥ u) : ℝ) ≤ 4 * η * m}} := rfl
      rw [hB1_eq, lpnSampleDist_measure_fst]
      have hgv := gv_bound_injective (F := ZMod 2) (m := m) (n := n) (η := η) hη0
        (by simp [ZMod.card]; linarith) (by simpa [ZMod.card] using hm)
      simpa [ZMod.card] using hgv
    have hB2 : (μ.toOuterMeasure B₂).toReal ≤ Real.exp (-(η * (m : ℝ) / 3)) := by
      have hB2_eq : B₂ = {t | t.2.2 ∈ {e | 2 * η * (m : ℝ) ≤ (hammingNorm e : ℝ)}} := rfl
      rw [hB2_eq, lpnSampleDist_measure_err]
      exact error_weight_bound_binary m hη0 (by linarith)
    linarith
  have hadd := PMF.toOuterMeasure_toReal_add_compl μ G
  linarith

end Papers.arxiv_2605_10056
