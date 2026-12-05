module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Kumar, Nandyala Hemachandra, "A Label
   Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution",
   arXiv:2610.22998 (v1), https://arxiv.org/abs/2610.22998. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Neighborhood Label Distributions, Noise Models, and Stochastic Graph Corruption

Core definitions and foundational API for Kumar and Hemachandra,
"A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution"
(`arXiv:2610.22998v1`).

## Main declarations

- **Neighborhood label distribution (`sec:nld_main`)**: `classCount`, `nldVec`, `nldPMF`,
  `localHomophily`, and `pmfShannonEntropyReal_nldPMF`.
- **Label-noise transition matrices (`sec:noise_mod`)**: `uniformMatrix`, `slnMatrix`
  (`matrix:sln`), `pwnMatrix` (`eq:pair_matrix`), and doubly-stochastic membership lemmas.
- **Stochastic label-noise model**: `rowTransitionPMF`, `vecMulPMF`, `noisyLabelMeasure`,
  `expectedNoisyNLDVec`, `expectedNoisyNLDPMF`, and `integral_nldVec_eq_vecMul`.

## Source correspondence

Read against `log_2026.tex` (`arXiv:2610.22998v1`):
- Section 2 (`sec:sln`): `slnMatrix`, `slnMatrix_mem_doublyStochastic`.
- Section 2 (`sec:pairwise_noise`): `pwnMatrix`, `pwnMatrix_mem_doublyStochastic`.
- Section 2 (`sec:nld_main`): `classCount`, `nldVec`, `nldPMF`.
- Section 4 (`sec:high_fp`): `localHomophily`, `localHomophily_eq_nldVec`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open Finset Matrix MeasureTheory InformationTheory

namespace Papers.arxiv_2610_22998

section NeighborhoodLabelDistribution

variable {V : Type*} [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}

/-- Exact integer count `c_{v,j}` of neighbors of `v` in `G` whose label under `y` is `j`. -/
def classCount (y : V → Fin K) (v : V) (j : Fin K) : ℕ :=
  #{u ∈ G.neighborFinset v | y u = j}

lemma classCount_def (y : V → Fin K) (v : V) (j : Fin K) :
    classCount G y v j = #{u ∈ G.neighborFinset v | y u = j} := by
  rw [classCount]

lemma classCount_le_degree (y : V → Fin K) (v : V) (j : Fin K) :
    classCount G y v j ≤ G.degree v := by
  rw [classCount_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

@[simp]
lemma sum_classCount_eq_degree (y : V → Fin K) (v : V) :
    ∑ j : Fin K, classCount G y v j = G.degree v := by
  classical
  simp only [classCount_def, ← G.card_neighborFinset_eq_degree]
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp
  · intro a _ b _ hab
    simp only [Finset.disjoint_left, Finset.mem_filter]
    rintro u ⟨_, rfl⟩ ⟨_, hba⟩
    exact hab hba

/-- Neighborhood Label Distribution (NLD) vector `l_v` of node `v` in `G` under labels `y`. -/
noncomputable def nldVec (y : V → Fin K) (v : V) (j : Fin K) : ℝ :=
  (classCount G y v j : ℝ) / (G.degree v : ℝ)

lemma nldVec_def (y : V → Fin K) (v : V) (j : Fin K) :
    nldVec G y v j = (classCount G y v j : ℝ) / (G.degree v : ℝ) := by
  rw [nldVec]

lemma nldVec_nonneg (y : V → Fin K) (v : V) (j : Fin K) :
    0 ≤ nldVec G y v j := by
  rw [nldVec_def]
  positivity

lemma nldVec_le_one (y : V → Fin K) (v : V) (j : Fin K) :
    nldVec G y v j ≤ 1 := by
  rw [nldVec_def]
  rcases Nat.eq_zero_or_pos (G.degree v) with hd | hd
  · simp [hd]
  · rw [div_le_one (Nat.cast_pos.mpr hd)]
    exact_mod_cast classCount_le_degree G y v j

lemma sum_nldVec_eq_one (y : V → Fin K) {v : V} (hv : 0 < G.degree v) :
    ∑ j : Fin K, nldVec G y v j = 1 := by
  simp only [nldVec_def, ← Finset.sum_div, ← Nat.cast_sum, sum_classCount_eq_degree]
  exact div_self (Nat.cast_pos.mpr hv).ne'

/-- NLD of a positive-degree vertex `v` packaged as a `PMF (Fin K)`. -/
noncomputable def nldPMF (y : V → Fin K) {v : V} (hv : 0 < G.degree v) : PMF (Fin K) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (nldVec G y v j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ nldVec_nonneg G y v j),
      sum_nldVec_eq_one G y hv, ENNReal.ofReal_one]

lemma nldPMF_apply (y : V → Fin K) {v : V} (hv : 0 < G.degree v) (j : Fin K) :
    nldPMF G y hv j = ENNReal.ofReal (nldVec G y v j) := by
  rw [nldPMF, PMF.ofFintype_apply]

@[simp]
lemma nldPMF_toReal (y : V → Fin K) {v : V} (hv : 0 < G.degree v) (j : Fin K) :
    (nldPMF G y hv j).toReal = nldVec G y v j := by
  rw [nldPMF_apply, ENNReal.toReal_ofReal (nldVec_nonneg G y v j)]

lemma pmfShannonEntropyReal_nldPMF (y : V → Fin K) {v : V} (hv : 0 < G.degree v) :
    pmfShannonEntropyReal (nldPMF G y hv) = ∑ j : Fin K, Real.negMulLog (nldVec G y v j) := by
  simp [pmfShannonEntropyReal_def]

/-- Clean local homophily of vertex `v` under labeling `y`: fraction of neighbors sharing `y v`. -/
noncomputable def localHomophily (y : V → Fin K) (v : V) : ℝ :=
  (#{u ∈ G.neighborFinset v | y u = y v} : ℝ) / (G.degree v : ℝ)

lemma localHomophily_def (y : V → Fin K) (v : V) :
    localHomophily G y v = (#{u ∈ G.neighborFinset v | y u = y v} : ℝ) / (G.degree v : ℝ) := by
  rw [localHomophily]

lemma localHomophily_eq_nldVec (y : V → Fin K) (v : V) :
    localHomophily G y v = nldVec G y v (y v) := by
  rw [localHomophily_def, nldVec_def, classCount_def]

lemma localHomophily_nonneg (y : V → Fin K) (v : V) : 0 ≤ localHomophily G y v := by
  rw [localHomophily_eq_nldVec]
  exact nldVec_nonneg G y v (y v)

lemma localHomophily_le_one (y : V → Fin K) (v : V) : localHomophily G y v ≤ 1 := by
  rw [localHomophily_eq_nldVec]
  exact nldVec_le_one G y v (y v)

end NeighborhoodLabelDistribution

section NoiseMatrices

/-- The `K × K` uniform matrix `U` with every entry equal to `1 / K`. -/
noncomputable def uniformMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun _ _ ↦ (K : ℝ)⁻¹

lemma uniformMatrix_def (K : ℕ) :
    uniformMatrix K = Matrix.of (fun _ _ : Fin K ↦ (K : ℝ)⁻¹) := by
  rw [uniformMatrix]

@[simp]
lemma uniformMatrix_apply (K : ℕ) (i j : Fin K) :
    uniformMatrix K i j = (K : ℝ)⁻¹ := by
  rw [uniformMatrix_def, Matrix.of_apply]

@[simp]
lemma uniformMatrix_transpose (K : ℕ) : (uniformMatrix K)ᵀ = uniformMatrix K := by
  ext i j
  simp

lemma uniformMatrix_mem_doublyStochastic (K : ℕ) [NeZero K] :
    uniformMatrix K ∈ doublyStochastic ℝ (Fin K) := by
  rw [mem_doublyStochastic_iff_sum]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  refine ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K), fun i ↦ ?_, fun j ↦ ?_⟩ <;>
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hK]

@[simp]
lemma uniformMatrix_mul_uniformMatrix (K : ℕ) [NeZero K] :
    uniformMatrix K * uniformMatrix K = uniformMatrix K := by
  ext i j
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [Matrix.mul_apply, uniformMatrix_apply, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  field_simp

lemma mul_uniformMatrix_of_mem_rowStochastic {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ Matrix.rowStochastic ℝ (Fin K)) :
    C * uniformMatrix K = uniformMatrix K := by
  ext i j
  simp only [Matrix.mul_apply, uniformMatrix_apply, ← Finset.sum_mul,
    Matrix.sum_row_of_mem_rowStochastic hC i, one_mul]

lemma uniformMatrix_mul_of_mem_colStochastic {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin K)) :
    uniformMatrix K * C = uniformMatrix K := by
  ext i j
  simp only [Matrix.mul_apply, uniformMatrix_apply, ← Finset.mul_sum,
    Matrix.sum_col_of_mem_colStochastic hC j, mul_one]

lemma vecMul_uniformMatrix_eq_const {K : ℕ} {l : Fin K → ℝ} (hl : ∑ i, l i = 1) :
    l ᵥ* uniformMatrix K = fun _ ↦ (K : ℝ)⁻¹ := by
  ext j
  simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hl]

/-- Symmetric Label Noise (SLN) transition matrix `Q_sln` (`matrix:sln`) with noise rate `p`. -/
noncomputable def slnMatrix (K : ℕ) (p : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - p else p / ((K : ℝ) - 1)

lemma slnMatrix_def (K : ℕ) (p : ℝ) :
    slnMatrix K p = Matrix.of (fun i j : Fin K ↦ if i = j then 1 - p else p / ((K : ℝ) - 1)) := by
  rw [slnMatrix]

@[simp]
lemma slnMatrix_apply (K : ℕ) (p : ℝ) (i j : Fin K) :
    slnMatrix K p i j = if i = j then 1 - p else p / ((K : ℝ) - 1) := by
  rw [slnMatrix_def, Matrix.of_apply]

lemma slnMatrix_apply_diag (K : ℕ) (p : ℝ) (i : Fin K) :
    slnMatrix K p i i = 1 - p := by simp

lemma slnMatrix_apply_ne (K : ℕ) (p : ℝ) {i j : Fin K} (hij : i ≠ j) :
    slnMatrix K p i j = p / ((K : ℝ) - 1) := by simp [hij]

@[simp]
lemma slnMatrix_transpose (K : ℕ) (p : ℝ) : (slnMatrix K p)ᵀ = slnMatrix K p := by
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

lemma slnMatrix_eq_smul_one_add_smul_uniform {K : ℕ} (hK : 2 ≤ K) (p : ℝ) :
    let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
    slnMatrix K p = α • (1 : Matrix (Fin K) (Fin K) ℝ) + (1 - α) • uniformMatrix K := by
  intro α
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [slnMatrix_apply_diag, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, uniformMatrix_apply, α]
    field_simp
    ring
  · simp only [slnMatrix_apply_ne K p hij, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add, uniformMatrix_apply, α]
    field_simp
    ring

lemma slnMatrix_mem_doublyStochastic {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    slnMatrix K p ∈ doublyStochastic ℝ (Fin K) := by
  rw [mem_doublyStochastic_iff_sum]
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hnn : ∀ i j : Fin K, 0 ≤ slnMatrix K p i j := fun i j ↦ by
    by_cases h : i = j
    · simpa [h] using sub_nonneg.mpr hp.2
    · simpa [h] using div_nonneg hp.1 hK1.le
  have hrow : ∀ i : Fin K, ∑ j : Fin K, slnMatrix K p i j = 1 := fun i ↦ by
    have hsum : ∑ j : Fin K, slnMatrix K p i j =
        slnMatrix K p i i + ∑ j ∈ Finset.univ.erase i, slnMatrix K p i j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hsum, slnMatrix_apply_diag]
    have hconst : ∑ j ∈ Finset.univ.erase i, slnMatrix K p i j =
        ∑ _j ∈ Finset.univ.erase i, p / ((K : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ slnMatrix_apply_ne K p (Finset.ne_of_mem_erase hj).symm
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one,
      mul_div_cancel₀ _ hK1.ne']
    ring
  refine ⟨hnn, hrow, fun j ↦ ?_⟩
  have hsym : ∀ i : Fin K, slnMatrix K p i j = slnMatrix K p j i := fun i ↦ by
    simp [slnMatrix_apply, eq_comm]
  simp_rw [hsym]
  exact hrow j

/-- Pairwise Label Noise (PWN) transition matrix `Q_pw` (`eq:pair_matrix`) with noise rate `p`. -/
noncomputable def pwnMatrix (K : ℕ) (p : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if j = i then 1 - p else if (j : ℕ) = ((i : ℕ) + 1) % K then p else 0

lemma pwnMatrix_def (K : ℕ) (p : ℝ) :
    pwnMatrix K p = Matrix.of (fun i j : Fin K ↦
      if j = i then 1 - p else if (j : ℕ) = ((i : ℕ) + 1) % K then p else 0) := by
  rw [pwnMatrix]

@[simp]
lemma pwnMatrix_apply (K : ℕ) (p : ℝ) (i j : Fin K) :
    pwnMatrix K p i j =
      if j = i then 1 - p else if (j : ℕ) = ((i : ℕ) + 1) % K then p else 0 := by
  rw [pwnMatrix_def, Matrix.of_apply]

lemma pwnMatrix_apply_diag (K : ℕ) (p : ℝ) (i : Fin K) :
    pwnMatrix K p i i = 1 - p := by simp

private lemma fin_add_one_ne_self {K : ℕ} [NeZero K] (hK : 2 ≤ K) (i : Fin K) :
    i + 1 ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  have h1 : ((1 : Fin K) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1] at hval
  rcases lt_or_ge (i.val + 1) K with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hiK : i.val + 1 = K := by omega
    rw [hiK, Nat.mod_self] at hval; omega

private lemma fin_sub_one_ne_self {K : ℕ} [NeZero K] (hK : 2 ≤ K) (j : Fin K) :
    j - 1 ≠ j := by
  intro h
  have h1 := congrArg (· + 1) h
  rw [sub_add_cancel] at h1
  exact fin_add_one_ne_self hK j h1.symm

private lemma fin_val_eq_add_one_mod_iff {K : ℕ} [NeZero K] (hK : 2 ≤ K) (i j : Fin K) :
    (j : ℕ) = ((i : ℕ) + 1) % K ↔ j = i + 1 := by
  have h1 : ((1 : Fin K) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.ext_iff, Fin.val_add, h1]

lemma pwnMatrix_apply_add_one {K : ℕ} [NeZero K] (hK : 2 ≤ K) (p : ℝ) (i : Fin K) :
    pwnMatrix K p i (i + 1) = p := by
  have hne : i + 1 ≠ i := fin_add_one_ne_self hK i
  have hmod : ((i + 1 : Fin K) : ℕ) = ((i : ℕ) + 1) % K :=
    (fin_val_eq_add_one_mod_iff hK i (i + 1)).mpr rfl
  simp [hne, hmod]

lemma pwnMatrix_mem_doublyStochastic {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pwnMatrix K p ∈ doublyStochastic ℝ (Fin K) := by
  have : NeZero K := ⟨by omega⟩
  rw [mem_doublyStochastic_iff_sum]
  have hnn : ∀ i j : Fin K, 0 ≤ pwnMatrix K p i j := fun i j ↦ by
    simp only [pwnMatrix_apply]
    split_ifs
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
    · exact le_rfl
  have hrow : ∀ i : Fin K, ∑ j : Fin K, pwnMatrix K p i j = 1 := fun i ↦ by
    have hterm : ∀ j : Fin K, pwnMatrix K p i j =
        (if j = i then 1 - p else 0) + (if j = i + 1 then p else 0) := fun j ↦ by
      rw [pwnMatrix_apply]
      by_cases hji : j = i
      · subst hji
        have hne : j ≠ j + 1 := (fin_add_one_ne_self hK j).symm
        simp [hne]
      · by_cases hjs : j = i + 1
        · subst hjs
          have hmod : ((i + 1 : Fin K) : ℕ) = ((i : ℕ) + 1) % K :=
            (fin_val_eq_add_one_mod_iff hK i (i + 1)).mpr rfl
          simp [hji, hmod]
        · have hmod : ¬((j : ℕ) = ((i : ℕ) + 1) % K) := by
            rw [fin_val_eq_add_one_mod_iff hK i j]
            exact hjs
          simp [hji, hjs, hmod]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hcol : ∀ j : Fin K, ∑ i : Fin K, pwnMatrix K p i j = 1 := fun j ↦ by
    have hterm : ∀ i : Fin K, pwnMatrix K p i j =
        (if i = j then 1 - p else 0) + (if i = j - 1 then p else 0) := fun i ↦ by
      have hpred_eq : ((j : ℕ) = ((i : ℕ) + 1) % K) ↔ i = j - 1 := by
        rw [fin_val_eq_add_one_mod_iff hK i j, eq_sub_iff_add_eq, eq_comm]
      rw [pwnMatrix_apply]
      by_cases hij : i = j
      · subst hij
        have hne : i ≠ i - 1 := (fin_sub_one_ne_self hK i).symm
        simp [hne]
      · by_cases his : i = j - 1
        · subst his
          have hne : j ≠ j - 1 := (fin_sub_one_ne_self hK j).symm
          have hmod : (j : ℕ) = (((j - 1 : Fin K) : ℕ) + 1) % K := hpred_eq.mpr rfl
          simp [hij, hne, hmod]
        · have hne : j ≠ i := Ne.symm hij
          have hmod : ¬((j : ℕ) = ((i : ℕ) + 1) % K) := by
            rw [hpred_eq]
            exact his
          simp [hij, hne, his, hmod]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  exact ⟨hnn, hrow, hcol⟩

lemma vecMul_pwnMatrix_apply {K : ℕ} [NeZero K] (hK : 2 ≤ K) (p : ℝ) (l : Fin K → ℝ)
    (i : Fin K) :
    (l ᵥ* pwnMatrix K p) i = l i * (1 - p) + l (i - 1) * p := by
  simp only [Matrix.vecMul, dotProduct]
  have hterm : ∀ m : Fin K, l m * pwnMatrix K p m i =
      (if m = i then l i * (1 - p) else 0) + (if m = i - 1 then l (i - 1) * p else 0) :=
    fun m ↦ by
      have hsucc_eq : ((i : ℕ) = ((m : ℕ) + 1) % K) ↔ m = i - 1 := by
        rw [fin_val_eq_add_one_mod_iff hK m i, eq_sub_iff_add_eq, eq_comm]
      rw [pwnMatrix_apply]
      by_cases hmi : m = i
      · subst hmi
        have hne : m ≠ m - 1 := (fin_sub_one_ne_self hK m).symm
        simp [hne]
      · by_cases hmp : m = i - 1
        · subst hmp
          have hne : i ≠ i - 1 := (fin_sub_one_ne_self hK i).symm
          have hmod : (i : ℕ) = (((i - 1 : Fin K) : ℕ) + 1) % K := hsucc_eq.mpr rfl
          simp [hmi, hne, hmod]
        · have hne : i ≠ m := Ne.symm hmi
          have hmod : ¬((i : ℕ) = ((m : ℕ) + 1) % K) := by
            rw [hsucc_eq]
            exact hmp
          simp [hmi, hne, hmp, hmod]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end NoiseMatrices

section StochasticNoiseModel

variable {V : Type*} [Fintype V] {K : ℕ}

/-- Row `i` of a row-stochastic matrix `M` packaged as a `PMF (Fin K)`. -/
noncomputable def rowTransitionPMF (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) (i : Fin K) : PMF (Fin K) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (M i j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hM),
      Matrix.sum_row_of_mem_rowStochastic hM i, ENNReal.ofReal_one]

lemma rowTransitionPMF_apply (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) (i j : Fin K) :
    rowTransitionPMF M hM i j = ENNReal.ofReal (M i j) := by
  rw [rowTransitionPMF, PMF.ofFintype_apply]

@[simp]
lemma rowTransitionPMF_toReal (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) (i j : Fin K) :
    (rowTransitionPMF M hM i j).toReal = M i j := by
  rw [rowTransitionPMF_apply, ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hM)]

/-- Pushforward of a distribution `p : PMF (Fin K)` by a row-stochastic matrix `M`, representing
`p ᵥ* M`. -/
noncomputable def vecMulPMF (p : PMF (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) : PMF (Fin K) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (∑ i : Fin K, (p i).toReal * M i j)) <| by
    have hnn : ∀ j : Fin K, 0 ≤ ∑ i : Fin K, (p i).toReal * M i j := fun j ↦
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Matrix.nonneg_of_mem_rowStochastic hM)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j), Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM, mul_one,
      PMF.sum_toReal_eq_one p, ENNReal.ofReal_one]

lemma vecMulPMF_apply (p : PMF (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) (j : Fin K) :
    vecMulPMF p M hM j = ENNReal.ofReal (∑ i : Fin K, (p i).toReal * M i j) := by
  rw [vecMulPMF, PMF.ofFintype_apply]

@[simp]
lemma vecMulPMF_toReal (p : PMF (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) (j : Fin K) :
    (vecMulPMF p M hM j).toReal = ∑ i : Fin K, (p i).toReal * M i j := by
  rw [vecMulPMF_apply, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Matrix.nonneg_of_mem_rowStochastic hM)

lemma vecMulPMF_toReal_eq_vecMul (p : PMF (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin K)) (j : Fin K) :
    (vecMulPMF p M hM j).toReal = ((fun i ↦ (p i).toReal) ᵥ* M) j := by
  simp [Matrix.vecMul, dotProduct]

/-- Product probability measure on noisy node labelings `ŷ : V → Fin K`, where each node `u` is
corrupted independently according to row `y u` of `Q u`. -/
noncomputable def noisyLabelMeasure (y : V → Fin K) (Q : V → Matrix (Fin K) (Fin K) ℝ)
    (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K)) : Measure (V → Fin K) :=
  Measure.pi fun u ↦ (rowTransitionPMF (Q u) (hQ u) (y u)).toMeasure

lemma noisyLabelMeasure_def (y : V → Fin K) (Q : V → Matrix (Fin K) (Fin K) ℝ)
    (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K)) :
    noisyLabelMeasure y Q hQ =
      Measure.pi fun u ↦ (rowTransitionPMF (Q u) (hQ u) (y u)).toMeasure := by
  rw [noisyLabelMeasure]

instance instIsProbabilityMeasureNoisyLabelMeasure (y : V → Fin K)
    (Q : V → Matrix (Fin K) (Fin K) ℝ) (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K)) :
    IsProbabilityMeasure (noisyLabelMeasure y Q hQ) := by
  rw [noisyLabelMeasure_def]
  infer_instance

lemma integral_eval_indicator_noisyLabelMeasure (y : V → Fin K)
    (Q : V → Matrix (Fin K) (Fin K) ℝ) (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K))
    (u : V) (i : Fin K) :
    ∫ ŷ : V → Fin K, (if ŷ u = i then (1 : ℝ) else 0) ∂(noisyLabelMeasure y Q hQ) =
      Q u (y u) i := by
  classical
  let μ : ∀ w : V, Measure (Fin K) := fun w ↦ (rowTransitionPMF (Q w) (hQ w) (y w)).toMeasure
  have hmp : MeasurePreserving (fun ŷ : V → Fin K ↦ ŷ u) (Measure.pi μ) (μ u) :=
    MeasureTheory.measurePreserving_eval μ u
  have hmap := (MeasureTheory.integral_map (measurable_pi_apply u).aemeasurable
    (measurable_of_finite (fun x : Fin K ↦ if x = i then (1 : ℝ) else 0)).aestronglyMeasurable
    (μ := Measure.pi μ)).symm
  rw [hmp.map_eq] at hmap
  rw [noisyLabelMeasure_def]
  change ∫ ŷ : V → Fin K, (fun x : Fin K ↦ if x = i then (1 : ℝ) else 0) (ŷ u)
      ∂(Measure.pi μ) = Q u (y u) i
  rw [hmap, show μ u = (rowTransitionPMF (Q u) (hQ u) (y u)).toMeasure from rfl,
    PMF.integral_eq_sum]
  simp

/-- Expected noisy NLD vector `l_v ᵥ* Q₀` of node `v` under a common transition matrix `Q₀`. -/
noncomputable def expectedNoisyNLDVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) (Q₀ : Matrix (Fin K) (Fin K) ℝ) (v : V) (i : Fin K) : ℝ :=
  (nldVec G y v ᵥ* Q₀) i

lemma expectedNoisyNLDVec_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) (Q₀ : Matrix (Fin K) (Fin K) ℝ) (v : V) (i : Fin K) :
    expectedNoisyNLDVec G y Q₀ v i = (nldVec G y v ᵥ* Q₀) i := by
  rw [expectedNoisyNLDVec]

/-- Expected noisy NLD distribution `l_v ᵥ* Q₀` packaged as a `PMF (Fin K)`. -/
noncomputable def expectedNoisyNLDPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) {v : V} (hv : 0 < G.degree v)
    (Q₀ : Matrix (Fin K) (Fin K) ℝ) (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) :
    PMF (Fin K) :=
  vecMulPMF (nldPMF G y hv) Q₀ hQ₀

@[simp]
lemma expectedNoisyNLDPMF_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) {v : V} (hv : 0 < G.degree v)
    (Q₀ : Matrix (Fin K) (Fin K) ℝ) (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) (i : Fin K) :
    (expectedNoisyNLDPMF G y hv Q₀ hQ₀ i).toReal = expectedNoisyNLDVec G y Q₀ v i := by
  rw [expectedNoisyNLDPMF, vecMulPMF_toReal, expectedNoisyNLDVec_def]
  simp [Matrix.vecMul, dotProduct]

lemma integral_nldVec_nodeDependent_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) (Q : V → Matrix (Fin K) (Fin K) ℝ)
    (hQ : ∀ u, Q u ∈ Matrix.rowStochastic ℝ (Fin K)) (v : V) (i : Fin K) :
    ∫ ŷ : V → Fin K, nldVec G ŷ v i ∂(noisyLabelMeasure y Q hQ) =
      (∑ u ∈ G.neighborFinset v, Q u (y u) i) / (G.degree v : ℝ) := by
  have hpoint : ∀ ŷ : V → Fin K, nldVec G ŷ v i =
      (G.degree v : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset v, (if ŷ u = i then (1 : ℝ) else 0) :=
    fun ŷ ↦ by
      rw [nldVec_def, classCount_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
      simp [Nat.cast_ite]
  simp_rw [hpoint, integral_const_mul]
  rw [MeasureTheory.integral_finsetSum _ (fun u _ ↦ Integrable.of_finite)]
  simp_rw [integral_eval_indicator_noisyLabelMeasure y Q hQ _ i]
  rw [div_eq_inv_mul]

lemma integral_nldVec_eq_vecMul (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) (Q₀ : Matrix (Fin K) (Fin K) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) (v : V) (i : Fin K) :
    ∫ ŷ : V → Fin K, nldVec G ŷ v i ∂(noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)) =
      expectedNoisyNLDVec G y Q₀ v i := by
  classical
  rw [integral_nldVec_nodeDependent_eq]
  have hpart : ∑ u ∈ G.neighborFinset v, Q₀ (y u) i =
      ∑ j : Fin K, (classCount G y v j : ℝ) * Q₀ j i := by
    calc ∑ u ∈ G.neighborFinset v, Q₀ (y u) i
        = ∑ u ∈ G.neighborFinset v, ∑ j : Fin K, (if y u = j then Q₀ j i else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp
      _ = ∑ j : Fin K, ∑ u ∈ G.neighborFinset v, (if y u = j then Q₀ j i else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin K, (classCount G y v j : ℝ) * Q₀ j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [classCount_def, Finset.card_filter, Nat.cast_sum]
          simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  rw [hpart, Finset.sum_div, expectedNoisyNLDVec_def]
  simp only [Matrix.vecMul, dotProduct, nldVec_def]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma expectedNoisyNLDPMF_toReal_eq_integral (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Fin K) {v : V} (hv : 0 < G.degree v)
    (Q₀ : Matrix (Fin K) (Fin K) ℝ) (hQ₀ : Q₀ ∈ Matrix.rowStochastic ℝ (Fin K)) (i : Fin K) :
    (expectedNoisyNLDPMF G y hv Q₀ hQ₀ i).toReal =
      ∫ ŷ : V → Fin K, nldVec G ŷ v i ∂(noisyLabelMeasure y (fun _ ↦ Q₀) (fun _ ↦ hQ₀)) := by
  rw [expectedNoisyNLDPMF_toReal, integral_nldVec_eq_vecMul]

end StochasticNoiseModel

end Papers.arxiv_2610_22998
