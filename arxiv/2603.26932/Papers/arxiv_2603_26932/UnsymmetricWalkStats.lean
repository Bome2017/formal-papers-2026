module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26932.BoundedDimWalkProbs
public import Papers.arxiv_2603_26932.ProfinitePieceAlgebra
public import Papers.arxiv_2603_26932.ProfiniteProductLimits
public import Papers.arxiv_2603_26932.WalkCharacterization

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2603_26932.UnsymmetricReduction

/-!
# Profinite Unsymmetric Walk-Matrix Statistics (`arXiv:2603.26932v1`, Appendix B.2)

This module formalizes the local piece probability estimates, finite-`n` profinite product
factorization, and asymptotic satisfaction-frequency theorem for Condition `\mathcal{W}_p` in the
unsymmetric profinite Haar random matrix-vector model of Appendix B.2 of Nikita Lvov and Alexander
Van Werde, *On the satisfaction frequency of spectral characterization conditions*
(`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

* `abs_rectMatrixVec_subsingleton_sub_limit_le`: Lemma B.4 (`lem: TrivialCoker_pbetaWithoutSym`,
  `eq:TediousPop2`), showing the `3 / q^n` rate of convergence of the trivial local vector-cokernel
  probability over `R_{p, β}` to `∏_{i ≥ 2} (1 - 1 / q^i)`.
* `abs_rectMatrixVec_iso_fq_sub_limit_le`: Lemma B.5 (`lem: 1D-cokernelWithoutSym`, `eq:SafeKee2`),
  showing the `6 / q^n` rate of convergence of the 1-dimensional local vector-cokernel probability
  over `R_{p, β}` to `(1 / q^2) ∏_{i ≥ 2} (1 - 1 / q^i)`.
* `measurableSet_rectProfiniteWalkConditionW`, `rectProfiniteWalkConditionW_prob_eq`: measurability
  and finite-`n` independent-piece product factorization of `\mathcal{W}_p` in the unsymmetric
  profinite Haar model.
* `tendsto_rectProfiniteWalkConditionW`: Theorem B.6 (`thm: HaarWalk2`, `eq:SlowWisp2`), proving
  that for every fixed prime `p`, the unsymmetric profinite `\mathcal{W}_p` probability converges
  to `(1 + 1 / p) ∏_{i ≥ 1} (1 - 1 / p^i)`.

## Source correspondence

* Appendix B.2, Lemma B.4 (`lem: TrivialCoker_pbetaWithoutSym`, `eq:TediousPop2`):
  `abs_rectMatrixVec_subsingleton_sub_limit_le`.
* Appendix B.2, Lemma B.5 (`lem: 1D-cokernelWithoutSym`, `eq:SafeKee2`):
  `abs_rectMatrixVec_iso_fq_sub_limit_le`.
* Appendix B.2, Theorem B.6 (`thm: HaarWalk2`, `eq:SlowWisp2`):
  `rectProfiniteWalkConditionW_prob_eq`, `tendsto_rectProfiniteWalkConditionW`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Local piece probability estimates (Lemmas B.4 and B.5) -/

section LocalPieceEstimates

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "𝒪" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "π" => IsLocalRing.residue (LocalPieceRingBorel p β hβ hirr)
local notation "μ" => localPieceHaar p β hβ hirr
local notation "βbar" => Polynomial.map (Int.castRingHom (ZMod p)) β

private def rectVecIndexEquiv (n : ℕ) : (Fin n × Fin n) ⊕ Fin n ≃ Fin n × Fin (n + 1) where
  toFun
    | Sum.inl p => (p.1, finSumFinEquiv (Sum.inl p.2))
    | Sum.inr i => (i, finSumFinEquiv (Sum.inr 0))
  invFun p :=
    match finSumFinEquiv.symm p.2 with
    | Sum.inl j => Sum.inl (p.1, j)
    | Sum.inr _ => Sum.inr p.1
  left_inv x := by rcases x with ⟨i, j⟩ | i <;> simp
  right_inv p := by
    rcases p with ⟨i, j⟩
    have hj := finSumFinEquiv.apply_symm_apply j
    dsimp only; generalize h : finSumFinEquiv.symm j = s at hj ⊢
    rcases s with j₁ | j₂
    · exact Prod.ext rfl hj
    · fin_cases j₂; exact Prod.ext rfl hj

private lemma measurePreserving_concatCols_vecToCol {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun Mz : Matrix (Fin n) (Fin n) A × (Fin n → A) ↦
        concatCols Mz.1 (vecToCol Mz.2))
      ((rectMatrixMeasure ν n n).prod (vecMeasure ν n)) (rectMatrixMeasure ν n (n + 1)) := by
  let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin n) ⊕ Fin n ↦ A)
  let eMat := (rectEntryMeasurableEquiv A n n).prodCongr (MeasurableEquiv.refl (Fin n → A))
  let eLeft := eSum.trans eMat
  let eIdx := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin (n + 1) ↦ A) (rectVecIndexEquiv n)
  let eRight := eIdx.trans (rectEntryMeasurableEquiv A n (n + 1))
  have hmpMat : MeasurePreserving eMat
      ((Measure.pi fun _ : Fin n × Fin n ↦ ν).prod (Measure.pi fun _ : Fin n ↦ ν))
      ((rectMatrixMeasure ν n n).prod (vecMeasure ν n)) := by
    rw [rectMatrixMeasure_def, vecMeasure_def]
    exact MeasurePreserving.prod ⟨(rectEntryMeasurableEquiv A n n).measurable, rfl⟩
      (MeasurePreserving.id _)
  have hmpLeft : MeasurePreserving eLeft (Measure.pi fun _ : (Fin n × Fin n) ⊕ Fin n ↦ ν)
      ((rectMatrixMeasure ν n n).prod (vecMeasure ν n)) :=
    hmpMat.comp (measurePreserving_sumPiEquivProdPi (X := fun _ ↦ A) (fun _ ↦ ν))
  have hmpEntry : MeasurePreserving (rectEntryMeasurableEquiv A n (n + 1))
      (Measure.pi fun _ : Fin n × Fin (n + 1) ↦ ν) (rectMatrixMeasure ν n (n + 1)) := by
    rw [rectMatrixMeasure_def]; exact ⟨(rectEntryMeasurableEquiv A n (n + 1)).measurable, rfl⟩
  have hmpRight : MeasurePreserving eRight (Measure.pi fun _ : (Fin n × Fin n) ⊕ Fin n ↦ ν)
      (rectMatrixMeasure ν n (n + 1)) :=
    hmpEntry.comp (measurePreserving_piCongrLeft (fun _ ↦ ν) (rectVecIndexEquiv n))
  have hmpComp := hmpRight.comp (hmpLeft.symm eLeft)
  have hfun : (eRight ∘ eLeft.symm) = fun Mz : Matrix (Fin n) (Fin n) A × (Fin n → A) ↦
      concatCols Mz.1 (vecToCol Mz.2) := by
    funext ⟨M, z⟩; ext i j
    rw [Function.comp_apply, concatCols_apply]
    change eIdx (eSum.symm ((rectEntryMeasurableEquiv A n n).symm M, z)) (i, j) = _
    have hj := finSumFinEquiv.apply_symm_apply j
    generalize hs : finSumFinEquiv.symm j = s at hj ⊢
    rcases s with j₁ | j₂
    · have hij : (i, j) = rectVecIndexEquiv n (Sum.inl (i, j₁)) := Prod.ext rfl hj.symm
      rw [hij]; change Equiv.piCongrLeft (fun _ ↦ A) (rectVecIndexEquiv n) _ _ = M i j₁
      rw [Equiv.piCongrLeft_apply_apply]; rfl
    · fin_cases j₂
      have hij : (i, j) = rectVecIndexEquiv n (Sum.inr i) := Prod.ext rfl hj.symm
      rw [hij]; change Equiv.piCongrLeft (fun _ ↦ A) (rectVecIndexEquiv n) _ _ = z i
      rw [Equiv.piCongrLeft_apply_apply]; rfl
  rwa [hfun] at hmpComp

private lemma measurableSet_rectMatrix_residue_rank (n r : ℕ) :
    MeasurableSet { M : Matrix (Fin n) (Fin n) 𝒪 | ((π).mapMatrix M).rank = r } :=
  (isClopen_of_mod_maximal_pow_matrix p β hβ hirr 1 _ fun A B h ↦ by
    have heq : A.map π = B.map π := by
      ext i j; simp only [Matrix.map_apply]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      simpa [pow_one] using h i j
    simp only [Set.mem_ofPred_eq, RingHom.mapMatrix_apply, heq]).isOpen.measurableSet

private lemma measurableSet_rectMatrixVec_subsingleton (n : ℕ) :
    MeasurableSet { Mz : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) |
      Subsingleton (matrixVecCoker Mz.1 Mz.2) } :=
  (measurableSet_subsingleton_matrixCoker p β hβ hirr n (n + 1)).preimage
    (measurePreserving_concatCols_vecToCol μ n).measurable

private lemma measurableSet_rectIdealVec_iso_fq (k : ℕ) :
    MeasurableSet { Kz : Matrix (Fin k) (Fin k) ↥𝔪 × (Fin k → 𝒪) |
      Nonempty (matrixVecCoker (Kz.1.map Subtype.val) Kz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } := by
  let toBig : Matrix (Fin k) (Fin k) ↥𝔪 × (Fin k → 𝒪) → Matrix (Fin k) (Fin k) 𝒪 × (Fin k → 𝒪) :=
    Prod.map (fun K ↦ K.map Subtype.val) id
  have htoBig : Measurable toBig :=
    (Measurable.of_eval_matrix _ fun i j ↦
      measurable_subtype_coe.comp (Matrix.measurable_apply (i := i) (j := j))).prodMap
      measurable_id
  change MeasurableSet (toBig ⁻¹' { Mζ | Nonempty (matrixVecCoker Mζ.1 Mζ.2 ≃ₗ[Polynomial ℤ]
    (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) })
  exact (measurableSet_matrixVecCoker_iso_fq p β hβ hirr k k).preimage htoBig

include hβ hirr in
private lemma two_le_local_q : (2 : ℝ) ≤ (p : ℝ) ^ β.natDegree := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hdeg : 1 ≤ β.natDegree := natDegree_pos_of_monic_irreducible_mod p hβ hirr
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by positivity) hp2 1
    _ ≤ (p : ℝ) ^ β.natDegree := pow_le_pow_right₀ (by linarith) hdeg

private lemma tprod_one_sub_inv_pow_split {q : ℝ} (hq : 2 ≤ q) (s : ℕ) :
    (∏' i : ℕ, (1 - 1 / q ^ (i + s))) =
      (1 - 1 / q ^ s) * ∏' i : ℕ, (1 - 1 / q ^ (i + (s + 1))) := by
  have hr_lt : 1 / q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hsum : Summable (fun i : ℕ ↦ 1 / q ^ (i + s)) :=
    ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left (1 / q ^ s)).congr fun i ↦ by
      rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_add, add_comm]
  have hsplit := tprod_one_sub_eq_prod_range_mul_shift
    (a := fun i ↦ 1 / q ^ (i + s)) (fun _ ↦ by positivity) hsum 1
  simpa [Finset.prod_range_one, Nat.add_right_comm, Nat.add_assoc] using hsplit

private lemma rectMatrix_rank_sub_limit_le (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    |(rectMatrixMeasure μ n (n + m)).real
        { U : Matrix (Fin n) (Fin (n + m)) 𝒪 | (U.map π).rank = n - k } -
      rectRankLimitProb (p ^ β.natDegree) m k| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have h := abs_rectMatrixMeasure_residue_rank_sub_limit_le
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) m hk
  rw [card_residueField_localPieceRingBorel p β hβ hirr] at h
  simpa [localPieceHaar_def, ringHaar_def, Nat.cast_pow] using h

/-- Lemma B.4 (`lem: TrivialCoker_pbetaWithoutSym`, `eq:TediousPop2`): for every `n ≥ 1`, the
probability that `matrixVecCoker M ζ` is trivial under `(rectMatrixMeasure μ n n).prod
(vecMeasure μ n)` over `R_{p, β}` lies within `3 / q^n` of `∏_{i ≥ 2} (1 - 1 / q^i)`. -/
theorem abs_rectMatrixVec_subsingleton_sub_limit_le {n : ℕ} (hn : 1 ≤ n) :
    |((rectMatrixMeasure μ n n).prod (vecMeasure μ n)).real
        { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) } -
      ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (i + 2))| ≤
      3 / ((p : ℝ) ^ β.natDegree) ^ n := by
  have hmeas_U : MeasurableSet { U : Matrix (Fin n) (Fin (n + 1)) 𝒪 |
      (U.map π).rank = n - 0 } := by
    have heq : { U : Matrix (Fin n) (Fin (n + 1)) 𝒪 | (U.map π).rank = n - 0 } =
        { U | Subsingleton (matrixCoker U) } := by
      ext U; simp only [Set.mem_ofPred_eq, Nat.sub_zero, subsingleton_matrixCoker_iff_residue_rank]
    rw [heq]; exact measurableSet_subsingleton_matrixCoker p β hβ hirr n (n + 1)
  have hpre : { Mz : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) |
      Subsingleton (matrixVecCoker Mz.1 Mz.2) } =
      (fun Mz : Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪) ↦ concatCols Mz.1 (vecToCol Mz.2)) ⁻¹'
        { U : Matrix (Fin n) (Fin (n + 1)) 𝒪 | (U.map π).rank = n - 0 } := by
    ext ⟨M, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Nat.sub_zero, matrixVecCoker_def,
      subsingleton_matrixCoker_iff_residue_rank]
  have hprob : ((rectMatrixMeasure μ n n).prod (vecMeasure μ n)).real
        { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) } =
      (rectMatrixMeasure μ n (n + 1)).real
        { U : Matrix (Fin n) (Fin (n + 1)) 𝒪 | (U.map π).rank = n - 0 } := by
    rw [hpre, Measure.real,
      (measurePreserving_concatCols_vecToCol μ n).measure_preimage hmeas_U.nullMeasurableSet,
      ← Measure.real_def]
  set q : ℝ := (p : ℝ) ^ β.natDegree
  have hq2 : 2 ≤ q := two_le_local_q p β hβ hirr
  have h1q : (1 : ℝ) - 1 / q ≠ 0 := by linarith [one_div_le_one_div_of_le zero_lt_two hq2]
  have hlim : rectRankLimitProb (p ^ β.natDegree) 1 0 = ∏' i : ℕ, (1 - 1 / q ^ (i + 2)) := by
    simp only [rectRankLimitProb_def, zero_mul, pow_zero, div_one, zero_add, add_zero, one_mul,
      Finset.Icc_self, Finset.prod_singleton, pow_one, Nat.cast_pow]
    change (∏' i : ℕ, (1 - 1 / q ^ (i + 1))) / (1 - 1 / q) = ∏' i : ℕ, (1 - 1 / q ^ (i + 2))
    rw [tprod_one_sub_inv_pow_split hq2 1, pow_one, mul_div_cancel_left₀ _ h1q]
  rw [hprob, ← hlim]
  exact rectMatrix_rank_sub_limit_le p β hβ hirr 1 (le_trans (Nat.zero_le 1) hn)

/-- Lemma B.5 (`lem: 1D-cokernelWithoutSym`, `eq:SafeKee2`): for every `n ≥ 2`, the probability that
`matrixVecCoker M ζ ≃ₗ[ℤ[X]] 𝔽_p[X] / (β mod p)` under `(rectMatrixMeasure μ n n).prod
(vecMeasure μ n)` over `R_{p, β}` lies within `6 / q^n` of `(1 / q^2) ∏_{i ≥ 2} (1 - 1 / q^i)`. -/
theorem abs_rectMatrixVec_iso_fq_sub_limit_le {n : ℕ} (hn : 2 ≤ n) :
    |((rectMatrixMeasure μ n n).prod (vecMeasure μ n)).real
        { Mz | Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) } -
      (1 / ((p : ℝ) ^ β.natDegree) ^ 2) *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.natDegree) ^ (i + 2))| ≤
      6 / ((p : ℝ) ^ β.natDegree) ^ n := by
  let ν := (rectMatrixMeasure μ n n).prod (vecMeasure μ n)
  let T : Set (Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪)) :=
    { Mz | Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) }
  let R₁ : Set (Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪)) :=
    { Mz | ((π).mapMatrix Mz.1).rank = n - 1 }
  let R₂ : Set (Matrix (Fin n) (Fin n) 𝒪 × (Fin n → 𝒪)) :=
    { Mz | ((π).mapMatrix Mz.1).rank = n - 2 }
  have hT_meas : MeasurableSet T := measurableSet_matrixVecCoker_iso_fq p β hβ hirr n n
  have hR₂_meas : MeasurableSet R₂ :=
    (measurableSet_rectMatrix_residue_rank p β hβ hirr n (n - 2)).preimage measurable_fst
  have hT_eq : T = (R₁ ∩ T) ∪ (R₂ ∩ T) := by
    ext ⟨M, z⟩; simp only [T, R₁, R₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun h ↦ ?_, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h⟩
    rcases residue_rank_of_matrixVecCoker_iso_fq p β hβ hirr hn M z h with h1 | h2
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h2, h⟩
  have hdisj : Disjoint (R₁ ∩ T) (R₂ ∩ T) := Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
    simp only [R₁, R₂, Set.mem_ofPred_eq] at h1 h2; omega
  have hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (z₁ : Fin m₁ → 𝒪)
      (B : Matrix (Fin m₂) (Fin m₂) 𝒪) (z₂ : Fin m₂ → 𝒪),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[𝒪] matrixVecCoker B z₂) →
      (Nonempty (matrixVecCoker A z₁ ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p) ⧸ Ideal.span {βbar})) ↔
        Nonempty (matrixVecCoker B z₂ ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p) ⧸ Ideal.span {βbar}))) := by
    rintro _ _ A z₁ B z₂ ⟨e⟩
    let eP := e.restrictScalars (Polynomial ℤ)
    exact ⟨fun ⟨f⟩ ↦ ⟨eP.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨eP.trans f⟩⟩
  set q : ℝ := (p : ℝ) ^ β.natDegree
  set c₁ : ℝ := (1 / q) * (1 - 1 / q ^ 2) * (1 - 1 / q)
  set c₂ : ℝ := (1 - 1 / q ^ 2) ^ 2 * (1 - 1 / q)
  have hR₁T : ν.real (R₁ ∩ T) =
      (rectMatrixMeasure μ n n).real { M | ((π).mapMatrix M).rank = n - 1 } * c₁ := by
    have hred := rectMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq p β hβ hirr
      (n := n) (k := 1) (by omega) hE_inv hT_meas (measurableSet_rectIdealVec_iso_fq p β hβ hirr 1)
    rw [Measure.real, hred, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    congr 1; exact rectMatrixVec_one_iso_fq_prob p β hβ hirr
  have hR₂T : ν.real (R₂ ∩ T) =
      (rectMatrixMeasure μ n n).real { M | ((π).mapMatrix M).rank = n - 2 } * c₂ := by
    have hred := rectMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq p β hβ hirr
      (n := n) (k := 2) hn hE_inv hT_meas (measurableSet_rectIdealVec_iso_fq p β hβ hirr 2)
    rw [Measure.real, hred, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    congr 1; exact rectMatrixVec_two_iso_fq_prob p β hβ hirr
  have hprob : ν.real T =
      (rectMatrixMeasure μ n n).real { M | ((π).mapMatrix M).rank = n - 1 } * c₁ +
      (rectMatrixMeasure μ n n).real { M | ((π).mapMatrix M).rank = n - 2 } * c₂ := by
    rw [hT_eq, measureReal_union hdisj (hR₂_meas.inter hT_meas), hR₁T, hR₂T]
  have hq2 : 2 ≤ q := two_le_local_q p β hβ hirr
  have hlim_eq :
      rectRankLimitProb (p ^ β.natDegree) 0 1 * c₁ +
        rectRankLimitProb (p ^ β.natDegree) 0 2 * c₂ =
      (1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (i + 2)) := by
    have hIcc2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    simp only [rectRankLimitProb_def, zero_add, add_zero, mul_one, Finset.Icc_self,
      Finset.prod_singleton, pow_one, hIcc2, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Nat.cast_pow, Nat.add_assoc]
    change (1 / q * ∏' i : ℕ, (1 - 1 / q ^ (i + 2))) / (1 - 1 / q) * c₁ +
        (1 / q ^ 4 * ∏' i : ℕ, (1 - 1 / q ^ (i + 3))) /
          ((1 - 1 / q) * (1 - 1 / q ^ 2)) * c₂ =
      (1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (i + 2))
    rw [tprod_one_sub_inv_pow_split hq2 2]
    have hq0 : q ≠ 0 := by linarith
    have hq1 : q - 1 ≠ 0 := by linarith
    have hq2m1 : q ^ 2 - 1 ≠ 0 := by nlinarith
    have h1q : (1 : ℝ) - 1 / q ≠ 0 := by linarith [one_div_le_one_div_of_le zero_lt_two hq2]
    have h1q2 : (1 : ℝ) - 1 / q ^ 2 ≠ 0 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : 4 ≤ q ^ 2)]
    have halg : ((1 / q) * (1 - 1 / q ^ 2) / (1 - 1 / q)) * c₁ +
          ((1 / q ^ 4) / ((1 - 1 / q) * (1 - 1 / q ^ 2))) * c₂ =
        (1 / q ^ 2) * (1 - 1 / q ^ 2) := by
      simp only [c₁, c₂]; have hneg1 : (-1 : ℝ) + q ≠ 0 := by linarith
      field_simp [hq0, hq1, hq2m1, h1q, h1q2, hneg1]; ring
    calc (1 / q * ((1 - 1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (i + 3)))) / (1 - 1 / q) * c₁ +
          (1 / q ^ 4 * ∏' i : ℕ, (1 - 1 / q ^ (i + 3))) /
            ((1 - 1 / q) * (1 - 1 / q ^ 2)) * c₂
        = (((1 / q) * (1 - 1 / q ^ 2) / (1 - 1 / q)) * c₁ +
            ((1 / q ^ 4) / ((1 - 1 / q) * (1 - 1 / q ^ 2))) * c₂) *
            ∏' i : ℕ, (1 - 1 / q ^ (i + 3)) := by ring
      _ = ((1 / q ^ 2) * (1 - 1 / q ^ 2)) * ∏' i : ℕ, (1 - 1 / q ^ (i + 3)) := by rw [halg]
      _ = (1 / q ^ 2) * ((1 - 1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (i + 3))) := by ring
  change |ν.real T - (1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (i + 2))| ≤ 6 / q ^ n
  rw [hprob, ← hlim_eq]
  set r₁ := (rectMatrixMeasure μ n n).real { M | ((π).mapMatrix M).rank = n - 1 }
  set r₂ := (rectMatrixMeasure μ n n).real { M | ((π).mapMatrix M).rank = n - 2 }
  set L₁ := rectRankLimitProb (p ^ β.natDegree) 0 1
  set L₂ := rectRankLimitProb (p ^ β.natDegree) 0 2
  have herr₁ : |r₁ - L₁| ≤ 3 / q ^ n := rectMatrix_rank_sub_limit_le p β hβ hirr 0 (by omega)
  have herr₂ : |r₂ - L₂| ≤ 3 / q ^ n := rectMatrix_rank_sub_limit_le p β hβ hirr 0 hn
  have hinv_le : 1 / q ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hinv2_le : 1 / q ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have h1q_0 : 0 ≤ 1 - 1 / q := by linarith
  have h1q_1 : 1 - 1 / q ≤ 1 := sub_le_self 1 (by positivity)
  have h1q2_0 : 0 ≤ 1 - 1 / q ^ 2 := by linarith
  have h1q2_1 : 1 - 1 / q ^ 2 ≤ 1 := sub_le_self 1 (by positivity)
  have hc₁_0 : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₁_1 : c₁ ≤ 1 := (mul_le_mul (mul_le_mul hinv_le h1q2_1 h1q2_0 zero_le_one)
    h1q_1 h1q_0 (by positivity)).trans_eq (by ring)
  have hc₂_0 : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc₂_1 : c₂ ≤ 1 := (mul_le_mul (pow_le_one₀ h1q2_0 h1q2_1) h1q_1 h1q_0 zero_le_one).trans_eq
    (by ring)
  calc |r₁ * c₁ + r₂ * c₂ - (L₁ * c₁ + L₂ * c₂)|
      = |(r₁ - L₁) * c₁ + (r₂ - L₂) * c₂| := by ring_nf
    _ ≤ |(r₁ - L₁) * c₁| + |(r₂ - L₂) * c₂| := abs_add_le _ _
    _ = |r₁ - L₁| * c₁ + |r₂ - L₂| * c₂ := by
        rw [abs_mul (r₁ - L₁) c₁, abs_mul (r₂ - L₂) c₂, abs_of_nonneg hc₁_0, abs_of_nonneg hc₂_0]
    _ ≤ (3 / q ^ n) * 1 + (3 / q ^ n) * 1 := by gcongr
    _ = 6 / q ^ n := by ring

end LocalPieceEstimates

/-! ### Part 2: Finite-`n` profinite factorization and Theorem B.6 (`thm: HaarWalk2`) -/

private noncomputable def profiniteRectVecPiMap (n : ℕ)
    (Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)))
    (idx : PrimeIrredIdx) :
    Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt idx) × (Fin n → LocalPieceRingBorelAt idx) :=
  (Mz.1.map (fun r ↦ profinitePolyBorelAlgEquiv r idx),
    fun r : Fin n ↦ profinitePolyBorelAlgEquiv (Mz.2 r) idx)

private lemma measurable_profiniteRectVecPiMap (n : ℕ) :
    Measurable (profiniteRectVecPiMap n) :=
  Measurable.of_eval fun idx ↦
    (Measurable.of_eval_matrix _ fun _ _ ↦
      ((measurable_pi_apply idx).comp continuous_profinitePolyBorelAlgEquiv.measurable).comp
        (Matrix.measurable_apply.comp measurable_fst)).prodMk
    (Measurable.of_eval fun r ↦
      ((measurable_pi_apply idx).comp continuous_profinitePolyBorelAlgEquiv.measurable).comp
        ((measurable_pi_apply r).comp measurable_snd))

private noncomputable def localPieceRectVecMeasure (n : ℕ) (idx : PrimeIrredIdx) :
    Measure (Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt idx) ×
      (Fin n → LocalPieceRingBorelAt idx)) :=
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  (rectMatrixMeasure (localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
      (irreducible_map_liftMonicPoly idx.2)) n n).prod
    (vecMeasure (localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
      (irreducible_map_liftMonicPoly idx.2)) n)

private lemma isProbabilityMeasure_localPieceRectVecMeasure (n : ℕ) (idx : PrimeIrredIdx) :
    IsProbabilityMeasure (localPieceRectVecMeasure n idx) := by
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  dsimp only [localPieceRectVecMeasure]; infer_instance

private lemma map_profiniteRectVecPiMap_eq_infinitePi (n : ℕ) :
    ((rectMatrixMeasure (profiniteHaar (Polynomial ℤ)) n n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).map (profiniteRectVecPiMap n) =
      Measure.infinitePi (localPieceRectVecMeasure n) := by
  have _ : ∀ idx : PrimeIrredIdx,
      IsProbabilityMeasure
        (let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩;
          localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
            (irreducible_map_liftMonicPoly idx.2)) := fun idx ↦ by
    let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩; infer_instance
  exact map_rectMatrixVecPiMap_eq_infinitePi (profiniteHaar (Polynomial ℤ))
    (fun idx : PrimeIrredIdx ↦
      let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩;
      localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
        (irreducible_map_liftMonicPoly idx.2))
    continuous_profinitePolyBorelAlgEquiv.measurable map_profiniteHaar_poly_eq_infinitePi n n

private noncomputable def profiniteModulePiece_rectMatrixVecCoker_equiv_idx {n : ℕ}
    (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (hβ : β.Monic)
    (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ))) :
    let idx : PrimeIrredIdx :=
      ⟨⟨p, Fact.out⟩, ⟨β.map (Int.castRingHom (ZMod p)), hβ.map _, hirr⟩⟩
    profiniteModulePiece p β hβ (matrixVecCoker Mz.1 Mz.2) ≃ₗ[Polynomial ℤ]
      matrixVecCoker (profiniteRectVecPiMap n Mz idx).1 (profiniteRectVecPiMap n Mz idx).2 := by
  let βbar : MonicIrredPoly (ZMod p) := ⟨β.map (Int.castRingHom (ZMod p)), hβ.map _, hirr⟩
  let idx : PrimeIrredIdx := ⟨⟨p, Fact.out⟩, βbar⟩
  have hmod : β.map (Int.castRingHom (ZMod p)) =
      (liftMonicPoly βbar.1).map (Int.castRingHom (ZMod p)) :=
    (map_liftMonicPoly βbar.1 βbar.2.1).symm
  let e₁ := profiniteModulePieceCongr p hβ (monic_liftMonicPoly βbar.1) hmod
    (matrixVecCoker Mz.1 Mz.2)
  let e₂ := profiniteModulePieceMatrixVecCokerPolyEquiv p (liftMonicPoly βbar.1)
    (monic_liftMonicPoly βbar.1) Mz.1 Mz.2
  have hfun : ∀ r : ProfiniteRingCompletion (Polynomial ℤ),
      profinitePolyToLocalPieceRing p (liftMonicPoly βbar.1) (monic_liftMonicPoly βbar.1) r =
        profinitePolyBorelAlgEquiv r idx := fun r ↦ by
    rw [profinitePolyBorelAlgEquiv_apply]; exact profinitePolyToLocalPieceRing_liftMonicPoly idx r
  have hM_eq : Mz.1.map (profinitePolyToLocalPieceRing p (liftMonicPoly βbar.1)
      (monic_liftMonicPoly βbar.1)) = (profiniteRectVecPiMap n Mz idx).1 :=
    Matrix.ext fun i j ↦ hfun (Mz.1 i j)
  have hζ_eq : (fun r ↦ profinitePolyToLocalPieceRing p (liftMonicPoly βbar.1)
      (monic_liftMonicPoly βbar.1) (Mz.2 r)) = (profiniteRectVecPiMap n Mz idx).2 :=
    funext fun r ↦ hfun (Mz.2 r)
  change profiniteModulePiece p β hβ (matrixVecCoker Mz.1 Mz.2) ≃ₗ[Polynomial ℤ]
    matrixVecCoker (profiniteRectVecPiMap n Mz idx).1 (profiniteRectVecPiMap n Mz idx).2
  rw [← hM_eq, ← hζ_eq]; exact e₁.trans e₂

private def rectWalkFiberEvent (p : Nat.Primes) (n : ℕ) :
    Set (∀ β : MonicIrredPoly (ZMod p.1),
      Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt ⟨p, β⟩) ×
        (Fin n → LocalPieceRingBorelAt ⟨p, β⟩)) :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  { ω | (∀ β : MonicIrredPoly (ZMod p.1), Subsingleton (matrixVecCoker (ω β).1 (ω β).2)) ∨
    ∃ a : ZMod p.1,
      Nonempty (matrixVecCoker (ω (linearMonicIrredPoly a)).1 (ω (linearMonicIrredPoly a)).2
        ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) ∧
      ∀ β : MonicIrredPoly (ZMod p.1), β ≠ linearMonicIrredPoly a →
        Subsingleton (matrixVecCoker (ω β).1 (ω β).2) }

private lemma profiniteConditionW_iff_mem_rectWalkFiberEvent {n : ℕ} (p : Nat.Primes)
    (Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ))) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ProfiniteConditionW p.1 (matrixVecCoker Mz.1 Mz.2) ↔
      (fun β : MonicIrredPoly (ZMod p.1) ↦ profiniteRectVecPiMap n Mz ⟨p, β⟩) ∈
        rectWalkFiberEvent p n := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have heqv := fun β hβ hirr ↦
    profiniteModulePiece_rectMatrixVecCoker_equiv_idx p.1 β hβ hirr Mz
  have hW1 : ProfiniteConditionW1 p.1 (matrixVecCoker Mz.1 Mz.2) ↔
      ∀ β : MonicIrredPoly (ZMod p.1),
        Subsingleton (matrixVecCoker (profiniteRectVecPiMap n Mz ⟨p, β⟩).1
          (profiniteRectVecPiMap n Mz ⟨p, β⟩).2) := by
    refine ⟨fun h β ↦ ?_, fun h β hβ hirr ↦ (heqv β hβ hirr).toEquiv.subsingleton_congr.mpr
      (h ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩)⟩
    have hβeq : (⟨(liftMonicPoly β.1).map (Int.castRingHom (ZMod p.1)),
        (monic_liftMonicPoly β.1).map _, irreducible_map_liftMonicPoly β⟩ :
          MonicIrredPoly (ZMod p.1)) = β := Subtype.ext (map_liftMonicPoly β.1 β.2.1)
    exact hβeq ▸ (heqv (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
      (irreducible_map_liftMonicPoly β)).toEquiv.subsingleton_congr.mp
      (h (liftMonicPoly β.1) (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β))
  have hW2 : ProfiniteConditionW2 p.1 (matrixVecCoker Mz.1 Mz.2) ↔
      ∃ a : ZMod p.1,
        Nonempty (matrixVecCoker
            (profiniteRectVecPiMap n Mz ⟨p, linearMonicIrredPoly a⟩).1
            (profiniteRectVecPiMap n Mz ⟨p, linearMonicIrredPoly a⟩).2
          ≃ₗ[Polynomial ℤ] (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) ∧
        ∀ β : MonicIrredPoly (ZMod p.1), β ≠ linearMonicIrredPoly a →
          Subsingleton (matrixVecCoker (profiniteRectVecPiMap n Mz ⟨p, β⟩).1
            (profiniteRectVecPiMap n Mz ⟨p, β⟩).2) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨e_a⟩, hall⟩
      have hmap : (Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p.1)) =
          Polynomial.X - Polynomial.C (a : ZMod p.1) := by simp
      have hlin : (⟨(Polynomial.X - Polynomial.C a).map (Int.castRingHom (ZMod p.1)),
          (Polynomial.monic_X_sub_C a).map _,
          hmap ▸ Polynomial.irreducible_X_sub_C (a : ZMod p.1)⟩ :
            MonicIrredPoly (ZMod p.1)) = linearMonicIrredPoly (a : ZMod p.1) := Subtype.ext hmap
      refine ⟨(a : ZMod p.1), hlin ▸ ⟨(heqv (Polynomial.X - Polynomial.C a)
          (Polynomial.monic_X_sub_C a) (hmap ▸ Polynomial.irreducible_X_sub_C _)).symm.trans e_a⟩,
        fun β hne ↦ ?_⟩
      have hmap_ne : (liftMonicPoly β.1).map (Int.castRingHom (ZMod p.1)) ≠
          Polynomial.X - Polynomial.C (a : ZMod p.1) := by
        rw [map_liftMonicPoly β.1 β.2.1]; exact fun heq ↦ hne (Subtype.ext heq)
      have hβeq : (⟨(liftMonicPoly β.1).map (Int.castRingHom (ZMod p.1)),
          (monic_liftMonicPoly β.1).map _, irreducible_map_liftMonicPoly β⟩ :
            MonicIrredPoly (ZMod p.1)) = β := Subtype.ext (map_liftMonicPoly β.1 β.2.1)
      exact hβeq ▸ (heqv (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
        (irreducible_map_liftMonicPoly β)).toEquiv.subsingleton_congr.mp
        (hall (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
          (irreducible_map_liftMonicPoly β) hmap_ne)
    · rintro ⟨a, ⟨e_a⟩, hall⟩
      obtain ⟨a₀, rfl⟩ := ZMod.intCast_surjective a
      have hmap : (Polynomial.X - Polynomial.C a₀).map (Int.castRingHom (ZMod p.1)) =
          Polynomial.X - Polynomial.C (a₀ : ZMod p.1) := by simp
      have hlin : (⟨(Polynomial.X - Polynomial.C a₀).map (Int.castRingHom (ZMod p.1)),
          (Polynomial.monic_X_sub_C a₀).map _,
          hmap ▸ Polynomial.irreducible_X_sub_C (a₀ : ZMod p.1)⟩ :
            MonicIrredPoly (ZMod p.1)) = linearMonicIrredPoly (a₀ : ZMod p.1) := Subtype.ext hmap
      refine ⟨a₀, ⟨(heqv (Polynomial.X - Polynomial.C a₀) (Polynomial.monic_X_sub_C a₀)
          (hmap ▸ Polynomial.irreducible_X_sub_C _)).trans (hlin.symm ▸ e_a)⟩,
        fun β hβ hirr hne ↦ (heqv β hβ hirr).toEquiv.subsingleton_congr.mpr
          (hall ⟨β.map (Int.castRingHom (ZMod p.1)), hβ.map _, hirr⟩
            fun heq ↦ hne (congr_arg Subtype.val heq))⟩
  exact or_congr hW1 hW2

private lemma rectWalkFiberEvent_measurable_and_prob (p : Nat.Primes) (n : ℕ) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    MeasurableSet (rectWalkFiberEvent p n) ∧
      (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦
          localPieceRectVecMeasure n ⟨p, β⟩)).real (rectWalkFiberEvent p n) =
        (∏' β : MonicIrredPoly (ZMod p.1),
          (localPieceRectVecMeasure n ⟨p, β⟩).real
            { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) }) +
        ∑ a : ZMod p.1,
          (localPieceRectVecMeasure n ⟨p, linearMonicIrredPoly a⟩).real
            { Mz | Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
              (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) } *
          ∏' (β : { β : MonicIrredPoly (ZMod p.1) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            (localPieceRectVecMeasure n ⟨p, β.1⟩).real
              { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) } := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : ∀ β : MonicIrredPoly (ZMod p.1),
      IsProbabilityMeasure (localPieceRectVecMeasure n ⟨p, β⟩) :=
    fun β ↦ isProbabilityMeasure_localPieceRectVecMeasure n ⟨p, β⟩
  have _ : Countable (MonicIrredPoly (ZMod p.1)) :=
    Function.Injective.countable (f := fun β : MonicIrredPoly (ZMod p.1) ↦ (⟨p, β⟩ : PrimeIrredIdx))
      fun _ _ h ↦ by cases h; rfl
  have hlin_inj : Function.Injective (linearMonicIrredPoly (F := ZMod p.1)) := fun a b hab ↦
    Polynomial.C_injective (sub_right_inj.mp (congr_arg Subtype.val hab))
  have hP_meas : ∀ β : MonicIrredPoly (ZMod p.1),
      MeasurableSet { Mz : Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt ⟨p, β⟩) ×
        (Fin n → LocalPieceRingBorelAt ⟨p, β⟩) | Subsingleton (matrixVecCoker Mz.1 Mz.2) } :=
    fun β ↦ measurableSet_rectMatrixVec_subsingleton p.1 (liftMonicPoly β.1)
      (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β) n
  have hQ_meas : ∀ a : ZMod p.1,
      MeasurableSet { Mz : Matrix (Fin n) (Fin n)
          (LocalPieceRingBorelAt ⟨p, linearMonicIrredPoly a⟩) ×
        (Fin n → LocalPieceRingBorelAt ⟨p, linearMonicIrredPoly a⟩) |
        Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) } := fun a ↦ by
    have hmap : (liftMonicPoly (linearMonicIrredPoly a).1).map (Int.castRingHom (ZMod p.1)) =
        Polynomial.X - Polynomial.C a :=
      map_liftMonicPoly (linearMonicIrredPoly a).1 (linearMonicIrredPoly a).2.1
    rw [← hmap]
    exact measurableSet_matrixVecCoker_iso_fq p.1 (liftMonicPoly (linearMonicIrredPoly a).1)
      (monic_liftMonicPoly (linearMonicIrredPoly a).1)
      (irreducible_map_liftMonicPoly (linearMonicIrredPoly a)) n n
  have hdisj : ∀ a : ZMod p.1,
      Disjoint
        { Mz : Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt ⟨p, linearMonicIrredPoly a⟩) ×
          (Fin n → LocalPieceRingBorelAt ⟨p, linearMonicIrredPoly a⟩) |
          Subsingleton (matrixVecCoker Mz.1 Mz.2) }
        { Mz | Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
          (Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) } := fun a ↦
    Set.disjoint_left.mpr fun _ hsub ⟨e⟩ ↦ by
      have hsubQ := e.toEquiv.subsingleton_congr.mp hsub
      have h10 : (1 : Polynomial (ZMod p.1) ⧸ Ideal.span {Polynomial.X - Polynomial.C a}) = 0 :=
        @Subsingleton.elim _ hsubQ _ _
      have hdeg := Polynomial.natDegree_le_of_dvd
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)) one_ne_zero
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_sub_C] at hdeg; omega
  obtain ⟨hmeas, hprob⟩ := infinitePi_real_all_or_unique
    (fun β : MonicIrredPoly (ZMod p.1) ↦ localPieceRectVecMeasure n ⟨p, β⟩)
    hlin_inj hP_meas hQ_meas hdisj
  refine ⟨hmeas, hprob.trans ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_
  let eSub : { β : MonicIrredPoly (ZMod p.1) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
      { β : MonicIrredPoly (ZMod p.1) // β ≠ linearMonicIrredPoly a } :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [coe_linearMonicIrredPoly, Subtype.ext_iff]
  exact (eSub.tprod_eq (fun β : { β : MonicIrredPoly (ZMod p.1) // β ≠ linearMonicIrredPoly a } ↦
    (localPieceRectVecMeasure n ⟨p, β.1⟩).real
      { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) })).symm

private lemma measurable_rectCharShift_pair (n : ℕ) :
    Measurable (fun Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) ↦
      (Mz.1 - (profiniteCharShift ℤ n).1, Mz.2)) := by
  have hsub : (· - (profiniteCharShift ℤ n).1 :
      Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) →
        Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ))) =
      (-(profiniteCharShift ℤ n).1 + ·) := funext fun M ↦ sub_eq_neg_add M _
  exact (hsub ▸ measurable_const_add (-(profiniteCharShift ℤ n).1)).prodMap measurable_id

private lemma rectMatrixVec_real_charShift_eq (n : ℕ)
    {S : Set (Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)))} (hS : MeasurableSet S) :
    ((rectMatrixMeasure (profiniteHaar (Polynomial ℤ)) n n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        ((fun Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
            (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) ↦
            (Mz.1 - (profiniteCharShift ℤ n).1, Mz.2)) ⁻¹' S) =
      ((rectMatrixMeasure (profiniteHaar (Polynomial ℤ)) n n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real S := by
  rw [Measure.real, Measure.real,
    ← Measure.map_apply (measurable_rectCharShift_pair n) hS,
    map_charShift_rectMatrixVecMeasure ℤ n]

private lemma measurable_projPrime {X : PrimeIrredIdx → Type*} [∀ idx, MeasurableSpace (X idx)]
    (pP : Nat.Primes) :
    Measurable (fun (ω : ∀ idx : PrimeIrredIdx, X idx) (β : MonicIrredPoly (ZMod pP.1)) ↦
      ω ⟨pP, β⟩) :=
  Measurable.of_eval fun β ↦ measurable_pi_apply (⟨pP, β⟩ : PrimeIrredIdx)

private lemma preimage_rectWalkFiberEvent (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let pP : Nat.Primes := ⟨p, Fact.out⟩
    { Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
        (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
        ProfiniteConditionW p (matrixVecCoker Mz.1 Mz.2) } =
      ((fun (ω : ∀ idx : PrimeIrredIdx,
          Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt idx) ×
            (Fin n → LocalPieceRingBorelAt idx)) (β : MonicIrredPoly (ZMod pP.1)) ↦
          ω ⟨pP, β⟩) ∘ profiniteRectVecPiMap n) ⁻¹' rectWalkFiberEvent pP n := by
  ext Mz; exact profiniteConditionW_iff_mem_rectWalkFiberEvent ⟨p, Fact.out⟩ Mz

private lemma preimage_rectCharShift_conditionW (p : ℕ) [Fact p.Prime] (n : ℕ) :
    { Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
        (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
        ProfiniteConditionW p (matrixVecCoker (Mz.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
      (fun Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
        (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) ↦
        (Mz.1 - (profiniteCharShift ℤ n).1, Mz.2)) ⁻¹'
        { Mz | ProfiniteConditionW p (matrixVecCoker Mz.1 Mz.2) } := by
  ext ⟨M, z⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq]

/-- Measurability of the single-prime unsymmetric `\mathcal{W}_p` event for `(M - x I, ζ)`. -/
theorem measurableSet_rectProfiniteWalkConditionW (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MeasurableSet { Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
      ProfiniteConditionW p (matrixVecCoker (Mz.1 - (profiniteCharShift ℤ n).1) Mz.2) } := by
  let pP : Nat.Primes := ⟨p, Fact.out⟩
  rw [preimage_rectCharShift_conditionW p n, preimage_rectWalkFiberEvent p n]
  exact ((rectWalkFiberEvent_measurable_and_prob pP n).1.preimage
    ((measurable_projPrime pP).comp (measurable_profiniteRectVecPiMap n))).preimage
    (measurable_rectCharShift_pair n)

/-- Finite-`n` independent-piece factorization of the single-prime `\mathcal{W}_p` probability in
the unsymmetric profinite Haar model (Appendix B.2). -/
theorem rectProfiniteWalkConditionW_prob_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((rectMatrixMeasure (profiniteHaar (Polynomial ℤ)) n n).prod
        (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        { Mz | ProfiniteConditionW p
          (matrixVecCoker (Mz.1 - (profiniteCharShift ℤ n).1) Mz.2) } =
      (∏' β : MonicIrredPoly (ZMod p),
        ((rectMatrixMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
            (irreducible_map_liftMonicPoly β)) n n).prod
          (vecMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
            (irreducible_map_liftMonicPoly β)) n)).real
          { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) }) +
      ∑ a : ZMod p,
        ((rectMatrixMeasure (localPieceHaar p (liftMonicPoly (linearMonicIrredPoly a).1)
            (monic_liftMonicPoly (linearMonicIrredPoly a).1)
            (irreducible_map_liftMonicPoly (linearMonicIrredPoly a))) n n).prod
          (vecMeasure (localPieceHaar p (liftMonicPoly (linearMonicIrredPoly a).1)
            (monic_liftMonicPoly (linearMonicIrredPoly a).1)
            (irreducible_map_liftMonicPoly (linearMonicIrredPoly a))) n)).real
          { Mz | Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
            (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) } *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          ((rectMatrixMeasure (localPieceHaar p (liftMonicPoly β.1.1) (monic_liftMonicPoly β.1.1)
              (irreducible_map_liftMonicPoly β.1)) n n).prod
            (vecMeasure (localPieceHaar p (liftMonicPoly β.1.1) (monic_liftMonicPoly β.1.1)
              (irreducible_map_liftMonicPoly β.1)) n)).real
            { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) } := by
  let pP : Nat.Primes := ⟨p, Fact.out⟩
  let _ : ∀ idx : PrimeIrredIdx, IsProbabilityMeasure (localPieceRectVecMeasure n idx) :=
    isProbabilityMeasure_localPieceRectVecMeasure n
  obtain ⟨hfib_meas, hfib_prob⟩ := rectWalkFiberEvent_measurable_and_prob pP n
  let proj : (∀ idx : PrimeIrredIdx,
      Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt idx) × (Fin n → LocalPieceRingBorelAt idx)) →
      ∀ β : MonicIrredPoly (ZMod pP.1),
        Matrix (Fin n) (Fin n) (LocalPieceRingBorelAt ⟨pP, β⟩) ×
          (Fin n → LocalPieceRingBorelAt ⟨pP, β⟩) :=
    fun ω β ↦ ω ⟨pP, β⟩
  have hproj_meas : Measurable proj := measurable_projPrime pP
  have hpre0 : { Mz : Matrix (Fin n) (Fin n) (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
      ProfiniteConditionW p (matrixVecCoker Mz.1 Mz.2) } =
      (proj ∘ profiniteRectVecPiMap n) ⁻¹' rectWalkFiberEvent pP n :=
    preimage_rectWalkFiberEvent p n
  have hmeas0 : MeasurableSet { Mz : Matrix (Fin n) (Fin n)
      (ProfiniteRingCompletion (Polynomial ℤ)) ×
      (Fin n → ProfiniteRingCompletion (Polynomial ℤ)) |
      ProfiniteConditionW p (matrixVecCoker Mz.1 Mz.2) } :=
    hpre0 ▸ hfib_meas.preimage (hproj_meas.comp (measurable_profiniteRectVecPiMap n))
  rw [preimage_rectCharShift_conditionW p n, rectMatrixVec_real_charShift_eq n hmeas0, hpre0,
    Measure.real,
    ← Measure.map_apply (hproj_meas.comp (measurable_profiniteRectVecPiMap n)) hfib_meas,
    ← Measure.map_map hproj_meas (measurable_profiniteRectVecPiMap n),
    map_profiniteRectVecPiMap_eq_infinitePi n,
    primeIrred_infinitePi_map_prime (localPieceRectVecMeasure n) pP, ← Measure.real_def]
  exact hfib_prob

private lemma half_le_walkUnsymPieceLimit (p : ℕ) [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) :
    1 / 2 ≤ walkUnsymPieceLimit p β := by
  set q : ℝ := (p : ℝ) ^ β.1.natDegree
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hq : 2 ≤ q := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by positivity) hp2 1
      _ ≤ q := pow_le_pow_right₀ (by linarith) β.2.2.natDegree_pos
  have hr_lt : 1 / q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hfun : (fun i : ℕ ↦ 1 / q ^ (i + 2)) = fun i : ℕ ↦ (1 / q ^ 2) * (1 / q) ^ i := by
    ext i; rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_add, add_comm]
  have hsum : Summable (fun i : ℕ ↦ 1 / q ^ (i + 2)) :=
    hfun ▸ (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have htsum : (∑' i : ℕ, 1 / q ^ (i + 2)) ≤ 1 / 2 := by
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
    have h1 : 1 / q ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : (1 - 1 / q)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [one_div_le_one_div_of_le zero_lt_two hq] : 1 / 2 ≤ 1 - 1 / q)
      linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    calc (1 / q ^ 2) * (1 - 1 / q)⁻¹ ≤ (1 / 4) * 2 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  rw [walkUnsymPieceLimit_def]
  change 1 / 2 ≤ ∏' i : ℕ, (1 - 1 / q ^ (i + 2))
  linarith [(tprod_one_sub_bounds (a := fun i ↦ 1 / q ^ (i + 2)) (fun _ ↦ by positivity)
    (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hsum).2.2]

private lemma natDegree_liftMonicPoly_irred_unsym (p : ℕ) [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) :
    (liftMonicPoly β.1).natDegree = β.1.natDegree := by
  rw [← (monic_liftMonicPoly β.1).natDegree_map (Int.castRingHom (ZMod p)),
    map_liftMonicPoly β.1 β.2.1]

/-- Theorem B.6 (`thm: HaarWalk2`, `eq:SlowWisp2`): for every fixed prime `p`, the probability that
`coker (M - x I, ζ)` satisfies Condition `\mathcal{W}_p` under the unsymmetric profinite Haar
distribution converges as `n → ∞` to `walkUnsymPrimeFactor p = (1 + 1 / p) ∏_{i ≥ 1} (1 - 1 / p^i)`.
-/
theorem tendsto_rectProfiniteWalkConditionW (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto
      (fun n ↦ ((rectMatrixMeasure (profiniteHaar (Polynomial ℤ)) n n).prod
          (vecMeasure (profiniteHaar (Polynomial ℤ)) n)).real
        { Mz | ProfiniteConditionW p
          (matrixVecCoker (Mz.1 - (profiniteCharShift ℤ n).1) Mz.2) })
      Filter.atTop (𝓝 (walkUnsymPrimeFactor p)) := by
  let P : ℕ → MonicIrredPoly (ZMod p) → ℝ := fun n β ↦
    ((rectMatrixMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
        (irreducible_map_liftMonicPoly β)) n n).prod
      (vecMeasure (localPieceHaar p (liftMonicPoly β.1) (monic_liftMonicPoly β.1)
        (irreducible_map_liftMonicPoly β)) n)).real
      { Mz | Subsingleton (matrixVecCoker Mz.1 Mz.2) }
  let Q : ℕ → ZMod p → ℝ := fun n a ↦
    let βₐ := linearMonicIrredPoly a
    ((rectMatrixMeasure (localPieceHaar p (liftMonicPoly βₐ.1) (monic_liftMonicPoly βₐ.1)
        (irreducible_map_liftMonicPoly βₐ)) n n).prod
      (vecMeasure (localPieceHaar p (liftMonicPoly βₐ.1) (monic_liftMonicPoly βₐ.1)
        (irreducible_map_liftMonicPoly βₐ)) n)).real
      { Mz | Nonempty (matrixVecCoker Mz.1 Mz.2 ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C a})) }
  have herrP : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ β : MonicIrredPoly (ZMod p),
      |P n β - walkUnsymPieceLimit p β| ≤ 6 / ((p : ℝ) ^ β.1.natDegree) ^ n := fun n hn β ↦ by
    have hlem := abs_rectMatrixVec_subsingleton_sub_limit_le p (liftMonicPoly β.1)
      (monic_liftMonicPoly β.1) (irreducible_map_liftMonicPoly β) (by omega : 1 ≤ n)
    rw [natDegree_liftMonicPoly_irred_unsym p β] at hlem; rw [walkUnsymPieceLimit_def]
    exact hlem.trans (div_le_div_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 6) (by positivity))
  have herrQ : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ a : ZMod p,
      |Q n a - walkUnsymLinearLimit p| ≤ 6 / (p : ℝ) ^ n := fun n hn a ↦ by
    let βₐ := linearMonicIrredPoly a
    have hlem := abs_rectMatrixVec_iso_fq_sub_limit_le p (liftMonicPoly βₐ.1)
      (monic_liftMonicPoly βₐ.1) (irreducible_map_liftMonicPoly βₐ) hn
    have hdeg1 : (liftMonicPoly βₐ.1).natDegree = 1 := by
      rw [natDegree_liftMonicPoly_irred_unsym p βₐ, natDegree_linearMonicIrredPoly]
    have hmap_a : (liftMonicPoly βₐ.1).map (Int.castRingHom (ZMod p)) =
        Polynomial.X - Polynomial.C a := map_liftMonicPoly βₐ.1 βₐ.2.1
    rw [hdeg1, hmap_a, pow_one] at hlem; rw [walkUnsymLinearLimit_def]; exact hlem
  have ht := tendsto_tprod_add_sum_monicIrredPoly p (P := P) (P_inf := walkUnsymPieceLimit p)
    (Q := Q) (Q_inf := fun _ ↦ walkUnsymLinearLimit p) (c₁ := 1 / 2) (by norm_num)
    (half_le_walkUnsymPieceLimit p) (multipliable_walkUnsymPieceLimit p) (N₀ := 2) (C := 6)
    (by norm_num) herrP herrQ
  rw [tprod_add_sum_walkUnsymPieceLimit p, ← walkUnsymPrimeFactor_def p] at ht
  exact ht.congr fun n ↦ (rectProfiniteWalkConditionW_prob_eq p n).symm

end Papers.arxiv_2603_26932

end
