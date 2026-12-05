module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.BinaryReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bounded Potential Outcomes and Infinite Unbounded Worst-Case Risk

Formalizes the affine rescaling and conditional Bernoulli-mixture reduction for bounded potential
outcomes in `[L, U]^{2n}` (`thm:minimax_risk_reduction_bounded_case`), together with strict
positivity `reducedMinimaxRisk_pos` and infinite worst-case risk over unbounded outcomes
`unboundedMaxRisk_eq_top` (`main.tex`, lines 163–172 and 573–610) of `arXiv:2608.13822`.

## Source correspondence

* `main.tex`:
  - `thm:minimax_risk_reduction_bounded_case` (lines 163–171 and 573–610):
    `boundedMaxRisk_bre_mix`, `boundedMinimaxRisk_eq`, `boundedMinimaxRisk_toReal_eq`.
  - Unbounded worst-case risk remark (line 172): `reducedMinimaxRisk_pos`,
    `unboundedMaxRisk_eq_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Papers.arxiv_2608_13822

namespace Papers.arxiv_2608_13822

/-! ### Affine Rescaling Between `[L, U]` and `[0, 1]` -/

private def scaleOutcomes {n : ℕ} (L U : ℝ) (P : PotentialOutcomes n) : PotentialOutcomes n :=
  fun i ↦ (((P i).1 - L) / (U - L), ((P i).2 - L) / (U - L))

private def unscaleOutcomes {n : ℕ} (L U : ℝ) (Q : PotentialOutcomes n) : PotentialOutcomes n :=
  fun i ↦ ((U - L) * (Q i).1 + L, (U - L) * (Q i).2 + L)

private lemma isBoundedOutcomes_unscaleOutcomes {n : ℕ} {L U : ℝ} (hLU : L < U)
    {Q : PotentialOutcomes n} (hQ : IsBoundedOutcomes 0 1 Q) :
    IsBoundedOutcomes L U (unscaleOutcomes L U Q) := by
  have hpos : 0 ≤ U - L := sub_nonneg.mpr hLU.le
  refine (isBoundedOutcomes_iff _ _ _).mpr fun i ↦ ?_
  rcases (isBoundedOutcomes_iff _ _ _).mp hQ i with ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [unscaleOutcomes] <;> nlinarith

private lemma isBoundedOutcomes_scaleOutcomes {n : ℕ} {L U : ℝ} (hLU : L < U)
    {P : PotentialOutcomes n} (hP : IsBoundedOutcomes L U P) :
    IsBoundedOutcomes 0 1 (scaleOutcomes L U P) := by
  have hpos : 0 < U - L := sub_pos.mpr hLU
  refine (isBoundedOutcomes_iff _ _ _).mpr fun i ↦ ?_
  rcases (isBoundedOutcomes_iff _ _ _).mp hP i with ⟨⟨h1L, h1U⟩, ⟨h2L, h2U⟩⟩
  refine ⟨⟨div_nonneg (sub_nonneg.mpr h1L) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right h1U L)⟩,
    ⟨div_nonneg (sub_nonneg.mpr h2L) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right h2U L)⟩⟩

private lemma isBinaryOutcomes_imp_isBounded_unit {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) : IsBoundedOutcomes 0 1 P :=
  (isBoundedOutcomes_iff _ _ _).mpr fun i ↦ by
    rcases (isBinaryOutcomes_iff _).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]

private lemma sate_unscaleOutcomes {n : ℕ} (L U : ℝ) (Q : PotentialOutcomes n) :
    sate (unscaleOutcomes L U Q) = (U - L) * sate Q := by
  simp only [sate_apply, unscaleOutcomes]
  have hsum : (∑ i : Fin n, (((U - L) * (Q i).1 + L) - ((U - L) * (Q i).2 + L))) =
      (U - L) * ∑ i : Fin n, ((Q i).1 - (Q i).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, mul_div_assoc]

private lemma observedOutcome_unscaleOutcomes {n : ℕ} (L U : ℝ) (Q : PotentialOutcomes n)
    (a : Fin n → Bool) :
    observedOutcome (unscaleOutcomes L U Q) a =
      fun i ↦ (U - L) * observedOutcome Q a i + L := by
  ext i
  cases ha : a i <;> simp [observedOutcome_apply, unscaleOutcomes, ha]

private lemma experimentRisk_rescale_unscale {n : ℕ} {L U : ℝ} (hLU : L < U)
    (A : Design n) (τHat : Estimator n) (Q : PotentialOutcomes n) :
    experimentRisk A τHat (unscaleOutcomes L U Q) =
      (U - L) ^ 2 * experimentRisk A
        (fun a y ↦ τHat a (fun i ↦ (U - L) * y i + L) / (U - L)) Q := by
  have hne : U - L ≠ 0 := sub_ne_zero.mpr hLU.ne'
  rw [experimentRisk_def, experimentRisk_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [observedOutcome_unscaleOutcomes, sate_unscaleOutcomes]
  have hsq :
      (τHat a (fun i ↦ (U - L) * observedOutcome Q a i + L) - (U - L) * sate Q) ^ 2 =
        (U - L) ^ 2 *
          (τHat a (fun i ↦ (U - L) * observedOutcome Q a i + L) / (U - L) - sate Q) ^ 2 := by
    field_simp [hne]
  rw [hsq, ← mul_assoc, mul_comm ((A a).toReal), mul_assoc]

private lemma bernoulliMixEstimator_scale {n : ℕ} (L U : ℝ)
    (f : Fin (n + 1) → ℝ) (P : PotentialOutcomes n) (a : Fin n → Bool) :
    bernoulliMixEstimator L U f a (observedOutcome P a) =
      (U - L) * bernoulliMixEstimator 0 1 f a (observedOutcome (scaleOutcomes L U P) a) := by
  simp only [bernoulliMixEstimator_apply, sub_zero, div_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hobs : (fun j ↦ (observedOutcome P a j - L) / (U - L)) =
      observedOutcome (scaleOutcomes L U P) a := by
    ext j
    cases ha : a j <;> simp [observedOutcome_apply, scaleOutcomes, ha]
  rw [hobs]

private lemma experimentRisk_bernoulliMix_scale {n : ℕ} {L U : ℝ} (hLU : L < U)
    (A : Design n) (f : Fin (n + 1) → ℝ) (P : PotentialOutcomes n) :
    experimentRisk A (bernoulliMixEstimator L U f) P =
      (U - L) ^ 2 * experimentRisk A (bernoulliMixEstimator 0 1 f) (scaleOutcomes L U P) := by
  rw [experimentRisk_def, experimentRisk_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [bernoulliMixEstimator_scale L U f P a]
  have hsate : sate P = (U - L) * sate (scaleOutcomes L U P) := by
    have h := sate_unscaleOutcomes L U (scaleOutcomes L U P)
    have hne : U - L ≠ 0 := sub_ne_zero.mpr hLU.ne'
    have hp : unscaleOutcomes L U (scaleOutcomes L U P) = P := by
      ext i <;> dsimp only [unscaleOutcomes, scaleOutcomes] <;> field_simp [hne] <;> ring
    rwa [hp] at h
  rw [hsate]
  ring

/-! ### Conditional Bernoulli-Mixture Coupling on `[0, 1]^{2n}` -/

private def bernoulliStep (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

private lemma bernoulliStep_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bernoulliStep p b := by
  cases b <;> simp only [bernoulliStep, ↓reduceIte, Bool.false_eq_true]
  · linarith [hp.2]
  · exact hp.1

private lemma sum_bernoulliStep (p : ℝ) : ∑ b : Bool, bernoulliStep p b = 1 := by
  simp [bernoulliStep]

private def bernoulliPairWeight {n : ℕ} (P : PotentialOutcomes n) (i : Fin n)
    (z : Bool × Bool) : ℝ :=
  bernoulliStep (P i).1 z.1 * bernoulliStep (P i).2 z.2

private lemma bernoulliPairWeight_nonneg {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBoundedOutcomes 0 1 P) (i : Fin n) (z : Bool × Bool) :
    0 ≤ bernoulliPairWeight P i z :=
  mul_nonneg (bernoulliStep_nonneg ((isBoundedOutcomes_iff _ _ _).mp hP i).1 z.1)
    (bernoulliStep_nonneg ((isBoundedOutcomes_iff _ _ _).mp hP i).2 z.2)

private lemma sum_bernoulliPairWeight {n : ℕ} (P : PotentialOutcomes n) (i : Fin n) :
    ∑ z : Bool × Bool, bernoulliPairWeight P i z = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [bernoulliPairWeight, ← Finset.mul_sum, sum_bernoulliStep, mul_one, sum_bernoulliStep]

private lemma sum_bernoulliPrior_prod {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBoundedOutcomes 0 1 P) :
    ∑ B : Fin n → Bool × Bool,
        ENNReal.ofReal (∏ i : Fin n, bernoulliPairWeight P i (B i)) = 1 := by
  have hnn : ∀ B : Fin n → Bool × Bool, 0 ≤ ∏ i : Fin n, bernoulliPairWeight P i (B i) :=
    fun B ↦ Finset.prod_nonneg fun i _ ↦ bernoulliPairWeight_nonneg hP i (B i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ ↦ hnn B),
    ← Fintype.prod_sum fun (i : Fin n) (z : Bool × Bool) ↦ bernoulliPairWeight P i z]
  simp [sum_bernoulliPairWeight]

private def bernoulliPriorPMF {n : ℕ} (P : PotentialOutcomes n)
    (hP : IsBoundedOutcomes 0 1 P) :
    PMF {Z : PotentialOutcomes n // IsBinaryOutcomes Z} :=
  (PMF.ofFintype (fun B : Fin n → Bool × Bool ↦
      ENNReal.ofReal (∏ i : Fin n, bernoulliPairWeight P i (B i)))
    (sum_bernoulliPrior_prod hP)).map (binaryOutcomesEquiv n)

private lemma bernoulliPriorPMF_toReal_equiv {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBoundedOutcomes 0 1 P) (B : Fin n → Bool × Bool) :
    (bernoulliPriorPMF P hP (binaryOutcomesEquiv n B)).toReal =
      ∏ i : Fin n, bernoulliPairWeight P i (B i) := by
  dsimp only [bernoulliPriorPMF]
  rw [PMF.map_apply]
  have heq : ∀ B' : Fin n → Bool × Bool,
      (binaryOutcomesEquiv n B = binaryOutcomesEquiv n B') ↔ (B' = B) :=
    fun B' ↦ (binaryOutcomesEquiv n).injective.eq_iff.trans eq_comm
  simp_rw [heq, tsum_ite_eq]
  rw [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ bernoulliPairWeight_nonneg hP i (B i))

private lemma sate_eq_sum_bernoulliPrior {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBoundedOutcomes 0 1 P) :
    sate P = ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
      (bernoulliPriorPMF P hP Z).toReal * sate Z.1 := by
  rw [Fintype.sum_equiv (binaryOutcomesEquiv n).symm _
    (fun B ↦ (∏ i : Fin n, bernoulliPairWeight P i (B i)) *
      sate (boolPairToPotential B))
    (fun Z ↦ by
      have hZ : Z = binaryOutcomesEquiv n ((binaryOutcomesEquiv n).symm Z) :=
        ((binaryOutcomesEquiv n).apply_symm_apply Z).symm
      conv_lhs => rw [hZ, bernoulliPriorPMF_toReal_equiv, binaryOutcomesEquiv_apply_val])]
  simp_rw [sate_apply, boolPairToPotential_apply, mul_div_assoc', ← Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_weighted_coord_marginal (bernoulliPairWeight P) (sum_bernoulliPairWeight P) i
    (fun z ↦ (if z.1 then (1 : ℝ) else 0) - (if z.2 then 1 else 0))]
  simp [Fintype.sum_prod_type, bernoulliPairWeight, bernoulliStep]
  ring

private lemma bernoulliMix_unit_eq_sum_bernoulliPrior {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBoundedOutcomes 0 1 P) (f : Fin (n + 1) → ℝ) (a : Fin n → Bool) :
    bernoulliMixEstimator 0 1 f a (observedOutcome P a) =
      ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
        (bernoulliPriorPMF P hP Z).toReal * optEstimator f a (observedOutcome Z.1 a) := by
  rw [Fintype.sum_equiv (binaryOutcomesEquiv n).symm _
    (fun B ↦ (∏ i : Fin n, bernoulliPairWeight P i (B i)) *
      optEstimator f a (observedOutcome (boolPairToPotential B) a))
    (fun Z ↦ by
      have hZ : Z = binaryOutcomesEquiv n ((binaryOutcomesEquiv n).symm Z) :=
        ((binaryOutcomesEquiv n).apply_symm_apply Z).symm
      conv_lhs => rw [hZ, bernoulliPriorPMF_toReal_equiv, binaryOutcomesEquiv_apply_val])]
  have hopt_eq : ∀ B : Fin n → Bool × Bool,
      optEstimator f a (observedOutcome (boolPairToPotential B) a) =
        f (countTrue fun i ↦ stepClassVar (a i) (B i)) := fun B ↦ by
    rw [optEstimator_apply, classVarCount_eq_countTrue]
    congr 1
    exact congrArg countTrue (funext (decide_classVar_boolPair a B))
  simp_rw [hopt_eq]
  rw [← Finset.sum_fiberwise Finset.univ (fun B : Fin n → Bool × Bool ↦
      fun i ↦ stepClassVar (a i) (B i))]
  have hfib_eq : ∀ b : Fin n → Bool,
      ∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool × Bool ↦
          (fun i ↦ stepClassVar (a i) (B i)) = b),
          (∏ i : Fin n, bernoulliPairWeight P i (B i)) *
            f (countTrue fun i ↦ stepClassVar (a i) (B i)) =
        (∏ i : Fin n, if b i then classVar a (observedOutcome P a) i
          else 1 - classVar a (observedOutcome P a) i) * f (countTrue b) := fun b ↦ by
    have hconst :
        ∑ B ∈ Finset.univ.filter (fun B : Fin n → Bool × Bool ↦
            (fun i ↦ stepClassVar (a i) (B i)) = b),
            (∏ i : Fin n, bernoulliPairWeight P i (B i)) *
              f (countTrue fun i ↦ stepClassVar (a i) (B i)) =
          (∑ B : Fin n → Bool × Bool,
            (∏ i : Fin n, bernoulliPairWeight P i (B i)) *
              (∏ i : Fin n, if stepClassVar (a i) (B i) = b i then (1 : ℝ) else 0)) *
            f (countTrue b) := by
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      by_cases hB : (fun i ↦ stepClassVar (a i) (B i)) = b
      · have hprod1 : (∏ i : Fin n, if stepClassVar (a i) (B i) = b i then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (congrFun hB i) h
        simp only [hB, ↓reduceIte, hprod1, mul_one]
      · have hne : ∃ i : Fin n, stepClassVar (a i) (B i) ≠ b i := by
          by_contra hall
          push Not at hall
          exact hB (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne
        have hprod0 : (∏ i : Fin n, if stepClassVar (a i) (B i) = b i then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
        simp only [hB, ↓reduceIte, hprod0, mul_zero, zero_mul]
    rw [hconst, prod_weighted_prod (bernoulliPairWeight P)
      (fun i x ↦ if stepClassVar (a i) x = b i then (1 : ℝ) else 0)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ha : a i <;> cases b i <;>
      simp [Fintype.sum_prod_type, bernoulliPairWeight, bernoulliStep,
        stepClassVar_apply, classVar_apply, observedOutcome_apply, ha] <;>
      ring
  simp_rw [hfib_eq, bernoulliMixEstimator_apply, sub_zero, div_one, one_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hclamp : ∀ i : Fin n,
      max 0 (min 1 (classVar a (observedOutcome P a) i)) =
        classVar a (observedOutcome P a) i := fun i ↦ by
    have hicc : classVar a (observedOutcome P a) i ∈ Set.Icc (0 : ℝ) 1 := by
      rcases (isBoundedOutcomes_iff _ _ _).mp hP i with ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
      cases ha : a i <;>
        simp only [classVar_apply, observedOutcome_apply, ha, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨sub_nonneg.mpr h21, by linarith⟩
      · exact ⟨h10, h11⟩
    rw [min_eq_right hicc.2, max_eq_right hicc.1]
  have hprod_eq :
      (∏ i : Fin n, if b i then classVar a (observedOutcome P a) i
        else 1 - classVar a (observedOutcome P a) i) =
      ∏ i : Fin n,
        if b i then max 0 (min 1 (classVar a (observedOutcome P a) i))
        else 1 - max 0 (min 1 (classVar a (observedOutcome P a) i)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hclamp i]
  have hidx_eq : countTrue b =
      ⟨(Finset.univ.filter fun i ↦ b i).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ := by
    ext
    rw [countTrue_val]
  rw [hprod_eq, hidx_eq]

/-! ### Bounded Minimax Reduction (`thm:minimax_risk_reduction_bounded_case`) -/

private lemma experimentRisk_bre_mix_unit_le {n : ℕ} {fStar : Fin (n + 1) → ℝ}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n)
    {P : PotentialOutcomes n} (hP : IsBoundedOutcomes 0 1 P) :
    experimentRisk (breDesign n) (bernoulliMixEstimator 0 1 fStar) P ≤ reducedMinimaxRisk n := by
  let G := bernoulliPriorPMF P hP
  have hpoint : ∀ a : Fin n → Bool,
      (bernoulliMixEstimator 0 1 fStar a (observedOutcome P a) - sate P) ^ 2 ≤
        ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
          (G Z).toReal * (optEstimator fStar a (observedOutcome Z.1 a) - sate Z.1) ^ 2 := by
    intro a
    rw [bernoulliMix_unit_eq_sum_bernoulliPrior hP fStar a, sate_eq_sum_bernoulliPrior hP,
      ← Finset.sum_sub_distrib]
    have hsub : (∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
          ((G Z).toReal * optEstimator fStar a (observedOutcome Z.1 a) -
            (G Z).toReal * sate Z.1)) =
        ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
          (G Z).toReal * (optEstimator fStar a (observedOutcome Z.1 a) - sate Z.1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]
    exact weighted_sq_jensen (fun Z ↦ (G Z).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one G) _
  calc experimentRisk (breDesign n) (bernoulliMixEstimator 0 1 fStar) P
      = ∑ a : Fin n → Bool, (breDesign n a).toReal *
          (bernoulliMixEstimator 0 1 fStar a (observedOutcome P a) - sate P) ^ 2 :=
        experimentRisk_def _ _ _
    _ ≤ ∑ a : Fin n → Bool, (breDesign n a).toReal *
          ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
            (G Z).toReal * (optEstimator fStar a (observedOutcome Z.1 a) - sate Z.1) ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpoint a) ENNReal.toReal_nonneg
    _ = ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
          (G Z).toReal * experimentRisk (breDesign n) (optEstimator fStar) Z.1 := by
        simp_rw [Finset.mul_sum, experimentRisk_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ ∑ Z : {Z : PotentialOutcomes n // IsBinaryOutcomes Z},
          (G Z).toReal * reducedMinimaxRisk n := by
        refine Finset.sum_le_sum fun Z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← binaryMaxRisk_bre_opt n hf, binaryMaxRisk_def]
        exact le_ciSup (binaryMaxRisk_bddAbove (breDesign n) (optEstimator fStar)) Z
    _ = reducedMinimaxRisk n := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma boundedMinimaxRisk_lower {n : ℕ} {L U : ℝ} (hLU : L < U) :
    ENNReal.ofReal ((U - L) ^ 2 * reducedMinimaxRisk n) ≤ boundedMinimaxRisk n L U := by
  rw [boundedMinimaxRisk_def]
  refine le_iInf fun A ↦ le_iInf fun τHat ↦ ?_
  let τBin : Estimator n := fun a y ↦ τHat a (fun i ↦ (U - L) * y i + L) / (U - L)
  obtain ⟨P_max, hP_max⟩ := exists_eq_ciSup_of_finite
    (f := fun P : {P : PotentialOutcomes n // IsBinaryOutcomes P} ↦ experimentRisk A τBin P.1)
  have hmax_le : binaryMaxRisk A τBin = experimentRisk A τBin P_max.1 := by
    rw [binaryMaxRisk_def]; exact hP_max.symm
  have hmin_le : reducedMinimaxRisk n ≤ experimentRisk A τBin P_max.1 := by
    rw [← hmax_le]
    exact reducedMinimaxRisk_le_binaryMaxRisk A τBin
  have hQ_bnd : IsBoundedOutcomes L U (unscaleOutcomes L U P_max.1) :=
    isBoundedOutcomes_unscaleOutcomes hLU (isBinaryOutcomes_imp_isBounded_unit P_max.2)
  calc ENNReal.ofReal ((U - L) ^ 2 * reducedMinimaxRisk n)
      ≤ ENNReal.ofReal ((U - L) ^ 2 * experimentRisk A τBin P_max.1) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _))
    _ = ENNReal.ofReal (experimentRisk A τHat (unscaleOutcomes L U P_max.1)) := by
        rw [experimentRisk_rescale_unscale hLU A τHat P_max.1]
    _ ≤ boundedMaxRisk L U A τHat := by
        rw [boundedMaxRisk_def]
        exact le_iSup (fun Q : {Q : PotentialOutcomes n // IsBoundedOutcomes L U Q} ↦
          ENNReal.ofReal (experimentRisk A τHat Q.1)) ⟨unscaleOutcomes L U P_max.1, hQ_bnd⟩

private lemma boundedMaxRisk_bre_mix_le {n : ℕ} {L U : ℝ} (hLU : L < U)
    {fStar : Fin (n + 1) → ℝ}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n) :
    boundedMaxRisk L U (breDesign n) (bernoulliMixEstimator L U fStar) ≤
      ENNReal.ofReal ((U - L) ^ 2 * reducedMinimaxRisk n) := by
  rw [boundedMaxRisk_def]
  refine iSup_le fun P ↦ ENNReal.ofReal_le_ofReal ?_
  rw [experimentRisk_bernoulliMix_scale hLU (breDesign n) fStar P.1]
  exact mul_le_mul_of_nonneg_left
    (experimentRisk_bre_mix_unit_le hf (isBoundedOutcomes_scaleOutcomes hLU P.2)) (sq_nonneg _)

/-- Worst-case risk of `BRE(1/2)` paired with the conditional Bernoulli-mixture estimator over
bounded potential outcomes `[L, U]^{2n}` (`thm:minimax_risk_reduction_bounded_case`). -/
theorem boundedMaxRisk_bre_mix (n : ℕ) {L U : ℝ} (hLU : L < U)
    {fStar : Fin (n + 1) → ℝ}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n) :
    boundedMaxRisk L U (breDesign n) (bernoulliMixEstimator L U fStar) =
      ENNReal.ofReal ((U - L) ^ 2 * reducedMinimaxRisk n) :=
  le_antisymm (boundedMaxRisk_bre_mix_le hLU hf)
    ((boundedMinimaxRisk_lower hLU).trans (by
      rw [boundedMinimaxRisk_def]
      exact (iInf_le _ (breDesign n)).trans (iInf_le _ (bernoulliMixEstimator L U fStar))))

/-- Minimax risk over bounded potential outcomes `[L, U]^{2n}` equals `(U - L)^2 ρ_n^*` in
`ℝ≥0∞` (`thm:minimax_risk_reduction_bounded_case`). -/
theorem boundedMinimaxRisk_eq (n : ℕ) {L U : ℝ} (hLU : L < U) :
    boundedMinimaxRisk n L U = ENNReal.ofReal ((U - L) ^ 2 * reducedMinimaxRisk n) := by
  obtain ⟨fStar, hfStar, _⟩ := existsUnique_reduced_minimax_estimator n
  refine le_antisymm ?_ (boundedMinimaxRisk_lower hLU)
  rw [boundedMinimaxRisk_def]
  exact ((iInf_le _ (breDesign n)).trans (iInf_le _ (bernoulliMixEstimator L U fStar))).trans_eq
    (boundedMaxRisk_bre_mix n hLU hfStar)

/-- Real-valued minimax risk over bounded potential outcomes `[L, U]^{2n}` equals
`(U - L)^2 ρ_n^*` (`thm:minimax_risk_reduction_bounded_case`). -/
theorem boundedMinimaxRisk_toReal_eq (n : ℕ) {L U : ℝ} (hLU : L < U) :
    (boundedMinimaxRisk n L U).toReal = (U - L) ^ 2 * reducedMinimaxRisk n := by
  have hnonneg : 0 ≤ reducedMinimaxRisk n := by
    rw [← binaryMinimaxRisk_eq_reducedMinimaxRisk, binaryMinimaxRisk_def]
    exact le_ciInf fun A ↦ le_ciInf fun τHat ↦ binaryMaxRisk_nonneg A τHat
  rw [boundedMinimaxRisk_eq n hLU, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) hnonneg)]

/-! ### Positivity and Infinite Unbounded Worst-Case Risk -/

/-- Strict positivity of the reduced minimax risk `ρ_n^*` for every `1 ≤ n`. -/
theorem reducedMinimaxRisk_pos {n : ℕ} (hn : 1 ≤ n) : 0 < reducedMinimaxRisk n := by
  have hM : 0 < unnormalizedMinimaxRisk n :=
    unnormalizedMinimaxRisk_one_pos.trans_le (strictMono_unnormalizedMinimaxRisk.monotone hn)
  rw [unnormalizedMinimaxRisk_eq_sq_mul] at hM
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  exact pos_of_mul_pos_right hM hn2.le

/-- Over unbounded potential outcomes (`ℝ^{2n}`), the worst-case risk of every experimental
design `A` and estimator `τHat` is infinite whenever `1 ≤ n` (`main.tex`, line 172). -/
theorem unboundedMaxRisk_eq_top {n : ℕ} (hn : 1 ≤ n) (A : Design n) (τHat : Estimator n) :
    (⨆ P : PotentialOutcomes n, ENNReal.ofReal (experimentRisk A τHat P)) = ⊤ := by
  by_contra htop
  have hρ : 0 < reducedMinimaxRisk n := reducedMinimaxRisk_pos hn
  obtain ⟨N, hN⟩ := exists_nat_gt
    (⨆ P : PotentialOutcomes n, ENNReal.ofReal (experimentRisk A τHat P)).toReal
  let U : ℝ := max 1 ((N : ℝ) / reducedMinimaxRisk n)
  have hU1 : 1 ≤ U := le_max_left _ _
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU1
  have hdiv : (N : ℝ) / reducedMinimaxRisk n ≤ U := le_max_right _ _
  have hNU : (N : ℝ) ≤ (U - 0) ^ 2 * reducedMinimaxRisk n := by
    have h1 : (N : ℝ) ≤ U * reducedMinimaxRisk n := by
      rwa [div_le_iff₀ hρ] at hdiv
    have h2 : U ≤ (U - 0) ^ 2 := by
      rw [sub_zero, sq]
      exact le_mul_of_one_le_left hU0.le hU1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hρ.le)
  have hle :
      ENNReal.ofReal (N : ℝ) ≤
        ⨆ P : PotentialOutcomes n, ENNReal.ofReal (experimentRisk A τHat P) := by
    calc ENNReal.ofReal (N : ℝ)
        ≤ ENNReal.ofReal ((U - 0) ^ 2 * reducedMinimaxRisk n) := ENNReal.ofReal_le_ofReal hNU
      _ ≤ boundedMinimaxRisk n 0 U := boundedMinimaxRisk_lower hU0
      _ ≤ boundedMaxRisk 0 U A τHat := by
          rw [boundedMinimaxRisk_def]
          exact (iInf_le _ A).trans (iInf_le _ τHat)
      _ ≤ ⨆ P : PotentialOutcomes n, ENNReal.ofReal (experimentRisk A τHat P) := by
          rw [boundedMaxRisk_def]
          exact iSup_le fun P ↦ le_iSup
            (fun Q : PotentialOutcomes n ↦ ENNReal.ofReal (experimentRisk A τHat Q)) P.1
  rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
  linarith

end Papers.arxiv_2608_13822
