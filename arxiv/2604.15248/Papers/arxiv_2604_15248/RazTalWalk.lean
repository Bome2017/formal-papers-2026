module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15248.RazTalDist
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Derivatives, Gaussian Moments, and Lévy Maximal Inequality

This module provides the analytic ingredients for the level-2 pseudorandomness theorem of the
Raz–Tal distribution (`Papers.arxiv_2604_15248.RazTalPRG`):

1. Multilinear partial derivatives `multilinearDeriv`, exact Taylor expansion `multilinearExt_add`,
   and the random-restriction derivative bound `sum_abs_multilinearDeriv_le`.
2. Gaussian sign-flip symmetry, exact coordinatewise expectations (`integral_rtJointVec_eq_zero`),
   pairwise covariances (`abs_integral_mul_rtJointVec_le`), and higher-moment bounds
   (`abs_integral_prod_rtJointVec_le`) for `rtJointVec X = (X, H_N X)`.
3. A self-contained discrete Lévy maximal inequality (`levy_maximal_rtJointVec`) for the `t`-step
   Raz–Tal Gaussian random walk.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped BigOperators NNReal ENNReal

/-! ## Multilinear Derivatives and Random-Restriction Bound -/

/-- Multilinear partial derivative of `multilinearExt p` with respect to the coordinates in `S`:
`∂_S p̃(x) = ∑_{T ⊇ S} p̂(T) ∏_{i ∈ T \ S} x_i`. -/
@[expose]
noncomputable def multilinearDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ S ⊆ T),
    fourierCoeff p T * ∏ i ∈ T \ S, x i

theorem multilinearDeriv_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearDeriv p ∅ x = multilinearExt p x := by
  unfold multilinearDeriv
  rw [multilinearExt_eq_sum]
  simp

/-- Exact multilinear Taylor expansion `p̃(x + y) = ∑_S ∂_S p̃(x) · ∏_{i ∈ S} y_i`. -/
theorem multilinearExt_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (x y : ι → ℝ) :
    multilinearExt p (x + y) =
      ∑ S : Finset ι, multilinearDeriv p S x * ∏ i ∈ S, y i := by
  rw [multilinearExt_eq_sum]
  unfold multilinearDeriv
  have hprod : ∀ T : Finset ι,
      ∏ i ∈ T, (x + y) i =
        ∑ S ∈ T.powerset, (∏ i ∈ S, y i) * (∏ i ∈ T \ S, x i) := by
    intro T
    have hcomm : (∏ i ∈ T, (x + y) i) = ∏ i ∈ T, (y i + x i) :=
      Finset.prod_congr rfl fun i _ ↦ add_comm (x i) (y i)
    rw [hcomm, Finset.prod_add]
  simp_rw [hprod, Finset.mul_sum]
  have hpow : ∀ T : Finset ι,
      ∑ S ∈ T.powerset, fourierCoeff p T * ((∏ i ∈ S, y i) * ∏ i ∈ T \ S, x i) =
        ∑ S : Finset ι,
          if S ⊆ T then fourierCoeff p T * ((∏ i ∈ T \ S, x i) * ∏ i ∈ S, y i) else 0 := by
    intro T
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun S _ ↦ by ring
    ext S
    simp [Finset.mem_powerset]
  simp_rw [hpow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs <;> ring

private noncomputable def resWeight {ι : Type*} (x : ι → ℝ) (i : ι) : Option Bool → ℝ
  | none => 1 / 2
  | some false => (1 / 2 + x i) / 2
  | some true => (1 / 2 - x i) / 2

private lemma resWeight_nonneg {ι : Type*} {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1 / 2)
    (i : ι) (b : Option Bool) : 0 ≤ resWeight x i b := by
  have hxi := abs_le.mp (hx i)
  rcases b with _ | (_ | _) <;> simp only [resWeight] <;> linarith

private lemma sum_resWeight {ι : Type*} (x : ι → ℝ) (i : ι) :
    ∑ b : Option Bool, resWeight x i b = 1 := by
  have h : ∑ b : Option Bool, resWeight x i b =
      resWeight x i none + (resWeight x i (some false) + resWeight x i (some true)) := by
    simp [Fintype.sum_option, add_comm]
  rw [h]
  simp only [resWeight]
  ring

private lemma sum_resWeight_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ∑ ρ : ι → Option Bool, ∏ i : ι, resWeight x i (ρ i) = 1 := by
  rw [← Fintype.prod_sum (fun i b ↦ resWeight x i b)]
  simp_rw [sum_resWeight]
  simp

private lemma sum_resWeight_fourierCoeff_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (x : ι → ℝ) (S : Finset ι) :
    ∑ ρ : ι → Option Bool,
        (∏ i : ι, resWeight x i (ρ i)) * fourierCoeff (restrictFun p ρ) S =
      (1 / 2 : ℝ) ^ S.card * multilinearDeriv p S x := by
  have hcoeff : ∀ ρ : ι → Option Bool,
      fourierCoeff (restrictFun p ρ) S =
        ∑ U : Finset ι,
          if U ∩ Restriction.freeSet ρ = S then
            fourierCoeff p U * chi ℝ (U \ Restriction.freeSet ρ) (Restriction.fixedBits ρ)
          else 0 := by
    intro ρ
    have hfn : restrictFun p ρ =
        fun z ↦ p ((Restriction.freeSet ρ).piecewise z (Restriction.fixedBits ρ)) := by
      funext z
      simp [restrictFun_apply, Restriction.apply_eq_piecewise]
    rw [hfn, fourierCoeff_piecewise, Finset.sum_filter]
  simp_rw [hcoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ U : Finset ι,
      ∑ ρ : ι → Option Bool,
          (∏ i : ι, resWeight x i (ρ i)) *
            (if U ∩ Restriction.freeSet ρ = S then
              fourierCoeff p U * chi ℝ (U \ Restriction.freeSet ρ) (Restriction.fixedBits ρ)
            else 0) =
        if S ⊆ U then
          (1 / 2 : ℝ) ^ S.card * (fourierCoeff p U * ∏ i ∈ U \ S, x i)
        else 0 := by
    intro U
    by_cases hSU : S ⊆ U
    · simp only [hSU, ↓reduceIte]
      let fac : ι → Option Bool → ℝ := fun i b ↦
        if i ∈ S then
          if b = none then 1 else 0
        else if i ∈ U then
          match b with
          | none => 0
          | some c => signVal c
        else 1
      have hfactor : ∀ ρ : ι → Option Bool,
          (if U ∩ Restriction.freeSet ρ = S then
            chi ℝ (U \ Restriction.freeSet ρ) (Restriction.fixedBits ρ)
          else 0) = ∏ i : ι, fac i (ρ i) := by
        intro ρ
        by_cases hEq : U ∩ Restriction.freeSet ρ = S
        · simp only [hEq, ↓reduceIte]
          have hUs : U \ Restriction.freeSet ρ = U \ S := by
            ext i
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨hiU, hif⟩
              refine ⟨hiU, fun hiS ↦ hif ?_⟩
              rw [← hEq] at hiS
              exact (Finset.mem_inter.mp hiS).2
            · rintro ⟨hiU, hiS⟩
              refine ⟨hiU, fun hif ↦ hiS ?_⟩
              rw [← hEq]
              exact Finset.mem_inter.mpr ⟨hiU, hif⟩
          rw [hUs, chi_eq_prod_signVal]
          have hprod_eq : ∏ i : ι, fac i (ρ i) =
              ∏ i ∈ U \ S, signVal (Restriction.fixedBits ρ i) := by
            rw [← Finset.prod_subset (Finset.subset_univ (U \ S))]
            · refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
              have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
              have hnotfree : i ∉ Restriction.freeSet ρ := by
                intro hif
                apply hiS
                rw [← hEq]
                exact Finset.mem_inter.mpr ⟨hiU, hif⟩
              simp only [fac, hiS, ↓reduceIte, hiU]
              cases hρi : ρ i with
              | none =>
                exfalso
                apply hnotfree
                simp [Restriction.mem_freeSet_iff, hρi]
              | some c =>
                simp [Restriction.fixedBits_apply, hρi]
            · intro i _ hi
              by_cases hiS : i ∈ S
              · have hfree : i ∈ Restriction.freeSet ρ := by
                  rw [← hEq] at hiS
                  exact (Finset.mem_inter.mp hiS).2
                have hnone : ρ i = none := by simpa [Restriction.mem_freeSet_iff] using hfree
                simp [fac, hiS, hnone]
              · have hiU : i ∉ U := fun hU ↦ hi (Finset.mem_sdiff.mpr ⟨hU, hiS⟩)
                simp [fac, hiS, hiU]
          exact hprod_eq.symm
        · simp only [hEq, ↓reduceIte]
          symm
          have hex : ∃ i : ι, fac i (ρ i) = 0 := by
            by_contra hall
            push Not at hall
            apply hEq
            ext i
            simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hiU, hfree⟩
              by_contra hiS
              have hnone : ρ i = none := by simpa [Restriction.mem_freeSet_iff] using hfree
              have h0 : fac i (ρ i) = 0 := by simp [fac, hiS, hiU, hnone]
              exact hall i h0
            · intro hiS
              refine ⟨hSU hiS, ?_⟩
              have hne := hall i
              simp only [fac, hiS, ↓reduceIte] at hne
              by_cases hnone : ρ i = none
              · simpa [Restriction.mem_freeSet_iff] using hnone
              · simp [hnone] at hne
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
      have hrew : ∀ ρ : ι → Option Bool,
          (∏ i : ι, resWeight x i (ρ i)) *
              (if U ∩ Restriction.freeSet ρ = S then
                fourierCoeff p U * chi ℝ (U \ Restriction.freeSet ρ) (Restriction.fixedBits ρ)
              else 0) =
            fourierCoeff p U * ∏ i : ι, (resWeight x i (ρ i) * fac i (ρ i)) := by
        intro ρ
        rw [Finset.prod_mul_distrib, ← hfactor ρ]
        split_ifs <;> ring
      simp_rw [hrew]
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i b ↦ resWeight x i b * fac i b)]
      have hcoord : ∀ i : ι,
          ∑ b : Option Bool, resWeight x i b * fac i b =
            if i ∈ S then (1 / 2 : ℝ) else if i ∈ U then x i else 1 := by
        intro i
        have hsplit : ∑ b : Option Bool, resWeight x i b * fac i b =
            resWeight x i none * fac i none +
              (resWeight x i (some false) * fac i (some false) +
                resWeight x i (some true) * fac i (some true)) := by
          simp [Fintype.sum_option, add_comm]
        rw [hsplit]
        by_cases hiS : i ∈ S
        · simp [fac, hiS, resWeight]
        · by_cases hiU : i ∈ U
          · simp only [fac, hiS, hiU, ↓reduceIte, resWeight, signVal, Bool.false_eq_true]
            ring
          · simp only [fac, hiS, hiU, ↓reduceIte, mul_one, resWeight]
            ring
      simp_rw [hcoord]
      have hprod_split :
          (∏ i : ι, if i ∈ S then (1 / 2 : ℝ) else if i ∈ U then x i else 1) =
            (1 / 2 : ℝ) ^ S.card * ∏ i ∈ U \ S, x i := by
        have h1 : (∏ i : ι, if i ∈ S then (1 / 2 : ℝ) else if i ∈ U then x i else 1) =
            (∏ i ∈ S, (1 / 2 : ℝ)) *
              (∏ i ∈ Sᶜ, if i ∈ U then x i else 1) := by
          rw [← Finset.prod_mul_prod_compl S]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
          · refine Finset.prod_congr rfl fun i hi ↦ by
              have hnot : i ∉ S := Finset.mem_compl.mp hi
              simp [hnot]
        rw [h1, Finset.prod_const]
        congr 1
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, and_comm]
      rw [hprod_split]
      ring
    · simp only [hSU, ↓reduceIte]
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      have hne : U ∩ Restriction.freeSet ρ ≠ S := by
        intro hEq
        apply hSU
        rw [← hEq]
        exact Finset.inter_subset_left
      simp [hne]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  rfl

/-- Random-restriction derivative bound: if `|x_i| ≤ 1 / 2` for every coordinate `i`, and every
restriction `p_{|ρ}` has level-`k` Fourier growth at most `L`, then
`∑_{#S = k} |∂_S p̃(x)| ≤ 2^k · L`. -/
theorem sum_abs_multilinearDeriv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (k : ℕ) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1 / 2)
    {L : ℝ} (hL : ∀ ρ : Restriction ι, fourierGrowth k (restrictFun p ρ) ≤ L) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k),
      |multilinearDeriv p S x| ≤ (2 : ℝ) ^ k * L := by
  have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k),
      |multilinearDeriv p S x| ≤
        (2 : ℝ) ^ k * ∑ ρ : ι → Option Bool,
          (∏ i : ι, resWeight x i (ρ i)) * |fourierCoeff (restrictFun p ρ) S| := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_filter.mp hS).2
    have hident := sum_resWeight_fourierCoeff_restrict p x S
    rw [hcard] at hident
    have hderiv : multilinearDeriv p S x =
        (2 : ℝ) ^ k * ∑ ρ : ι → Option Bool,
          (∏ i : ι, resWeight x i (ρ i)) * fourierCoeff (restrictFun p ρ) S := by
      rw [hident, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hderiv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ resWeight_nonneg hx i (ρ i))]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k), |multilinearDeriv p S x|
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k),
          (2 : ℝ) ^ k * ∑ ρ : ι → Option Bool,
            (∏ i : ι, resWeight x i (ρ i)) * |fourierCoeff (restrictFun p ρ) S| :=
        Finset.sum_le_sum hstep
    _ = (2 : ℝ) ^ k * ∑ ρ : ι → Option Bool,
          (∏ i : ι, resWeight x i (ρ i)) * fourierGrowth k (restrictFun p ρ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [← Finset.mul_sum, fourierGrowth_eq_sum]
    _ ≤ (2 : ℝ) ^ k * ∑ ρ : ι → Option Bool, (∏ i : ι, resWeight x i (ρ i)) * L := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ ↦ ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hL ρ)
          (Finset.prod_nonneg fun i _ ↦ resWeight_nonneg hx i (ρ i))
    _ = (2 : ℝ) ^ k * L := by
        rw [← Finset.sum_mul, sum_resWeight_prod, one_mul]

/-- Uniform bound `|∂_S p̃(x)| ≤ ‖p̂‖₁` whenever `|x_i| ≤ 1` for all `i`. -/
theorem abs_multilinearDeriv_le_fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (S : Finset ι) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |multilinearDeriv p S x| ≤ fourierL1 p := by
  unfold multilinearDeriv
  rw [fourierL1_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ S ⊆ T),
        |fourierCoeff p T * ∏ i ∈ T \ S, x i|
      ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ S ⊆ T), |fourierCoeff p T| := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        calc |fourierCoeff p T| * ∏ i ∈ T \ S, |x i|
            ≤ |fourierCoeff p T| * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hx i)
          _ = |fourierCoeff p T| := mul_one _
    _ ≤ ∑ T : Finset ι, |fourierCoeff p T| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-! ## Gaussian Symmetry, Covariances, and Higher Moments of `rtJointVec` -/

/-- Linearity of `rtJointVec` under negation. -/
theorem rtJointVec_neg {n : ℕ} (X : BitString n → ℝ) :
    rtJointVec (-X) = -rtJointVec X := by
  funext bx
  simp only [rtJointVec_apply, Pi.neg_apply]
  cases h0 : bx 0
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, hadamardTransformReal_apply]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ by
      simp only [Pi.neg_apply]
      ring

/-- Linearity of `rtJointVec` under finite sums. -/
theorem rtJointVec_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → BitString n → ℝ) :
    rtJointVec (fun x ↦ ∑ a ∈ s, f a x) = fun bx ↦ ∑ a ∈ s, rtJointVec (f a) bx := by
  funext bx
  simp only [rtJointVec_apply]
  cases h0 : bx 0
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, hadamardTransformReal_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Negation preserves the centered isotropic Gaussian product measure `gaussianVec n v`. -/
theorem measurePreserving_neg_gaussianVec (n : ℕ) (v : ℝ≥0) :
    MeasurePreserving (fun X : BitString n → ℝ ↦ -X) (gaussianVec n v) (gaussianVec n v) := by
  refine ⟨measurable_neg, ?_⟩
  rw [gaussianVec_eq_pi]
  rw [show (fun X : BitString n → ℝ ↦ -X) = fun X x ↦ -(X x) from rfl]
  rw [Measure.pi_map_pi (f := fun _ (r : ℝ) ↦ -r) (fun _ ↦ measurable_neg.aemeasurable)]
  congr 1
  funext _
  simpa using gaussianReal_map_neg (μ := 0) (v := v)

/-- Coordinatewise expectation of `rtJointVec X` under `gaussianVec n v` is `0`. -/
theorem integral_rtJointVec_eq_zero (n : ℕ) (v : ℝ≥0) (bx : BitString (n + 1)) :
    ∫ X, rtJointVec X bx ∂gaussianVec n v = 0 := by
  have hlaw := hasLaw_rtJointVec_coord n v bx
  have h1 : ∫ X, rtJointVec X bx ∂gaussianVec n v = ∫ z, z ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := id) continuous_id.aestronglyMeasurable
  rw [h1, integral_id_gaussianReal]

/-- Pairwise coordinate covariance under `gaussianVec n v`. -/
theorem integral_eval_mul_eval_gaussianVec (n : ℕ) (v : ℝ≥0) (x y : BitString n) :
    ∫ X, X x * X y ∂gaussianVec n v = if x = y then (v : ℝ) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [gaussianVec_eq_pi]
    simpa [sq] using integral_sq_of_hasLaw_gaussianReal (hasLaw_eval_pi_gaussian v x)
  · simp only [hxy, ↓reduceIte]
    have hi : iIndepFun (fun (z : BitString n) (X : BitString n → ℝ) ↦ X z)
        (gaussianVec n v) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hind : IndepFun (fun X : BitString n → ℝ ↦ X x) (fun X : BitString n → ℝ ↦ X y)
        (gaussianVec n v) := hi.indepFun hxy
    have hmul := hind.integral_mul_eq_mul_integral
      (measurable_pi_apply x).aestronglyMeasurable
      (measurable_pi_apply y).aestronglyMeasurable
    have hx0 : ∫ X, X x ∂gaussianVec n v = 0 := by
      rw [gaussianVec_eq_pi]
      have h := (hasLaw_eval_pi_gaussian (ι := BitString n) v x).integral_comp (f := id)
        continuous_id.aestronglyMeasurable
      simpa using h
    simpa only [Pi.mul_apply, hx0, zero_mul] using hmul

private lemma integrable_eval_mul_eval_gaussianVec (n : ℕ) (v : ℝ≥0) (x y : BitString n) :
    Integrable (fun X : BitString n → ℝ ↦ X x * X y) (gaussianVec n v) := by
  have hdom : Integrable (fun X : BitString n → ℝ ↦ |X x| ^ 2 + |X y| ^ 2) (gaussianVec n v) :=
    (integrable_abs_pow_of_hasLaw_gaussianReal (hasLaw_eval_pi_gaussian v x) 2).add
      (integrable_abs_pow_of_hasLaw_gaussianReal (hasLaw_eval_pi_gaussian v y) 2)
  refine hdom.mono' ((continuous_apply x).mul (continuous_apply y)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|X x| - |X y|), abs_nonneg (X x), abs_nonneg (X y)]

private lemma dotSign_mul_dotSign {n : ℕ} (x y z : BitString n) :
    dotSign ℝ x z * dotSign ℝ y z = dotSign ℝ (fun i ↦ xor (x i) (y i)) z := by
  rw [dotSign_eq_neg_one_pow, dotSign_eq_neg_one_pow, dotSign_eq_neg_one_pow]
  rw [← pow_add]
  have hbit : ∀ a b c : Bool,
      ((a && c).toNat + (b && c).toNat) % 2 = (xor a b && c).toNat % 2 := by
    decide
  have hmod : (dotNat x z + dotNat y z) % 2 = dotNat (fun i ↦ xor (x i) (y i)) z % 2 := by
    rw [dotNat_eq_sum, dotNat_eq_sum, dotNat_eq_sum]
    rw [← Finset.sum_add_distrib]
    have hsum_mod : ∀ s : Finset (Fin n),
        (∑ i ∈ s, ((x i && z i).toNat + (y i && z i).toNat)) % 2 =
          (∑ i ∈ s, (xor (x i) (y i) && z i).toNat) % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih, hbit, ← Nat.add_mod]
    exact hsum_mod Finset.univ
  have hpow : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
    intro a b hab
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  exact hpow _ _ hmod

/-- Pairwise covariance bound for distinct coordinates of `rtJointVec X`:
`|∫ G(X)_i · G(X)_j ∂μ| ≤ v / √(2^n)` for `i ≠ j`. -/
theorem abs_integral_mul_rtJointVec_le (n : ℕ) (v : ℝ≥0)
    {bx₁ bx₂ : BitString (n + 1)} (hne : bx₁ ≠ bx₂) :
    |∫ X, rtJointVec X bx₁ * rtJointVec X bx₂ ∂gaussianVec n v| ≤
      (v : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
  let μ := gaussianVec n v
  have htail_ne : bx₁ 0 = bx₂ 0 → Fin.tail bx₁ ≠ Fin.tail bx₂ := by
    intro h0 htail
    apply hne
    funext i
    refine Fin.cases h0 (fun j ↦ ?_) i
    exact congrFun htail j
  have h_XH : ∀ x y : BitString n,
      ∫ X, X x * hadamardTransformReal X y ∂μ =
        (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * dotSign ℝ y x * (v : ℝ) := by
    intro x y
    have hrew : (fun X : BitString n → ℝ ↦ X x * hadamardTransformReal X y) =
        fun X ↦ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ z : BitString n, dotSign ℝ y z * (X x * X z) := by
      funext X
      rw [hadamardTransformReal_apply]
      rw [← mul_assoc, mul_comm (X x), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hrew, integral_const_mul,
      integral_finsetSum _ fun z _ ↦ (integrable_eval_mul_eval_gaussianVec n v x z).const_mul _]
    have hterm : ∀ z : BitString n,
        ∫ X, dotSign ℝ y z * (X x * X z) ∂gaussianVec n v =
          if x = z then dotSign ℝ y x * (v : ℝ) else 0 := by
      intro z
      rw [integral_const_mul, integral_eval_mul_eval_gaussianVec]
      split_ifs with hxz
      · subst hxz; rfl
      · simp
    change (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ∑ z : BitString n, ∫ X, dotSign ℝ y z * (X x * X z) ∂gaussianVec n v = _
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [rtJointVec_apply]
  cases h1 : bx₁ 0 <;> cases h2 : bx₂ 0
  · simp only [↓reduceIte]
    rw [integral_eval_mul_eval_gaussianVec, ite_eq_right_iff.mpr (fun h ↦ absurd h
      (htail_ne (h1.trans h2.symm))), abs_zero]
    positivity
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [h_XH]
    have hds : |dotSign ℝ (Fin.tail bx₂) (Fin.tail bx₁)| = 1 := by
      rw [dotSign_eq_neg_one_pow, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_mul, abs_mul, hds, mul_one, abs_of_nonneg (by positivity),
      abs_of_nonneg (NNReal.coe_nonneg v), div_eq_inv_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hcomm : (fun X : BitString n → ℝ ↦
        hadamardTransformReal X (Fin.tail bx₁) * X (Fin.tail bx₂)) =
        fun X ↦ X (Fin.tail bx₂) * hadamardTransformReal X (Fin.tail bx₁) := by
      funext X; ring
    rw [hcomm, h_XH]
    have hds : |dotSign ℝ (Fin.tail bx₁) (Fin.tail bx₂)| = 1 := by
      rw [dotSign_eq_neg_one_pow, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_mul, abs_mul, hds, mul_one, abs_of_nonneg (by positivity),
      abs_of_nonneg (NNReal.coe_nonneg v), div_eq_inv_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hrew : (fun X : BitString n → ℝ ↦
        hadamardTransformReal X (Fin.tail bx₁) * hadamardTransformReal X (Fin.tail bx₂)) =
        fun X ↦ ((2 : ℝ) ^ n)⁻¹ *
          ∑ z₁ : BitString n, ∑ z₂ : BitString n,
            (dotSign ℝ (Fin.tail bx₁) z₁ * dotSign ℝ (Fin.tail bx₂) z₂) * (X z₁ * X z₂) := by
      funext X
      rw [hadamardTransformReal_apply, hadamardTransformReal_apply]
      have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      rw [show (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (∑ y, dotSign ℝ (Fin.tail bx₁) y * X y) *
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (∑ y, dotSign ℝ (Fin.tail bx₂) y * X y)) =
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
            ((∑ y, dotSign ℝ (Fin.tail bx₁) y * X y) *
              (∑ y, dotSign ℝ (Fin.tail bx₂) y * X y)) by ring, hsq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ ↦ by ring
    rw [hrew, integral_const_mul, integral_finsetSum _ fun z₁ _ ↦
      integrable_finsetSum _ fun z₂ _ ↦
        (integrable_eval_mul_eval_gaussianVec n v z₁ z₂).const_mul _]
    have hinner : ∀ z₁ : BitString n,
        ∫ X, ∑ z₂ : BitString n,
          (dotSign ℝ (Fin.tail bx₁) z₁ * dotSign ℝ (Fin.tail bx₂) z₂) * (X z₁ * X z₂)
          ∂gaussianVec n v =
          (dotSign ℝ (Fin.tail bx₁) z₁ * dotSign ℝ (Fin.tail bx₂) z₁) * (v : ℝ) := by
      intro z₁
      rw [integral_finsetSum _ fun z₂ _ ↦
        (integrable_eval_mul_eval_gaussianVec n v z₁ z₂).const_mul _]
      have ht : ∀ z₂ : BitString n,
          ∫ X, (dotSign ℝ (Fin.tail bx₁) z₁ * dotSign ℝ (Fin.tail bx₂) z₂) * (X z₁ * X z₂)
            ∂gaussianVec n v =
            if z₁ = z₂ then
              (dotSign ℝ (Fin.tail bx₁) z₁ * dotSign ℝ (Fin.tail bx₂) z₁) * (v : ℝ)
            else 0 := by
        intro z₂
        rw [integral_const_mul, integral_eval_mul_eval_gaussianVec]
        split_ifs with hzz
        · subst hzz; rfl
        · simp
      simp_rw [ht]
      rw [Finset.sum_ite_eq Finset.univ z₁]
      simp only [Finset.mem_univ, ↓reduceIte]
    change |((2 : ℝ) ^ n)⁻¹ * ∑ z₁ : BitString n,
      ∫ X, ∑ z₂ : BitString n,
        (dotSign ℝ (Fin.tail bx₁) z₁ * dotSign ℝ (Fin.tail bx₂) z₂) * (X z₁ * X z₂)
        ∂gaussianVec n v| ≤ _
    simp_rw [hinner, ← Finset.sum_mul, dotSign_mul_dotSign]
    have hxor_ne : (fun i ↦ xor (Fin.tail bx₁ i) (Fin.tail bx₂ i)) ≠ zeroBits n := by
      intro hzero
      apply htail_ne (h1.trans h2.symm)
      funext i
      have hi := congrFun hzero i
      simp only [zeroBits_apply] at hi
      cases hbi : Fin.tail bx₁ i <;> cases hbj : Fin.tail bx₂ i <;> simp_all
    rw [sum_dotSign ℝ _, ite_eq_right_iff.mpr (fun h ↦ absurd h hxor_ne),
      zero_mul, mul_zero, abs_zero]
    positivity

private lemma abs_prod_le_sum_abs_pow {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (y : ι → ℝ) :
    |∏ i ∈ S, y i| ≤ ∑ i ∈ S, |y i| ^ S.card := by
  classical
  obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S (fun i ↦ |y i|) hS
  rw [Finset.abs_prod]
  calc ∏ i ∈ S, |y i|
      ≤ ∏ _i ∈ S, |y i₀| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ hmax i hi)
    _ = |y i₀| ^ S.card := Finset.prod_const _
    _ ≤ ∑ i ∈ S, |y i| ^ S.card :=
        Finset.single_le_sum (f := fun i ↦ |y i| ^ S.card) (fun _ _ ↦ by positivity) hi₀S

/-- Integrability of any product of coordinates of `rtJointVec X` under `gaussianVec n v`. -/
theorem integrable_prod_rtJointVec (n : ℕ) (v : ℝ≥0) (S : Finset (BitString (n + 1))) :
    Integrable (fun X : BitString n → ℝ ↦ ∏ bx ∈ S, rtJointVec X bx) (gaussianVec n v) := by
  by_cases hS : S.Nonempty
  · have hdom : Integrable (fun X : BitString n → ℝ ↦ ∑ bx ∈ S, |rtJointVec X bx| ^ S.card)
        (gaussianVec n v) :=
      integrable_finsetSum _ fun bx _ ↦
        integrable_abs_pow_of_hasLaw_gaussianReal (hasLaw_rtJointVec_coord n v bx) S.card
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun X ↦ ?_)
    · exact (continuous_finsetProd _ fun bx _ ↦
        (continuous_apply bx).comp continuous_rtJointVec).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_prod_le_sum_abs_pow S hS (rtJointVec X)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Higher-moment bound for any nonempty subset `S` of coordinates of `rtJointVec X`:
`|∫ ∏_{i ∈ S} G(X)_i ∂μ| ≤ #S · (√v)^{#S} · ∫ |z|^{#S} ∂N(0, 1)`. -/
theorem abs_integral_prod_rtJointVec_le (n : ℕ) (v : ℝ≥0)
    {S : Finset (BitString (n + 1))} (hS : S.Nonempty) :
    |∫ X, ∏ bx ∈ S, rtJointVec X bx ∂gaussianVec n v| ≤
      (S.card : ℝ) * (Real.sqrt (v : ℝ)) ^ S.card *
        ∫ z, |z| ^ S.card ∂gaussianReal 0 1 := by
  let μ := gaussianVec n v
  have hnorm : |∫ X, ∏ bx ∈ S, rtJointVec X bx ∂μ| ≤
      ∫ X, |∏ bx ∈ S, rtJointVec X bx| ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun X ↦ ∏ bx ∈ S, rtJointVec X bx)
    simpa only [Real.norm_eq_abs] using h
  calc |∫ X, ∏ bx ∈ S, rtJointVec X bx ∂μ|
      ≤ ∫ X, |∏ bx ∈ S, rtJointVec X bx| ∂μ := hnorm
    _ ≤ ∫ X, ∑ bx ∈ S, |rtJointVec X bx| ^ S.card ∂μ := by
        refine integral_mono (integrable_prod_rtJointVec n v S).abs
          (integrable_finsetSum _ fun bx _ ↦
            integrable_abs_pow_of_hasLaw_gaussianReal (hasLaw_rtJointVec_coord n v bx) S.card)
          fun X ↦ abs_prod_le_sum_abs_pow S hS (rtJointVec X)
    _ = ∑ bx ∈ S, ∫ X, |rtJointVec X bx| ^ S.card ∂μ :=
        integral_finsetSum _ fun bx _ ↦
          integrable_abs_pow_of_hasLaw_gaussianReal (hasLaw_rtJointVec_coord n v bx) S.card
    _ = ∑ _bx ∈ S, (Real.sqrt (v : ℝ)) ^ S.card * ∫ z, |z| ^ S.card ∂gaussianReal 0 1 := by
        refine Finset.sum_congr rfl fun bx _ ↦
          integral_abs_pow_of_hasLaw_gaussianReal (hasLaw_rtJointVec_coord n v bx) S.card
    _ = (S.card : ℝ) * (Real.sqrt (v : ℝ)) ^ S.card *
          ∫ z, |z| ^ S.card ∂gaussianReal 0 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ## Discrete Lévy Maximal Inequality -/

private def flipSign {n t : ℕ} (k : ℕ) (ω : Fin t → BitString n → ℝ) :
    Fin t → BitString n → ℝ :=
  fun j ↦ if k ≤ j.1 then -ω j else ω j

private lemma measurePreserving_flipSign (n t : ℕ) (v : ℝ≥0) (k : ℕ) :
    MeasurePreserving (flipSign (n := n) (t := t) k)
      (Measure.pi fun _ : Fin t ↦ gaussianVec n v)
      (Measure.pi fun _ : Fin t ↦ gaussianVec n v) := by
  have hm : ∀ j : Fin t,
      Measurable (fun X : BitString n → ℝ ↦ if k ≤ j.1 then -X else X) := fun j ↦ by
    split_ifs
    · exact measurable_neg
    · exact measurable_id
  refine ⟨Measurable.of_eval fun j ↦ (hm j).comp (measurable_pi_apply j), ?_⟩
  rw [show flipSign (n := n) (t := t) k =
      fun ω j ↦ (fun X ↦ if k ≤ j.1 then -X else X) (ω j) from rfl]
  rw [Measure.pi_map_pi (fun j ↦ (hm j).aemeasurable)]
  congr 1
  funext j
  split_ifs
  · exact (measurePreserving_neg_gaussianVec n v).map_eq
  · exact Measure.map_id

/-- `k`-th partial sum along coordinate `bx` of a `t`-step Raz–Tal Gaussian walk. -/
@[expose]
noncomputable def coordPartialSum {n t : ℕ} (bx : BitString (n + 1)) (k : ℕ)
    (ω : Fin t → BitString n → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < k), rtJointVec (ω j) bx

theorem continuous_coordPartialSum {n t : ℕ} (bx : BitString (n + 1)) (k : ℕ) :
    Continuous (coordPartialSum (n := n) (t := t) bx k) :=
  continuous_finsetSum _ fun j _ ↦
    ((continuous_apply bx).comp continuous_rtJointVec).comp (continuous_apply j)

private lemma hasLaw_coordPartialSum_full (n t : ℕ) (v : ℝ≥0) (bx : BitString (n + 1)) :
    HasLaw (coordPartialSum (n := n) (t := t) bx t)
      (gaussianReal 0 (t • v))
      (Measure.pi fun _ : Fin t ↦ gaussianVec n v) := by
  have hfun : coordPartialSum (n := n) (t := t) bx t =
      (fun X : BitString n → ℝ ↦ rtJointVec X bx) ∘
        (fun ω : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ j : Fin t, ω j x) := by
    funext ω
    simp only [coordPartialSum, Function.comp_apply]
    have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < t) = Finset.univ := by
      ext j; simp
    rw [hfilt, rtJointVec_sum]
  have hm_sum : Measurable (fun ω : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ j : Fin t, ω j x) :=
    Measurable.of_eval fun x ↦
      Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply x).comp (measurable_pi_apply j)
  have hm_coord : Measurable (fun X : BitString n → ℝ ↦ rtJointVec X bx) :=
    ((continuous_apply bx).comp continuous_rtJointVec).measurable
  rw [hfun]
  refine ⟨(hm_coord.comp hm_sum).aemeasurable, ?_⟩
  rw [← Measure.map_map hm_coord hm_sum, map_sum_gaussianVec]
  exact (hasLaw_rtJointVec_coord n (t • v) bx).map_eq

/-- One-sided discrete Lévy maximal inequality for a coordinate of the `t`-step Raz–Tal Gaussian
walk: `P(∃ k ≤ t, lam < S_k) ≤ 2 exp(-lam² / (2 t v))`. -/
private lemma levy_maximal_one_sided (n t : ℕ) (v : ℝ≥0) (bx : BitString (n + 1))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi fun _ : Fin t ↦ gaussianVec n v).real
        {ω | ∃ k ≤ t, lam < coordPartialSum bx k ω} ≤
      2 * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) := by
  let P := Measure.pi fun _ : Fin t ↦ gaussianVec n v
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  let hit : Fin t → Set (Fin t → BitString n → ℝ) := fun k ↦
    {ω | lam < coordPartialSum bx (k.1 + 1) ω ∧
      ∀ r : Fin (k.1 + 1), coordPartialSum bx r.1 ω ≤ lam}
  have hmeas_hit : ∀ k : Fin t, MeasurableSet (hit k) := fun k ↦ by
    have hhit_eq : hit k = {ω | lam < coordPartialSum bx (k.1 + 1) ω} ∩
        ⋂ (r : Fin (k.1 + 1)), {ω | coordPartialSum bx r.1 ω ≤ lam} := by
      ext ω; simp [hit]
    rw [hhit_eq]
    exact (measurableSet_lt measurable_const (continuous_coordPartialSum bx _).measurable).inter
      (MeasurableSet.iInter fun (r : Fin (k.1 + 1)) ↦
        measurableSet_le (continuous_coordPartialSum bx r.1).measurable measurable_const)
  have hmeas_end : MeasurableSet {ω : Fin t → BitString n → ℝ |
      lam < coordPartialSum bx t ω} :=
    measurableSet_lt measurable_const (continuous_coordPartialSum bx t).measurable
  have hunion : {ω : Fin t → BitString n → ℝ | ∃ k ≤ t, lam < coordPartialSum bx k ω} =
      ⋃ k : Fin t, hit k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hit]
    constructor
    · rintro ⟨m, hmt, hmlam⟩
      classical
      have hex : ∃ r, lam < coordPartialSum bx r ω := ⟨m, hmlam⟩
      let m₀ := Nat.find hex
      have hm₀ : lam < coordPartialSum bx m₀ ω := Nat.find_spec hex
      have hm₀_le : m₀ ≤ m := Nat.find_min' hex hmlam
      have hm₀_pos : 0 < m₀ := by
        by_contra h0
        have hm0 : m₀ = 0 := by omega
        rw [hm0] at hm₀
        have hsum0 : coordPartialSum bx 0 ω = 0 := by simp [coordPartialSum]
        linarith
      refine ⟨⟨m₀ - 1, by omega⟩, ?_, fun r ↦ ?_⟩
      · simpa [Nat.sub_add_cancel hm₀_pos] using hm₀
      · have hrlt : r.1 < m₀ := by
          have hr := r.isLt
          dsimp only at hr
          omega
        exact not_lt.mp (Nat.find_min hex hrlt)
    · rintro ⟨k, hk, _⟩
      exact ⟨k.1 + 1, k.isLt, hk⟩
  have hdisj : Pairwise (Function.onFun Disjoint hit) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := h2.2 ⟨k₁.1 + 1, by omega⟩
      linarith [h1.1]
    · have := h1.2 ⟨k₂.1 + 1, by omega⟩
      linarith [h2.1]
  have hhit_le : ∀ k : Fin t,
      P.real (hit k) ≤ 2 * P.real (hit k ∩ {ω | lam < coordPartialSum bx t ω}) := by
    intro k
    let φ := flipSign (n := n) (t := t) (k.1 + 1)
    have hmp : MeasurePreserving φ P P := measurePreserving_flipSign n t v (k.1 + 1)
    have hfix_prefix : ∀ (r : ℕ) (ω : Fin t → BitString n → ℝ), r ≤ k.1 + 1 →
        coordPartialSum bx r (φ ω) = coordPartialSum bx r ω := by
      intro r ω hr
      unfold coordPartialSum
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j.1 < r := (Finset.mem_filter.mp hj).2
      have hnotle : ¬ (k.1 + 1 ≤ j.1) := by omega
      simp [φ, flipSign, hnotle]
    have htail_neg : ∀ ω : Fin t → BitString n → ℝ,
        coordPartialSum bx t (φ ω) - coordPartialSum bx (k.1 + 1) (φ ω) =
          -(coordPartialSum bx t ω - coordPartialSum bx (k.1 + 1) ω) := by
      intro ω
      have hsplit : ∀ ω' : Fin t → BitString n → ℝ,
          coordPartialSum bx t ω' - coordPartialSum bx (k.1 + 1) ω' =
            ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ k.1 + 1 ≤ j.1),
              rtJointVec (ω' j) bx := by
        intro ω'
        unfold coordPartialSum
        have hfull : Finset.univ.filter (fun j : Fin t ↦ j.1 < t) = Finset.univ := by
          ext j; simp
        rw [hfull]
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin t ↦ j.1 < k.1 + 1) (fun j ↦ rtJointVec (ω' j) bx)).symm
        have hcompl : Finset.univ.filter (fun j : Fin t ↦ ¬ j.1 < k.1 + 1) =
            Finset.univ.filter (fun j : Fin t ↦ k.1 + 1 ≤ j.1) := by
          ext j; simp
        rw [hcompl] at hpart
        linarith
      rw [hsplit (φ ω), hsplit ω, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjge : k.1 + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
      simp [φ, flipSign, hjge, rtJointVec_neg]
    let E := hit k ∩ {ω | lam < coordPartialSum bx t ω}
    have hsub : hit k ⊆ E ∪ φ ⁻¹' E := by
      intro ω hω
      by_cases htail : 0 ≤ coordPartialSum bx t ω - coordPartialSum bx (k.1 + 1) ω
      · left
        refine ⟨hω, ?_⟩
        change lam < coordPartialSum bx t ω
        linarith [hω.1]
      · right
        refine ⟨⟨?_, fun r ↦ ?_⟩, ?_⟩
        · rw [hfix_prefix (k.1 + 1) ω le_rfl]
          exact hω.1
        · rw [hfix_prefix r.1 ω (by omega)]
          exact hω.2 r
        · change lam < coordPartialSum bx t (φ ω)
          have h1 := htail_neg ω
          have h2 := hfix_prefix (k.1 + 1) ω le_rfl
          linarith [hω.1]
    have hmeasE : MeasurableSet E := (hmeas_hit k).inter hmeas_end
    have hpre_eq : P.real (φ ⁻¹' E) = P.real E := by
      simp only [Measure.real, hmp.measure_preimage hmeasE.nullMeasurableSet]
    calc P.real (hit k)
        ≤ P.real (E ∪ φ ⁻¹' E) := measureReal_mono hsub
      _ ≤ P.real E + P.real (φ ⁻¹' E) := measureReal_union_le _ _
      _ = 2 * P.real E := by rw [hpre_eq]; ring
  have hsum_eq : P.real (⋃ k : Fin t, hit k) = ∑ k : Fin t, P.real (hit k) := by
    have hu : (⋃ k : Fin t, hit k) = ⋃ k ∈ (Finset.univ : Finset (Fin t)), hit k := by simp
    rw [hu]
    exact measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun k _ ↦ hmeas_hit k)
  have hsum_inter :
      ∑ k : Fin t, P.real (hit k ∩ {ω | lam < coordPartialSum bx t ω}) =
        P.real (⋃ k : Fin t, (hit k ∩ {ω | lam < coordPartialSum bx t ω})) := by
    have hu : (⋃ k : Fin t, (hit k ∩ {ω | lam < coordPartialSum bx t ω})) =
        ⋃ k ∈ (Finset.univ : Finset (Fin t)), (hit k ∩ {ω | lam < coordPartialSum bx t ω}) := by
      simp
    rw [hu]
    symm
    exact measureReal_biUnion_finset
      (fun i _ j _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun k _ ↦ (hmeas_hit k).inter hmeas_end)
  have htail_bound :
      P.real {ω | lam ≤ coordPartialSum bx t ω} ≤
        Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) := by
    have hsub := hasSubgaussianMGF_of_hasLaw_gaussianReal (hasLaw_coordPartialSum_full n t v bx)
    exact hsub.measure_ge_le hlam
  rw [hunion, hsum_eq]
  calc ∑ k : Fin t, P.real (hit k)
      ≤ ∑ k : Fin t, 2 * P.real (hit k ∩ {ω | lam < coordPartialSum bx t ω}) :=
        Finset.sum_le_sum fun k _ ↦ hhit_le k
    _ = 2 * ∑ k : Fin t, P.real (hit k ∩ {ω | lam < coordPartialSum bx t ω}) := by
        rw [← Finset.mul_sum]
    _ = 2 * P.real (⋃ k : Fin t, (hit k ∩ {ω | lam < coordPartialSum bx t ω})) := by
        rw [hsum_inter]
    _ ≤ 2 * P.real {ω | lam ≤ coordPartialSum bx t ω} := by
        refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)
        intro ω hω
        obtain ⟨k, _, hk⟩ := Set.mem_iUnion.mp hω
        exact le_of_lt (show lam < coordPartialSum bx t ω from hk)
    _ ≤ 2 * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) :=
        mul_le_mul_of_nonneg_left htail_bound (by norm_num)

/-- Two-sided discrete Lévy maximal inequality across all `2 · 2^n` coordinates of the `t`-step
Raz–Tal walk:
`P(∃ k ≤ t, ∃ bx, lam < |S_k(bx)|) ≤ 8 · 2^n · exp(-lam² / (2 t v))`. -/
theorem levy_maximal_rtJointVec (n t : ℕ) (v : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi fun _ : Fin t ↦ gaussianVec n v).real
        {ω | ∃ k ≤ t, ∃ bx : BitString (n + 1), lam < |coordPartialSum bx k ω|} ≤
      8 * (2 : ℝ) ^ n * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) := by
  let P := Measure.pi fun _ : Fin t ↦ gaussianVec n v
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  let E : BitString (n + 1) → Set (Fin t → BitString n → ℝ) := fun bx ↦
    {ω | ∃ k ≤ t, lam < |coordPartialSum bx k ω|}
  have hcov : {ω | ∃ k ≤ t, ∃ bx : BitString (n + 1), lam < |coordPartialSum bx k ω|} ⊆
      ⋃ bx ∈ (Finset.univ : Finset (BitString (n + 1))), E bx := by
    intro ω ⟨k, hk, bx, hbx⟩
    exact Set.mem_biUnion (Finset.mem_univ bx) ⟨k, hk, hbx⟩
  have hE_le : ∀ bx : BitString (n + 1),
      P.real (E bx) ≤ 4 * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) := by
    intro bx
    let Epos : Set (Fin t → BitString n → ℝ) := {ω | ∃ k ≤ t, lam < coordPartialSum bx k ω}
    let φ := flipSign (n := n) (t := t) 0
    have hmp : MeasurePreserving φ P P := measurePreserving_flipSign n t v 0
    have hneg_sum : ∀ k ω, coordPartialSum bx k (φ ω) = -coordPartialSum bx k ω := by
      intro k ω
      unfold coordPartialSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [φ, flipSign, rtJointVec_neg]
    have hsub : E bx ⊆ Epos ∪ φ ⁻¹' Epos := by
      intro ω ⟨k, hk, habs⟩
      rcases le_total 0 (coordPartialSum bx k ω) with h0 | h0
      · left; exact ⟨k, hk, by rwa [abs_of_nonneg h0] at habs⟩
      · right
        refine ⟨k, hk, ?_⟩
        rw [hneg_sum]
        rwa [abs_of_nonpos h0] at habs
    have hmeas_Epos : MeasurableSet Epos := by
      have heq : Epos = ⋃ k : Fin (t + 1), {ω | lam < coordPartialSum bx k.1 ω} := by
        ext ω; simp only [Epos, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩,
          fun ⟨k, h⟩ ↦ ⟨k.1, Nat.le_of_lt_succ k.isLt, h⟩⟩
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        measurableSet_lt measurable_const (continuous_coordPartialSum bx k.1).measurable
    have hpre_eq : P.real (φ ⁻¹' Epos) = P.real Epos := by
      simp only [Measure.real, hmp.measure_preimage hmeas_Epos.nullMeasurableSet]
    calc P.real (E bx)
        ≤ P.real (Epos ∪ φ ⁻¹' Epos) := measureReal_mono hsub
      _ ≤ P.real Epos + P.real (φ ⁻¹' Epos) := measureReal_union_le _ _
      _ = 2 * P.real Epos := by rw [hpre_eq]; ring
      _ ≤ 2 * (2 * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (levy_maximal_one_sided n t v bx hlam) (by norm_num)
      _ = 4 * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) := by ring
  calc P.real {ω | ∃ k ≤ t, ∃ bx : BitString (n + 1), lam < |coordPartialSum bx k ω|}
      ≤ P.real (⋃ bx ∈ (Finset.univ : Finset (BitString (n + 1))), E bx) :=
        measureReal_mono hcov (measure_ne_top P _)
    _ ≤ ∑ bx : BitString (n + 1), P.real (E bx) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _bx : BitString (n + 1), 4 * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) :=
        Finset.sum_le_sum fun bx _ ↦ hE_le bx
    _ = 8 * (2 : ℝ) ^ n * Real.exp (-lam ^ 2 / (2 * ((t • v : ℝ≥0) : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, pow_succ]
        push_cast
        ring

theorem coordPartialSum_apply {n t : ℕ} (bx : BitString (n + 1)) (k : ℕ)
    (ω : Fin t → BitString n → ℝ) :
    coordPartialSum bx k ω =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < k), rtJointVec (ω j) bx := rfl

end Papers.arxiv_2604_15248
