module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04444.RademacherNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Lower Bound for Classical Rademacher Norm Estimation

Proves an unconditional `Ω(α⁻² log(1 / α))` nonadaptive query lower bound for classical Rademacher
norm estimation, refuting the literal `M = O(1 / α²)` claim (without polylogarithmic factors) in
Theorem `thm:rademacher-norm` (L990 of `arXiv:2601.04444`) and justifying the sharp `Õ(1 / α²)`
repair proved in `RademacherNorm.lean`.

## Main results
- `rademacherNorm_query_lower_bound`: every nonadaptive Rademacher query scheme estimating
  `√(E_{k ← [N]}[v_k²])` within additive error `α ∈ (0, 1/16)` with probability at least `2 / 3`
  on all `v ∈ [-1, 1]^N` (for `N ≥ ⌈1000 / α²⌉`) requires at least
  `(⌊log₂(1 / (3 α))⌋ + 1) / (250 α²)` queries.
- `rademacherNorm_literal_O_inv_sq_false`: public disproof of the literal `M = O(1 / α²)` statement
  under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

section Divergences

/-- Squared Hellinger distance `H²(P, Q) = 1 - ∑ x, √(P(x) Q(x))` on a finite type. -/
noncomputable def hellingerSq {α : Type*} [Fintype α] (P Q : PMF α) : ℝ :=
  1 - ∑ x : α, Real.sqrt ((P x).toReal * (Q x).toReal)

/-- Total variation distance `d_TV(P, Q) = (1 / 2) ∑ x, |P(x) - Q(x)|` on a finite type. -/
noncomputable def tvDist {α : Type*} [Fintype α] (P Q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |(P x).toReal - (Q x).toReal|

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ x : α, (P x).toReal = 1 := by
  have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal P Set.univ
  have huniv : P.toOuterMeasure Set.univ = 1 := by
    have h2 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal P Set.univ
    simpa using h2
  rw [huniv, ENNReal.toReal_one] at h1
  simpa using h1.symm

theorem hellingerSq_nonneg {α : Type*} [Fintype α] (P Q : PMF α) :
    0 ≤ hellingerSq P Q := by
  unfold hellingerSq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x ↦ Real.sqrt (P x).toReal) (fun x ↦ Real.sqrt (Q x).toReal)
  have h1 : ∑ x : α, Real.sqrt (P x).toReal ^ 2 = 1 := by
    simpa [Real.sq_sqrt ENNReal.toReal_nonneg] using pmf_sum_toReal_eq_one P
  have h2 : ∑ x : α, Real.sqrt (Q x).toReal ^ 2 = 1 := by
    simpa [Real.sq_sqrt ENNReal.toReal_nonneg] using pmf_sum_toReal_eq_one Q
  have h_mul : ∑ x : α, Real.sqrt (P x).toReal * Real.sqrt (Q x).toReal =
      ∑ x : α, Real.sqrt ((P x).toReal * (Q x).toReal) :=
    Finset.sum_congr rfl (fun x _ ↦ (Real.sqrt_mul ENNReal.toReal_nonneg _).symm)
  rw [h1, h2, h_mul, mul_one] at hcs
  have hnn : 0 ≤ ∑ x : α, Real.sqrt ((P x).toReal * (Q x).toReal) :=
    Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (1 - ∑ x : α, Real.sqrt ((P x).toReal * (Q x).toReal))]

theorem hellingerSq_le_one {α : Type*} [Fintype α] (P Q : PMF α) :
    hellingerSq P Q ≤ 1 := by
  unfold hellingerSq
  have hnn : 0 ≤ ∑ x : α, Real.sqrt ((P x).toReal * (Q x).toReal) :=
    Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  linarith

theorem abs_toOuterMeasure_sub_le_tvDist {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α) :
    |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤ tvDist P Q := by
  classical
  have hsumP := pmf_sum_toReal_eq_one P
  have hsumQ := pmf_sum_toReal_eq_one Q
  have hE_P := Cslib.Probability.PMF.toOuterMeasure_apply_toReal P E
  have hE_Q := Cslib.Probability.PMF.toOuterMeasure_apply_toReal Q E
  have h1 : |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤
      ∑ x : α, if x ∈ E then |(P x).toReal - (Q x).toReal| else 0 := by
    rw [hE_P, hE_Q, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    split_ifs <;> simp
  have h2 : |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤
      ∑ x : α, if x ∉ E then |(P x).toReal - (Q x).toReal| else 0 := by
    have hcompl : (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal =
        -((∑ x : α, if x ∉ E then (P x).toReal else 0) -
          (∑ x : α, if x ∉ E then (Q x).toReal else 0)) := by
      have hsplitP : ∑ x : α, (P x).toReal =
          (∑ x : α, if x ∈ E then (P x).toReal else 0) +
          (∑ x : α, if x ∉ E then (P x).toReal else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx])
      have hsplitQ : ∑ x : α, (Q x).toReal =
          (∑ x : α, if x ∈ E then (Q x).toReal else 0) +
          (∑ x : α, if x ∉ E then (Q x).toReal else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx])
      rw [hE_P, hE_Q]; linarith
    rw [hcompl, abs_neg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    split_ifs <;> simp
  have hadd : (∑ x : α, if x ∈ E then |(P x).toReal - (Q x).toReal| else 0) +
      (∑ x : α, if x ∉ E then |(P x).toReal - (Q x).toReal| else 0) =
      ∑ x : α, |(P x).toReal - (Q x).toReal| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx])
  unfold tvDist
  linarith

theorem tvDist_sq_le_two_mul_hellingerSq {α : Type*} [Fintype α] (P Q : PMF α) :
    tvDist P Q ^ 2 ≤ 2 * hellingerSq P Q := by
  have h_fac : ∑ x : α, |(P x).toReal - (Q x).toReal| =
      ∑ x : α, |Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal| *
        (Real.sqrt (P x).toReal + Real.sqrt (Q x).toReal) := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have hdiff : (P x).toReal - (Q x).toReal =
        (Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal) *
          (Real.sqrt (P x).toReal + Real.sqrt (Q x).toReal) := by
      have hp := Real.sq_sqrt (ENNReal.toReal_nonneg (a := P x))
      have hq := Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q x))
      nlinarith
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x ↦ |Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal|)
    (fun x ↦ Real.sqrt (P x).toReal + Real.sqrt (Q x).toReal)
  have hsum_diff :
      ∑ x : α, |Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal| ^ 2 = 2 * hellingerSq P Q := by
    have h1 : ∑ x : α, |Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal| ^ 2 =
        ∑ x : α, ((P x).toReal + (Q x).toReal - 2 * Real.sqrt ((P x).toReal * (Q x).toReal)) := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [sq_abs, sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sqrt_mul ENNReal.toReal_nonneg]
      ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one P, pmf_sum_toReal_eq_one Q]
    unfold hellingerSq
    ring
  have hsum_add :
      ∑ x : α, (Real.sqrt (P x).toReal + Real.sqrt (Q x).toReal) ^ 2 ≤ 4 := by
    have h1 : ∑ x : α, (Real.sqrt (P x).toReal + Real.sqrt (Q x).toReal) ^ 2 =
        ∑ x : α, ((P x).toReal + (Q x).toReal + 2 * Real.sqrt ((P x).toReal * (Q x).toReal)) := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [add_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sqrt_mul ENNReal.toReal_nonneg]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one P, pmf_sum_toReal_eq_one Q]
    have hH := hellingerSq_nonneg P Q
    unfold hellingerSq at hH
    linarith
  rw [hsum_diff] at hcs
  have h4 : (∑ x : α, |Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal| *
      (Real.sqrt (P x).toReal + Real.sqrt (Q x).toReal)) ^ 2 ≤ 8 * hellingerSq P Q := by
    have hH := hellingerSq_nonneg P Q
    nlinarith
  unfold tvDist
  rw [h_fac]
  nlinarith

/-- Product subadditivity of squared Hellinger distance:
`H²(∏ Pᵢ, ∏ Qᵢ) ≤ ∑ H²(Pᵢ, Qᵢ)`. -/
theorem hellingerSq_pi_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (P Q : ∀ i, PMF (α i)) :
    hellingerSq (Cslib.Probability.PMF.pi P) (Cslib.Probability.PMF.pi Q) ≤
      ∑ i : ι, hellingerSq (P i) (Q i) := by
  have hprod :
      1 - hellingerSq (Cslib.Probability.PMF.pi P) (Cslib.Probability.PMF.pi Q) =
        ∏ i : ι, (1 - hellingerSq (P i) (Q i)) := by
    unfold hellingerSq
    simp only [sub_sub_cancel]
    have h_each : ∀ x : ∀ i, α i,
        Real.sqrt ((Cslib.Probability.PMF.pi P x).toReal *
          (Cslib.Probability.PMF.pi Q x).toReal) =
        ∏ i : ι, Real.sqrt ((P i (x i)).toReal * (Q i (x i)).toReal) := by
      intro x
      rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
      have h_sqrt_prod : ∀ (s : Finset ι) (f : ι → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
            ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      exact h_sqrt_prod Finset.univ _ (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg)
    simp_rw [h_each]
    exact (Fintype.prod_sum (fun i a ↦ Real.sqrt ((P i a).toReal * (Q i a).toReal))).symm
  have h_one_sub_prod : ∀ (s : Finset ι) (a : ι → ℝ),
      (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) → 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
    intro s a ha
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hxs := ha x (Finset.mem_insert_self x s)
      have h_ih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      have h_prod_nn : 0 ≤ ∏ i ∈ s, (1 - a i) :=
        Finset.prod_nonneg (fun i hi ↦ by linarith [(ha i (Finset.mem_insert_of_mem hi)).2])
      have h_prod_le : ∏ i ∈ s, (1 - a i) ≤ 1 := by
        have h_gen : ∀ (t : Finset ι), (∀ i ∈ t, 0 ≤ a i ∧ a i ≤ 1) →
            ∏ i ∈ t, (1 - a i) ≤ 1 := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp
          | insert y u hy ihu =>
            rw [Finset.prod_insert hy]
            have hy' := ht y (Finset.mem_insert_self y u)
            have hu' := ihu (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
            have hunn : 0 ≤ ∏ i ∈ u, (1 - a i) :=
              Finset.prod_nonneg (fun i hi ↦ by linarith [(ht i (Finset.mem_insert_of_mem hi)).2])
            nlinarith
        exact h_gen s (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      nlinarith
  have h := h_one_sub_prod Finset.univ (fun i ↦ hellingerSq (P i) (Q i))
    (fun i _ ↦ ⟨hellingerSq_nonneg (P i) (Q i), hellingerSq_le_one (P i) (Q i)⟩)
  linarith

/-- Convex mixture `(1 - p) P + p Q` of two `PMF`s on a finite type. -/
noncomputable def mixPMF {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : PMF α) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((1 - p) * (P x).toReal + p * (Q x).toReal)) (by
    have hnn : ∀ x : α, 0 ≤ (1 - p) * (P x).toReal + p * (Q x).toReal :=
      fun x ↦ add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        (mul_nonneg hp0 ENNReal.toReal_nonneg)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one P, pmf_sum_toReal_eq_one Q]
    have h1 : (1 - p) * 1 + p * 1 = 1 := by ring
    rw [h1, ENNReal.ofReal_one])

theorem mixPMF_apply_toReal {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : PMF α) (x : α) :
    (mixPMF hp0 hp1 P Q x).toReal = (1 - p) * (P x).toReal + p * (Q x).toReal := by
  unfold mixPMF
  simp only [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    (mul_nonneg hp0 ENNReal.toReal_nonneg))

/-- Mixture convexity of squared Hellinger distance: `H²(P, (1-p)P + pQ) ≤ p * H²(P, Q)`. -/
theorem hellingerSq_mix_le {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : PMF α) :
    hellingerSq P (mixPMF hp0 hp1 P Q) ≤ p * hellingerSq P Q := by
  unfold hellingerSq
  have h_pt : ∀ x : α,
      (1 - p) * (P x).toReal + p * Real.sqrt ((P x).toReal * (Q x).toReal) ≤
        Real.sqrt ((P x).toReal * (mixPMF hp0 hp1 P Q x).toReal) := by
    intro x
    rw [mixPMF_apply_toReal]
    have hconc : (1 - p) * Real.sqrt (P x).toReal + p * Real.sqrt (Q x).toReal ≤
        Real.sqrt ((1 - p) * (P x).toReal + p * (Q x).toReal) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hp_sq := Real.sq_sqrt (ENNReal.toReal_nonneg (a := P x))
      have hq_sq := Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q x))
      have hdiff : ((1 - p) * (P x).toReal + p * (Q x).toReal) -
          ((1 - p) * Real.sqrt (P x).toReal + p * Real.sqrt (Q x).toReal) ^ 2 =
          p * (1 - p) * (Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal) ^ 2 := by
        nlinarith
      have hnn : 0 ≤ p * (1 - p) * (Real.sqrt (P x).toReal - Real.sqrt (Q x).toReal) ^ 2 :=
        mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hconc (Real.sqrt_nonneg (P x).toReal)
    rw [← Real.sqrt_mul ENNReal.toReal_nonneg] at hmul
    have hlhs : Real.sqrt (P x).toReal *
        ((1 - p) * Real.sqrt (P x).toReal + p * Real.sqrt (Q x).toReal) =
        (1 - p) * (P x).toReal + p * Real.sqrt ((P x).toReal * (Q x).toReal) := by
      rw [mul_add, mul_left_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg,
        mul_left_comm, ← Real.sqrt_mul ENNReal.toReal_nonneg]
    linarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ h_pt x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pmf_sum_toReal_eq_one P] at hsum
  linarith

/-- Chi-square upper bound on squared Hellinger distance:
`2 * H²(P, Q) ≤ (∑ x, Q(x)² / P(x)) - 1` when `P` has full support. -/
theorem two_mul_hellingerSq_le_chiSq {α : Type*} [Fintype α] (P Q : PMF α)
    (hP : ∀ x : α, 0 < (P x).toReal) :
    2 * hellingerSq P Q ≤ (∑ x : α, (Q x).toReal ^ 2 / (P x).toReal) - 1 := by
  have h_pt : ∀ x : α,
      (Real.sqrt (Q x).toReal - Real.sqrt (P x).toReal) ^ 2 ≤
        ((Q x).toReal - (P x).toReal) ^ 2 / (P x).toReal := by
    intro x
    have hPx := hP x
    have h_id : (Q x).toReal - (P x).toReal =
        (Real.sqrt (Q x).toReal - Real.sqrt (P x).toReal) *
          (Real.sqrt (Q x).toReal + Real.sqrt (P x).toReal) := by
      have hp := Real.sq_sqrt (ENNReal.toReal_nonneg (a := P x))
      have hq := Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q x))
      nlinarith
    rw [h_id, mul_pow, le_div_iff₀ hPx]
    have hge : (P x).toReal ≤ (Real.sqrt (Q x).toReal + Real.sqrt (P x).toReal) ^ 2 := by
      have hp := Real.sq_sqrt (ENNReal.toReal_nonneg (a := P x))
      nlinarith [Real.sqrt_nonneg (Q x).toReal, Real.sqrt_nonneg (P x).toReal]
    exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ h_pt x)
  have hlhs : ∑ x : α, (Real.sqrt (Q x).toReal - Real.sqrt (P x).toReal) ^ 2 =
      2 * hellingerSq P Q := by
    have h1 : ∑ x : α, (Real.sqrt (Q x).toReal - Real.sqrt (P x).toReal) ^ 2 =
        ∑ x : α, ((Q x).toReal + (P x).toReal - 2 * Real.sqrt ((P x).toReal * (Q x).toReal)) := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sqrt_mul ENNReal.toReal_nonneg]
      ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one P, pmf_sum_toReal_eq_one Q]
    unfold hellingerSq; ring
  have hrhs : ∑ x : α, ((Q x).toReal - (P x).toReal) ^ 2 / (P x).toReal =
      (∑ x : α, (Q x).toReal ^ 2 / (P x).toReal) - 1 := by
    have h1 : ∀ x : α, ((Q x).toReal - (P x).toReal) ^ 2 / (P x).toReal =
        (Q x).toReal ^ 2 / (P x).toReal - 2 * (Q x).toReal + (P x).toReal := by
      intro x
      have hPx := (hP x).ne'
      field_simp [hPx]
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one P, pmf_sum_toReal_eq_one Q]
    ring
  rw [hlhs, hrhs] at hsum
  exact hsum

end Divergences

section SingleCoordinateBound

/-- Uniform distribution on `Fin m → Bool` (i.e. `m` i.i.d. Rademacher(`0`) draws). -/
noncomputable def unifBoolVec (m : ℕ) : PMF (Fin m → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin m ↦ rademacherPMF 0)

/-- Equal mixture of `m` i.i.d. Rademacher(`+η`) and `m` i.i.d. Rademacher(`-η`) draws. -/
noncomputable def radSignMix (m : ℕ) (η : ℝ) : PMF (Fin m → Bool) :=
  mixPMF (p := 1 / 2) (by norm_num) (by norm_num)
    (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ rademacherPMF η))
    (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ rademacherPMF (-η)))

private lemma rademacherPMF_apply_signReal {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (b : Bool) :
    (rademacherPMF μ b).toReal = (1 + μ * signReal b) / 2 := by
  cases b with
  | false => rw [rademacherPMF_apply_false_toReal hμ, signReal_false]; ring
  | true => rw [rademacherPMF_apply_true_toReal hμ, signReal_true]; ring

private lemma unifBoolVec_apply_toReal (m : ℕ) (x : Fin m → Bool) :
    (unifBoolVec m x).toReal = (2 : ℝ)⁻¹ ^ m := by
  unfold unifBoolVec
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h_each : ∀ i : Fin m, (rademacherPMF 0 (x i)).toReal = (2 : ℝ)⁻¹ := by
    intro i; rw [rademacherPMF_apply_signReal h0]; ring
  simp [h_each]

/-- Exact chi-square divergence between `radSignMix m η` and `unifBoolVec m`. -/
theorem chiSq_radSignMix_eq (m : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (∑ x : Fin m → Bool, (radSignMix m η x).toReal ^ 2 / (unifBoolVec m x).toReal) - 1 =
      ((1 + η ^ 2) ^ m + (1 - η ^ 2) ^ m) / 2 - 1 := by
  have hη_mem : η ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hη1⟩
  have hneg_mem : (-η) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_pt : ∀ x : Fin m → Bool,
      (radSignMix m η x).toReal ^ 2 / (unifBoolVec m x).toReal =
        (1 / 4 : ℝ) *
          ((∏ i : Fin m, (1 + η * signReal (x i)) ^ 2 / 2) +
           (∏ i : Fin m, (1 - η * signReal (x i)) ^ 2 / 2) +
           2 * (∏ i : Fin m, (1 - η ^ 2) / 2)) := by
    intro x
    unfold radSignMix
    rw [mixPMF_apply_toReal, unifBoolVec_apply_toReal,
      Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod]
    simp_rw [rademacherPMF_apply_signReal hη_mem, rademacherPMF_apply_signReal hneg_mem]
    set A : ℝ := ∏ i : Fin m, (1 + η * signReal (x i))
    set B : ℝ := ∏ i : Fin m, (1 - η * signReal (x i))
    have hA : ∏ i : Fin m, (1 + η * signReal (x i)) / 2 = A * (2 : ℝ)⁻¹ ^ m := by
      simp_rw [div_eq_mul_inv]; rw [Finset.prod_mul_distrib]; simp [A]
    have hB : ∏ i : Fin m, (1 + -η * signReal (x i)) / 2 = B * (2 : ℝ)⁻¹ ^ m := by
      have h_eq : ∀ i : Fin m, (1 + -η * signReal (x i)) / 2 = (1 - η * signReal (x i)) * 2⁻¹ :=
        fun i ↦ by ring
      simp_rw [h_eq]; rw [Finset.prod_mul_distrib]; simp [B]
    have hA2 : ∏ i : Fin m, (1 + η * signReal (x i)) ^ 2 / 2 = A ^ 2 * (2 : ℝ)⁻¹ ^ m := by
      simp_rw [div_eq_mul_inv]; rw [Finset.prod_mul_distrib, Finset.prod_pow]; simp [A]
    have hB2 : ∏ i : Fin m, (1 - η * signReal (x i)) ^ 2 / 2 = B ^ 2 * (2 : ℝ)⁻¹ ^ m := by
      simp_rw [div_eq_mul_inv]; rw [Finset.prod_mul_distrib, Finset.prod_pow]; simp [B]
    have hAB : ∏ i : Fin m, (1 - η ^ 2) / 2 = A * B * (2 : ℝ)⁻¹ ^ m := by
      have h_each : ∀ i : Fin m,
          (1 + η * signReal (x i)) * (1 - η * signReal (x i)) = 1 - η ^ 2 := by
        intro i
        have hs : signReal (x i) ^ 2 = 1 := by cases x i <;> simp
        linear_combination -η ^ 2 * hs
      have hmul : A * B = ∏ i : Fin m, (1 - η ^ 2) := by
        dsimp only [A, B]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ ↦ h_each i)
      rw [hmul]
      simp_rw [div_eq_mul_inv]; rw [Finset.prod_mul_distrib]; simp
    rw [hA, hB, hA2, hB2, hAB]
    have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
    field_simp [h2pos.ne']
    ring
  simp_rw [h_pt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ x : Fin m → Bool, ∏ i : Fin m, (1 + η * signReal (x i)) ^ 2 / 2 =
      (1 + η ^ 2) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ (1 + η * signReal b) ^ 2 / 2)]
    simp
    ring
  have hsum2 : ∑ x : Fin m → Bool, ∏ i : Fin m, (1 - η * signReal (x i)) ^ 2 / 2 =
      (1 + η ^ 2) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ (1 - η * signReal b) ^ 2 / 2)]
    simp
    ring
  have hsum3 : ∑ x : Fin m → Bool, ∏ _i : Fin m, (1 - η ^ 2) / 2 = (1 - η ^ 2) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (_ : Bool) ↦ (1 - η ^ 2) / 2)]
    simp
    ring
  rw [hsum1, hsum2, hsum3]
  ring

/-- Squared Hellinger bound for a single coordinate queried `m` times:
`H²(Unif, RadSignMix(m, η)) ≤ min 1 (m² η⁴)`. -/
theorem hellingerSq_radSignMix_le (m : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    hellingerSq (unifBoolVec m) (radSignMix m η) ≤ min 1 ((m : ℝ) ^ 2 * η ^ 4) := by
  refine le_min (hellingerSq_le_one _ _) ?_
  by_cases hbig : 1 ≤ (m : ℝ) * η ^ 2
  · have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * η ^ 4 := by
      have : (1 : ℝ) ^ 2 ≤ ((m : ℝ) * η ^ 2) ^ 2 := pow_le_pow_left₀ zero_le_one hbig 2
      nlinarith
    exact (hellingerSq_le_one _ _).trans h1
  push Not at hbig
  set z : ℝ := η ^ 2
  have hz0 : 0 ≤ z := sq_nonneg η
  have hz1 : z ≤ 1 := by nlinarith
  set t : ℝ := (m : ℝ) * z
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := hbig.le
  have hP_pos : ∀ x : Fin m → Bool, 0 < (unifBoolVec m x).toReal := by
    intro x; rw [unifBoolVec_apply_toReal]; positivity
  have h_chi := two_mul_hellingerSq_le_chiSq (unifBoolVec m) (radSignMix m η) hP_pos
  rw [chiSq_radSignMix_eq m hη0 hη1] at h_chi
  have h_plus : (1 + z) ^ m ≤ Real.exp t := by
    calc (1 + z) ^ m ≤ (Real.exp z) ^ m := by
          gcongr
          rw [add_comm]
          exact Real.add_one_le_exp z
      _ = Real.exp ((m : ℝ) * z) := (Real.exp_nat_mul z m).symm
  have h_minus : (1 - z) ^ m ≤ Real.exp (-t) := by
    calc (1 - z) ^ m ≤ (Real.exp (-z)) ^ m := by
          refine pow_le_pow_left₀ (by linarith) ?_ m
          have := Real.add_one_le_exp (-z)
          linarith
      _ = Real.exp ((m : ℝ) * (-z)) := (Real.exp_nat_mul (-z) m).symm
      _ = Real.exp (-t) := by congr 1; dsimp only [t]; ring
  have h_exp_quad : ∀ y : ℝ, |y| ≤ 1 → Real.exp y ≤ 1 + y + y ^ 2 := by
    intro y hy
    have hb := Real.exp_bound (x := y) (n := 2) hy (by norm_num)
    have hsum2 : ∑ k ∈ Finset.range 2, y ^ k / (k.factorial : ℝ) = 1 + y := by
      simp [Finset.sum_range_succ]
    rw [hsum2] at hb
    have hle := (abs_le.mp hb).2
    have hfac : |y| ^ 2 * (((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ))) ≤ y ^ 2 := by
      rw [sq_abs]
      have : (((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ))) = 3 / 4 := by norm_num
      rw [this]
      nlinarith [sq_nonneg y]
    linarith
  have he1 : Real.exp t ≤ 1 + t + t ^ 2 := h_exp_quad t (by rw [abs_of_nonneg ht0]; exact ht1)
  have he2 : Real.exp (-t) ≤ 1 + (-t) + (-t) ^ 2 :=
    h_exp_quad (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1)
  have ht2_eq : t ^ 2 = (m : ℝ) ^ 2 * η ^ 4 := by dsimp only [t, z]; ring
  rw [neg_sq] at he2
  dsimp only [z] at h_plus h_minus
  linarith [hellingerSq_nonneg (unifBoolVec m) (radSignMix m η)]

/-- Geometric sum bound across scales `j = 0, ..., J`:
`∑_{j=0}^J 5 α² * 4^j * min(1, m² * (2^{-j})⁴) ≤ 14 α² m`. -/
theorem sum_geom_min_le (J m : ℕ) {α : ℝ} (hα0 : 0 < α) :
    ∑ j ∈ Finset.range (J + 1),
      5 * α ^ 2 * (4 : ℝ) ^ j * min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤
      14 * α ^ 2 * (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      min_eq_right zero_le_one, mul_zero, Finset.sum_const_zero, le_refl]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set k₀ : ℕ := Nat.log 4 m
  have hk0_le : (4 : ℝ) ^ k₀ ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 4 hm
  have hk0_lt : (m : ℝ) < (4 : ℝ) ^ (k₀ + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) m
  have h_inv_pow : ∀ j : ℕ, ((2 : ℝ)⁻¹ ^ j) ^ 4 = ((4 : ℝ) ^ j)⁻¹ ^ 2 := by
    intro j
    rw [← pow_mul, inv_pow, inv_pow ((4 : ℝ) ^ j) 2, ← pow_mul]
    have h4 : (4 : ℝ) ^ (j * 2) = (2 : ℝ) ^ (j * 4) := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
      congr 1; ring
    rw [h4]
  have h_split :
      ∑ j ∈ Finset.range (J + 1),
        5 * α ^ 2 * (4 : ℝ) ^ j * min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤
      5 * α ^ 2 *
        ((∑ j ∈ Finset.range (k₀ + 1), (4 : ℝ) ^ j) +
         (∑ d ∈ Finset.range (J + 1), (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + d))) := by
    have h_le_ind : ∀ j ∈ Finset.range (J + 1),
        5 * α ^ 2 * (4 : ℝ) ^ j * min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤
        5 * α ^ 2 *
          ((if j ≤ k₀ then (4 : ℝ) ^ j else 0) +
           (if k₀ + 1 ≤ j then (m : ℝ) ^ 2 / (4 : ℝ) ^ j else 0)) := by
      intro j _
      by_cases hj : j ≤ k₀
      · have hnot : ¬ k₀ + 1 ≤ j := by omega
        simp only [hj, ↓reduceIte, hnot, add_zero]
        have hmin : min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤ 1 := min_le_left _ _
        have h1 : 5 * α ^ 2 * (4 : ℝ) ^ j * min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤
            5 * α ^ 2 * (4 : ℝ) ^ j * 1 :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
        linarith
      · have hge : k₀ + 1 ≤ j := by omega
        simp only [hj, ↓reduceIte, hge, zero_add]
        have hmin : min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤
            (m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4 := min_le_right _ _
        have h1 : 5 * α ^ 2 * (4 : ℝ) ^ j * min 1 ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤
            5 * α ^ 2 * (4 : ℝ) ^ j * ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
        have h2 : (4 : ℝ) ^ j * ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) =
            (m : ℝ) ^ 2 / (4 : ℝ) ^ j := by
          rw [h_inv_pow]
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
          field_simp [h4pos.ne']
        have h3 : 5 * α ^ 2 * (4 : ℝ) ^ j * ((m : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 4) =
            5 * α ^ 2 * ((m : ℝ) ^ 2 / (4 : ℝ) ^ j) := by
          rw [mul_assoc, h2]
        linarith
    have hsum1 := Finset.sum_le_sum h_le_ind
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
    refine hsum1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · have hsub : (Finset.range (J + 1)).filter (· ≤ k₀) ⊆ Finset.range (k₀ + 1) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    · rw [← Finset.sum_filter]
      have h_inj : ∀ j ∈ (Finset.range (J + 1)).filter (fun j ↦ k₀ + 1 ≤ j),
          j - (k₀ + 1) ∈ Finset.range (J + 1) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_range.mpr (by omega)
      have h_eq :
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j ↦ k₀ + 1 ≤ j), (m : ℝ) ^ 2 / (4 : ℝ) ^ j =
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j ↦ k₀ + 1 ≤ j),
            (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + (j - (k₀ + 1))) := by
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        rw [Finset.mem_filter] at hj
        congr 2; omega
      rw [h_eq]
      rw [← Finset.sum_image (f := fun d ↦ (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + d))
        (g := fun j ↦ j - (k₀ + 1)) (by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at hab
          omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr h_inj) (fun _ _ _ ↦ by positivity)
  have h_geom1 : ∑ j ∈ Finset.range (k₀ + 1), (4 : ℝ) ^ j ≤ (4 / 3 : ℝ) * (m : ℝ) := by
    have hsum : (4 - 1 : ℝ) * ∑ j ∈ Finset.range (k₀ + 1), (4 : ℝ) ^ j =
        (4 : ℝ) ^ (k₀ + 1) - 1 := by
      have := geom_sum_mul (4 : ℝ) (k₀ + 1)
      linarith
    have hpow : (4 : ℝ) ^ (k₀ + 1) = 4 * (4 : ℝ) ^ k₀ := by rw [pow_succ]; ring
    linarith
  have h_geom2 :
      ∑ d ∈ Finset.range (J + 1), (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + d) ≤
        (4 / 3 : ℝ) * (m : ℝ) := by
    have h_each : ∀ d : ℕ, (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + d) ≤
        (m : ℝ) * ((4 : ℝ)⁻¹) ^ d := by
      intro d
      rw [pow_add, inv_pow, ← div_eq_mul_inv]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k₀ + 1) := by positivity
      have h4d : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
      rw [div_le_div_iff₀ (mul_pos h4pos h4d) h4d]
      have hmd : 0 < (m : ℝ) * (4 : ℝ) ^ d := by positivity
      nlinarith [hk0_lt]
    have h1 : ∑ d ∈ Finset.range (J + 1), (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + d) ≤
        (m : ℝ) * ∑ d ∈ Finset.range (J + 1), ((4 : ℝ)⁻¹) ^ d := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ ↦ h_each d)
    have h2 : ∑ d ∈ Finset.range (J + 1), ((4 : ℝ)⁻¹) ^ d ≤ 4 / 3 := by
      have hsum := geom_sum_mul ((4 : ℝ)⁻¹) (J + 1)
      have hnn : 0 ≤ ((4 : ℝ)⁻¹) ^ (J + 1) := by positivity
      linarith
    have h3 : (m : ℝ) * ∑ d ∈ Finset.range (J + 1), ((4 : ℝ)⁻¹) ^ d ≤ (m : ℝ) * (4 / 3) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
    linarith
  have hcomb :
      5 * α ^ 2 * ((∑ j ∈ Finset.range (k₀ + 1), (4 : ℝ) ^ j) +
        (∑ d ∈ Finset.range (J + 1), (m : ℝ) ^ 2 / (4 : ℝ) ^ (k₀ + 1 + d))) ≤
      14 * α ^ 2 * (m : ℝ) := by
    nlinarith [sq_nonneg α, (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
  exact h_split.trans hcomb

end SingleCoordinateBound

section LowerBoundProof

/-- Three-valued coordinate prior at scale `j`: `0` with probability `1 - p`, `+η` with probability
`p / 2`, `-η` with probability `p / 2`. -/
noncomputable def singleCoordPrior {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun c : Fin 3 ↦
    match c with
    | ⟨0, _⟩ => ENNReal.ofReal (1 - p)
    | ⟨1, _⟩ => ENNReal.ofReal (p / 2)
    | ⟨2, _⟩ => ENNReal.ofReal (p / 2)) (by
    rw [Fin.sum_univ_three]
    dsimp only
    rw [← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    have h1 : (1 - p) + p / 2 + p / 2 = 1 := by ring
    rw [h1, ENNReal.ofReal_one])

/-- Coordinate value associated with `Fin 3`: `0 ↦ 0`, `1 ↦ +η`, `2 ↦ -η`. -/
def coordVal (η : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => η
  | ⟨2, _⟩ => -η

theorem coordVal_mem_Icc {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : Fin 3) :
    coordVal η c ∈ Set.Icc (-1 : ℝ) 1 := by
  fin_cases c <;> simp [coordVal] <;> constructor <;> linarith

/-- Chebyshev concentration of `rmsNorm²` under the i.i.d. scale-`j` prior:
When `p_j = 5 α² 4^j ≤ 1`, `η = 2^{-j}`, and `N ≥ 1000 / α²`,
`Pr[rmsNorm v ≤ 2.1 α] ≤ 1 / 50`. -/
private lemma prior_rmsNorm_small_prob {N : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hN_ge : 4000 / α ^ 2 ≤ (N : ℝ)) {j : ℕ}
    (hp1 : 5 * α ^ 2 * (4 : ℝ) ^ j ≤ 1) :
    let p := 5 * α ^ 2 * (4 : ℝ) ^ j
    let η := (2 : ℝ)⁻¹ ^ j
    let π := Cslib.Probability.PMF.pi
      (fun _ : Fin N ↦ singleCoordPrior (p := p) (by positivity) hp1)
    (π.toOuterMeasure {c | rmsNorm (fun k ↦ coordVal η (c k)) ≤ (21 / 10 : ℝ) * α}).toReal ≤
      1 / 50 := by
  intro p η π
  have hp0 : 0 ≤ p := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < 4000 / α ^ 2 := by positivity
    linarith
  have hη2 : η ^ 2 = ((4 : ℝ) ^ j)⁻¹ := by
    dsimp only [η]
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
    rw [one_div, inv_pow]
  have hp_η2 : p * η ^ 2 = 5 * α ^ 2 := by
    dsimp only [p]
    rw [hη2]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    field_simp [h4pos.ne']
  -- Indicator `I k = 1` iff `c k ≠ 0`, i.e., `coordVal η (c k)^2 = η^2`.
  let ind : Fin 3 → ℝ := fun c ↦ if c = 0 then 0 else 1
  have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
  have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
  have h_e1 : ∑ c : Fin 3, (singleCoordPrior hp0 hp1 c).toReal * ind c = p := by
    rw [Fin.sum_univ_three]
    simp only [singleCoordPrior, PMF.ofFintype_apply, ind, h1ne0, h2ne0, ↓reduceIte,
      mul_zero, zero_add, mul_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have h_e2 : ∑ c : Fin 3, (singleCoordPrior hp0 hp1 c).toReal * (ind c - p) ^ 2 = p * (1 - p) := by
    rw [Fin.sum_univ_three]
    simp only [singleCoordPrior, PMF.ofFintype_apply, ind, h1ne0, h2ne0, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
    ring
  have h_e0 : ∑ c : Fin 3, (singleCoordPrior hp0 hp1 c).toReal * (ind c - p) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [singleCoordPrior, PMF.ofFintype_apply, ind, h1ne0, h2ne0, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
    ring
  -- Compute variance of `S = ∑ k, (ind (c k) - p)` under `π`:
  have h_var : ∑ c : Fin N → Fin 3, (π c).toReal * (∑ k : Fin N, (ind (c k) - p)) ^ 2 =
      (N : ℝ) * p * (1 - p) := by
    have h_expand : ∀ c : Fin N → Fin 3,
        (∑ k : Fin N, (ind (c k) - p)) ^ 2 =
          ∑ k : Fin N, ∑ l : Fin N, (ind (c k) - p) * (ind (c l) - p) := by
      intro c; rw [sq, Finset.sum_mul_sum]
    simp_rw [h_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_inner : ∀ k : Fin N,
        ∑ c : Fin N → Fin 3, ∑ l : Fin N,
          (π c).toReal * ((ind (c k) - p) * (ind (c l) - p)) =
        p * (1 - p) := by
      intro k
      rw [Finset.sum_comm]
      have h_pair : ∀ l : Fin N,
          ∑ c : Fin N → Fin 3, (π c).toReal * ((ind (c k) - p) * (ind (c l) - p)) =
          if k = l then p * (1 - p) else 0 := by
        intro l
        by_cases hkl : k = l
        · subst hkl
          simp only [↓reduceIte, ← sq]
          have h1 := Cslib.Probability.PMF.sum_pi_mul_eval
            (fun _ : Fin N ↦ singleCoordPrior hp0 hp1) k (fun a ↦ (ind a - p) ^ 2)
          exact h1.trans h_e2
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkl h))]
          let g : Fin N → Fin 3 → ℝ := fun i a ↦
            if i = k then (ind a - p) else if i = l then (ind a - p) else 1
          have h_prod : ∀ c : Fin N → Fin 3,
              (π c).toReal * ((ind (c k) - p) * (ind (c l) - p)) =
                ∏ i : Fin N, (singleCoordPrior hp0 hp1 (c i)).toReal * g i (c i) := by
            intro c
            rw [Finset.prod_mul_distrib]
            have hπ : (π c).toReal = ∏ i : Fin N, (singleCoordPrior hp0 hp1 (c i)).toReal := by
              dsimp only [π]
              rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            rw [hπ]
            congr 1
            have hg : ∏ i : Fin N, g i (c i) = (ind (c k) - p) * (ind (c l) - p) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
              have hl_mem : l ∈ Finset.univ.erase k :=
                Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩
              rw [← Finset.mul_prod_erase _ _ hl_mem]
              have hrest : ∏ i ∈ (Finset.univ.erase k).erase l, g i (c i) = 1 :=
                Finset.prod_eq_one (fun i hi ↦ by
                  have h1 : i ≠ l := (Finset.mem_erase.mp hi).1
                  have h2 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  simp [g, h1, h2])
              simp [g, Ne.symm hkl, hrest]
            exact hg.symm
          simp_rw [h_prod]
          rw [← Fintype.prod_sum (fun i a ↦ (singleCoordPrior hp0 hp1 a).toReal * g i a)]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, h_e0])
      simp_rw [h_pair]
      simp
    simp_rw [h_inner]
    simp [mul_assoc]
  -- Markov on `(∑ (ind (c k) - p))²`
  have h_markov :
      (π.toOuterMeasure {c | rmsNorm (fun k ↦ coordVal η (c k)) ≤ (21 / 10 : ℝ) * α}).toReal *
        ((1 / 20 : ℝ) * (N : ℝ) * p) ^ 2 ≤ (N : ℝ) * p * (1 - p) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul, ← h_var]
    refine Finset.sum_le_sum (fun c _ ↦ ?_)
    split_ifs with hc
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simp only [Set.mem_ofPred_eq] at hc
      have hsq : rmsNorm (fun k ↦ coordVal η (c k)) ^ 2 ≤ ((21 / 10 : ℝ) * α) ^ 2 :=
        pow_le_pow_left₀ (rmsNorm_nonneg _) hc 2
      rw [rmsNorm_sq] at hsq
      have h_val_sq : ∀ k : Fin N, coordVal η (c k) ^ 2 = η ^ 2 * ind (c k) := by
        intro k
        generalize hck : c k = a
        fin_cases a <;> simp [coordVal, ind]
      simp_rw [h_val_sq, ← Finset.mul_sum] at hsq
      have h_sum_ind : ∑ k : Fin N, ind (c k) ≤ (19 / 20 : ℝ) * (N : ℝ) * p := by
        have hη2_pos : 0 < η ^ 2 := by rw [hη2]; positivity
        have h1 : (1 / (N : ℝ)) * (η ^ 2 * ∑ k : Fin N, ind (c k)) ≤ (441 / 100 : ℝ) * α ^ 2 := by
          nlinarith
        have h2 : η ^ 2 * ∑ k : Fin N, ind (c k) ≤ (N : ℝ) * ((441 / 100 : ℝ) * α ^ 2) := by
          have := (mul_le_mul_iff_right₀ hN_pos).mpr h1
          have hcancel : (1 / (N : ℝ)) * (η ^ 2 * ∑ k : Fin N, ind (c k)) * (N : ℝ) =
              η ^ 2 * ∑ k : Fin N, ind (c k) := by field_simp [hN_pos.ne']
          linarith
        have h3 : (441 / 100 : ℝ) * α ^ 2 ≤ (19 / 20 : ℝ) * (p * η ^ 2) := by
          rw [hp_η2]; nlinarith [sq_nonneg α]
        have h4 : η ^ 2 * ∑ k : Fin N, ind (c k) ≤ η ^ 2 * ((19 / 20 : ℝ) * (N : ℝ) * p) := by
          nlinarith
        exact le_of_mul_le_mul_left h4 hη2_pos
      have h_dev : (1 / 20 : ℝ) * (N : ℝ) * p ≤ -(∑ k : Fin N, (ind (c k) - p)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        linarith
      have hsq_dev : ((1 / 20 : ℝ) * (N : ℝ) * p) ^ 2 ≤ (-(∑ k : Fin N, (ind (c k) - p))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h_dev 2
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have h_denom_pos : 0 < ((1 / 20 : ℝ) * (N : ℝ) * p) ^ 2 := by
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    positivity
  have h1 : (π.toOuterMeasure {c | rmsNorm (fun k ↦ coordVal η (c k)) ≤ (21 / 10 : ℝ) * α}).toReal ≤
      ((N : ℝ) * p * (1 - p)) / ((1 / 20 : ℝ) * (N : ℝ) * p) ^ 2 :=
    (le_div_iff₀ h_denom_pos).mpr h_markov
  have h2 : ((N : ℝ) * p * (1 - p)) / ((1 / 20 : ℝ) * (N : ℝ) * p) ^ 2 ≤ 1 / 50 := by
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    rw [div_le_iff₀ h_denom_pos]
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hNp : (20000 : ℝ) ≤ (N : ℝ) * p := by
      have hN1 : 4000 ≤ (N : ℝ) * α ^ 2 := (div_le_iff₀ (sq_pos_of_pos hα0)).mp hN_ge
      dsimp only [p]
      nlinarith [mul_nonneg hN_pos.le (sq_nonneg α)]
    nlinarith [mul_pos hN_pos hp_pos]
  exact h1.trans h2

/-- Information-theoretic query lower bound for classical Rademacher norm estimation:
Any nonadaptive Rademacher query scheme on `N ≥ ⌈4000 / α²⌉` coordinates achieving additive error
`α ∈ (0, 1/16)` with success probability at least `2 / 3` on all `v ∈ [-1, 1]^N` requires at least
`(⌊log₂(1 / (3 α))⌋ + 1) / (320 α²)` queries (`Ω(α⁻² log(1 / α))`). -/
theorem rademacherNorm_query_lower_bound {N M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα16 : α < 1 / 16)
    (hN_ge : 4000 / α ^ 2 ≤ (N : ℝ)) (S : NonadaptiveRademacherScheme N M)
    (hS : S.ApproximatesNorm α (2 / 3)) :
    ((Nat.floor (Real.log (1 / (3 * α)) / Real.log 2) + 1 : ℕ) : ℝ) / (320 * α ^ 2) ≤ (M : ℝ) := by
  classical
  set J : ℕ := Nat.floor (Real.log (1 / (3 * α)) / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3α_gt1 : (1 : ℝ) < 1 / (3 * α) := by
    rw [one_lt_div (by positivity)]; linarith
  have h2J_le : (2 : ℝ) ^ J ≤ 1 / (3 * α) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ J),
      ← Real.exp_log (by positivity : (0 : ℝ) < 1 / (3 * α))]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog2_pos).mp (Nat.floor_le (by
      exact div_nonneg (Real.log_nonneg h3α_gt1.le) hlog2_pos.le))
  -- For each scale `j ≤ J`, define the prior `π_j` on `Fin N → Fin 3` and induced outcome `PMF`
  -- `P_j`.
  have hp_le1 : ∀ j ≤ J, 5 * α ^ 2 * (4 : ℝ) ^ j ≤ 1 := by
    intro j hj
    have h2j : (2 : ℝ) ^ j ≤ 1 / (3 * α) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans h2J_le
    have h4j : (4 : ℝ) ^ j ≤ 1 / (9 * α ^ 2) := by
      have hsq := pow_le_pow_left₀ (by positivity) h2j 2
      have h4eq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      have hrhs : (1 / (3 * α)) ^ 2 = 1 / (9 * α ^ 2) := by field_simp [hα0.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h4j (by positivity : 0 ≤ 5 * α ^ 2)
    have hsimp : 5 * α ^ 2 * (1 / (9 * α ^ 2)) = 5 / 9 := by field_simp [hα0.ne']
    linarith
  set P0 : PMF ((S.Seed × (Fin M → Fin N)) × (Fin M → Bool)) := S.outcomeDist (fun _ ↦ 0)
  -- For each `j ≤ J`, bound `H²(P0, P_j)` from BELOW by `0.045` and from ABOVE by the per-query
  -- sum.
  have h_lb_and_ub : ∀ j (hj : j ≤ J),
      (45 / 1000 : ℝ) ≤
        ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
          ∑ k : Fin N, 5 * α ^ 2 * (4 : ℝ) ^ j *
            min 1 (((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) ^ 2 *
              ((2 : ℝ)⁻¹ ^ j) ^ 4) := by
    intro j hj
    set p : ℝ := 5 * α ^ 2 * (4 : ℝ) ^ j
    set η : ℝ := (2 : ℝ)⁻¹ ^ j
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := hp_le1 j hj
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set π : PMF (Fin N → Fin 3) :=
      Cslib.Probability.PMF.pi (fun _ : Fin N ↦ singleCoordPrior hp0 hp1)
    set Pj : PMF ((S.Seed × (Fin M → Fin N)) × (Fin M → Bool)) :=
      π.bind fun c ↦ S.outcomeDist (fun k ↦ coordVal η (c k))
    -- 1. Lower bound `H²(P0, Pj) ≥ 45 / 1000` via TV distance on event `E = {est ≤ α}`.
    set E : Set ((S.Seed × (Fin M → Fin N)) × (Fin M → Bool)) :=
      {x | S.estimate x.1.1 x.1.2 x.2 ≤ α}
    have hP0_E : (2 / 3 : ℝ) ≤ (P0.toOuterMeasure E).toReal := by
      have hfail0 := hS (fun _ ↦ 0) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      have hrms0 : rmsNorm (fun _ : Fin N ↦ (0 : ℝ)) = 0 := by
        have hsq0 : rmsNorm (fun _ : Fin N ↦ (0 : ℝ)) ^ 2 = 0 := by rw [rmsNorm_sq]; simp
        nlinarith [rmsNorm_nonneg (fun _ : Fin N ↦ (0 : ℝ))]
      have hcompl : Eᶜ ⊆ {x | α < |S.estimate x.1.1 x.1.2 x.2 -
        rmsNorm (fun _ : Fin N ↦ (0 : ℝ))|} := by
        intro x hx
        simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_le, hrms0, sub_zero] at hx ⊢
        exact hx.trans_le (le_abs_self _)
      have h1 := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top P0 _)
        (toOuterMeasure_ne_top P0 _)).mpr (P0.toOuterMeasure.mono hcompl)
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P0 E
      rw [NonadaptiveRademacherScheme.failureProb_eq_toReal] at hfail0
      linarith
    have hPj_E : (Pj.toOuterMeasure E).toReal ≤ 36 / 100 := by
      -- Expand `(Pj.toOuterMeasure E).toReal = ∑ c, (π c).toReal * ((S.outcomeDist
      -- v_c).toOuterMeasure E).toReal`
      have h_bind_ev : (Pj.toOuterMeasure E).toReal =
          ∑ c : Fin N → Fin 3, (π c).toReal *
            ((S.outcomeDist (fun k ↦ coordVal η (c k))).toOuterMeasure E).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ ↦ ?_)
        by_cases hx : x ∈ E
        · simp only [hx, ↓reduceIte]
          dsimp only [Pj]
          rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
            (fun c _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
          refine Finset.sum_congr rfl (fun c _ ↦ by rw [ENNReal.toReal_mul])
        · simp [hx]
      rw [h_bind_ev]
      have h_each_c : ∀ c : Fin N → Fin 3,
          (π c).toReal * ((S.outcomeDist (fun k ↦ coordVal η (c k))).toOuterMeasure E).toReal ≤
          (π c).toReal * (1 / 3 : ℝ) +
            if rmsNorm (fun k ↦ coordVal η (c k)) ≤ (21 / 10 : ℝ) * α then (π c).toReal else 0 := by
        intro c
        by_cases hsm : rmsNorm (fun k ↦ coordVal η (c k)) ≤ (21 / 10 : ℝ) * α
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsm))]
          have hle1 : ((S.outcomeDist (fun k ↦ coordVal η (c k))).toOuterMeasure E).toReal ≤ 1 :=
            ((ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
              (toOuterMeasure_le_one _ _)).trans (by simp)
          nlinarith [ENNReal.toReal_nonneg (a := π c)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsm h)), add_zero]
          push Not at hsm
          have hsub : E ⊆ {x | α < |S.estimate x.1.1 x.1.2 x.2 -
              rmsNorm (fun k ↦ coordVal η (c k))|} := by
            intro x hx
            simp only [E, Set.mem_ofPred_eq] at hx ⊢
            have h1 : α < rmsNorm (fun k ↦ coordVal η (c k)) - S.estimate x.1.1 x.1.2 x.2 := by
              linarith
            exact h1.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
          set pc := S.outcomeDist (fun k ↦ coordVal η (c k))
          have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top pc _)
            (toOuterMeasure_ne_top pc _)).mpr (pc.toOuterMeasure.mono hsub)
          have hfail := hS (fun k ↦ coordVal η (c k)) (fun k ↦ coordVal_mem_Icc hη0 hη1 (c k))
          rw [NonadaptiveRademacherScheme.failureProb_eq_toReal] at hfail
          exact mul_le_mul_of_nonneg_left (hmono.trans (by linarith)) ENNReal.toReal_nonneg
      have hsum_le := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) ↦ h_each_c c)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one π, one_mul] at hsum_le
      have hsm_prob : (∑ c : Fin N → Fin 3,
          if rmsNorm (fun k ↦ coordVal η (c k)) ≤ (21 / 10 : ℝ) * α then (π c).toReal else 0) ≤
          1 / 50 := by
        have h1 := prior_rmsNorm_small_prob hα0 hN_ge hp1
        dsimp only at h1
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at h1
        exact h1
      linarith
    have hH_lb : (45 / 1000 : ℝ) ≤ hellingerSq P0 Pj := by
      have htv1 := abs_toOuterMeasure_sub_le_tvDist P0 Pj E
      have htv2 : (3 / 10 : ℝ) ≤ tvDist P0 Pj := by
        have := le_trans (le_abs_self _) htv1
        linarith
      have hsq := tvDist_sq_le_two_mul_hellingerSq P0 Pj
      nlinarith
    -- 2. Upper bound `H²(P0, Pj)` by averaging over `sq ~ S.queryDist` and factoring by coordinate
    -- `k`.
    have hPj_eq : Pj = S.queryDist.bind fun sq ↦
        (π.bind fun c ↦ Cslib.Probability.PMF.pi (fun i : Fin M ↦
          rademacherPMF (coordVal η (c (sq.2 i))))).map (sq, ·) := by
      dsimp only [Pj]
      simp_rw [NonadaptiveRademacherScheme.outcomeDist_eq_bind]
      rw [PMF.bind_comm]
      congr 1; funext sq
      rw [PMF.map_bind]
    have hH_avg : hellingerSq P0 Pj =
        ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
          hellingerSq
            (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0))
            (π.bind fun c ↦ Cslib.Probability.PMF.pi
              (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) := by
      unfold hellingerSq
      have h1 : (1 : ℝ) - ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
          (1 - ∑ y : Fin M → Bool, Real.sqrt
            ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
             ((π.bind fun c ↦ Cslib.Probability.PMF.pi
               (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal)) =
          1 - ∑ sq, (S.queryDist sq).toReal +
            ∑ sq, (S.queryDist sq).toReal * ∑ y : Fin M → Bool, Real.sqrt
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
               ((π.bind fun c ↦ Cslib.Probability.PMF.pi
                 (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal) := by
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib]
        ring
      have hbind_pair_apply : ∀ (K : S.Seed × (Fin M → Fin N) → PMF (Fin M → Bool))
          (sq : S.Seed × (Fin M → Fin N)) (y : Fin M → Bool),
          (S.queryDist.bind fun sq' ↦ (K sq').map (sq', ·)) (sq, y) =
            S.queryDist sq * K sq y := by
        intro K sq y
        rw [PMF.bind_apply, tsum_fintype]
        have h_in : ∀ sq' : S.Seed × (Fin M → Fin N),
            S.queryDist sq' * ((K sq').map (sq', ·)) (sq, y) =
            if sq = sq' then S.queryDist sq * K sq y else 0 := by
          intro sq'
          rw [PMF.map_apply, tsum_fintype]
          by_cases h : sq = sq'
          · subst h; simp
          · rw [ite_eq_right_iff.mpr (fun hh ↦ False.elim (h hh))]
            rw [Finset.sum_eq_zero (fun y' _ ↦ by
              have : (sq, y) ≠ (sq', y') := fun heq ↦ h (congrArg Prod.fst heq)
              simp [this]), mul_zero]
        simp_rw [h_in]; simp
      have hsum_eq :
          ∑ p_xy : (S.Seed × (Fin M → Fin N)) × (Fin M → Bool),
            Real.sqrt ((P0 p_xy).toReal * (Pj p_xy).toReal) =
          ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
            ∑ y : Fin M → Bool, Real.sqrt
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
               ((π.bind fun c ↦ Cslib.Probability.PMF.pi
                 (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun sq _ ↦ ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ ↦ ?_)
        have h0 : (P0 (sq, y)).toReal = (S.queryDist sq).toReal *
            (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal := by
          dsimp only [P0]
          rw [NonadaptiveRademacherScheme.outcomeDist_eq_bind, hbind_pair_apply, ENNReal.toReal_mul]
        have hj' : (Pj (sq, y)).toReal = (S.queryDist sq).toReal *
            ((π.bind fun c ↦ Cslib.Probability.PMF.pi
              (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal := by
          rw [hPj_eq, hbind_pair_apply, ENNReal.toReal_mul]
        rw [h0, hj']
        have hre : (S.queryDist sq).toReal *
              (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
              ((S.queryDist sq).toReal *
              ((π.bind fun c ↦ Cslib.Probability.PMF.pi
                (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal) =
            (S.queryDist sq).toReal ^ 2 *
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
              ((π.bind fun c ↦ Cslib.Probability.PMF.pi
                (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal) := by ring
        rw [hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ENNReal.toReal_nonneg]
      rw [hsum_eq]
      have htot := pmf_sum_toReal_eq_one S.queryDist
      have hsimp : ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
          (1 - ∑ y : Fin M → Bool, Real.sqrt
            ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
             ((π.bind fun c ↦ Cslib.Probability.PMF.pi
               (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal)) =
          (∑ sq, (S.queryDist sq).toReal) -
            ∑ sq, (S.queryDist sq).toReal * ∑ y : Fin M → Bool, Real.sqrt
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y).toReal *
               ((π.bind fun c ↦ Cslib.Probability.PMF.pi
                 (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) y).toReal) := by
        simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib]
      rw [hsimp, htot]
    -- 3. For each fixed query list `q = sq.2`, factor `Fin M` by fibers `{i | q i = k}`!
    have h_each_sq : ∀ sq : S.Seed × (Fin M → Fin N),
        hellingerSq
          (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0))
          (π.bind fun c ↦ Cslib.Probability.PMF.pi
            (fun i : Fin M ↦ rademacherPMF (coordVal η (c (sq.2 i))))) ≤
        ∑ k : Fin N, p *
          min 1 (((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) ^ 2 * η ^ 4) := by
      intro sq
      let q := sq.2
      let m : Fin N → ℕ := fun k ↦ (Finset.univ.filter (fun i : Fin M ↦ q i = k)).card
      let eFiber : ∀ k : Fin N, {i : Fin M // q i = k} ≃ Fin (m k) := fun k ↦
        Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])
      let eM : Fin M ≃ Σ k : Fin N, Fin (m k) :=
        (Equiv.sigmaFiberEquiv q).symm.trans (Equiv.sigmaCongrRight eFiber)
      let eVec : (Fin M → Bool) ≃ (∀ k : Fin N, Fin (m k) → Bool) :=
        { toFun := fun f k r ↦ f (eM.symm ⟨k, r⟩)
          invFun := fun g i ↦ g (eM i).1 (eM i).2
          left_inv := fun f ↦ by ext i; simp
          right_inv := fun g ↦ by ext k r; dsimp only; rw [Equiv.apply_symm_apply] }
      -- Show `hellingerSq` is invariant under bijection `eVec`, and both sides become `PMF.pi` over
      -- `Fin N`!
      let P0_fac : ∀ k : Fin N, PMF (Fin (m k) → Bool) := fun k ↦ unifBoolVec (m k)
      let Pj_fac : ∀ k : Fin N, PMF (Fin (m k) → Bool) := fun k ↦
        mixPMF hp0 hp1 (unifBoolVec (m k)) (radSignMix (m k) η)
      have h0_eq : ∀ y : Fin M → Bool,
          Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0) y =
            Cslib.Probability.PMF.pi P0_fac (eVec y) := by
        intro y
        rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
        have h1 := Fintype.prod_equiv eM (fun i : Fin M ↦ rademacherPMF 0 (y i))
          (fun s : Σ k : Fin N, Fin (m k) ↦ rademacherPMF 0 (y (eM.symm s))) (fun i ↦ by simp)
        rw [h1, Fintype.prod_sigma]
        refine Finset.prod_congr rfl (fun k _ ↦ ?_)
        dsimp only [P0_fac, unifBoolVec]
        rw [Cslib.Probability.PMF.pi_apply]
        rfl
      have hj_eq : ∀ y : Fin M → Bool,
          (π.bind fun c ↦ Cslib.Probability.PMF.pi
            (fun i : Fin M ↦ rademacherPMF (coordVal η (c (q i))))) y =
            Cslib.Probability.PMF.pi Pj_fac (eVec y) := by
        intro y
        have h_inner_c : ∀ c : Fin N → Fin 3,
            Cslib.Probability.PMF.pi (fun i : Fin M ↦ rademacherPMF (coordVal η (c (q i)))) y =
            ∏ k : Fin N,
              Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η (c k)))
                (eVec y k) := by
          intro c
          rw [Cslib.Probability.PMF.pi_apply]
          have h1 := Fintype.prod_equiv eM
            (fun i : Fin M ↦ rademacherPMF (coordVal η (c (q i))) (y i))
            (fun s : Σ k : Fin N, Fin (m k) ↦
              rademacherPMF (coordVal η (c s.1)) (y (eM.symm s)))
            (fun i ↦ by
              rw [Equiv.symm_apply_apply]
              have hfst : (eM i).1 = q i := by dsimp only [eM]; simp
              rw [hfst])
          rw [h1, Fintype.prod_sigma]
          refine Finset.prod_congr rfl (fun k _ ↦ ?_)
          rw [Cslib.Probability.PMF.pi_apply]
          rfl
        rw [PMF.bind_apply, tsum_fintype]
        simp_rw [h_inner_c]
        have h_pi_c : ∀ c : Fin N → Fin 3,
            π c * ∏ k : Fin N,
              Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η (c k)))
                (eVec y k) =
            ∏ k : Fin N,
              singleCoordPrior hp0 hp1 (c k) *
                Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η (c k)))
                  (eVec y k) := by
          intro c; dsimp only [π]; rw [Cslib.Probability.PMF.pi_apply, Finset.prod_mul_distrib]
        simp_rw [h_pi_c]
        rw [← Fintype.prod_sum (fun k (a : Fin 3) ↦
          singleCoordPrior hp0 hp1 a *
            Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η a))
              (eVec y k))]
        rw [Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_congr rfl (fun k _ ↦ ?_)
        -- Verify the single-coordinate mixture `singleCoordPrior` gives `mixPMF hp0 hp1 unif
        -- radSignMix`.
        rw [Fin.sum_univ_three]
        have h_ne1 : (singleCoordPrior hp0 hp1 0 *
            Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η 0)) (eVec y k) +
            singleCoordPrior hp0 hp1 1 *
            Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η 1)) (eVec y k) +
            singleCoordPrior hp0 hp1 2 *
            Cslib.Probability.PMF.pi (fun _ : Fin (m k) ↦ rademacherPMF (coordVal η 2))
              (eVec y k)) ≠ ⊤ := by
          refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
             ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)⟩,
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)⟩
        rw [← ENNReal.toReal_eq_toReal_iff' h_ne1 (PMF.apply_ne_top _ _)]
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
           ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)⟩)
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
        dsimp only [Pj_fac, radSignMix, singleCoordPrior, coordVal, unifBoolVec]
        rw [mixPMF_apply_toReal, mixPMF_apply_toReal]
        simp only [PMF.ofFintype_apply]
        rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
        ring
      have hH_eq :
          hellingerSq
            (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ rademacherPMF 0))
            (π.bind fun c ↦ Cslib.Probability.PMF.pi
              (fun i : Fin M ↦ rademacherPMF (coordVal η (c (q i))))) =
          hellingerSq (Cslib.Probability.PMF.pi P0_fac) (Cslib.Probability.PMF.pi Pj_fac) := by
        unfold hellingerSq
        congr 1
        exact Fintype.sum_equiv eVec _ _ (fun y ↦ by rw [h0_eq y, hj_eq y])
      rw [hH_eq]
      refine (hellingerSq_pi_le_sum P0_fac Pj_fac).trans ?_
      refine Finset.sum_le_sum (fun k _ ↦ ?_)
      exact (hellingerSq_mix_le hp0 hp1 (unifBoolVec (m k)) (radSignMix (m k) η)).trans
        (mul_le_mul_of_nonneg_left (hellingerSq_radSignMix_le (m k) hη0 hη1) hp0)
    have hH_ub : hellingerSq P0 Pj ≤
        ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
          ∑ k : Fin N, p *
            min 1 (((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) ^ 2 * η ^ 4) := by
      rw [hH_avg]
      exact Finset.sum_le_sum (fun sq _ ↦
        mul_le_mul_of_nonneg_left (h_each_sq sq) ENNReal.toReal_nonneg)
    exact hH_lb.trans hH_ub
  -- Sum over `j = 0, ..., J`!
  have hsum_j := Finset.sum_le_sum (s := Finset.range (J + 1))
    (fun j hj ↦ h_lb_and_ub j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hlhs : ∑ _j ∈ Finset.range (J + 1), (45 / 1000 : ℝ) =
      ((J + 1 : ℕ) : ℝ) * (45 / 1000 : ℝ) := by simp
  rw [hlhs] at hsum_j
  have hrhs_le :
      ∑ j ∈ Finset.range (J + 1),
        ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal *
          ∑ k : Fin N, 5 * α ^ 2 * (4 : ℝ) ^ j *
            min 1 (((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) ^ 2 *
              ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤ 14 * α ^ 2 * (M : ℝ) := by
    rw [Finset.sum_comm]
    have h_each_sq : ∀ sq : S.Seed × (Fin M → Fin N),
        ∑ j ∈ Finset.range (J + 1), (S.queryDist sq).toReal *
          ∑ k : Fin N, 5 * α ^ 2 * (4 : ℝ) ^ j *
            min 1 (((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) ^ 2 *
              ((2 : ℝ)⁻¹ ^ j) ^ 4) ≤ (S.queryDist sq).toReal * (14 * α ^ 2 * (M : ℝ)) := by
      intro sq
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Finset.sum_comm]
      calc ∑ k : Fin N, ∑ j ∈ Finset.range (J + 1),
            5 * α ^ 2 * (4 : ℝ) ^ j *
              min 1 (((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) ^ 2 *
                ((2 : ℝ)⁻¹ ^ j) ^ 4)
          ≤ ∑ k : Fin N,
              14 * α ^ 2 * ((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) :=
            Finset.sum_le_sum (fun k _ ↦ sum_geom_min_le J _ hα0)
        _ = 14 * α ^ 2 *
              ∑ k : Fin N, ((Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card : ℝ) := by
            rw [← Finset.mul_sum]
        _ = 14 * α ^ 2 * (M : ℝ) := by
            congr 1
            have hcard : ∑ k : Fin N, (Finset.univ.filter (fun i : Fin M ↦ sq.2 i = k)).card =
              M := by
              have h := Finset.card_eq_sum_card_fiberwise
                (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin N)))
                (f := sq.2) (fun _ _ ↦ Finset.mem_univ _)
              simpa using h.symm
            exact_mod_cast hcard
    calc _ ≤ ∑ sq : S.Seed × (Fin M → Fin N), (S.queryDist sq).toReal * (14 * α ^ 2 * (M : ℝ)) :=
          Finset.sum_le_sum (fun sq _ ↦ h_each_sq sq)
      _ = 14 * α ^ 2 * (M : ℝ) := by
          rw [← Finset.sum_mul, pmf_sum_toReal_eq_one S.queryDist, one_mul]
  have hcomb : ((J + 1 : ℕ) : ℝ) * (45 / 1000 : ℝ) ≤ 14 * α ^ 2 * (M : ℝ) := hsum_j.trans hrhs_le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Public Case-1 counterexample refuting the literal `M = O(1 / α²)` claim in Theorem
`thm:rademacher-norm` (L990 of `arXiv:2601.04444`):
No absolute constant `C` suffices for all `α ∈ (0, 1)` and `N ≥ 1`; polylogarithmic factors
`Ω(α⁻² log(1 / α))` are information-theoretically necessary. -/
theorem rademacherNorm_literal_O_inv_sq_false :
    ¬ ∃ C : ℝ, ∀ (α : ℝ), 0 < α → α < 1 → ∀ (N : ℕ), 1 ≤ N →
      ∃ (M : ℕ) (S : NonadaptiveRademacherScheme N M),
        (M : ℝ) ≤ C / α ^ 2 ∧ S.ApproximatesNorm α (2 / 3) := by
  rintro ⟨C, hC⟩
  set K : ℕ := max 4 (Nat.ceil (320 * max C 0) + 1)
  set α : ℝ := 1 / (3 * (2 : ℝ) ^ K)
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have h2K_ge : (16 : ℝ) ≤ (2 : ℝ) ^ K := by
    have h4 : 4 ≤ K := le_max_left _ _
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) h4
  have hα16 : α < 1 / 16 := by
    dsimp only [α]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hα1 : α < 1 := by linarith
  set N : ℕ := max 1 (Nat.ceil (4000 / α ^ 2))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ge : 4000 / α ^ 2 ≤ (N : ℝ) := by
    have h1 : 4000 / α ^ 2 ≤ (Nat.ceil (4000 / α ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4000 / α ^ 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 _
    exact h1.trans h2
  rcases hC α hα0 hα1 N hN1 with ⟨M, S, hM_le, hS⟩
  have hlb := rademacherNorm_query_lower_bound hα0 hα16 hN_ge S hS
  have hlog_eq : Real.log (1 / (3 * α)) / Real.log 2 = (K : ℝ) := by
    have h1 : 1 / (3 * α) = (2 : ℝ) ^ K := by
      dsimp only [α]; field_simp
    rw [h1, Real.log_pow]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2_ne]
  rw [hlog_eq, Nat.floor_natCast] at hlb
  have hK_gt : 320 * C < ((K + 1 : ℕ) : ℝ) := by
    have h1 : 320 * max C 0 ≤ (Nat.ceil (320 * max C 0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (320 * max C 0) + 1 : ℕ) ≤ K := le_max_right _ _
    have h3 : (Nat.ceil (320 * max C 0) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h2
    have h4 : C ≤ max C 0 := le_max_left _ _
    push_cast
    linarith
  have h_contra : C / α ^ 2 < ((K + 1 : ℕ) : ℝ) / (320 * α ^ 2) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hα0) (by positivity)]
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα0
    nlinarith
  linarith

end LowerBoundProof

end Papers.arxiv_2601_04444

