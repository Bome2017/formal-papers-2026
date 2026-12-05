module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_30078.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The van der Corput Property, Intersectivity, and Exponential-Sum Bridge

Formalization of the van der Corput property, the maximal-set lower bound, and the bridge from
exponential-sum lower bounds to density bounds in Khalid Younis, *Sets whose differences avoid a
bracket quadratic* (`arXiv:2608.30078`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».cosinePoly`: finite cosine polynomial
  $T(\theta) = a_0 + \sum_{h \in S} a_h \cos(2\pi \theta h)$, with `cosinePoly_zero`,
  `cosinePoly_neg`, and `continuous_cosinePoly`.
* `Papers.«arxiv-2608.30078».AvoidsDiffSet`: difference-avoidance predicate
  $a - a' \notin S$ for distinct $a, a' \in A$.
* `Papers.«arxiv-2608.30078».IsVanDerCorputSeq` and
  `Papers.«arxiv-2608.30078».IsIntersectiveSeq`: the van der Corput and intersectivity
  properties for sequences of difference sets $S_N \subseteq \{-N, \dots, N\} \setminus \{0\}$.
* `Papers.«arxiv-2608.30078».integral_norm_expSum_sq_mul_cosinePoly`: exact Fourier integral
  identity $\int_0^1 \left|\sum_{a \in A} e(\theta a)\right|^2 T(\theta)\,d\theta = a_0 |A|$.
* `Papers.«arxiv-2608.30078».card_le_two_mul_const_mul_N` and
  `Papers.«arxiv-2608.30078».isIntersectiveSeq_of_isVanDerCorputSeq`: quantitative van der Corput
  upper bound $|A| \le 2 a_0 N$ and the implication van der Corput $\implies$ intersective.
* `Papers.«arxiv-2608.30078».exists_avoidsDiffSet_card_ge`: maximal-set lower bound
  $N \le (2 |S| + 1) |A|$.
* `Papers.«arxiv-2608.30078».card_le_pow_of_re_expSum_lower_bound` and
  `Papers.«arxiv-2608.30078».card_le_two_mul_pow_of_re_expSum_lower_bound`: bridge from
  $\Re \sum_{n=1}^X e(-\theta h(n)) \ge -X^{1 - c'}$ for polynomial-growth sequences $h$ to
  $|A| \le C N^{1 - c}$ (and $|A| \le 2 N^{1 - c}$).

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 1 (line 79): `exists_avoidsDiffSet_card_ge`.
  - Section 1.1 (lines 92–114): `cosinePoly`, `AvoidsDiffSet`, `IsVanDerCorputSeq`,
    `IsIntersectiveSeq`, `integral_norm_expSum_sq_mul_cosinePoly`,
    `card_le_two_mul_const_mul_N`, `isIntersectiveSeq_of_isVanDerCorputSeq`,
    `card_le_pow_of_re_expSum_lower_bound`, `card_le_two_mul_pow_of_re_expSum_lower_bound`.
  - Section 6.4 (lines 924–926): `card_le_pow_of_re_expSum_lower_bound` applied to general
    bracket polynomials.

## Formalization notes

None.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2608_30078

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      intervalIntegrable_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [heq, Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### Section 1: Cosine Polynomials, Difference Avoidance, and van der Corput Sequences -/

/-- A finite cosine polynomial $T(\theta) = a_0 + \sum_{h \in S} a_h \cos(2\pi \theta h)$. -/
noncomputable def cosinePoly (S : Finset ℤ) (a₀ : ℝ) (a : ℤ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ h ∈ S, a h * Real.cos (2 * Real.pi * θ * (h : ℝ))

/-- Definitional unfolding of `cosinePoly`. -/
lemma cosinePoly_def (S : Finset ℤ) (a₀ : ℝ) (a : ℤ → ℝ) (θ : ℝ) :
    cosinePoly S a₀ a θ = a₀ + ∑ h ∈ S, a h * Real.cos (2 * Real.pi * θ * (h : ℝ)) := by rfl

/-- Evaluation of `cosinePoly` at `θ = 0`. -/
@[simp]
theorem cosinePoly_zero (S : Finset ℤ) (a₀ : ℝ) (a : ℤ → ℝ) :
    cosinePoly S a₀ a 0 = a₀ + ∑ h ∈ S, a h := by
  simp [cosinePoly_def]

/-- Evenness of `cosinePoly`. -/
theorem cosinePoly_neg (S : Finset ℤ) (a₀ : ℝ) (a : ℤ → ℝ) (θ : ℝ) :
    cosinePoly S a₀ a (-θ) = cosinePoly S a₀ a θ := by
  simp only [cosinePoly_def]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [show 2 * Real.pi * -θ * (h : ℝ) = -(2 * Real.pi * θ * (h : ℝ)) by ring, Real.cos_neg]

/-- Continuity of `cosinePoly`. -/
theorem continuous_cosinePoly (S : Finset ℤ) (a₀ : ℝ) (a : ℤ → ℝ) :
    Continuous (cosinePoly S a₀ a) := by
  have h : cosinePoly S a₀ a =
      fun θ ↦ a₀ + ∑ h ∈ S, a h * Real.cos (2 * Real.pi * θ * (h : ℝ)) := by
    funext θ; exact cosinePoly_def S a₀ a θ
  rw [h]
  refine continuous_const.add (continuous_sum S fun h _ ↦ ?_)
  exact continuous_const.mul (Real.continuous_cos.comp
    ((continuous_const.mul continuous_id).mul continuous_const))

/-- A finite set of integers `A` avoids the difference set `S` if `a - a' ∉ S` for all distinct
`a, a' ∈ A`. -/
def AvoidsDiffSet (A : Finset ℤ) (S : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → a - a' ∉ S

/-- Definitional unfolding of `AvoidsDiffSet`. -/
lemma avoidsDiffSet_def (A : Finset ℤ) (S : Finset ℤ) :
    AvoidsDiffSet A S = (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → a - a' ∉ S) := by rfl

/-- Characterization of `AvoidsDiffSet`. -/
@[simp, grind =]
theorem avoidsDiffSet_iff (A : Finset ℤ) (S : Finset ℤ) :
    AvoidsDiffSet A S ↔ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → a - a' ∉ S := by exact Iff.rfl

/-- A sequence of sets `S : ℕ → Finset ℤ` satisfies the *van der Corput property* if for each
`N ≥ 1`, `S N ⊆ {-N, …, N} \ {0}`, and there exist real cosine polynomials `T_N` supported on
`S N` with `T_N(0) = 1`, `T_N(θ) ≥ 0` everywhere, and constant term `a₀ N → 0`. -/
def IsVanDerCorputSeq (S : ℕ → Finset ℤ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → S N ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0) ∧
    ∃ (a₀ : ℕ → ℝ) (a : ℕ → ℤ → ℝ),
      Tendsto a₀ atTop (nhds 0) ∧
        ∀ N : ℕ, 1 ≤ N →
          cosinePoly (S N) (a₀ N) (a N) 0 = 1 ∧
            ∀ θ : ℝ, 0 ≤ cosinePoly (S N) (a₀ N) (a N) θ

/-- Definitional unfolding of `IsVanDerCorputSeq`. -/
lemma isVanDerCorputSeq_def (S : ℕ → Finset ℤ) :
    IsVanDerCorputSeq S =
      ((∀ N : ℕ, 1 ≤ N → S N ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0) ∧
        ∃ (a₀ : ℕ → ℝ) (a : ℕ → ℤ → ℝ),
          Tendsto a₀ atTop (nhds 0) ∧
            ∀ N : ℕ, 1 ≤ N →
              cosinePoly (S N) (a₀ N) (a N) 0 = 1 ∧
                ∀ θ : ℝ, 0 ≤ cosinePoly (S N) (a₀ N) (a N) θ) := by rfl

/-- Characterization of `IsVanDerCorputSeq`. -/
@[simp, grind =]
theorem isVanDerCorputSeq_iff (S : ℕ → Finset ℤ) :
    IsVanDerCorputSeq S ↔
      (∀ N : ℕ, 1 ≤ N → S N ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0) ∧
        ∃ (a₀ : ℕ → ℝ) (a : ℕ → ℤ → ℝ),
          Tendsto a₀ atTop (nhds 0) ∧
            ∀ N : ℕ, 1 ≤ N →
              cosinePoly (S N) (a₀ N) (a N) 0 = 1 ∧
                ∀ θ : ℝ, 0 ≤ cosinePoly (S N) (a₀ N) (a N) θ := by exact Iff.rfl

/-- A sequence of sets `S : ℕ → Finset ℤ` is *intersective* if every subset `A ⊆ {1, …, N}`
avoiding differences in `S N` has cardinality `o(N)`. -/
def IsIntersectiveSeq (S : ℕ → Finset ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) → AvoidsDiffSet A (S N) →
      (A.card : ℝ) ≤ ε * (N : ℝ)

/-- Definitional unfolding of `IsIntersectiveSeq`. -/
lemma isIntersectiveSeq_def (S : ℕ → Finset ℤ) :
    IsIntersectiveSeq S =
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) → AvoidsDiffSet A (S N) →
          (A.card : ℝ) ≤ ε * (N : ℝ)) := by rfl

/-- Characterization of `IsIntersectiveSeq`. -/
@[simp, grind =]
theorem isIntersectiveSeq_iff (S : ℕ → Finset ℤ) :
    IsIntersectiveSeq S ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) → AvoidsDiffSet A (S N) →
          (A.card : ℝ) ≤ ε * (N : ℝ) := by exact Iff.rfl

/-! ### Section 2: Fourier Orthogonality and the van der Corput Upper Bound -/

private lemma norm_expSum_sq_cast_complex (A : Finset ℤ) (θ : ℝ) :
    ((‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, e (θ * ((x - y : ℤ) : ℝ)) := by
  have hsq : ((‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ A, e (θ * (x : ℝ))) * star (∑ y ∈ A, e (θ * (y : ℝ))) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  rw [hsq, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← e_sub]
  congr 1
  push_cast
  ring

private lemma norm_expSum_sq_mul_cos (A : Finset ℤ) (θ : ℝ) (h : ℤ) :
    ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 * Real.cos (2 * Real.pi * θ * (h : ℝ)) =
      (∑ x ∈ A, ∑ y ∈ A, e (θ * ((x - y + h : ℤ) : ℝ))).re := by
  have hcos : Real.cos (2 * Real.pi * θ * (h : ℝ)) = (e (θ * (h : ℝ))).re := by
    rw [re_e]; ring_nf
  rw [hcos, ← Complex.re_ofReal_mul, norm_expSum_sq_cast_complex, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← e_add]
  congr 1
  push_cast
  ring

private lemma integral_e_mul_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, e (θ * (k : ℝ)) = if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    let F : ℝ → ℂ := fun θ ↦ c⁻¹ * Complex.exp (c * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (e (θ * (k : ℝ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := hlin.cexp
      have hF : HasDerivAt F (c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c)) θ := hexp.const_mul c⁻¹
      convert hF using 1
      rw [e_def, show c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c) = Complex.exp (c * (θ : ℂ)) by
        field_simp [hc]]
      congr 1
      dsimp only [c]
      push_cast
      ring
    have hint : IntervalIntegrable (fun θ : ℝ ↦ e (θ * (k : ℝ))) MeasureTheory.volume 0 1 :=
      (continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      have : Complex.exp c = e (k : ℝ) := by
        rw [e_def]
        congr 1
      rw [this, e_int]
    simp [F, h1]

/-- Exact Fourier integral identity (Section 1.1): if `0 ∉ S` and `A` avoids differences in `S`,
then $\int_0^1 \left|\sum_{x \in A} e(\theta x)\right|^2 T(\theta)\,d\theta = a_0 |A|$. -/
theorem integral_norm_expSum_sq_mul_cosinePoly {S A : Finset ℤ}
    (h0 : (0 : ℤ) ∉ S) (havoid : AvoidsDiffSet A S) (a₀ : ℝ) (a : ℤ → ℝ) :
    ∫ θ in (0 : ℝ)..1,
      ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 * cosinePoly S a₀ a θ = a₀ * (A.card : ℝ) := by
  have hnorm_cont : Continuous fun θ : ℝ ↦ ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 := by
    have hsum : Continuous fun θ : ℝ ↦ ∑ x ∈ A, e (θ * (x : ℝ)) :=
      continuous_sum A fun x _ ↦ continuous_e.comp (continuous_id.mul continuous_const)
    exact (continuous_norm.comp hsum).pow 2
  have hsplit : (fun θ : ℝ ↦ ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 * cosinePoly S a₀ a θ) =
      fun θ : ℝ ↦ a₀ * ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 +
        ∑ h ∈ S, a h * (‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 *
          Real.cos (2 * Real.pi * θ * (h : ℝ))) := by
    funext θ
    rw [cosinePoly_def, mul_add, mul_comm _ a₀, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hsplit]
  have hint0 : IntervalIntegrable (fun θ : ℝ ↦ a₀ * ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hnorm_cont).intervalIntegrable 0 1
  have hinth : ∀ h ∈ S, IntervalIntegrable
      (fun θ : ℝ ↦ a h * (‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 *
        Real.cos (2 * Real.pi * θ * (h : ℝ)))) MeasureTheory.volume 0 1 := by
    intro h _
    exact (continuous_const.mul (hnorm_cont.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).mul continuous_const)))).intervalIntegrable 0 1
  have hint_sum : IntervalIntegrable
      (fun θ : ℝ ↦ ∑ h ∈ S, a h * (‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 *
        Real.cos (2 * Real.pi * θ * (h : ℝ)))) MeasureTheory.volume 0 1 :=
    (continuous_sum S fun h _ ↦ continuous_const.mul (hnorm_cont.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).mul continuous_const)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint0 hint_sum,
    intervalIntegral_sum S hinth, intervalIntegral.integral_const_mul]
  have hdiag : ∫ θ in (0 : ℝ)..1, ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 = (A.card : ℝ) := by
    have hpt : ∀ θ : ℝ, ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 =
        Complex.reCLM (∑ x ∈ A, ∑ y ∈ A, e (θ * ((x - y : ℤ) : ℝ))) := by
      intro θ
      have := congrArg Complex.re (norm_expSum_sq_cast_complex A θ)
      simpa only [Complex.ofReal_re, Complex.reCLM_apply] using this
    simp_rw [hpt]
    have hcont : Continuous fun θ : ℝ ↦ ∑ x ∈ A, ∑ y ∈ A, e (θ * ((x - y : ℤ) : ℝ)) :=
      continuous_sum A fun x _ ↦ continuous_sum A fun y _ ↦
        continuous_e.comp (continuous_id.mul continuous_const)
    rw [Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1),
      Complex.reCLM_apply,
      intervalIntegral_sum A (f := fun x θ ↦ ∑ y ∈ A, e (θ * ((x - y : ℤ) : ℝ))) (fun x _ ↦
        (continuous_sum A fun y _ ↦
          continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
    have heval : ∑ x ∈ A, ∫ θ in (0 : ℝ)..1, ∑ y ∈ A, e (θ * ((x - y : ℤ) : ℝ)) =
        (A.card : ℂ) := by
      calc ∑ x ∈ A, ∫ θ in (0 : ℝ)..1, ∑ y ∈ A, e (θ * ((x - y : ℤ) : ℝ))
        _ = ∑ x ∈ A, ∑ y ∈ A, ∫ θ in (0 : ℝ)..1, e (θ * ((x - y : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact intervalIntegral_sum A (f := fun y θ ↦ e (θ * ((x - y : ℤ) : ℝ))) fun y _ ↦
              (continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
        _ = ∑ x ∈ A, ∑ y ∈ A, (if x - y = 0 then (1 : ℂ) else 0) := by
            simp_rw [integral_e_mul_int]
        _ = ∑ x ∈ A, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hyx; simp [sub_ne_zero.mpr (Ne.symm hyx)]
            · intro hx'; exact absurd hx hx'
        _ = (A.card : ℂ) := by simp
    rw [heval]
    simp
  have hoff : ∑ h ∈ S, ∫ θ in (0 : ℝ)..1,
      a h * (‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 *
        Real.cos (2 * Real.pi * θ * (h : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hpt : ∀ θ : ℝ,
        ‖∑ x ∈ A, e (θ * (x : ℝ))‖ ^ 2 * Real.cos (2 * Real.pi * θ * (h : ℝ)) =
          Complex.reCLM (∑ x ∈ A, ∑ y ∈ A, e (θ * ((x - y + h : ℤ) : ℝ))) := fun θ ↦
      norm_expSum_sq_mul_cos A θ h
    simp_rw [hpt]
    have hcont : Continuous fun θ : ℝ ↦ ∑ x ∈ A, ∑ y ∈ A, e (θ * ((x - y + h : ℤ) : ℝ)) :=
      continuous_sum A fun x _ ↦ continuous_sum A fun y _ ↦
        continuous_e.comp (continuous_id.mul continuous_const)
    rw [Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1),
      Complex.reCLM_apply,
      intervalIntegral_sum A (f := fun x θ ↦ ∑ y ∈ A, e (θ * ((x - y + h : ℤ) : ℝ))) (fun x _ ↦
        (continuous_sum A fun y _ ↦
          continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
    have hzero : ∑ x ∈ A, ∫ θ in (0 : ℝ)..1, ∑ y ∈ A, e (θ * ((x - y + h : ℤ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [intervalIntegral_sum A (f := fun y θ ↦ e (θ * ((x - y + h : ℤ) : ℝ))) (fun y _ ↦
        (continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [integral_e_mul_int]
      have hne : x - y + h ≠ 0 := by
        intro heq
        by_cases hxy : y = x
        · subst hxy
          have : h = 0 := by omega
          exact h0 (this ▸ hh)
        · have hyx : y - x = h := by omega
          exact havoid y hy x hx hxy (hyx ▸ hh)
      simp [hne]
    rw [hzero]
    simp
  rw [hdiag, hoff, add_zero]

private lemma discrete_avg_norm_expSum_sq_mul_cosinePoly {N : ℕ} (hN : 1 ≤ N)
    {S A : Finset ℤ} (hS : S ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0)
    (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (havoid : AvoidsDiffSet A S)
    (a₀ : ℝ) (a : ℤ → ℝ) :
    ((2 * N : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range (2 * N),
      ‖∑ x ∈ A, e (((r : ℝ) / ((2 * N : ℕ) : ℝ)) * (x : ℝ))‖ ^ 2 *
        cosinePoly S a₀ a ((r : ℝ) / ((2 * N : ℕ) : ℝ)) = a₀ * (A.card : ℝ) := by
  set M : ℕ := 2 * N
  have hM : 1 ≤ M := by omega
  have hM_eq : (M : ℤ) = 2 * (N : ℤ) := by dsimp only [M]; push_cast; ring
  have hsplit : ∀ r : ℕ,
      ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 *
        cosinePoly S a₀ a ((r : ℝ) / (M : ℝ)) =
      a₀ * ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 +
        ∑ h ∈ S, a h * (‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 *
          Real.cos (2 * Real.pi * ((r : ℝ) / (M : ℝ)) * (h : ℝ))) := by
    intro r
    rw [cosinePoly_def, mul_add, mul_comm _ a₀, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum,
    show ((M : ℝ)⁻¹) * (a₀ * ∑ r ∈ Finset.range M,
      ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2) =
      a₀ * (((M : ℝ)⁻¹) * ∑ r ∈ Finset.range M,
        ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2) by ring]
  have hdiag : ((M : ℝ)⁻¹) * ∑ r ∈ Finset.range M,
      ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 = (A.card : ℝ) := by
    have hpt : ∀ r : ℕ, ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 =
        (∑ x ∈ A, ∑ y ∈ A, e (((x - y : ℤ) : ℝ) * (r : ℝ) / (M : ℝ))).re := by
      intro r
      have := congrArg Complex.re (norm_expSum_sq_cast_complex A ((r : ℝ) / (M : ℝ)))
      simpa only [Complex.ofReal_re, show ∀ x y : ℤ,
        ((r : ℝ) / (M : ℝ)) * ((x - y : ℤ) : ℝ) = ((x - y : ℤ) : ℝ) * (r : ℝ) / (M : ℝ)
        by intro x y; ring] using this
    simp_rw [hpt]
    rw [← Complex.re_sum, ← Complex.re_ofReal_mul]
    have hswap : (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ r ∈ Finset.range M,
        ∑ x ∈ A, ∑ y ∈ A, e (((x - y : ℤ) : ℝ) * (r : ℝ) / (M : ℝ)) =
        ∑ x ∈ A, ∑ y ∈ A, (((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
          e (((x - y : ℤ) : ℝ) * (r : ℝ) / (M : ℝ))) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range M) (t := A)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
    rw [hswap]
    have heval : ∑ x ∈ A, ∑ y ∈ A, (((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
        e (((x - y : ℤ) : ℝ) * (r : ℝ) / (M : ℝ))) = (A.card : ℂ) := by
      simp_rw [avg_e_mul_div_eq_ite hM]
      calc ∑ x ∈ A, ∑ y ∈ A, (if (M : ℤ) ∣ x - y then (1 : ℂ) else 0)
        _ = ∑ x ∈ A, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI := Finset.mem_Icc.mp (hA hx)
            rw [Finset.sum_eq_single x]
            · simp
            · intro y hy hyx
              have hyI := Finset.mem_Icc.mp (hA hy)
              have hndvd : ¬ ((M : ℤ) ∣ x - y) := by
                rintro ⟨k, hk⟩
                have hk0 : k = 0 := by nlinarith
                rw [hk0, mul_zero] at hk
                exact hyx (by omega)
              simp [hndvd]
            · intro hx'; exact absurd hx hx'
        _ = (A.card : ℂ) := by simp
    rw [heval]
    simp
  have hoff : ((M : ℝ)⁻¹) * ∑ r ∈ Finset.range M, ∑ h ∈ S,
      a h * (‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 *
        Real.cos (2 * Real.pi * ((r : ℝ) / (M : ℝ)) * (h : ℝ))) = 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hhI := Finset.mem_erase.mp (hS hh)
    have hh_ne : h ≠ 0 := hhI.1
    have hh_bounds := Finset.mem_Icc.mp hhI.2
    rw [← Finset.mul_sum, show ((M : ℝ)⁻¹) * (a h * ∑ r ∈ Finset.range M,
      ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 *
        Real.cos (2 * Real.pi * ((r : ℝ) / (M : ℝ)) * (h : ℝ))) =
      a h * (((M : ℝ)⁻¹) * ∑ r ∈ Finset.range M,
        ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 *
          Real.cos (2 * Real.pi * ((r : ℝ) / (M : ℝ)) * (h : ℝ))) by ring]
    have hpt : ∀ r : ℕ,
        ‖∑ x ∈ A, e (((r : ℝ) / (M : ℝ)) * (x : ℝ))‖ ^ 2 *
          Real.cos (2 * Real.pi * ((r : ℝ) / (M : ℝ)) * (h : ℝ)) =
        (∑ x ∈ A, ∑ y ∈ A, e (((x - y + h : ℤ) : ℝ) * (r : ℝ) / (M : ℝ))).re := by
      intro r
      rw [norm_expSum_sq_mul_cos]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      congr 1; ring
    simp_rw [hpt]
    rw [← Complex.re_sum, ← Complex.re_ofReal_mul]
    have hswap : (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ r ∈ Finset.range M,
        ∑ x ∈ A, ∑ y ∈ A, e (((x - y + h : ℤ) : ℝ) * (r : ℝ) / (M : ℝ)) =
        ∑ x ∈ A, ∑ y ∈ A, (((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
          e (((x - y + h : ℤ) : ℝ) * (r : ℝ) / (M : ℝ))) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range M) (t := A)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
    rw [hswap]
    have hzero : ∑ x ∈ A, ∑ y ∈ A, (((M : ℂ)⁻¹) * ∑ r ∈ Finset.range M,
        e (((x - y + h : ℤ) : ℝ) * (r : ℝ) / (M : ℝ))) = 0 := by
      simp_rw [avg_e_mul_div_eq_ite hM]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      have hxI := Finset.mem_Icc.mp (hA hx)
      have hyI := Finset.mem_Icc.mp (hA hy)
      have hndvd : ¬ ((M : ℤ) ∣ x - y + h) := by
        rintro ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        have hsum0 : x - y + h = 0 := by rw [hk, hk0, mul_zero]
        by_cases hxy : y = x
        · subst hxy
          exact hh_ne (by omega)
        · have hyx : y - x = h := by omega
          exact havoid y hy x hx hxy (hyx ▸ hh)
      simp [hndvd]
    rw [hzero]
    simp
  rw [hdiag, hoff, add_zero]

/-- Quantitative van der Corput upper bound (Section 1.1): if `S ⊆ {-N, …, N} \ {0}`,
`A ⊆ {1, …, N}` avoids differences in `S`, and `T` is a nonnegative cosine polynomial supported
on `S` with `T(0) = 1`, then `|A| ≤ 2 a₀ N`. -/
theorem card_le_two_mul_const_mul_N {N : ℕ} (hN : 1 ≤ N)
    {S A : Finset ℤ} (hS : S ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0)
    (hA : A ⊆ Finset.Icc 1 (N : ℤ)) (havoid : AvoidsDiffSet A S)
    {a₀ : ℝ} {a : ℤ → ℝ}
    (hT0 : cosinePoly S a₀ a 0 = 1)
    (hT_nonneg : ∀ θ : ℝ, 0 ≤ cosinePoly S a₀ a θ) :
    (A.card : ℝ) ≤ 2 * a₀ * (N : ℝ) := by
  have hMpos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have hterm_nonneg : ∀ B : Finset ℤ, ∀ r ∈ Finset.range (2 * N),
      0 ≤ ‖∑ x ∈ B, e (((r : ℝ) / ((2 * N : ℕ) : ℝ)) * (x : ℝ))‖ ^ 2 *
        cosinePoly S a₀ a ((r : ℝ) / ((2 * N : ℕ) : ℝ)) :=
    fun B r _ ↦ mul_nonneg (sq_nonneg _) (hT_nonneg _)
  have h0mem : 0 ∈ Finset.range (2 * N) := Finset.mem_range.mpr (by omega)
  by_cases hA0 : A.card = 0
  · have h1sub : ({1} : Finset ℤ) ⊆ Finset.Icc 1 (N : ℤ) := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hN⟩
    have h1av : AvoidsDiffSet ({1} : Finset ℤ) S := by
      intro x hx y hy hxy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact absurd rfl hxy
    have hid1 := discrete_avg_norm_expSum_sq_mul_cosinePoly hN hS h1sub h1av a₀ a
    have hsum_nonneg : 0 ≤ ((2 * N : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range (2 * N),
        ‖∑ x ∈ ({1} : Finset ℤ), e (((r : ℝ) / ((2 * N : ℕ) : ℝ)) * (x : ℝ))‖ ^ 2 *
          cosinePoly S a₀ a ((r : ℝ) / ((2 * N : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.mpr hMpos.le) (Finset.sum_nonneg (hterm_nonneg {1}))
    have ha0_nonneg : 0 ≤ a₀ := by
      rw [hid1, Finset.card_singleton, Nat.cast_one, mul_one] at hsum_nonneg
      exact hsum_nonneg
    rw [hA0, Nat.cast_zero]
    positivity
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    have hid := discrete_avg_norm_expSum_sq_mul_cosinePoly hN hS hA havoid a₀ a
    have hsingle := Finset.single_le_sum (hterm_nonneg A) h0mem
    have hr0 : ‖∑ x ∈ A, e ((((0 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) * (x : ℝ))‖ ^ 2 *
        cosinePoly S a₀ a (((0 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) = (A.card : ℝ) ^ 2 := by
      simp [hT0]
    rw [hr0] at hsingle
    have hlb : ((2 * N : ℕ) : ℝ)⁻¹ * (A.card : ℝ) ^ 2 ≤ a₀ * (A.card : ℝ) := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hMpos.le)
    have hmul : (A.card : ℝ) ^ 2 ≤ ((2 * N : ℕ) : ℝ) * (a₀ * (A.card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlb hMpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at this
    have hcast : ((2 * N : ℕ) : ℝ) * (a₀ * (A.card : ℝ)) = (2 * a₀ * (N : ℝ)) * (A.card : ℝ) := by
      push_cast; ring
    rw [hcast, sq] at hmul
    exact le_of_mul_le_mul_right hmul hApos

/-- Every van der Corput sequence is intersective (Section 1.1). -/
theorem isIntersectiveSeq_of_isVanDerCorputSeq {S : ℕ → Finset ℤ}
    (hS : IsVanDerCorputSeq S) : IsIntersectiveSeq S := by
  rw [isVanDerCorputSeq_iff] at hS
  rw [isIntersectiveSeq_iff]
  rcases hS with ⟨hSsub, a₀, a, ha₀, hT⟩
  intro ε hε
  rw [Metric.tendsto_atTop] at ha₀
  obtain ⟨N₀, hN₀⟩ := ha₀ (ε / 2) (by linarith)
  refine ⟨max N₀ 1, fun N hN A hA havoid ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hdist := hN₀ N hNN₀
  rw [Real.dist_eq, sub_zero] at hdist
  have ha₀le : a₀ N ≤ ε / 2 := (le_abs_self (a₀ N)).trans hdist.le
  obtain ⟨hT0, hTnn⟩ := hT N hN1
  have hcard := card_le_two_mul_const_mul_N hN1 (hSsub N hN1) hA havoid hT0 hTnn
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-! ### Section 3: Maximal-Set Lower Bound -/

/-- Maximal-set lower bound (Section 1): for any `N ≥ 1` and `S : Finset ℤ` with `0 ∉ S`, there
exists `A ⊆ {1, …, N}` avoiding differences in `S` such that `N ≤ (2 |S| + 1) |A|`. -/
theorem exists_avoidsDiffSet_card_ge {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ} (h0 : (0 : ℤ) ∉ S) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) ∧ AvoidsDiffSet A S ∧
      (N : ℝ) ≤ (2 * (S.card : ℝ) + 1) * (A.card : ℝ) := by
  classical
  have _ := hN
  have _ := h0
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let F : Finset (Finset ℤ) := I.powerset.filter (fun A ↦ AvoidsDiffSet A S)
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset I), ?_⟩⟩
    intro a ha; simp at ha
  obtain ⟨A, hAF, hAmax⟩ := F.exists_max_image Finset.card hFne
  obtain ⟨hApow, hAav⟩ := Finset.mem_filter.mp hAF
  have hAsub : A ⊆ I := Finset.mem_powerset.mp hApow
  refine ⟨A, hAsub, hAav, ?_⟩
  let B₁ : Finset ℤ := A.biUnion (fun a ↦ S.image (fun s ↦ a + s))
  let B₂ : Finset ℤ := A.biUnion (fun a ↦ S.image (fun s ↦ a - s))
  have hcov : I ⊆ A ∪ (B₁ ∪ B₂) := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ hxA
    · apply Finset.mem_union_right
      have hnotF : insert x A ∉ F := by
        intro hmem
        have hle := hAmax (insert x A) hmem
        rw [Finset.card_insert_of_notMem hxA] at hle
        omega
      have hnotav : ¬ AvoidsDiffSet (insert x A) S := by
        intro hav
        exact hnotF (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hAsub), hav⟩)
      rw [avoidsDiffSet_iff] at hnotav
      push Not at hnotav
      obtain ⟨u, hu, v, hv, huv, hsub⟩ := hnotav
      rcases Finset.mem_insert.mp hu with rfl | huA
      · rcases Finset.mem_insert.mp hv with rfl | hvA
        · exact absurd rfl huv
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_image.mpr ⟨u - v, hsub, by ring⟩⟩
      · rcases Finset.mem_insert.mp hv with rfl | hvA
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_image.mpr ⟨u - v, hsub, by ring⟩⟩
        · exact absurd hsub (hAav u huA v hvA huv)
  have hcard_I : I.card = N := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hcard_B₁ : B₁.card ≤ A.card * S.card := by
    calc B₁.card ≤ ∑ a ∈ A, (S.image (fun s ↦ a + s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, S.card := Finset.sum_le_sum fun a _ ↦ Finset.card_image_le
      _ = A.card * S.card := by simp
  have hcard_B₂ : B₂.card ≤ A.card * S.card := by
    calc B₂.card ≤ ∑ a ∈ A, (S.image (fun s ↦ a - s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, S.card := Finset.sum_le_sum fun a _ ↦ Finset.card_image_le
      _ = A.card * S.card := by simp
  have hcard_nat : N ≤ (2 * S.card + 1) * A.card := by
    calc N = I.card := hcard_I.symm
      _ ≤ (A ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hcov
      _ ≤ A.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
      _ ≤ A.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ A.card + (A.card * S.card + A.card * S.card) :=
          Nat.add_le_add_left (Nat.add_le_add hcard_B₁ hcard_B₂) _
      _ = (2 * S.card + 1) * A.card := by ring
  exact_mod_cast hcard_nat

/-! ### Section 4: Bridge from Exponential-Sum Lower Bounds to Density Bounds -/

/-- Bridge from a lower bound on the real part of the exponential sum
`∑_{n=1}^X e(-θ h(n))` for a polynomial-growth sequence `h : ℕ → ℤ` to a quantitative
upper bound `|A| ≤ C N^{1 - c}` on difference-avoiding subsets `A ⊆ {1, …, N}`
(Sections 1.1 and 6.4). -/
theorem card_le_pow_of_re_expSum_lower_bound {h : ℕ → ℤ}
    (hgrowth : ∃ d : ℕ, 1 ≤ d ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ Y : ℕ,
      (∀ n > Y, h n ≠ 0 ∧ C₁ * (n : ℝ) ^ d ≤ |(h n : ℝ)| ∧ |(h n : ℝ)| ≤ C₂ * (n : ℝ) ^ d) ∧
      Set.InjOn h {n : ℕ | Y < n})
    (hexp : ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤ (∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ))).re) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, a - a' ≠ h n) →
        (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - c) := by
  classical
  rcases hgrowth with ⟨d, hd, _, C₂, _, hC₂, Y, hbd, hinj⟩
  rcases hexp with ⟨c', hc', X₀, hX₀⟩
  set c₁ : ℝ := min c' (1 / 2)
  have hc₁_pos : 0 < c₁ := lt_min hc' (by norm_num)
  have hc₁_le : c₁ ≤ 1 / 2 := min_le_right _ _
  have hc₁_lec' : c₁ ≤ c' := min_le_left _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := c₁ / (d : ℝ)
  have hc_pos : 0 < c := div_pos hc₁_pos hd_pos
  set Xmin : ℕ := max (max X₀ 1) (max (2 * Y + 2) (Y ^ 2 + 1))
  set N₁ : ℕ := max 1 ⌈C₂ * (2 * (Xmin : ℝ)) ^ d⌉₊
  set Cbig : ℝ := 8 * (2 * C₂ ^ (1 / (d : ℝ))) ^ c₁
  have hCbig_pos : 0 < Cbig := by positivity
  set C : ℝ := max Cbig ((N₁ : ℝ) ^ c)
  have hC_pos : 0 < C := lt_of_lt_of_le hCbig_pos (le_max_left _ _)
  refine ⟨C, hC_pos, c, hc_pos, fun N hN A hA havoid ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hNlarge : N₁ ≤ N
  · set R : ℝ := ((N : ℝ) / C₂) ^ (1 / (d : ℝ))
    have hR_nonneg : 0 ≤ R := by positivity
    have hR_ge : 2 * (Xmin : ℝ) ≤ R := by
      have hNge : C₂ * (2 * (Xmin : ℝ)) ^ d ≤ (N : ℝ) := by
        calc C₂ * (2 * (Xmin : ℝ)) ^ d
          _ ≤ (⌈C₂ * (2 * (Xmin : ℝ)) ^ d⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (N₁ : ℝ) := Nat.cast_le.mpr (le_max_right 1 ⌈C₂ * (2 * (Xmin : ℝ)) ^ d⌉₊)
          _ ≤ (N : ℝ) := by exact_mod_cast hNlarge
      have hdiv : (2 * (Xmin : ℝ)) ^ d ≤ (N : ℝ) / C₂ := (le_div_iff₀ hC₂).mpr (by linarith)
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      rwa [← Real.rpow_natCast (2 * (Xmin : ℝ)) d, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hpow
    set X : ℕ := ⌊R⌋₊
    have hX_le_R : (X : ℝ) ≤ R := Nat.floor_le hR_nonneg
    have hX_ge_half : R / 2 ≤ (X : ℝ) := by
      have hXmin1 : (1 : ℝ) ≤ (Xmin : ℝ) := by
        exact_mod_cast le_trans (le_max_right X₀ 1) (le_max_left _ _)
      have hR2 : 2 ≤ R := by linarith
      have hlt : R - 1 < (X : ℝ) := by
        have := Nat.lt_floor_add_one R
        linarith
      linarith
    have hX_ge_Xmin : Xmin ≤ X := by
      have hle : (Xmin : ℝ) ≤ (X : ℝ) := by linarith
      exact_mod_cast hle
    have hX_ge_X0 : X₀ ≤ X :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_Xmin
    have hX_ge_1 : 1 ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_Xmin
    have hX_ge_2Y : 2 * Y + 2 ≤ X :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_ge_Xmin
    have hX_ge_Y2 : Y ^ 2 + 1 ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge_Xmin
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_1
    let I : Finset ℕ := Finset.Icc (Y + 1) X
    let S : Finset ℤ := I.image h
    have hSsub : S ⊆ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 := by
      intro k hk
      obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
      have hnY : Y < n := by omega
      obtain ⟨hne, _, hub⟩ := hbd n hnY
      refine Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ?_⟩
      have hRd : R ^ d = (N : ℝ) / C₂ := by
        rw [← Real.rpow_natCast R d, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have habs : |(h n : ℝ)| ≤ (N : ℝ) := by
        calc |(h n : ℝ)| ≤ C₂ * (n : ℝ) ^ d := hub
          _ ≤ C₂ * (X : ℝ) ^ d :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnX) d) hC₂.le
          _ ≤ C₂ * R ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXpos.le hX_le_R d) hC₂.le
          _ = C₂ * ((N : ℝ) / C₂) := by rw [hRd]
          _ = (N : ℝ) := mul_div_cancel₀ _ hC₂.ne'
      have hbounds := abs_le.mp habs
      exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩
    have hAav : AvoidsDiffSet A S := by
      intro a ha a' ha' hne hmem
      obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hmem
      exact havoid a ha a' ha' hne n hn.symm
    have hIinj : Set.InjOn h (I : Set ℕ) :=
      hinj.mono fun n hn ↦ by
        simp only [Finset.mem_coe, I, Finset.mem_Icc] at hn
        exact show Y < n by omega
    have hScard : S.card = X - Y := by
      rw [Finset.card_image_of_injOn hIinj]
      dsimp only [I]
      rw [Nat.card_Icc]
      omega
    have hScard_ge : (X : ℝ) / 2 ≤ (S.card : ℝ) := by
      rw [hScard]
      have hYX : Y ≤ X := by omega
      rw [Nat.cast_sub hYX]
      have : 2 * (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 * Y ≤ X by omega)
      linarith
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
    set M₀ : ℝ := (X : ℝ) ^ (1 - c₁) + (Y : ℝ)
    have hM₀_nonneg : 0 ≤ M₀ := by positivity
    have hden_pos : 0 < M₀ + (S.card : ℝ) := by linarith
    set a₀ : ℝ := M₀ / (M₀ + (S.card : ℝ))
    let a : ℤ → ℝ := fun _ ↦ 1 / (M₀ + (S.card : ℝ))
    have hT0 : cosinePoly S a₀ a 0 = 1 := by
      rw [cosinePoly_zero]
      dsimp only [a₀, a]
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hden_pos.ne']
    have hTnn : ∀ θ : ℝ, 0 ≤ cosinePoly S a₀ a θ := by
      intro θ
      rw [cosinePoly_def]
      dsimp only [a₀, a]
      have hsum_eq : ∑ k ∈ S, (1 / (M₀ + (S.card : ℝ))) *
          Real.cos (2 * Real.pi * θ * (k : ℝ)) =
          (∑ k ∈ S, Real.cos (2 * Real.pi * θ * (k : ℝ))) / (M₀ + (S.card : ℝ)) := by
        rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
      rw [hsum_eq, ← add_div]
      refine div_nonneg ?_ hden_pos.le
      have himg : ∑ k ∈ S, Real.cos (2 * Real.pi * θ * (k : ℝ)) =
          ∑ n ∈ I, (e (-θ * (h n : ℝ))).re := by
        rw [Finset.sum_image (fun x hx y hy hxy ↦ hIinj hx hy hxy)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [re_e, show 2 * Real.pi * (-θ * (h n : ℝ)) = -(2 * Real.pi * θ * (h n : ℝ)) by ring,
          Real.cos_neg]
      have hpart : ∑ n ∈ Finset.Icc 1 X, (e (-θ * (h n : ℝ))).re =
          (∑ n ∈ Finset.Icc 1 Y, (e (-θ * (h n : ℝ))).re) +
            ∑ n ∈ I, (e (-θ * (h n : ℝ))).re := by
        have hunion : Finset.Icc 1 X = Finset.Icc 1 Y ∪ I := by
          ext n
          simp only [I, Finset.mem_Icc, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Icc 1 Y) I := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          simp only [I, Finset.mem_Icc] at hn1 hn2
          omega
        rw [hunion, Finset.sum_union hdisj]
      have hhead : ∑ n ∈ Finset.Icc 1 Y, (e (-θ * (h n : ℝ))).re ≤ (Y : ℝ) := by
        calc ∑ n ∈ Finset.Icc 1 Y, (e (-θ * (h n : ℝ))).re
          _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [re_e]; exact Real.cos_le_one _
          _ = (Y : ℝ) := by simp [Nat.card_Icc]
      have hfull : -(X : ℝ) ^ (1 - c₁) ≤ ∑ n ∈ Finset.Icc 1 X, (e (-θ * (h n : ℝ))).re := by
        have h1 := hX₀ X hX_ge_X0 θ
        rw [Complex.re_sum] at h1
        have hpow : (X : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (1 - c₁) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        linarith
      rw [himg]
      linarith
    have hcard := card_le_two_mul_const_mul_N hN hSsub hA hAav hT0 hTnn
    have hY_le : (Y : ℝ) ≤ (X : ℝ) ^ (1 - c₁) := by
      have hYsq : (Y : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast (show Y ^ 2 ≤ X by omega)
      have hYhalf : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow (sq_nonneg (Y : ℝ)) hYsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg Y),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      exact hYhalf.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have ha₀_le : a₀ ≤ 4 * (X : ℝ) ^ (-c₁) := by
      dsimp only [a₀]
      calc M₀ / (M₀ + (S.card : ℝ))
        _ ≤ M₀ / (S.card : ℝ) :=
            div_le_div_of_nonneg_left hM₀_nonneg hScard_pos (by linarith)
        _ ≤ (2 * (X : ℝ) ^ (1 - c₁)) / ((X : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by dsimp only [M₀]; linarith)
              (by positivity) hScard_ge
        _ = 4 * (X : ℝ) ^ (-c₁) := by
            rw [Real.rpow_sub hXpos, Real.rpow_one, Real.rpow_neg hXpos.le]
            field_simp [hXpos.ne', (Real.rpow_pos_of_pos hXpos c₁).ne']
            ring
    have hX_pow_le : (X : ℝ) ^ (-c₁) ≤ (2 * C₂ ^ (1 / (d : ℝ))) ^ c₁ * (N : ℝ) ^ (-c) := by
      have hRpos : 0 < R := by linarith
      have h1 : (X : ℝ) ^ (-c₁) ≤ (R / 2) ^ (-c₁) := by
        rw [Real.rpow_neg hXpos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) c₁)
          (Real.rpow_le_rpow (by positivity) hX_ge_half hc₁_pos.le)
      have hR_eq : R / 2 = (N : ℝ) ^ (1 / (d : ℝ)) / (2 * C₂ ^ (1 / (d : ℝ))) := by
        dsimp only [R]
        rw [Real.div_rpow hNpos.le hC₂.le]
        ring
      have h2 : (R / 2) ^ (-c₁) = (2 * C₂ ^ (1 / (d : ℝ))) ^ c₁ * (N : ℝ) ^ (-c) := by
        rw [hR_eq, Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
          inv_div, ← Real.rpow_mul hNpos.le, show (1 / (d : ℝ)) * c₁ = c by dsimp only [c]; ring,
          Real.rpow_neg hNpos.le, div_eq_mul_inv]
      exact h1.trans_eq h2
    calc (A.card : ℝ)
      _ ≤ 2 * a₀ * (N : ℝ) := hcard
      _ ≤ 2 * (4 * (X : ℝ) ^ (-c₁)) * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₀_le zero_le_two) hNpos.le
          exact this
      _ ≤ 2 * (4 * ((2 * C₂ ^ (1 / (d : ℝ))) ^ c₁ * (N : ℝ) ^ (-c))) * (N : ℝ) := by
          gcongr
      _ = Cbig * ((N : ℝ) ^ (-c) * (N : ℝ)) := by dsimp only [Cbig]; ring
      _ = Cbig * (N : ℝ) ^ (1 - c) := by
          congr 1
          rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_inv_mul]
      _ ≤ C * (N : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hNlt : N ≤ N₁ := Nat.le_of_not_ge hNlarge
    have hcard_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
      have h1 : A.card ≤ (Finset.Icc 1 (N : ℤ)).card := Finset.card_le_card hA
      rw [Int.card_Icc] at h1
      have h2 : A.card ≤ N := by omega
      exact_mod_cast h2
    have hNc : (N : ℝ) ^ c ≤ C :=
      (Real.rpow_le_rpow hNpos.le (by exact_mod_cast hNlt) hc_pos.le).trans (le_max_right _ _)
    calc (A.card : ℝ)
      _ ≤ (N : ℝ) := hcard_le_N
      _ = (N : ℝ) ^ c * (N : ℝ) ^ (1 - c) := by
          rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
      _ ≤ C * (N : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_right hNc (by positivity)

/-- Absolute-constant variant of `card_le_pow_of_re_expSum_lower_bound`: by shrinking the
exponent `c > 0`, the implicit constant may be taken equal to `2` for all `N ≥ 1`
(matching Section 1.1). -/
theorem card_le_two_mul_pow_of_re_expSum_lower_bound {h : ℕ → ℤ}
    (hgrowth : ∃ d : ℕ, 1 ≤ d ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ Y : ℕ,
      (∀ n > Y, h n ≠ 0 ∧ C₁ * (n : ℝ) ^ d ≤ |(h n : ℝ)| ∧ |(h n : ℝ)| ≤ C₂ * (n : ℝ) ^ d) ∧
      Set.InjOn h {n : ℕ | Y < n})
    (hexp : ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤ (∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ))).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, a - a' ≠ h n) →
        (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  obtain ⟨C, hC, c₀, hc₀, hbound⟩ := card_le_pow_of_re_expSum_lower_bound hgrowth hexp
  set N₁ : ℕ := max 2 ⌈(max C 1) ^ (2 / c₀)⌉₊
  have hN₁_gt1 : (1 : ℝ) < (N₁ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos hN₁_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := min (c₀ / 2) (Real.log 2 / Real.log (N₁ : ℝ))
  have hc_pos : 0 < c := lt_min (by positivity) (div_pos hlog2_pos hlogN₁_pos)
  have hc_le_half : c ≤ c₀ / 2 := min_le_left _ _
  have hc_le_log : c ≤ Real.log 2 / Real.log (N₁ : ℝ) := min_le_right _ _
  refine ⟨c, hc_pos, fun N hN A hA havoid ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hNlarge : N₁ ≤ N
  · have hC_le : C ≤ (N₁ : ℝ) ^ (c₀ / 2) := by
      have h1 : (max C 1) ^ (2 / c₀) ≤ (N₁ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ c₀ / 2)
      rw [← Real.rpow_mul (by positivity),
        show (2 / c₀) * (c₀ / 2) = 1 by field_simp [hc₀.ne'], Real.rpow_one] at h2
      exact (le_max_left C 1).trans h2
    have hC_le_N : C ≤ (N : ℝ) ^ (c₀ / 2) :=
      hC_le.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNlarge) (by positivity))
    calc (A.card : ℝ)
      _ ≤ C * (N : ℝ) ^ (1 - c₀) := hbound N hN A hA havoid
      _ ≤ (N : ℝ) ^ (c₀ / 2) * (N : ℝ) ^ (1 - c₀) :=
          mul_le_mul_of_nonneg_right hC_le_N (by positivity)
      _ = (N : ℝ) ^ (1 - c₀ / 2) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (1 - c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ 2 * (N : ℝ) ^ (1 - c) := by linarith [Real.rpow_pos_of_pos hNpos (1 - c)]
  · have hNlt : N ≤ N₁ := Nat.le_of_not_ge hNlarge
    have hcard_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
      have h1 : A.card ≤ (Finset.Icc 1 (N : ℤ)).card := Finset.card_le_card hA
      rw [Int.card_Icc] at h1
      have h2 : A.card ≤ N := by omega
      exact_mod_cast h2
    have hNc : (N : ℝ) ^ c ≤ 2 := by
      calc (N : ℝ) ^ c
        _ ≤ (N₁ : ℝ) ^ c := Real.rpow_le_rpow hNpos.le (by exact_mod_cast hNlt) hc_pos.le
        _ = Real.exp (Real.log (N₁ : ℝ) * c) := Real.rpow_def_of_pos (by linarith) c
        _ ≤ Real.exp (Real.log (N₁ : ℝ) * (Real.log 2 / Real.log (N₁ : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_le_log hlogN₁_pos.le)
        _ = Real.exp (Real.log 2) := by rw [mul_div_cancel₀ _ hlogN₁_pos.ne']
        _ = 2 := Real.exp_log zero_lt_two
    calc (A.card : ℝ)
      _ ≤ (N : ℝ) := hcard_le_N
      _ = (N : ℝ) ^ c * (N : ℝ) ^ (1 - c) := by
          rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
      _ ≤ 2 * (N : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_right hNc (by positivity)

end Papers.arxiv_2608_30078
