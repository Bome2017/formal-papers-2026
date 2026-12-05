module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20866.WithinRound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit One-Round Descent Lemma for LOSCAR-SGD

Formalizes the conditional and full-expectation one-round descent inequality for LOSCAR-SGD
(`arXiv:2605.20866v1`, Appendix A.6, Lemma A.6), bounding
$\mathbb{E}[f(\bar x^{r+1}) \mid \{x_i^r\}_{i=1}^n]$ and $\mathbb{E}[f(\bar x^{r+1})]$ in terms
of $\|\nabla f(\bar x^r)\|^2$, round-start disagreement $X^r$, gradient variance $\sigma^2$, and
within-round drift $\Psi_H$.

## Main declarations

- **Smoothness expansion**: `condExp_f_xAvg_succ_le_init`.
- **Inner-product lower bound**: `condExp_inner_gradient_xAvg_roundStochGrad_ge`.
- **Quadratic gradient & noise bounds**: `condExp_norm_sq_sum_avgTrueGrad_le`,
  `condExp_norm_sq_sum_avgNoise_le`, `condExp_norm_sq_roundStochGrad_le`.
- **One-round descent**: `condExp_f_xAvg_succ_le`, `integral_f_xAvg_succ_le`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`, Appendix A.6):
- `\label{eq:start_one_round_descent_0980fd}`: `condExp_f_xAvg_succ_le_init`.
- `\label{eq:inner-term-final}`: `condExp_inner_gradient_xAvg_roundStochGrad_ge`.
- `\label{eq:mean-term}`, `\label{eq:G-final}`:
  `condExp_norm_sq_sum_avgTrueGrad_le`, `condExp_norm_sq_sum_avgNoise_le`,
  `condExp_norm_sq_roundStochGrad_le`.
- `\label{lem:explicit_one_round}`, `\label{eq:98y80_098yu0fd_0yhgfdf}`:
  `condExp_f_xAvg_succ_le`, `integral_f_xAvg_succ_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Private algebraic, measurability, and conditional-expectation helpers -/

section Helpers

private lemma eventuallyEq_finset_sum {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [AddCommMonoid E] {ι : Type*} (s : Finset ι) {f g : ι → Ω → E}
    (h : ∀ i ∈ s, f i =ᵐ[P] g i) : (∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Filter.EventuallyEq.rfl
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    simp only [Finset.sum_apply, Finset.sum_insert ha] at h2 ⊢
    rw [h1, h2]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private lemma inner_ge_half_norm_sq_sub {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) : ‖a‖ ^ 2 / 2 - ‖a - b‖ ^ 2 / 2 ≤ ⟪a, b⟫ := by
  linarith [norm_sub_sq_real a b, sq_nonneg ‖b‖]

private lemma norm_sum_sq_le_card_mul_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans
    (by simpa [nsmul_eq_mul] using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖f i‖))

private lemma memLp_finset_sum_fun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from
    (funext fun ω ↦ Finset.sum_apply ω s f).symm]
  exact memLp_finsetSum' s hf

private lemma integrable_sq_norm_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {u : Ω → E} (hu : MemLp u 2 P) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

private lemma condExp_add_fun {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (m : MeasurableSpace Ω) {f₁ f₂ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) :
    P[f₁ + f₂ | m] =ᵐ[P] fun ω ↦ P[f₁ | m] ω + P[f₂ | m] ω :=
  condExp_add h₁ h₂ m

private lemma condExp_mul_fun {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (c : ℝ) (f : Ω → ℝ) :
    P[fun ω ↦ c * f ω | m] =ᵐ[P] fun ω ↦ c * P[f | m] ω :=
  condExp_smul (m₀ := m₀) (μ := P) c f m

private lemma condExp_finsetSum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : MeasurableSpace Ω) (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from
    (funext fun ω ↦ Finset.sum_apply ω s f).symm]
  exact (condExp_finsetSum hf m).trans
    (Filter.Eventually.of_forall fun ω ↦ by simp only [Finset.sum_apply])

private lemma condExp_le_add_const_mul {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) {u a b : Ω → ℝ} (hu : Integrable u P) (ha : Integrable a P)
    (hb : Integrable b P) (c₁ c₂ : ℝ) (hpt : u ≤ᵐ[P] fun ω ↦ c₁ * a ω + c₂ * b ω) :
    P[u | m] ≤ᵐ[P] fun ω ↦ c₁ * P[a | m] ω + c₂ * P[b | m] ω := by
  have hpt' : u ≤ᵐ[P] (fun ω ↦ c₁ * a ω) + fun ω ↦ c₂ * b ω := hpt
  have hmono := condExp_mono (m := m) hu ((ha.const_mul c₁).add (hb.const_mul c₂)) hpt'
  filter_upwards [hmono, condExp_add (ha.const_mul c₁) (hb.const_mul c₂) m,
    condExp_mul_fun P m c₁ a, condExp_mul_fun P m c₂ b] with ω h1 h2 h3 h4
  simp only [Pi.add_apply] at h2
  rwa [h2, h3, h4] at h1

private lemma condExp_sub_const_mul_le {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) {u a b : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hu : Integrable u P) (c₁ c₂ : ℝ) (hpt : (fun ω ↦ c₁ * a ω - c₂ * b ω) ≤ᵐ[P] u) :
    (fun ω ↦ c₁ * P[a | m] ω - c₂ * P[b | m] ω) ≤ᵐ[P] P[u | m] := by
  have hpt' : ((fun ω ↦ c₁ * a ω) - fun ω ↦ c₂ * b ω) ≤ᵐ[P] u := hpt
  have hmono := condExp_mono (m := m) ((ha.const_mul c₁).sub (hb.const_mul c₂)) hu hpt'
  filter_upwards [hmono, condExp_sub (ha.const_mul c₁) (hb.const_mul c₂) m,
    condExp_mul_fun P m c₁ a, condExp_mul_fun P m c₂ b] with ω h1 h2 h3 h4
  simp only [Pi.sub_apply] at h2
  rwa [h2, h3, h4] at h1

private lemma integrable_sum_sq_wLocal_sub_xAvg {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin n, ∑ t ∈ Finset.range (totalLocalSteps τWorker M ζ i),
      ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
        xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2) P :=
  integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum (Finset.range (totalLocalSteps τWorker M ζ i)) fun t _ ↦
      integrable_sq_norm_of_memLp_two
        ((memLp_wLocal hindep hbdd τWorker M ζ η xInit r i t).sub
          (memLp_xAvg hindep hbdd τWorker M ζ η xInit r))

private lemma condExp_sum_norm_sq_wLocal_sub_xAvg_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[fun ω ↦ ∑ i : Fin n, ∑ t ∈ Finset.range (totalLocalSteps τWorker M ζ i),
          ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
            xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun ω ↦ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
          disagreementX τWorker M ζ g ξ S η xInit r ω +
        2 * (η r) ^ 2 * G ^ 2 * psiDrift (totalLocalSteps τWorker M ζ) := by
  let H := totalLocalSteps τWorker M ζ
  have hmX_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ (hasBoundedSecondMoment_iff.mp hbdd).2.1
      (areSamplesAndMasksIndep_iff.mp hindep).1
      (areSamplesAndMasksIndep_iff.mp hindep).2.1 η xInit r
  have hint_wx (i : Fin n) (t : ℕ) :
      Integrable (fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
        xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) P :=
    integrable_sq_norm_of_memLp_two
      ((memLp_wLocal hindep hbdd τWorker M ζ η xInit r i t).sub
        (memLp_xRound hindep hbdd τWorker M ζ η xInit r i))
  have hint_sum_wx : Integrable (fun ω ↦ ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
      ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
        xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.range (H i)) fun t _ ↦ hint_wx i t
  have hint_X := integrable_disagreementX hindep hbdd τWorker M ζ η xInit r
  have hpt :
      (fun ω ↦ ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
          ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
            xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ 2 * (maxSteps H : ℝ) * disagreementX τWorker M ζ g ξ S η xInit r ω +
          2 * ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
            ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsplit (i : Fin n) (t : ℕ) :
        ‖wLocal τWorker M ζ g ξ S η xInit r i t ω - xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 ≤
          2 * ‖xRound τWorker M ζ g ξ S η xInit r ω i -
              xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 +
            2 * ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 := by
      rw [show wLocal τWorker M ζ g ξ S η xInit r i t ω - xAvg τWorker M ζ g ξ S η xInit r ω =
          (xRound τWorker M ζ g ξ S η xInit r ω i - xAvg τWorker M ζ g ξ S η xInit r ω) +
            (wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xRound τWorker M ζ g ξ S η xInit r ω i) from by abel]
      exact norm_add_sq_le_two_mul _ _
    have hstep1 :
        ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
            ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 ≤
          2 * ∑ i : Fin n, (H i : ℝ) *
              ‖xRound τWorker M ζ g ξ S η xInit r ω i -
                xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 +
            2 * ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
              ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hsplit i t).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum])
    have hstep2 :
        ∑ i : Fin n, (H i : ℝ) *
            ‖xRound τWorker M ζ g ξ S η xInit r ω i - xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 ≤
          (maxSteps H : ℝ) * disagreementX τWorker M ζ g ξ S η xInit r ω := by
      rw [disagreementX_def, disagreementVec_def, xAvg_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_maxSteps H i)) (sq_nonneg _)
    linarith
  have hX_ce : P[disagreementX τWorker M ζ g ξ S η xInit r |
      xRoundSigma τWorker M ζ g ξ S η xInit r] = disagreementX τWorker M ζ g ξ S η xInit r :=
    condExp_of_stronglyMeasurable hmX_le
      (stronglyMeasurable_disagreementX_xRoundSigma τWorker M ζ g ξ S η xInit r) hint_X
  have hsum_i := condExp_finsetSum_fun (xRoundSigma τWorker M ζ g ξ S η xInit r) Finset.univ
    (fun i _ ↦ integrable_finsetSum (Finset.range (H i)) fun t _ ↦ hint_wx i t)
  have hsum_t : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      P[fun ω ↦ ∑ t ∈ Finset.range (H i),
          ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
            xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        fun ω ↦ ∑ t ∈ Finset.range (H i),
          P[fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
            xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
            xRoundSigma τWorker M ζ g ξ S η xInit r] ω := fun i _ ↦
    condExp_finsetSum_fun (xRoundSigma τWorker M ζ g ξ S η xInit r) (Finset.range (H i))
      fun t _ ↦ hint_wx i t
  have hce := condExp_le_add_const_mul P (xRoundSigma τWorker M ζ g ξ S η xInit r)
    (integrable_sum_sq_wLocal_sub_xAvg hindep hbdd τWorker M ζ η xInit r)
    hint_X hint_sum_wx (2 * (maxSteps H : ℝ)) 2 hpt
  have hdrift := sum_condExp_norm_sq_wLocal_sub_xRound_le hindep hbdd τWorker M ζ η xInit r
  filter_upwards [hce, hsum_i, eventuallyEq_finset_sum Finset.univ hsum_t, hdrift]
    with ω h1 h2 h3 h4
  simp only [Finset.sum_apply] at h3 h4
  rw [hX_ce, h2, h3] at h1
  dsimp only [H] at *
  linarith

private lemma condExp_norm_sq_sum_range_avgNoise_eq {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r k : ℕ) :
    P[fun ω ↦ ‖∑ t ∈ Finset.range k, avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
      ∑ t ∈ Finset.range k,
        P[fun ω ↦ ‖avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] := by
  let a := avgNoise τWorker M ζ f g ξ S η xInit r
  have hg_m := (hasBoundedVariance_iff.mp hvar).1
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
  | succ k ih =>
    let Sk : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ t ∈ Finset.range k, a t ω
    have hSk_lp := memLp_finset_sum_fun (Finset.range k) fun t _ ↦
      memLp_avgNoise hindep hvar τWorker M ζ η xInit r t
    have hak_lp := memLp_avgNoise hindep hvar τWorker M ζ η xInit r k
    have hSk_sq_int := integrable_sq_norm_of_memLp_two hSk_lp
    have hak_sq_int := integrable_sq_norm_of_memLp_two hak_lp
    have hinn_int := integrable_inner_of_memLp_two hSk_lp hak_lp
    have hsplit :
        (fun ω ↦ ‖∑ t ∈ Finset.range (k + 1), a t ω‖ ^ 2) =
          ((fun ω ↦ ‖Sk ω‖ ^ 2) + fun ω ↦ 2 * ⟪Sk ω, a k ω⟫) + fun ω ↦ ‖a k ω‖ ^ 2 := by
      funext ω; simp only [Pi.add_apply]; rw [Finset.sum_range_succ, norm_add_sq_real]
    have hSk_sm : StronglyMeasurable[filtrationRT τWorker M ζ g ξ S η xInit r k] Sk := by
      rw [show Sk = ∑ t ∈ Finset.range k, a t from
        (funext fun ω ↦ Finset.sum_apply ω (Finset.range k) a).symm]
      exact Finset.stronglyMeasurable_sum (Finset.range k) fun t ht ↦
        stronglyMeasurable_avgNoise_filtrationRT_of_lt τWorker M ζ hg_m ξ S η xInit f r
          (Finset.mem_range.mp ht)
    have hℱ_zero := condExp_inner_ae_eq_zero_of_condExp_eq_zero hSk_sm
      (hak_lp.integrable one_le_two) hinn_int
      (condExp_avgNoise_filtrationRT_ae_eq_zero hindep hunb hvar τWorker M ζ η xInit r k)
    have htower := condExp_condExp_of_le (μ := P) (f := fun ω ↦ ⟪Sk ω, a k ω⟫)
      (xRoundSigma_le_filtrationRT τWorker M ζ g ξ S η xInit r k)
      (filtrationRT_le τWorker M ζ hg_m hξ_m hS_m η xInit r k)
    have hcross_zero :
        P[fun ω ↦ ⟪Sk ω, a k ω⟫ | xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P] 0 :=
      htower.symm.trans ((condExp_congr_ae hℱ_zero).trans (by rw [condExp_zero]))
    have hadd1 := condExp_add_fun (xRoundSigma τWorker M ζ g ξ S η xInit r)
      (hSk_sq_int.add (hinn_int.const_mul 2)) hak_sq_int
    have hadd2 := condExp_add_fun (xRoundSigma τWorker M ζ g ξ S η xInit r)
      hSk_sq_int (hinn_int.const_mul 2)
    have hsmul := condExp_mul_fun P (xRoundSigma τWorker M ζ g ξ S η xInit r) (2 : ℝ)
      (fun ω ↦ ⟪Sk ω, a k ω⟫)
    rw [hsplit]
    filter_upwards [hadd1, hadd2, hsmul, hcross_zero, ih] with ω h1 h2 h3 h4 h5
    simp only [Pi.zero_apply, Finset.sum_apply] at h4 h5 ⊢
    dsimp only [Sk, a] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, mul_zero, add_zero, h5, Finset.sum_range_succ]

end Helpers

/-! ### Smoothness start and Step 1: inner-product lower bound -/

section Step1

/-- Smoothness expansion for the conditional expectation of one LOSCAR-SGD round. -/
theorem condExp_f_xAvg_succ_le_init {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {L G : ℝ}
    (hL : IsLSmooth f L) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit (r + 1) ω) |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω) -
        η r * P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ω +
        L * (η r) ^ 2 / 2 *
          P[fun ω ↦ ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2 |
            xRoundSigma τWorker M ζ g ξ S η xInit r] ω := by
  have hmX_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ (hasBoundedSecondMoment_iff.mp hbdd).2.1
      (areSamplesAndMasksIndep_iff.mp hindep).1
      (areSamplesAndMasksIndep_iff.mp hindep).2.1 η xInit r
  have hint_f := integrable_f_xAvg hindep hbdd τWorker M ζ η xInit hL r
  have hint_inn := integrable_inner_of_memLp_two
    (memLp_gradient_xAvg hindep hbdd τWorker M ζ η xInit hL r)
    (memLp_roundStochGrad hindep hbdd τWorker M ζ η xInit r)
  have hint_Gsq := integrable_sq_norm_of_memLp_two
    (memLp_roundStochGrad hindep hbdd τWorker M ζ η xInit r)
  have hpt :
      (fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit (r + 1) ω)) ≤ᵐ[P]
        fun ω ↦ 1 * (f (xAvg τWorker M ζ g ξ S η xInit r ω) -
            η r * ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
              roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫) +
          L * (η r) ^ 2 / 2 * ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hev := xAvg_succ_eq_xAvg_sub_smul_roundStochGrad τWorker M ζ g ξ S η xInit r ω
    have hdesc := hL.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
      (xAvg τWorker M ζ g ξ S η xInit r ω) (xAvg τWorker M ζ g ξ S η xInit (r + 1) ω)
    rw [hev, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, ← hev] at hdesc
    have hquad : L / 2 * ((η r) ^ 2 * ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2) =
        L * (η r) ^ 2 / 2 * ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by ring
    dsimp only; linarith
  have hce := condExp_le_add_const_mul P (xRoundSigma τWorker M ζ g ξ S η xInit r)
    (integrable_f_xAvg hindep hbdd τWorker M ζ η xInit hL (r + 1))
    (hint_f.sub (hint_inn.const_mul (η r))) hint_Gsq 1 (L * (η r) ^ 2 / 2) hpt
  have hf_ce : P[fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω) |
      xRoundSigma τWorker M ζ g ξ S η xInit r] =
      fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω) :=
    condExp_of_stronglyMeasurable hmX_le
      (hL.hasLipschitzGrad.continuous.comp_stronglyMeasurable
        (stronglyMeasurable_xAvg_xRoundSigma τWorker M ζ g ξ S η xInit r)) hint_f
  have hsub := condExp_sub hint_f (hint_inn.const_mul (η r))
    (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hsmul := condExp_mul_fun P (xRoundSigma τWorker M ζ g ξ S η xInit r) (η r)
    (fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
      roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫)
  filter_upwards [hce, hsub, hsmul] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h2
  rw [hf_ce] at h2
  rw [h2, h3, one_mul] at h1
  exact h1

/-- Step 1 inner-product lower bound:
$\mathbb{E}[\langle \nabla f(\bar x^r), G_r \rangle \mid \{x_i^r\}_{i=1}^n] \ge
\frac{\bar H}{2} \|\nabla f(\bar x^r)\|^2 - \frac{L^2 H_{\max}}{n} X^r -
\frac{L^2 \eta_r^2 G^2}{n} \Psi_H$ almost surely. -/
theorem condExp_inner_gradient_xAvg_roundStochGrad_ge {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {L G : ℝ}
    (hn : 1 ≤ n) (hL : IsLSmooth f L) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hunb : IsUnbiasedGrad P f g ξ) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (r : ℕ) :
    (fun ω ↦ (avgSteps (totalLocalSteps τWorker M ζ) / 2) *
          ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 -
        (L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
          disagreementX τWorker M ζ g ξ S η xInit r ω -
        (L ^ 2 * (η r) ^ 2 * G ^ 2 / (n : ℝ)) *
          psiDrift (totalLocalSteps τWorker M ζ)) ≤ᵐ[P]
      P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
          roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫ |
        xRoundSigma τWorker M ζ g ξ S η xInit r] := by
  let H := totalLocalSteps τWorker M ζ
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have hmX_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  have hgrad_sm : StronglyMeasurable[xRoundSigma τWorker M ζ g ξ S η xInit r]
      (fun ω ↦ gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)) :=
    stronglyMeasurable_gradient_xAvg_xRoundSigma τWorker M ζ g ξ S η xInit f r
  have hgrad_lp := memLp_gradient_xAvg hindep hbdd τWorker M ζ η xInit hL r
  have hint_st (t : ℕ) := integrable_inner_of_memLp_two hgrad_lp
    (memLp_avgStochGrad hindep hbdd τWorker M ζ η xInit r t)
  have hint_tr (t : ℕ) := integrable_inner_of_memLp_two hgrad_lp
    (memLp_avgTrueGrad hindep hbdd τWorker M ζ η xInit hL r t)
  have hce_t : ∀ t ∈ Finset.range (maxSteps H),
      P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
          avgStochGrad τWorker M ζ g ξ S η xInit r t ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
          avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] := by
    intro t _
    have hle_t := xRoundSigma_le_filtrationRT τWorker M ζ g ξ S η xInit r t
    have htower := condExp_condExp_of_le (μ := P)
      (f := fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
        avgStochGrad τWorker M ζ g ξ S η xInit r t ω⟫)
      hle_t (filtrationRT_le τWorker M ζ hg_m hξ_m hS_m η xInit r t)
    have hpull := condExp_inner_of_stronglyMeasurable_left (hgrad_sm.mono hle_t)
      ((memLp_avgStochGrad hindep hbdd τWorker M ζ η xInit r t).integrable one_le_two) (hint_st t)
    have hunb_t :=
      condExp_avgStochGrad_filtrationRT_ae_eq hindep hunb hbdd τWorker M ζ η xInit r t
    have hinner_eq :
        P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            avgStochGrad τWorker M ζ g ξ S η xInit r t ω⟫ |
          filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
          fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω⟫ := by
      filter_upwards [hpull, hunb_t] with ω h1 h2; rw [h1, h2]
    exact htower.symm.trans (condExp_congr_ae hinner_eq)
  have hce_sum_st :
      P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
          roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        fun ω ↦ ∑ t ∈ Finset.range (maxSteps H),
          P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            avgStochGrad τWorker M ζ g ξ S η xInit r t ω⟫ |
            xRoundSigma τWorker M ζ g ξ S η xInit r] ω := by
    rw [show (fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
          roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫) =
        fun ω ↦ ∑ t ∈ Finset.range (maxSteps H),
          ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            avgStochGrad τWorker M ζ g ξ S η xInit r t ω⟫ from by
      funext ω; rw [roundStochGrad_def, inner_sum]]
    exact condExp_finsetSum_fun (xRoundSigma τWorker M ζ g ξ S η xInit r)
      (Finset.range (maxSteps H)) fun t _ ↦ hint_st t
  have hce_sum_tr := condExp_finsetSum_fun (xRoundSigma τWorker M ζ g ξ S η xInit r)
    (Finset.range (maxSteps H)) fun t _ ↦ hint_tr t
  have hce_expand :
      P[fun ω ↦ ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
          roundStochGrad τWorker M ζ g ξ S η xInit r ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        P[fun ω ↦ ∑ t ∈ Finset.range (maxSteps H),
            ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
              avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] := by
    filter_upwards [hce_sum_st, eventuallyEq_finset_sum _ hce_t, hce_sum_tr] with ω h1 h2 h3
    simp only [Finset.sum_apply] at h2
    rw [h1, h2, ← h3]
  have hpt :
      (fun ω ↦ (avgSteps H / 2) * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 -
          L ^ 2 / (2 * (n : ℝ)) * ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
            ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ ∑ t ∈ Finset.range (maxSteps H),
          ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω⟫ := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm (t : ℕ) :
        (activeWorkerCount H t : ℝ) / (2 * (n : ℝ)) *
            ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 -
          L ^ 2 / (2 * (n : ℝ)) * ∑ i ∈ activeWorkers H t,
            ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 ≤
          ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
            avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω⟫ := by
      have hcoord : ∀ i ∈ activeWorkers H t,
          ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 / 2 -
            L ^ 2 / 2 * ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 ≤
            ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
              gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)⟫ := by
        intro i _
        have h1 := inner_ge_half_norm_sq_sub (gradient f (xAvg τWorker M ζ g ξ S η xInit r ω))
          (gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω))
        have hlip := (isLSmooth_iff.mp hL).2.2 (xAvg τWorker M ζ g ξ S η xInit r ω)
          (wLocal τWorker M ζ g ξ S η xInit r i t ω)
        rw [norm_sub_rev (xAvg τWorker M ζ g ξ S η xInit r ω)] at hlip
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rw [mul_pow] at hsq
        linarith
      have hmul_i := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcoord)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ← activeWorkerCount_def] at hmul_i
      rw [avgTrueGrad_def, real_inner_smul_right, inner_sum]
      refine le_trans (le_of_eq ?_) hmul_i
      field_simp [hn_ne]
    have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (maxSteps H)) ↦ hterm t
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      sum_activeWorkerCount_eq_mul_avgSteps hn H, ← Finset.mul_sum,
      ← sum_worker_range_eq_sum_activeWorkers H
        (fun i t ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
          xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2)] at hsum_t
    have hcoeff : (n : ℝ) * avgSteps H / (2 * (n : ℝ)) = avgSteps H / 2 := by field_simp [hn_ne]
    rwa [hcoeff] at hsum_t
  have hint_grad_sq := integrable_sq_norm_of_memLp_two hgrad_lp
  have hgrad_sq_ce :
      P[fun ω ↦ ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =
        fun ω ↦ ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 :=
    condExp_of_stronglyMeasurable hmX_le
      ((continuous_norm.pow 2).comp_stronglyMeasurable hgrad_sm) hint_grad_sq
  have hce := condExp_sub_const_mul_le P (xRoundSigma τWorker M ζ g ξ S η xInit r)
    hint_grad_sq (integrable_sum_sq_wLocal_sub_xAvg hindep hbdd τWorker M ζ η xInit r)
    (integrable_finsetSum (Finset.range (maxSteps H)) fun t _ ↦ hint_tr t)
    (avgSteps H / 2) (L ^ 2 / (2 * (n : ℝ))) hpt
  have hdbl := condExp_sum_norm_sq_wLocal_sub_xAvg_le hindep hbdd τWorker M ζ η xInit r
  filter_upwards [hce_expand, hce, hdbl] with ω h1 h2 h3
  rw [hgrad_sq_ce] at h2
  have hmul3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ L ^ 2 / (2 * (n : ℝ)))
  rw [h1]
  dsimp only [H] at *
  calc
    (avgSteps (totalLocalSteps τWorker M ζ) / 2) *
          ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 -
        (L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
          disagreementX τWorker M ζ g ξ S η xInit r ω -
        (L ^ 2 * (η r) ^ 2 * G ^ 2 / (n : ℝ)) * psiDrift (totalLocalSteps τWorker M ζ)
        = (avgSteps (totalLocalSteps τWorker M ζ) / 2) *
              ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 -
            L ^ 2 / (2 * (n : ℝ)) *
              (2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
                  disagreementX τWorker M ζ g ξ S η xInit r ω +
                2 * (η r) ^ 2 * G ^ 2 * psiDrift (totalLocalSteps τWorker M ζ)) := by ring
    _ ≤ P[fun ω ↦ ∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
            ⟪gradient f (xAvg τWorker M ζ g ξ S η xInit r ω),
              avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω⟫ |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ω := by linarith

end Step1

/-! ### Step 2: quadratic gradient and noise bounds -/

section Step2

/-- Conditional second-moment bound on the cumulative true-gradient sum:
$\mathbb{E}[\|\sum_{t=0}^{H_{\max}-1} \bar\nabla_t^r\|^2 \mid \{x_i^r\}_{i=1}^n] \le
2 \bar H H_{\max} \|\nabla f(\bar x^r)\|^2 + \frac{4 L^2 H_{\max}^2}{n} X^r +
\frac{4 L^2 \eta_r^2 G^2 H_{\max}}{n} \Psi_H$ almost surely. -/
theorem condExp_norm_sq_sum_avgTrueGrad_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {L G : ℝ}
    (hn : 1 ≤ n) (hL : IsLSmooth f L) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[fun ω ↦ ‖∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
          avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun ω ↦ 2 * avgSteps (totalLocalSteps τWorker M ζ) *
            (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
            ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
          (4 * L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) ^ 2 / (n : ℝ)) *
            disagreementX τWorker M ζ g ξ S η xInit r ω +
          (4 * L ^ 2 * (η r) ^ 2 * G ^ 2 *
            (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
            psiDrift (totalLocalSteps τWorker M ζ) := by
  let H := totalLocalSteps τWorker M ζ
  have hmX_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ (hasBoundedSecondMoment_iff.mp hbdd).2.1
      (areSamplesAndMasksIndep_iff.mp hindep).1
      (areSamplesAndMasksIndep_iff.mp hindep).2.1 η xInit r
  have hgrad_sm : StronglyMeasurable[xRoundSigma τWorker M ζ g ξ S η xInit r]
      (fun ω ↦ gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)) :=
    stronglyMeasurable_gradient_xAvg_xRoundSigma τWorker M ζ g ξ S η xInit f r
  have hgrad_lp := memLp_gradient_xAvg hindep hbdd τWorker M ζ η xInit hL r
  have hint_lhs := integrable_sq_norm_of_memLp_two
    (memLp_finset_sum_fun (Finset.range (maxSteps H)) fun t _ ↦
      memLp_avgTrueGrad hindep hbdd τWorker M ζ η xInit hL r t)
  have hint_grad_sq := integrable_sq_norm_of_memLp_two hgrad_lp
  have hpt :
      (fun ω ↦ ‖∑ t ∈ Finset.range (maxSteps H),
          avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ 2 * avgSteps H * (maxSteps H : ℝ) *
            ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
          2 * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ) * ∑ i : Fin n, ∑ t ∈ Finset.range (H i),
            ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
              xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have houter :
        ‖∑ t ∈ Finset.range (maxSteps H), avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 ≤
          (maxSteps H : ℝ) * ∑ t ∈ Finset.range (maxSteps H),
            ‖avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 := by
      simpa only [Finset.card_range] using norm_sum_sq_le_card_mul_sum_sq
        (Finset.range (maxSteps H)) (fun t ↦ avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω)
    have hterm (t : ℕ) :
        ‖avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 ≤
          2 * ((activeWorkerCount H t : ℝ) / (n : ℝ)) *
              ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
            2 * L ^ 2 / (n : ℝ) * ∑ i ∈ activeWorkers H t,
              ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by
      have hcoord (i : Fin n) :
          ‖gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)‖ ^ 2 ≤
            2 * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
              2 * L ^ 2 * ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by
        have h1 := norm_add_sq_le_two_mul (gradient f (xAvg τWorker M ζ g ξ S η xInit r ω))
          (gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω) -
            gradient f (xAvg τWorker M ζ g ξ S η xInit r ω))
        rw [add_sub_cancel] at h1
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ((isLSmooth_iff.mp hL).2.2
          (wLocal τWorker M ζ g ξ S η xInit r i t ω) (xAvg τWorker M ζ g ξ S η xInit r ω)) 2
        rw [mul_pow] at hsq
        linarith
      have hsum_coord :
          ∑ i ∈ activeWorkers H t, ‖gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)‖ ^ 2 ≤
            2 * (activeWorkerCount H t : ℝ) *
                ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
              2 * L ^ 2 * ∑ i ∈ activeWorkers H t,
                ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                  xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by
        refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← activeWorkerCount_def,
          ← Finset.mul_sum]
        ring
      have hinner_sq := norm_sum_sq_le_card_mul_sum_sq (activeWorkers H t)
        (fun i ↦ gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω))
      rw [← activeWorkerCount_def] at hinner_sq
      have hm_le : (activeWorkerCount H t : ℝ) ≤ n := Nat.cast_le.mpr (activeWorkerCount_le H t)
      have hm_sq : (activeWorkerCount H t : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
          (activeWorkerCount H t : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        calc
          (activeWorkerCount H t : ℝ) ^ 2 * (n : ℝ)
              = (activeWorkerCount H t : ℝ) * (activeWorkerCount H t : ℝ) * (n : ℝ) := by ring
          _ ≤ (activeWorkerCount H t : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
          _ = (activeWorkerCount H t : ℝ) * (n : ℝ) ^ 2 := by ring
      have hm_inv : (activeWorkerCount H t : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
      have havg_eq : ‖avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 =
          ((n : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ activeWorkers H t,
            gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)‖ ^ 2 := by
        rw [avgTrueGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          mul_pow, inv_pow]
      calc
        ‖avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2
            = ((n : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ activeWorkers H t,
                gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)‖ ^ 2 := havg_eq
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * ((activeWorkerCount H t : ℝ) * ∑ i ∈ activeWorkers H t,
              ‖gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinner_sq (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
        _ = (activeWorkerCount H t : ℝ) / (n : ℝ) ^ 2 * ∑ i ∈ activeWorkers H t,
              ‖gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)‖ ^ 2 := by ring
        _ ≤ (activeWorkerCount H t : ℝ) / (n : ℝ) ^ 2 *
              (2 * (activeWorkerCount H t : ℝ) *
                  ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
                2 * L ^ 2 * ∑ i ∈ activeWorkers H t,
                  ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                    xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_coord (by positivity)
        _ = (activeWorkerCount H t : ℝ) ^ 2 / (n : ℝ) ^ 2 *
              (2 * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2) +
            (activeWorkerCount H t : ℝ) / (n : ℝ) ^ 2 * (2 * L ^ 2 * ∑ i ∈ activeWorkers H t,
              ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2) := by ring
        _ ≤ (activeWorkerCount H t : ℝ) / (n : ℝ) *
              (2 * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2) +
            1 / (n : ℝ) * (2 * L ^ 2 * ∑ i ∈ activeWorkers H t,
              ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
                xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hm_sq (by positivity))
              (mul_le_mul_of_nonneg_right hm_inv
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        _ = _ := by ring
    have hmul_H := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t (_ : t ∈ Finset.range (maxSteps H)) ↦ hterm t)
      (Nat.cast_nonneg (maxSteps H))
    refine houter.trans (hmul_H.trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
      sum_activeWorkerCount_eq_mul_avgSteps hn H, ← Finset.mul_sum,
      ← sum_worker_range_eq_sum_activeWorkers H
        (fun i t ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
          xAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2)]
    field_simp [hn_ne]
  have hgrad_sq_ce :
      P[fun ω ↦ ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =
        fun ω ↦ ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 :=
    condExp_of_stronglyMeasurable hmX_le
      ((continuous_norm.pow 2).comp_stronglyMeasurable hgrad_sm) hint_grad_sq
  have hce := condExp_le_add_const_mul P (xRoundSigma τWorker M ζ g ξ S η xInit r)
    hint_lhs hint_grad_sq (integrable_sum_sq_wLocal_sub_xAvg hindep hbdd τWorker M ζ η xInit r)
    (2 * avgSteps H * (maxSteps H : ℝ)) (2 * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) hpt
  have hdbl := condExp_sum_norm_sq_wLocal_sub_xAvg_le hindep hbdd τWorker M ζ η xInit r
  filter_upwards [hce, hdbl] with ω h1 h2
  rw [hgrad_sq_ce] at h1
  have hmul2 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ 2 * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ))
  dsimp only [H] at *
  calc
    P[fun ω ↦ ‖∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
          avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ 2 * avgSteps (totalLocalSteps τWorker M ζ) *
              (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
              ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
            2 * L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ) *
              (2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
                  disagreementX τWorker M ζ g ξ S η xInit r ω +
                2 * (η r) ^ 2 * G ^ 2 * psiDrift (totalLocalSteps τWorker M ζ)) := by linarith
    _ = _ := by ring

/-- Conditional second-moment bound on the cumulative averaged gradient noise:
$\mathbb{E}[\|\sum_{t=0}^{H_{\max}-1} \bar\varepsilon_t^r\|^2 \mid \{x_i^r\}_{i=1}^n] \le
\frac{\bar H}{n} \sigma^2$ almost surely. -/
theorem condExp_norm_sq_sum_avgNoise_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ : ℝ}
    (hn : 1 ≤ n) (hindep : AreSamplesAndMasksIndep P ξ S) (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[fun ω ↦ ‖∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
          avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ avgSteps (totalLocalSteps τWorker M ζ) / (n : ℝ) * σ ^ 2 :=
  (condExp_norm_sq_sum_range_avgNoise_eq hindep hunb hvar τWorker M ζ η xInit r
    (maxSteps (totalLocalSteps τWorker M ζ))).trans_le
    (sum_condExp_norm_sq_avgNoise_xRoundSigma_le hn hindep hunb hvar τWorker M ζ η xInit r)

/-- Conditional second-moment bound on the round stochastic gradient:
$\mathbb{E}[\|G_r\|^2 \mid \{x_i^r\}_{i=1}^n] \le
4 \bar H H_{\max} \|\nabla f(\bar x^r)\|^2 + \frac{8 L^2 H_{\max}^2}{n} X^r +
\frac{8 L^2 \eta_r^2 G^2 H_{\max}}{n} \Psi_H + 2 \frac{\bar H}{n} \sigma^2$ almost surely. -/
theorem condExp_norm_sq_roundStochGrad_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {L σ G : ℝ}
    (hn : 1 ≤ n) (hL : IsLSmooth f L) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[fun ω ↦ ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun ω ↦ 4 * avgSteps (totalLocalSteps τWorker M ζ) *
            (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
            ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
          (8 * L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) ^ 2 / (n : ℝ)) *
            disagreementX τWorker M ζ g ξ S η xInit r ω +
          (8 * L ^ 2 * (η r) ^ 2 * G ^ 2 *
            (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
            psiDrift (totalLocalSteps τWorker M ζ) +
          2 * (avgSteps (totalLocalSteps τWorker M ζ) / (n : ℝ)) * σ ^ 2 := by
  let H := totalLocalSteps τWorker M ζ
  have hint_T := integrable_sq_norm_of_memLp_two
    (memLp_finset_sum_fun (Finset.range (maxSteps H)) fun t _ ↦
      memLp_avgTrueGrad hindep hbdd τWorker M ζ η xInit hL r t)
  have hint_N := integrable_sq_norm_of_memLp_two
    (memLp_finset_sum_fun (Finset.range (maxSteps H)) fun t _ ↦
      memLp_avgNoise hindep hvar τWorker M ζ η xInit r t)
  have hpt :
      (fun ω ↦ ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ 2 * ‖∑ t ∈ Finset.range (maxSteps H),
              avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 +
            2 * ‖∑ t ∈ Finset.range (maxSteps H),
              avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    rw [show roundStochGrad τWorker M ζ g ξ S η xInit r ω =
        (∑ t ∈ Finset.range (maxSteps H), avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω) +
          (∑ t ∈ Finset.range (maxSteps H), avgNoise τWorker M ζ f g ξ S η xInit r t ω) from by
      rw [roundStochGrad_def]
      simp_rw [avgStochGrad_eq_avgTrueGrad_add_avgNoise τWorker M ζ f]
      exact Finset.sum_add_distrib]
    exact norm_add_sq_le_two_mul _ _
  have hce := condExp_le_add_const_mul P (xRoundSigma τWorker M ζ g ξ S η xInit r)
    (integrable_sq_norm_of_memLp_two (memLp_roundStochGrad hindep hbdd τWorker M ζ η xInit r))
    hint_T hint_N 2 2 hpt
  have hT := condExp_norm_sq_sum_avgTrueGrad_le hn hL hindep hbdd τWorker M ζ η xInit r
  have hN := condExp_norm_sq_sum_avgNoise_le hn hindep hunb hvar τWorker M ζ η xInit r
  filter_upwards [hce, hT, hN] with ω h1 h2 h3
  dsimp only [H] at *
  calc
    P[fun ω ↦ ‖roundStochGrad τWorker M ζ g ξ S η xInit r ω‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ 2 * (2 * avgSteps (totalLocalSteps τWorker M ζ) *
              (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
              ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
            (4 * L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) ^ 2 / (n : ℝ)) *
              disagreementX τWorker M ζ g ξ S η xInit r ω +
            (4 * L ^ 2 * (η r) ^ 2 * G ^ 2 *
              (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
              psiDrift (totalLocalSteps τWorker M ζ)) +
          2 * (avgSteps (totalLocalSteps τWorker M ζ) / (n : ℝ) * σ ^ 2) := by linarith
    _ = _ := by ring

end Step2

/-! ### Step 3: one-round descent in conditional and full expectation -/

section Step3

/-- Conditional one-round descent inequality. -/
theorem condExp_f_xAvg_succ_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {L σ G : ℝ}
    (hn : 1 ≤ n) (hL : IsLSmooth f L) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (hη : 0 ≤ η r) :
    P[fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit (r + 1) ω) |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω) -
        η r * (avgSteps (totalLocalSteps τWorker M ζ) / 2 -
            2 * L * η r * avgSteps (totalLocalSteps τWorker M ζ) *
              (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) *
          ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
        η r * (L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
          (1 + 4 * L * η r * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) *
          disagreementX τWorker M ζ g ξ S η xInit r ω +
        L * (η r) ^ 2 * avgSteps (totalLocalSteps τWorker M ζ) * (σ ^ 2 / (n : ℝ)) +
        L ^ 2 * (η r) ^ 3 * G ^ 2 * (psiDrift (totalLocalSteps τWorker M ζ) / (n : ℝ)) *
          (1 + 4 * L * η r * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) := by
  have h0 := condExp_f_xAvg_succ_le_init hL hindep hbdd τWorker M ζ η xInit r
  have h1 := condExp_inner_gradient_xAvg_roundStochGrad_ge hn hL hindep hunb hbdd
    τWorker M ζ η xInit r
  have h2 := condExp_norm_sq_roundStochGrad_le hn hL hindep hunb hvar hbdd τWorker M ζ η xInit r
  have hLη : 0 ≤ L * (η r) ^ 2 / 2 :=
    mul_nonneg (mul_nonneg (isLSmooth_iff.mp hL).1.le (sq_nonneg _)) (by norm_num)
  filter_upwards [h0, h1, h2] with ω h0ω h1ω h2ω
  have h1_mul := mul_le_mul_of_nonneg_left h1ω hη
  have h2_mul := mul_le_mul_of_nonneg_left h2ω hLη
  calc
    P[fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit (r + 1) ω) |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ f (xAvg τWorker M ζ g ξ S η xInit r ω) -
            η r * ((avgSteps (totalLocalSteps τWorker M ζ) / 2) *
                ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 -
              (L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
                disagreementX τWorker M ζ g ξ S η xInit r ω -
              (L ^ 2 * (η r) ^ 2 * G ^ 2 / (n : ℝ)) *
                psiDrift (totalLocalSteps τWorker M ζ)) +
            L * (η r) ^ 2 / 2 *
              (4 * avgSteps (totalLocalSteps τWorker M ζ) *
                  (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
                  ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 +
                (8 * L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) ^ 2 / (n : ℝ)) *
                  disagreementX τWorker M ζ g ξ S η xInit r ω +
                (8 * L ^ 2 * (η r) ^ 2 * G ^ 2 *
                  (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
                  psiDrift (totalLocalSteps τWorker M ζ) +
                2 * (avgSteps (totalLocalSteps τWorker M ζ) / (n : ℝ)) * σ ^ 2) := by linarith
    _ = _ := by ring

/-- Full-expectation one-round descent inequality. -/
theorem integral_f_xAvg_succ_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {L σ G : ℝ}
    (hn : 1 ≤ n) (hL : IsLSmooth f L) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (hη : 0 ≤ η r) :
    (∫ ω, f (xAvg τWorker M ζ g ξ S η xInit (r + 1) ω) ∂P) ≤
      (∫ ω, f (xAvg τWorker M ζ g ξ S η xInit r ω) ∂P) -
        η r * (avgSteps (totalLocalSteps τWorker M ζ) / 2 -
            2 * L * η r * avgSteps (totalLocalSteps τWorker M ζ) *
              (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) *
          (∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2 ∂P) +
        η r * (L ^ 2 * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) / (n : ℝ)) *
          (1 + 4 * L * η r * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) *
          (∫ ω, disagreementX τWorker M ζ g ξ S η xInit r ω ∂P) +
        L * (η r) ^ 2 * avgSteps (totalLocalSteps τWorker M ζ) * (σ ^ 2 / (n : ℝ)) +
        L ^ 2 * (η r) ^ 3 * G ^ 2 * (psiDrift (totalLocalSteps τWorker M ζ) / (n : ℝ)) *
          (1 + 4 * L * η r * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) := by
  let H := totalLocalSteps τWorker M ζ
  let cG := η r * (avgSteps H / 2 - 2 * L * η r * avgSteps H * (maxSteps H : ℝ))
  let cX := η r * (L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) * (1 + 4 * L * η r * (maxSteps H : ℝ))
  let cV := L * (η r) ^ 2 * avgSteps H * (σ ^ 2 / (n : ℝ))
  let cP := L ^ 2 * (η r) ^ 3 * G ^ 2 * (psiDrift H / (n : ℝ)) *
    (1 + 4 * L * η r * (maxSteps H : ℝ))
  have hmX_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ (hasBoundedSecondMoment_iff.mp hbdd).2.1
      (areSamplesAndMasksIndep_iff.mp hindep).1
      (areSamplesAndMasksIndep_iff.mp hindep).2.1 η xInit r
  have hint_f := integrable_f_xAvg hindep hbdd τWorker M ζ η xInit hL r
  have hint_g := integrable_sq_norm_of_memLp_two
    (memLp_gradient_xAvg hindep hbdd τWorker M ζ η xInit hL r)
  have hint_X := integrable_disagreementX hindep hbdd τWorker M ζ η xInit r
  have h12 : Integrable (fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω) -
      cG * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2) P :=
    hint_f.sub (hint_g.const_mul cG)
  have h123 : Integrable (fun ω ↦ (f (xAvg τWorker M ζ g ξ S η xInit r ω) -
        cG * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2) +
      cX * disagreementX τWorker M ζ g ξ S η xInit r ω) P :=
    h12.add (hint_X.const_mul cX)
  have h1234 : Integrable (fun ω ↦ ((f (xAvg τWorker M ζ g ξ S η xInit r ω) -
        cG * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2) +
      cX * disagreementX τWorker M ζ g ξ S η xInit r ω) + cV) P :=
    h123.add (integrable_const cV)
  have hint_rhs : Integrable (fun ω ↦ (((f (xAvg τWorker M ζ g ξ S η xInit r ω) -
        cG * ‖gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)‖ ^ 2) +
      cX * disagreementX τWorker M ζ g ξ S η xInit r ω) + cV) + cP) P :=
    h1234.add (integrable_const cP)
  have hmono := integral_mono_ae integrable_condExp hint_rhs
    (condExp_f_xAvg_succ_le hn hL hindep hunb hvar hbdd τWorker M ζ η xInit r hη)
  rw [integral_condExp hmX_le, integral_add h1234 (integrable_const cP),
    integral_add h123 (integrable_const cV), integral_add h12 (hint_X.const_mul cX),
    integral_sub hint_f (hint_g.const_mul cG), integral_const_mul, integral_const_mul,
    integral_const, integral_const, probReal_univ, one_smul, one_smul] at hmono
  exact hmono

end Step3

end Papers.arxiv_2605_20866
