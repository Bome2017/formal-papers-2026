module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13033.ClassificationStep1

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Separable Critical Points of the Dirichlet Energy: Classification Step 2

Complete ODE classification of the non-degenerate case `X'' ≠ 0, Y'' ≠ 0` for the plane-section
system `PlaneSectionZero U V W X Y Z Λ'` when the separation constant `m` satisfies `m = -k² < 0`
or `m = k² > 0`, together with concrete `PlaneSectionZero` non-vacuity witnesses for all solution
branches, formalized under standard Lean axioms from Sections 4.2 and 4.3 of Rafael López,
*"Separable surfaces that are critical points of the Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.classification_step2_m_lt_zero`: Section 4.2 classification for
  `X'''' = -k² X''` and `Y'''' = -k² Y''` (`k ≠ 0`), forcing `Λ' = 0` and system `\eqref{ss1}`.
- `Papers.arxiv_2605_13033.classification_step2_m_gt_zero`: Section 4.3 classification for
  `X'''' = k² X''` and `Y'''' = k² Y''` (`k ≠ 0`), forcing `Λ' = 0` and all six hyperbolic and
  exponential branches including `\eqref{ss2}`.
- `Papers.arxiv_2605_13033.exists_planeSectionZero_m_lt_zero_witness`,
  `Papers.arxiv_2605_13033.exists_planeSectionZero_cosh_opp_witness`,
  `Papers.arxiv_2605_13033.exists_planeSectionZero_sinh_same_witness`,
  `Papers.arxiv_2605_13033.exists_planeSectionZero_sinh_opp_witness`,
  `Papers.arxiv_2605_13033.exists_planeSectionZero_exp_opp_witness`,
  `Papers.arxiv_2605_13033.exists_planeSectionZero_exp_same_witness`: concrete non-vacuity
  witnesses on open intervals with `X > 0`, `Y > 0`, `Z > 0`, `X'' ≠ 0`, `Y'' ≠ 0`.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 4.2 ("Case
  `m = -k^2 < 0`") and Section 4.3 ("Case `m = k^2 > 0`"), lines 397–471:
  `classification_step2_m_lt_zero` and `classification_step2_m_gt_zero`.

## Formalization Notes
- In Section 4.3 (`m = k^2 > 0`), the source paper states only the `cosh`-same branch `\eqref{ss2}`
  and omits the `cosh`-opposite, `sinh`-same, `sinh`-opposite, and exponential branches arising
  from the integration constants of `X'''' = k^2 X''`; all six branches satisfy `PlaneSectionZero`
  with `Λ' = 0`, as established here and demonstrated by explicit witnesses.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Private calculus, trigonometric, hyperbolic, and ODE helpers -/

section Helpers

private lemma hasDerivAt_of_cd1 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by rintro rfl; exact absurd hn (by simp))).differentiableAt
    (hs.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_deriv_of_cd2 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  hasDerivAt_of_cd1 hs le_rfl (hf.deriv_of_isOpen hs (m := 1) (by norm_num)) hx

private lemma hasDerivAt_deriv2_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
  hasDerivAt_of_cd1 hs le_rfl
    (((hf.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).deriv_of_isOpen hs (m := 2)
      (by norm_num)).deriv_of_isOpen hs (m := 1) (by norm_num)) hx

private lemma hasDerivAt_deriv3_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv (deriv (deriv f))) (deriv (deriv (deriv (deriv f))) x) x :=
  hasDerivAt_of_cd1 hs le_rfl (((hf.deriv_of_isOpen hs (m := 3) (by norm_num)).deriv_of_isOpen
    hs (m := 2) (by norm_num)).deriv_of_isOpen hs (m := 1) (by norm_num)) hx

private lemma hasDerivAt_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) : HasDerivAt f (deriv f x) x :=
  hasDerivAt_of_cd1 hs (by norm_num) hf hx

private lemma deriv_eq_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (h : ∀ x ∈ s, f x = g x) {x : ℝ} (hx : x ∈ s) : deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (eventually_of_mem (hs.mem_nhds hx) h)

private lemma exists_const_of_hasDerivAt_zero {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {g : ℝ → ℝ} (hg : ∀ x ∈ s, HasDerivAt g 0 x) : ∃ c : ℝ, ∀ x ∈ s, g x = c :=
  hs.exists_is_const_of_deriv_eq_zero hsc.convex.isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)

private lemma exists_exp_of_deriv_eq_mul {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g s) (k : ℝ) (hk : ∀ x ∈ s, deriv g x = k * g x) :
    ∃ c : ℝ, ∀ x ∈ s, g x = c * Real.exp (k * x) := by
  obtain ⟨c, hc⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := fun x ↦ g x * Real.exp (-k * x))
    fun x hx ↦ ((hasDerivAt_of_cd1 hs le_rfl hg hx).mul
      ((hasDerivAt_id' x).const_mul (-k)).exp).congr_deriv (by rw [hk x hx]; ring)
  exact ⟨c, fun x hx ↦ by
    rw [← hc x hx, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]⟩

private lemma exists_open_interval_around_negSum {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {w : ℝ} (hw : w ∈ negSumSet U V) :
    ∃ u₀ δ : ℝ, 0 < δ ∧ Set.Ioo (u₀ - δ) (u₀ + δ) ⊆ U ∧
      ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), -u - w ∈ V := by
  rw [mem_negSumSet_iff] at hw; rcases hw with ⟨u₀, hu₀, v₀, hv₀, rfl⟩
  let f : ℝ → ℝ := fun u ↦ -u - (-u₀ - v₀)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
    (hU.inter (hV.preimage (continuous_neg.sub continuous_const : Continuous f)))
    u₀ ⟨hu₀, by simpa [f] using hv₀⟩
  have hm (u : ℝ) (hu : u ∈ Set.Ioo (u₀ - δ) (u₀ + δ)) : u ∈ U ∧ -u - (-u₀ - v₀) ∈ V := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  exact ⟨u₀, δ, hδ, fun u hu ↦ (hm u hu).1, fun u hu ↦ (hm u hu).2⟩

private lemma analytic_eq_zero_univ_of_eq_zero_on {W : Set ℝ} (hW : IsOpen W)
    (hWne : W.Nonempty) {Φ : ℝ → ℝ} (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (h0 : ∀ w ∈ W, Φ w = 0) : ∀ w : ℝ, Φ w = 0 := by
  obtain ⟨w₀, hw₀⟩ := hWne
  exact fun w ↦ hΦ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ w₀) (eventually_of_mem (hW.mem_nhds hw₀) h0) (mem_univ w)

private lemma eq_zero_of_const_add_mul_add_exp_eq_zero {s : Set ℝ} (hs : IsOpen s)
    (hne : s.Nonempty) {α β γ r : ℝ} (hr : r ≠ 0)
    (h : ∀ w ∈ s, α + β * w + γ * Real.exp (r * w) = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨w₀, hw₀⟩ := hne
  have h1 : ∀ w ∈ s, β + γ * r * Real.exp (r * w) = 0 := fun w hw ↦ by
    have hd : HasDerivAt (fun t ↦ α + β * t + γ * Real.exp (r * t))
        (β + γ * r * Real.exp (r * w)) w :=
      ((((hasDerivAt_id' w).const_mul β).const_add α).add
        (((hasDerivAt_id' w).const_mul r).exp.const_mul γ)).congr_deriv (by ring)
    have hdv := hd.deriv; rw [deriv_eq_on_open hs h hw, deriv_const'] at hdv; linarith
  have h2 : HasDerivAt (fun t ↦ β + γ * r * Real.exp (r * t))
      (γ * r ^ 2 * Real.exp (r * w₀)) w₀ :=
    ((((hasDerivAt_id' w₀).const_mul r).exp.const_mul (γ * r)).const_add β).congr_deriv (by ring)
  have hdv := h2.deriv; rw [deriv_eq_on_open hs h1 hw₀, deriv_const'] at hdv
  have hγ : γ = 0 :=
    (mul_eq_zero.mp (by linarith : γ * (r ^ 2 * Real.exp (r * w₀)) = 0)).resolve_right
      (mul_ne_zero (pow_ne_zero 2 hr) (Real.exp_ne_zero _))
  have hβ : β = 0 := by simpa [hγ] using h1 w₀ hw₀
  exact ⟨by simpa [hβ, hγ] using h w₀ hw₀, hβ, hγ⟩

private lemma mul_exp_rpow_three_halves {c k w : ℝ} (hc : 0 ≤ c) :
    (c * Real.exp (k * w)) ^ (3 / 2 : ℝ) =
      c * Real.exp (k * w) * (√c * Real.exp (k / 2 * w)) := by
  have h2 : (√c * Real.exp (k / 2 * w)) ^ 2 = c * Real.exp (k * w) := by
    rw [mul_pow, Real.sq_sqrt hc, sq, ← Real.exp_add]; congr 2; ring
  nth_rw 1 [← h2]
  rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ', h2]
  ring

private lemma sq_sub_mul_pow_three_eq_zero {P Z Λ' c R : ℝ} (hZ : 0 ≤ Z) (hZe : Z = c * R)
    (hP : P + Λ' * Z ^ (3 / 2 : ℝ) = 0) : P ^ 2 - Λ' ^ 2 * c ^ 3 * R ^ 3 = 0 := by
  have h2 : P ^ 2 = Λ' ^ 2 * Z ^ 3 := by
    rw [show P = -(Λ' * Z ^ (3 / 2 : ℝ)) by linarith, neg_sq, mul_pow,
      ← Real.rpow_natCast (Z ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hZ,
      show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hZe] at h2; rw [h2]; ring

private lemma exp_neg_mul_cancel (a b : ℝ) : Real.exp (a * b) * Real.exp (-a * b) = 1 := by
  rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

private lemma exp_add_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma hasDerivAt_aff_add (k a b x : ℝ) : HasDerivAt (fun t ↦ k * t + a + b) k x :=
  ((((hasDerivAt_id' x).const_mul k).add_const a).add_const b).congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
    fun t ↦ by dsimp [Function.comp_def]; rw [neg_mul]

private lemma one_add_cos_eq (θ : ℝ) : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
  have h := Real.cos_add (θ / 2) (θ / 2)
  rw [show θ / 2 + θ / 2 = θ by ring] at h; linarith [Real.cos_sq_add_sin_sq (θ / 2)]

private lemma hasDerivAt_trig_combo (a b k c d x : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cos (k * t) + b * Real.sin (k * t) + c * t + d)
      (-a * k * Real.sin (k * x) + b * k * Real.cos (k * x) + c) x :=
  (((((hasDerivAt_id' x).const_mul k).cos.const_mul a).add
    (((hasDerivAt_id' x).const_mul k).sin.const_mul b)).add
      ((hasDerivAt_id' x).const_mul c)).add_const d |>.congr_deriv (by ring)

private lemma trig_combo_derivs {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {a₁ a₂ a₃ a₄ k : ℝ}
    (hf : ∀ x ∈ s, f x = a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x) + a₃ * x + a₄) :
    (∀ x ∈ s, deriv f x = -a₁ * k * Real.sin (k * x) + a₂ * k * Real.cos (k * x) + a₃) ∧
    (∀ x ∈ s, deriv (deriv f) x = -a₁ * k ^ 2 * Real.cos (k * x) -
      a₂ * k ^ 2 * Real.sin (k * x)) ∧
    (∀ x ∈ s, deriv (deriv (deriv f)) x =
      a₁ * k ^ 3 * Real.sin (k * x) - a₂ * k ^ 3 * Real.cos (k * x)) := by
  have h1 : ∀ x ∈ s, deriv f x = -a₁ * k * Real.sin (k * x) + a₂ * k * Real.cos (k * x) + a₃ :=
    fun x hx ↦ by
      rw [deriv_eq_on_open hs hf hx]; exact (hasDerivAt_trig_combo a₁ a₂ k a₃ a₄ x).deriv
  have h2 : ∀ x ∈ s, deriv (deriv f) x =
      -a₁ * k ^ 2 * Real.cos (k * x) - a₂ * k ^ 2 * Real.sin (k * x) := fun x hx ↦ by
    rw [deriv_eq_on_open hs h1 hx]
    exact (((hasDerivAt_trig_combo (a₂ * k) (-a₁ * k) k 0 a₃ x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)).deriv
  refine ⟨h1, h2, fun x hx ↦ ?_⟩
  rw [deriv_eq_on_open hs h2 hx]
  exact (((hasDerivAt_trig_combo (-a₁ * k ^ 2) (-a₂ * k ^ 2) k 0 0 x).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)).deriv

private lemma trig_shift_derivs {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {r k d a₃ a₄ : ℝ}
    (hf : ∀ x ∈ s, f x = r * Real.cos (k * x - d) + a₃ * x + a₄) :
    (∀ x ∈ s, deriv f x = -r * k * Real.sin (k * x - d) + a₃) ∧
    (∀ x ∈ s, deriv (deriv f) x = -(r * k ^ 2) * Real.cos (k * x - d)) ∧
    (∀ x ∈ s, deriv (deriv (deriv f)) x = r * k ^ 3 * Real.sin (k * x - d)) := by
  obtain ⟨h1, h2, h3⟩ := trig_combo_derivs hs (f := f) (a₁ := r * Real.cos d)
    (a₂ := r * Real.sin d) (a₃ := a₃) (a₄ := a₄) (k := k)
    fun x hx ↦ by rw [hf x hx, Real.cos_sub]; ring
  exact ⟨fun x hx ↦ by rw [h1 x hx, Real.sin_sub]; ring,
    fun x hx ↦ by rw [h2 x hx, Real.cos_sub]; ring,
    fun x hx ↦ by rw [h3 x hx, Real.sin_sub]; ring⟩

private lemma hasDerivAt_exp_combo (α β k c d x : ℝ) :
    HasDerivAt (fun t ↦ α * Real.exp (k * t) + β * Real.exp (-k * t) + c * t + d)
      (α * k * Real.exp (k * x) - β * k * Real.exp (-k * x) + c) x :=
  (((((hasDerivAt_id' x).const_mul k).exp.const_mul α).add
    (((hasDerivAt_id' x).const_mul (-k)).exp.const_mul β)).add
      ((hasDerivAt_id' x).const_mul c)).add_const d |>.congr_deriv (by ring)

private lemma exp_combo_derivs {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {α₁ α₂ a₃ a₄ k : ℝ}
    (hf : ∀ x ∈ s, f x = α₁ * Real.exp (k * x) + α₂ * Real.exp (-k * x) + a₃ * x + a₄) :
    (∀ x ∈ s, deriv f x = α₁ * k * Real.exp (k * x) - α₂ * k * Real.exp (-k * x) + a₃) ∧
    (∀ x ∈ s, deriv (deriv f) x = α₁ * k ^ 2 * Real.exp (k * x) +
      α₂ * k ^ 2 * Real.exp (-k * x)) ∧
    (∀ x ∈ s, deriv (deriv (deriv f)) x =
      α₁ * k ^ 3 * Real.exp (k * x) - α₂ * k ^ 3 * Real.exp (-k * x)) := by
  have h1 : ∀ x ∈ s, deriv f x = α₁ * k * Real.exp (k * x) - α₂ * k * Real.exp (-k * x) + a₃ :=
    fun x hx ↦ by rw [deriv_eq_on_open hs hf hx]; exact (hasDerivAt_exp_combo α₁ α₂ k a₃ a₄ x).deriv
  have h2 : ∀ x ∈ s, deriv (deriv f) x =
      α₁ * k ^ 2 * Real.exp (k * x) + α₂ * k ^ 2 * Real.exp (-k * x) := fun x hx ↦ by
    rw [deriv_eq_on_open hs h1 hx]
    exact (((hasDerivAt_exp_combo (α₁ * k) (-α₂ * k) k 0 a₃ x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)).deriv
  refine ⟨h1, h2, fun x hx ↦ ?_⟩
  rw [deriv_eq_on_open hs h2 hx]
  exact (((hasDerivAt_exp_combo (α₁ * k ^ 2) (α₂ * k ^ 2) k 0 0 x).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)).deriv

private lemma exists_affine_add_of_deriv2_eq {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {f p : ℝ → ℝ} (p' p'' : ℝ → ℝ) (hf : ContDiffOn ℝ 4 f s)
    (hp' : ∀ x : ℝ, HasDerivAt p (p' x) x) (hp'' : ∀ x : ℝ, HasDerivAt p' (p'' x) x)
    (hg : ∀ x ∈ s, deriv (deriv f) x = p'' x) :
    ∃ a₃ a₄ : ℝ, ∀ x ∈ s, f x = p x + a₃ * x + a₄ := by
  obtain ⟨a₃, ha₃⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := fun x ↦ deriv f x - p' x)
    fun x hx ↦ ((hasDerivAt_deriv_of_cd2 hs (hf.of_le (by norm_num)) hx).sub (hp'' x)).congr_deriv
      (by rw [hg x hx, sub_self])
  obtain ⟨a₄, ha₄⟩ := exists_const_of_hasDerivAt_zero hs hsc
    (g := fun x ↦ f x - p x - a₃ * x) fun x hx ↦
    (((hasDerivAt_of_cd4 hs hf hx).sub (hp' x)).sub
      ((hasDerivAt_id' x).const_mul a₃)).congr_deriv (by linarith [ha₃ x hx])
  exact ⟨a₃, a₄, fun x hx ↦ by linarith [ha₄ x hx]⟩

private lemma exists_trig_affine_of_deriv4_eq_neg_sq {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f s) {k : ℝ} (hk : k ≠ 0)
    (h4 : ∀ x ∈ s, deriv (deriv (deriv (deriv f))) x = -(k ^ 2) * deriv (deriv f) x) :
    ∃ a₁ a₂ a₃ a₄ : ℝ, ∀ x ∈ s,
      f x = a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x) + a₃ * x + a₄ := by
  let g : ℝ → ℝ := deriv (deriv f)
  have hcos : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.cos (k * t)) (-Real.sin (k * x) * k) x := fun x ↦
    ((hasDerivAt_id' x).const_mul k).cos.congr_deriv (by ring)
  have hsin : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sin (k * t)) (Real.cos (k * x) * k) x := fun x ↦
    ((hasDerivAt_id' x).const_mul k).sin.congr_deriv (by ring)
  obtain ⟨A, hA⟩ := exists_const_of_hasDerivAt_zero hs hsc
    (g := fun t ↦ g t * Real.cos (k * t) - (deriv g t / k) * Real.sin (k * t)) fun x hx ↦
    (((hasDerivAt_deriv2_of_cd4 hs hf hx).mul (hcos x)).sub
      (((hasDerivAt_deriv3_of_cd4 hs hf hx).div_const k).mul (hsin x))).congr_deriv
      (by rw [h4 x hx]; field_simp [hk]; ring)
  obtain ⟨B, hB⟩ := exists_const_of_hasDerivAt_zero hs hsc
    (g := fun t ↦ g t * Real.sin (k * t) + (deriv g t / k) * Real.cos (k * t)) fun x hx ↦
    (((hasDerivAt_deriv2_of_cd4 hs hf hx).mul (hsin x)).add
      (((hasDerivAt_deriv3_of_cd4 hs hf hx).div_const k).mul (hcos x))).congr_deriv
      (by rw [h4 x hx]; field_simp [hk]; ring)
  let a₁ : ℝ := -(A / k ^ 2); let a₂ : ℝ := -(B / k ^ 2)
  have hg_eq : ∀ x ∈ s, g x = -a₁ * k ^ 2 * Real.cos (k * x) -
      a₂ * k ^ 2 * Real.sin (k * x) := fun x hx ↦ by
    have hc : (g x * Real.cos (k * x) - (deriv g x / k) * Real.sin (k * x)) * Real.cos (k * x) +
        (g x * Real.sin (k * x) + (deriv g x / k) * Real.cos (k * x)) * Real.sin (k * x) =
        g x * (Real.cos (k * x) ^ 2 + Real.sin (k * x) ^ 2) := by ring
    rw [hA x hx, hB x hx, Real.cos_sq_add_sin_sq, mul_one] at hc
    rw [← hc]; dsimp [a₁, a₂]; field_simp [hk]; ring
  obtain ⟨a₃, a₄, ha⟩ := exists_affine_add_of_deriv2_eq hs hsc
    (fun x ↦ -a₁ * k * Real.sin (k * x) + a₂ * k * Real.cos (k * x))
    (fun x ↦ -a₁ * k ^ 2 * Real.cos (k * x) - a₂ * k ^ 2 * Real.sin (k * x)) hf
    (fun x ↦ ((((hasDerivAt_id' x).const_mul k).cos.const_mul a₁).add
      (((hasDerivAt_id' x).const_mul k).sin.const_mul a₂)).congr_deriv (by ring))
    (fun x ↦ ((((hasDerivAt_id' x).const_mul k).sin.const_mul (-a₁ * k)).add
      (((hasDerivAt_id' x).const_mul k).cos.const_mul (a₂ * k))).congr_deriv (by ring)) hg_eq
  exact ⟨a₁, a₂, a₃, a₄, ha⟩

private lemma exists_exp_affine_of_deriv4_eq_sq {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f s) {k : ℝ} (hk : k ≠ 0)
    (h4 : ∀ x ∈ s, deriv (deriv (deriv (deriv f))) x = k ^ 2 * deriv (deriv f) x) :
    ∃ α₁ α₂ a₃ a₄ : ℝ, ∀ x ∈ s,
      f x = α₁ * Real.exp (k * x) + α₂ * Real.exp (-k * x) + a₃ * x + a₄ := by
  let g : ℝ → ℝ := deriv (deriv f)
  have hg_cd : ContDiffOn ℝ 2 g s :=
    (hf.deriv_of_isOpen hs (m := 3) (by norm_num)).deriv_of_isOpen hs (m := 2) (by norm_num)
  have hdg_cd : ContDiffOn ℝ 1 (deriv g) s := hg_cd.deriv_of_isOpen hs (m := 1) (by norm_num)
  have hode : ∀ c, c = k ∨ c = -k →
      ∃ C : ℝ, ∀ x ∈ s, deriv g x + c * g x = C * Real.exp (c * x) := fun c hc ↦
    exists_exp_of_deriv_eq_mul hs hsc
      (hdg_cd.add (contDiffOn_const.mul (hg_cd.of_le (by norm_num)))) c fun x hx ↦ by
      have hd := (hasDerivAt_deriv3_of_cd4 hs hf hx).add
        ((hasDerivAt_deriv2_of_cd4 hs hf hx).const_mul c)
      have hc2 : c ^ 2 = k ^ 2 := by rcases hc with rfl | rfl <;> ring
      change deriv (deriv (deriv (deriv f)) + fun y ↦ c * deriv (deriv f) y) x = _
      rw [hd.deriv]; change deriv (deriv g) x + c * deriv g x = c * (deriv g x + c * g x)
      rw [h4 x hx, ← hc2]; ring
  obtain ⟨C₁, hC₁⟩ := hode k (Or.inl rfl); obtain ⟨C₂, hC₂⟩ := hode (-k) (Or.inr rfl)
  let α₁ : ℝ := C₁ / (2 * k ^ 3); let α₂ : ℝ := -C₂ / (2 * k ^ 3)
  have hg_eq : ∀ x ∈ s, g x = α₁ * k ^ 2 * Real.exp (k * x) +
      α₂ * k ^ 2 * Real.exp (-k * x) := fun x hx ↦ by
    have hsub : 2 * k * g x = C₁ * Real.exp (k * x) - C₂ * Real.exp (-k * x) := by
      linarith [hC₁ x hx, hC₂ x hx]
    dsimp [α₁, α₂]; field_simp [hk]; rw [neg_mul] at hsub; linear_combination hsub
  obtain ⟨a₃, a₄, ha⟩ := exists_affine_add_of_deriv2_eq hs hsc
    (fun x ↦ α₁ * k * Real.exp (k * x) - α₂ * k * Real.exp (-k * x))
    (fun x ↦ α₁ * k ^ 2 * Real.exp (k * x) + α₂ * k ^ 2 * Real.exp (-k * x)) hf
    (fun x ↦ ((((hasDerivAt_id' x).const_mul k).exp.const_mul α₁).add
      (((hasDerivAt_id' x).const_mul (-k)).exp.const_mul α₂)).congr_deriv (by ring))
    (fun x ↦ ((((hasDerivAt_id' x).const_mul k).exp.const_mul (α₁ * k)).sub
      (((hasDerivAt_id' x).const_mul (-k)).exp.const_mul (α₂ * k))).congr_deriv (by ring)) hg_eq
  exact ⟨α₁, α₂, a₃, a₄, ha⟩

end Helpers

/-! ### Part 1: Section 4.2 classification for `m = -k² < 0` -/

section TrigClassification

private lemma trig_coeffs_of_eq33 {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : k ≠ 0) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ} (hb12 : b₁ ^ 2 + b₂ ^ 2 ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = a₁ * Real.cos (k * u) + a₂ * Real.sin (k * u) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = b₁ * Real.cos (k * v) + b₂ * Real.sin (k * v) + b₃ * v + b₄) :
    b₃ = a₃ ∧ a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2 := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, _, hV, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hX', hX'', hX'''⟩ := trig_combo_derivs hU hX_eq
  obtain ⟨hY', hY'', hY'''⟩ := trig_combo_derivs hV hY_eq
  have heq_uv : ∀ u ∈ U, ∀ v ∈ V, k * (a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 - b₂ ^ 2) +
      (b₃ - a₃) * (a₁ * Real.sin (k * u) - a₂ * Real.cos (k * u) +
        b₁ * Real.sin (k * v) - b₂ * Real.cos (k * v)) = 0 := fun u hu v hv ↦ by
    have he33 := eq33_of_planeSectionZero hP hu hv
    rw [hX' u hu, hX'' u hu, hX''' u hu, hY' v hv, hY'' v hv, hY''' v hv] at he33
    have hfac : k ^ 3 * (k * (a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 - b₂ ^ 2) +
        (b₃ - a₃) * (a₁ * Real.sin (k * u) - a₂ * Real.cos (k * u) +
          b₁ * Real.sin (k * v) - b₂ * Real.cos (k * v))) = 0 := by
      linear_combination he33 - k ^ 4 * (a₁ ^ 2 + a₂ ^ 2) * Real.cos_sq_add_sin_sq (k * u) +
        k ^ 4 * (b₁ ^ 2 + b₂ ^ 2) * Real.cos_sq_add_sin_sq (k * v)
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hk)
  obtain ⟨u₀, hu₀⟩ := hUne; obtain ⟨v₀, hv₀⟩ := hVne
  let C := k * (a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 - b₂ ^ 2) +
    (b₃ - a₃) * (a₁ * Real.sin (k * u₀) - a₂ * Real.cos (k * u₀))
  let F : ℝ → ℝ := fun v ↦ C + (b₃ - a₃) * (b₁ * Real.sin (k * v) - b₂ * Real.cos (k * v))
  have hkv : AnalyticOnNhd ℝ (fun v ↦ k * v) Set.univ := analyticOnNhd_const.mul analyticOnNhd_id
  have hF_an : AnalyticOnNhd ℝ F Set.univ := analyticOnNhd_const.add (analyticOnNhd_const.mul
    ((analyticOnNhd_const.mul (Real.analyticOnNhd_sin.comp hkv (mapsTo_univ _ _))).sub
      (analyticOnNhd_const.mul (Real.analyticOnNhd_cos.comp hkv (mapsTo_univ _ _)))))
  have hF_all := analytic_eq_zero_univ_of_eq_zero_on hV ⟨v₀, hv₀⟩ hF_an fun v hv ↦ by
    dsimp [F, C]; linarith [heq_uv u₀ hu₀ v hv]
  have h0 := hF_all 0; have hpi := hF_all (Real.pi / k); have hpi2 := hF_all (Real.pi / (2 * k))
  dsimp [F] at h0 hpi hpi2
  rw [mul_zero, Real.sin_zero, Real.cos_zero] at h0
  rw [mul_div_cancel₀ _ hk, Real.sin_pi, Real.cos_pi] at hpi
  rw [show k * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp [hk],
    Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi2
  have hb1 : (b₃ - a₃) * b₁ = 0 := by linarith
  have hb2 : (b₃ - a₃) * b₂ = 0 := by linarith
  have hsq : (b₃ - a₃) ^ 2 * (b₁ ^ 2 + b₂ ^ 2) = 0 := by
    linear_combination ((b₃ - a₃) * b₁) * hb1 + ((b₃ - a₃) * b₂) * hb2
  have hb3 : b₃ = a₃ := by linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hb12)]
  have he_v0 := heq_uv u₀ hu₀ v₀ hv₀; rw [hb3, sub_self, zero_mul, add_zero] at he_v0
  exact ⟨hb3, by linarith [(mul_eq_zero.mp he_v0).resolve_left hk]⟩

private lemma trig_polar_pair {a₁ a₂ b₁ b₂ : ℝ} (ha12 : a₁ ^ 2 + a₂ ^ 2 ≠ 0)
    (heq : a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2) :
    ∃ r d₁ d₂ : ℝ, 0 < r ∧
      (∀ t : ℝ, a₁ * Real.cos t + a₂ * Real.sin t = r * Real.cos (t - d₁)) ∧
      (∀ t : ℝ, b₁ * Real.cos t + b₂ * Real.sin t = r * Real.cos (t - d₂)) := by
  let r := √(a₁ ^ 2 + a₂ ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha12.symm)
  have hpol : ∀ a b : ℝ, a ^ 2 + b ^ 2 = r ^ 2 →
      ∃ d : ℝ, ∀ t : ℝ, a * Real.cos t + b * Real.sin t = r * Real.cos (t - d) := fun a b h ↦ by
    let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    have hnr : ‖z‖ = r := by rw [Complex.norm_add_mul_I a b, h, Real.sqrt_sq hrpos.le]
    refine ⟨Complex.arg z, fun t ↦ ?_⟩
    rw [← show r * Real.cos (Complex.arg z) = a by simpa [z, hnr] using Complex.norm_mul_cos_arg z,
      ← show r * Real.sin (Complex.arg z) = b by simpa [z, hnr] using Complex.norm_mul_sin_arg z,
      Real.cos_sub]; ring
  have hr2 : r ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨d₁, hd₁⟩ := hpol a₁ a₂ hr2.symm; obtain ⟨d₂, hd₂⟩ := hpol b₁ b₂ (heq ▸ hr2.symm)
  exact ⟨r, d₁, d₂, hrpos, hd₁, hd₂⟩

private lemma trig_Z_solve {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k r d₁ d₂ a₃ a₄ b₄ : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : k ≠ 0) (hr : r ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = r * Real.cos (k * u - d₁) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = r * Real.cos (k * v - d₂) + a₃ * v + b₄) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cos (k * w + d₁ + d₂)) := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, hUc, hV, hVc, _, _, _, _, hZ, hZpos, hsum, _⟩
  obtain ⟨_, hX'', hX'''⟩ := trig_shift_derivs hU hX_eq
  obtain ⟨_, hY'', hY'''⟩ := trig_shift_derivs hV hY_eq
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV; have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  have hode : ∀ w ∈ W₁, k * Z w * Real.sin ((k * w + d₁ + d₂) / 2) +
      deriv Z w * Real.cos ((k * w + d₁ + d₂) / 2) = 0 := fun w hw ↦ by
    obtain ⟨u₀, δ, hδ, hI_U, hI_V⟩ := exists_open_interval_around_negSum hU hV hw
    let I₀ := Set.Ioo (u₀ - δ) (u₀ + δ); have hu₀ : u₀ ∈ I₀ := ⟨by linarith, by linarith⟩
    have hprod : ∀ u ∈ I₀, Real.cos ((k * (2 * u + w) - d₁ + d₂) / 2) *
        (k * Z w * Real.sin ((k * w + d₁ + d₂) / 2) +
          deriv Z w * Real.cos ((k * w + d₁ + d₂) / 2)) = 0 := fun u hu ↦ by
      have he32 := eq32_of_planeSectionZero hP (hI_U hu) (hI_V u hu)
      rw [show -u - (-u - w) = w by ring, hX'' u (hI_U hu), hX''' u (hI_U hu),
        hY'' (-u - w) (hI_V u hu), hY''' (-u - w) (hI_V u hu),
        show k * (-u - w) - d₂ = -(k * u + k * w + d₂) by ring, Real.cos_neg, Real.sin_neg] at he32
      have hcc := Real.cos_add_cos (k * u - d₁) (k * u + k * w + d₂)
      have hss := Real.sin_sub_sin (k * u - d₁) (k * u + k * w + d₂)
      rw [show (k * u - d₁ + (k * u + k * w + d₂)) / 2 = (k * (2 * u + w) - d₁ + d₂) / 2 by ring,
        show (k * u - d₁ - (k * u + k * w + d₂)) / 2 = -((k * w + d₁ + d₂) / 2) by ring] at hcc hss
      rw [Real.cos_neg] at hcc; rw [Real.sin_neg] at hss
      have hmul : (-2 * r * k ^ 2) * (Real.cos ((k * (2 * u + w) - d₁ + d₂) / 2) *
          (k * Z w * Real.sin ((k * w + d₁ + d₂) / 2) +
            deriv Z w * Real.cos ((k * w + d₁ + d₂) / 2))) = 0 := by
        linear_combination he32 - r * k ^ 3 * Z w * hss + r * k ^ 2 * deriv Z w * hcc
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hr) (pow_ne_zero 2 hk))
    have hex : ∃ u ∈ I₀, Real.cos ((k * (2 * u + w) - d₁ + d₂) / 2) ≠ 0 := by
      by_contra hvan; push Not at hvan
      have hd := ((((((hasDerivAt_id' u₀).const_mul 2).add_const w).const_mul k).sub_const
        d₁).add_const d₂ |>.div_const 2).congr_deriv (by ring) |>.cos.deriv
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) hvan),
        deriv_const] at hd
      have hsin0 : Real.sin ((k * (2 * u₀ + w) - d₁ + d₂) / 2) = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_right hk
      have hsq := Real.cos_sq_add_sin_sq ((k * (2 * u₀ + w) - d₁ + d₂) / 2)
      rw [hvan u₀ hu₀, hsin0] at hsq; norm_num at hsq
    obtain ⟨u, hu, hcosne⟩ := hex; exact (mul_eq_zero.mp (hprod u hu)).resolve_left hcosne
  have hcos_ne : ∀ w ∈ W₁, Real.cos ((k * w + d₁ + d₂) / 2) ≠ 0 := fun w hw hcos0 ↦ by
    have hsq := Real.cos_sq_add_sin_sq ((k * w + d₁ + d₂) / 2); rw [hcos0] at hsq
    have hsin_ne : Real.sin ((k * w + d₁ + d₂) / 2) ≠ 0 := fun h0 ↦ by
      rw [h0] at hsq; norm_num at hsq
    have he := hode w hw; rw [hcos0, mul_zero, add_zero] at he
    exact mul_ne_zero hk (hZpos w (hW₁sub hw)).ne' ((mul_eq_zero.mp he).resolve_right hsin_ne)
  have hden_pos : ∀ w ∈ W₁, 0 < 1 + Real.cos (k * w + d₁ + d₂) := fun w hw ↦ by
    rw [one_add_cos_eq]; exact mul_pos two_pos (sq_pos_of_ne_zero (hcos_ne w hw))
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hW₁ (ordConnected_negSumSet hUc hVc)
    (g := fun w ↦ Z w / (1 + Real.cos (k * w + d₁ + d₂))) fun w hw ↦ by
      have hden : HasDerivAt (fun t ↦ 1 + Real.cos (k * t + d₁ + d₂))
          (-k * Real.sin (k * w + d₁ + d₂)) w :=
        ((hasDerivAt_aff_add k d₁ d₂ w).cos.const_add 1).congr_deriv (by ring)
      refine ((hasDerivAt_of_cd4 hW₁ (hZ.mono hW₁sub) hw).div hden
        (hden_pos w hw).ne').congr_deriv ?_
      have hsin_eq := Real.sin_two_mul ((k * w + d₁ + d₂) / 2)
      rw [show 2 * ((k * w + d₁ + d₂) / 2) = k * w + d₁ + d₂ by ring] at hsin_eq
      have hnum : deriv Z w * (1 + Real.cos (k * w + d₁ + d₂)) -
          Z w * (-k * Real.sin (k * w + d₁ + d₂)) = 0 := by
        rw [one_add_cos_eq, hsin_eq]
        linear_combination 2 * Real.cos ((k * w + d₁ + d₂) / 2) * hode w hw
      rw [hnum, zero_div]
  obtain ⟨w₀, hw₀⟩ := nonempty_negSumSet hUne hVne
  exact ⟨c₁, (hc₁ w₀ hw₀) ▸ div_pos (hZpos w₀ (hW₁sub hw₀)) (hden_pos w₀ hw₀),
    fun w hw ↦ (div_eq_iff (hden_pos w hw).ne').mp (hc₁ w hw)⟩

private lemma trig_elim_a3_Lambda_b4 {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k r d₁ d₂ a₃ a₄ b₄ c₁ : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : k ≠ 0) (hc₁ : 0 < c₁)
    (hX_eq : ∀ u ∈ U, X u = r * Real.cos (k * u - d₁) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = r * Real.cos (k * v - d₂) + a₃ * v + b₄)
    (hZ_eq : ∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cos (k * w + d₁ + d₂))) :
    Λ' = 0 ∧ a₃ = 0 ∧ b₄ = -a₄ := by
  rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, _, hV, _, _, _, _, _, _, hZpos, hsum, heq0⟩
  have hX' := (trig_shift_derivs hU hX_eq).1; have hY' := (trig_shift_derivs hV hY_eq).1
  have hZ' : ∀ w ∈ negSumSet U V, deriv Z w = -c₁ * k * Real.sin (k * w + d₁ + d₂) :=
    fun w hw ↦ by
      rw [deriv_eq_on_open (isOpen_negSumSet hV) hZ_eq hw]
      exact (((hasDerivAt_aff_add k d₁ d₂ w).cos.const_add 1).const_mul c₁ |>.congr_deriv
        (by ring)).deriv
  let P₁ : ℝ → ℝ := fun w ↦ c₁ * (a₃ * (2 + 2 * Real.cos (k * w + d₁ + d₂) +
      k * w * Real.sin (k * w + d₁ + d₂)) - (a₄ + b₄) * k * Real.sin (k * w + d₁ + d₂))
  let Φ : ℝ → ℝ := fun w ↦ P₁ w ^ 2 - Λ' ^ 2 * c₁ ^ 3 * (1 + Real.cos (k * w + d₁ + d₂)) ^ 3
  have hlin_an : AnalyticOnNhd ℝ (fun w ↦ k * w + d₁ + d₂) Set.univ :=
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).add analyticOnNhd_const
  have hcos_an := Real.analyticOnNhd_cos.comp hlin_an (mapsTo_univ _ _)
  have hsin_an := Real.analyticOnNhd_sin.comp hlin_an (mapsTo_univ _ _)
  have hΦ_an : AnalyticOnNhd ℝ Φ Set.univ :=
    (((analyticOnNhd_const.mul ((analyticOnNhd_const.mul ((analyticOnNhd_const.add
      (analyticOnNhd_const.mul hcos_an)).add ((analyticOnNhd_const.mul analyticOnNhd_id).mul
      hsin_an))).sub (analyticOnNhd_const.mul hsin_an))).pow 2).sub
      (analyticOnNhd_const.mul ((analyticOnNhd_const.add hcos_an).pow 3)))
  have hΦ_all := analytic_eq_zero_univ_of_eq_zero_on (isOpen_negSumSet hV)
    (nonempty_negSumSet hUne hVne) hΦ_an fun w hw ↦ by
    have hww := hw; rw [mem_negSumSet_iff] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩; set ww := -u - v
    have he0 := heq0 u hu v hv; have huv : u + v = -ww := by ring
    refine sq_sub_mul_pow_three_eq_zero (hZpos ww (negSumSet_subset hsum hww)).le
      (hZ_eq ww hww) ?_
    rw [hX' u hu, hX_eq u hu, hY' v hv, hY_eq v hv, hZ_eq ww hww, hZ' ww hww] at he0
    set α := k * u - d₁; set θ := k * ww + d₁ + d₂
    have hβ : k * v - d₂ = -(α + θ) := by dsimp [α, θ]; linear_combination -k * huv
    rw [hβ, Real.cos_neg, Real.sin_neg, Real.cos_add α θ, Real.sin_add α θ] at he0
    rw [hZ_eq ww hww]; dsimp [P₁]
    linear_combination he0 - c₁ * a₃ * k * Real.sin θ * huv -
      r * k * c₁ * Real.sin α * Real.cos_sq_add_sin_sq θ
  let w0 := (Real.pi / 2 - d₁ - d₂) / k
  have hev (n : ℕ) : (c₁ * (a₃ * (2 + k * w0 + 2 * (n : ℝ) * Real.pi) - (a₄ + b₄) * k)) ^ 2 =
      Λ' ^ 2 * c₁ ^ 3 := by
    have h0 := hΦ_all ((Real.pi / 2 - d₁ - d₂ + 2 * (n : ℝ) * Real.pi) / k)
    have harg : k * ((Real.pi / 2 - d₁ - d₂ + 2 * (n : ℝ) * Real.pi) / k) + d₁ + d₂ =
        Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by field_simp [hk]; ring
    dsimp [Φ, P₁] at h0
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two, show k * ((Real.pi / 2 - d₁ - d₂ + 2 * (n : ℝ) * Real.pi) / k) =
        k * w0 + 2 * (n : ℝ) * Real.pi by dsimp [w0]; field_simp [hk]] at h0; linarith
  set A := c₁ * (a₃ * (2 + k * w0) - (a₄ + b₄) * k); set B := c₁ * a₃ * (2 * Real.pi)
  have h0' : A ^ 2 = Λ' ^ 2 * c₁ ^ 3 := by simpa [A] using hev 0
  have h1' : (A + B) ^ 2 = Λ' ^ 2 * c₁ ^ 3 := by
    have h := hev 1; simp only [Nat.cast_one] at h; linear_combination h
  have h2' : (A + 2 * B) ^ 2 = Λ' ^ 2 * c₁ ^ 3 := by
    have h := hev 2; simp only [Nat.cast_ofNat] at h; linear_combination h
  have ha3 : a₃ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith : B ^ 2 = 0))).resolve_right
      (mul_ne_zero two_ne_zero Real.pi_ne_zero))).resolve_left hc₁.ne'
  have hΛ : Λ' = 0 := by
    have h0 := hΦ_all ((-d₁ - d₂) / k); dsimp [Φ, P₁] at h0
    rw [show k * ((-d₁ - d₂) / k) + d₁ + d₂ = 0 by field_simp [hk]; ring, Real.cos_zero,
      Real.sin_zero, ha3] at h0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : Λ' ^ 2 * c₁ ^ 3 = 0)).resolve_right
      (pow_ne_zero 3 hc₁.ne'))
  have hb4 : b₄ = -a₄ := by
    rw [hΛ, zero_pow two_ne_zero, zero_mul] at h0'
    have hmul : c₁ * (a₄ + b₄) * k = 0 :=
      neg_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [A, ha3, mul_assoc] using h0'))
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk)).resolve_left hc₁.ne']
  exact ⟨hΛ, ha3, hb4⟩

/-- **Section 4.2 classification (`m = -k² < 0`)**: under `PlaneSectionZero U V W X Y Z Λ'`
with `U, V` nonempty, `X'' ≠ 0` on `U`, `Y'' ≠ 0` on `V`, `k ≠ 0`, and `X'''' = -k² X''`,
`Y'''' = -k² Y''`, we must have `Λ' = 0` and `(X, Y, Z)` is given by system `\eqref{ss1}`. -/
theorem classification_step2_m_lt_zero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u ≠ 0) (hY'' : ∀ v ∈ V, deriv (deriv Y) v ≠ 0)
    (hk : k ≠ 0)
    (hX4 : ∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = -(k ^ 2) * deriv (deriv X) u)
    (hY4 : ∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = -(k ^ 2) * deriv (deriv Y) v) :
    Λ' = 0 ∧ ∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
      (∀ u ∈ U, X u = r * Real.cos (k * u - d₁) + a₄) ∧
      (∀ v ∈ V, Y v = r * Real.cos (k * v - d₂) - a₄) ∧
      (∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cos (k * w + d₁ + d₂))) := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, hUc, hV, hVc, _, _, hX, hY, _, _, _, _⟩
  obtain ⟨a₁, a₂, a₃, a₄, hX_eq⟩ := exists_trig_affine_of_deriv4_eq_neg_sq hU hUc hX hk hX4
  obtain ⟨b₁, b₂, b₃, b₄, hY_eq⟩ := exists_trig_affine_of_deriv4_eq_neg_sq hV hVc hY hk hY4
  obtain ⟨u₀, hu₀⟩ := id hUne; obtain ⟨v₀, hv₀⟩ := id hVne
  have ha12 : a₁ ^ 2 + a₂ ^ 2 ≠ 0 := fun h0 ↦ by
    have hX2 := (trig_combo_derivs hU hX_eq).2.1 u₀ hu₀
    rw [show a₁ = 0 by nlinarith, show a₂ = 0 by nlinarith] at hX2
    exact hX'' u₀ hu₀ (by simpa using hX2)
  have hb12 : b₁ ^ 2 + b₂ ^ 2 ≠ 0 := fun h0 ↦ by
    have hY2 := (trig_combo_derivs hV hY_eq).2.1 v₀ hv₀
    rw [show b₁ = 0 by nlinarith, show b₂ = 0 by nlinarith] at hY2
    exact hY'' v₀ hv₀ (by simpa using hY2)
  obtain ⟨hb3, hsq⟩ := trig_coeffs_of_eq33 hP hUne hVne hk hb12 hX_eq hY_eq
  obtain ⟨r, d₁, d₂, hrpos, hr1, hr2⟩ := trig_polar_pair ha12 hsq
  have hXr : ∀ u ∈ U, X u = r * Real.cos (k * u - d₁) + a₃ * u + a₄ := fun u hu ↦ by
    rw [hX_eq u hu, hr1 (k * u)]
  have hYr : ∀ v ∈ V, Y v = r * Real.cos (k * v - d₂) + a₃ * v + b₄ := fun v hv ↦ by
    rw [hY_eq v hv, hr2 (k * v), hb3]
  obtain ⟨c₁, hc₁pos, hZ_eq⟩ := trig_Z_solve hP hUne hVne hk hrpos.ne' hXr hYr
  obtain ⟨hΛ, ha3, hb4⟩ := trig_elim_a3_Lambda_b4 hP hUne hVne hk hc₁pos hXr hYr hZ_eq
  exact ⟨hΛ, r, d₁, d₂, a₄, c₁, hrpos.ne', hc₁pos,
    fun u hu ↦ by rw [hXr u hu, ha3, zero_mul, add_zero],
    fun v hv ↦ by rw [hYr v hv, ha3, zero_mul, add_zero, hb4]; ring, hZ_eq⟩

end TrigClassification

/-! ### Part 2: Section 4.3 classification for `m = k² > 0` -/

section HyperbolicClassification

private lemma hyp_coeffs_of_eq33 {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : k ≠ 0) {α₁ α₂ a₃ a₄ β₁ β₂ b₃ b₄ : ℝ} (hα : α₁ ≠ 0 ∨ α₂ ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = α₁ * Real.exp (k * u) + α₂ * Real.exp (-k * u) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = β₁ * Real.exp (k * v) + β₂ * Real.exp (-k * v) + b₃ * v + b₄) :
    b₃ = a₃ ∧ α₁ * α₂ = β₁ * β₂ := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, _, hV, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hX', hX'', hX'''⟩ := exp_combo_derivs hU hX_eq
  obtain ⟨hY', hY'', hY'''⟩ := exp_combo_derivs hV hY_eq
  have heq_uv : ∀ u ∈ U, ∀ v ∈ V, 4 * k * (α₁ * α₂ - β₁ * β₂) +
      (b₃ - a₃) * (α₁ * Real.exp (k * u) - α₂ * Real.exp (-k * u) +
        β₁ * Real.exp (k * v) - β₂ * Real.exp (-k * v)) = 0 := fun u hu v hv ↦ by
    have he33 := eq33_of_planeSectionZero hP hu hv
    rw [hX' u hu, hX'' u hu, hX''' u hu, hY' v hv, hY'' v hv, hY''' v hv] at he33
    have hfac : k ^ 3 * (4 * k * (α₁ * α₂ - β₁ * β₂) +
        (b₃ - a₃) * (α₁ * Real.exp (k * u) - α₂ * Real.exp (-k * u) +
          β₁ * Real.exp (k * v) - β₂ * Real.exp (-k * v))) = 0 := by
      linear_combination he33 - 4 * k ^ 4 * α₁ * α₂ * exp_neg_mul_cancel k u +
        4 * k ^ 4 * β₁ * β₂ * exp_neg_mul_cancel k v
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hk)
  obtain ⟨u₀, hu₀⟩ := hUne; obtain ⟨v₀, hv₀⟩ := hVne
  let C := 4 * k * (α₁ * α₂ - β₁ * β₂) +
    (b₃ - a₃) * (β₁ * Real.exp (k * v₀) - β₂ * Real.exp (-k * v₀))
  let F : ℝ → ℝ := fun u ↦ C + (b₃ - a₃) * (α₁ * Real.exp (k * u) - α₂ * Real.exp (-k * u))
  have hF_an : AnalyticOnNhd ℝ F Set.univ := analyticOnNhd_const.add (analyticOnNhd_const.mul
    ((analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).rexp).sub
      (analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).rexp)))
  have hF_all := analytic_eq_zero_univ_of_eq_zero_on hU ⟨u₀, hu₀⟩ hF_an fun u hu ↦ by
    dsimp [F, C]; linarith [heq_uv u hu v₀ hv₀]
  have hev (p : ℝ) (hp : 0 < p) : C + (b₃ - a₃) * α₁ * p - (b₃ - a₃) * α₂ * p⁻¹ = 0 := by
    have h0 := hF_all (Real.log p / k); dsimp [F] at h0
    rw [mul_div_cancel₀ _ hk, neg_mul, mul_div_cancel₀ _ hk, Real.exp_neg, Real.exp_log hp] at h0
    linarith
  have h1 := hev 1 one_pos; have h2 := hev 2 two_pos; have h4 := hev 4 (by norm_num)
  norm_num at h1 h2 h4
  have hb3 : b₃ = a₃ := by
    rcases hα with hα₁ | hα₂
    · linarith [(mul_eq_zero.mp (by linarith : (b₃ - a₃) * α₁ = 0)).resolve_right hα₁]
    · linarith [(mul_eq_zero.mp (by linarith : (b₃ - a₃) * α₂ = 0)).resolve_right hα₂]
  have he_v0 := heq_uv u₀ hu₀ v₀ hv₀; rw [hb3, sub_self, zero_mul, add_zero] at he_v0
  exact ⟨hb3, by linarith [(mul_eq_zero.mp he_v0).resolve_left (mul_ne_zero (by norm_num) hk)]⟩

private lemma hyp_eq32_exp_system {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hk : k ≠ 0) {α₁ α₂ a₃ a₄ β₁ β₂ b₄ : ℝ}
    (hX_eq : ∀ u ∈ U, X u = α₁ * Real.exp (k * u) + α₂ * Real.exp (-k * u) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = β₁ * Real.exp (k * v) + β₂ * Real.exp (-k * v) + a₃ * v + b₄) :
    ∀ w ∈ negSumSet U V,
      (k * Z w * (α₁ - β₂ * Real.exp (k * w)) + deriv Z w * (α₁ + β₂ * Real.exp (k * w)) = 0) ∧
      (k * Z w * (-α₂ + β₁ * Real.exp (-k * w)) + deriv Z w * (α₂ + β₁ * Real.exp (-k * w)) = 0) :=
  fun w hw ↦ by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, _, hV, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, hX'', hX'''⟩ := exp_combo_derivs hU hX_eq
  obtain ⟨_, hY'', hY'''⟩ := exp_combo_derivs hV hY_eq
  obtain ⟨u₀, δ, hδ, hI_U, hI_V⟩ := exists_open_interval_around_negSum hU hV hw
  let I₀ := Set.Ioo (u₀ - δ) (u₀ + δ); have hu₀ : u₀ ∈ I₀ := ⟨by linarith, by linarith⟩
  let A := k * Z w * (α₁ - β₂ * Real.exp (k * w)) + deriv Z w * (α₁ + β₂ * Real.exp (k * w))
  let B := k * Z w * (-α₂ + β₁ * Real.exp (-k * w)) + deriv Z w * (α₂ + β₁ * Real.exp (-k * w))
  have hF : ∀ u ∈ I₀, A * Real.exp (k * u) + B * Real.exp (-k * u) = 0 := fun u hu ↦ by
    have he32 := eq32_of_planeSectionZero hP (hI_U hu) (hI_V u hu)
    rw [show -u - (-u - w) = w by ring, hX'' u (hI_U hu), hX''' u (hI_U hu),
      hY'' (-u - w) (hI_V u hu), hY''' (-u - w) (hI_V u hu),
      show Real.exp (k * (-u - w)) = Real.exp (-k * w) * Real.exp (-k * u) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-k * (-u - w)) = Real.exp (k * w) * Real.exp (k * u) by
        rw [← Real.exp_add]; congr 1; ring] at he32
    exact (mul_eq_zero.mp (by dsimp [A, B]; linear_combination he32 :
      k ^ 2 * (A * Real.exp (k * u) + B * Real.exp (-k * u)) = 0)).resolve_left (pow_ne_zero 2 hk)
  have hd0 : deriv (fun u ↦ A * Real.exp (k * u) + B * Real.exp (-k * u)) u₀ = 0 := by
    rw [deriv_eq_on_open isOpen_Ioo hF hu₀, deriv_const']
  have hF' : deriv (fun u ↦ A * Real.exp (k * u) + B * Real.exp (-k * u)) u₀ =
      k * (A * Real.exp (k * u₀) - B * Real.exp (-k * u₀)) :=
    (((hasDerivAt_exp_combo A B k 0 0 u₀).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)).deriv
  have h0_val := hF u₀ hu₀
  have hdiff_val : A * Real.exp (k * u₀) - B * Real.exp (-k * u₀) = 0 :=
    (mul_eq_zero.mp (hF' ▸ hd0)).resolve_left hk
  exact ⟨(mul_eq_zero.mp (by linarith : A * Real.exp (k * u₀) = 0)).resolve_right
      (Real.exp_ne_zero _),
    (mul_eq_zero.mp (by linarith : B * Real.exp (-k * u₀) = 0)).resolve_right (Real.exp_ne_zero _)⟩

private lemma hyp_exp_same_solve {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k' α β a₃ a₄ b₄ : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk' : k' ≠ 0) (hX_eq : ∀ u ∈ U, X u = α * Real.exp (k' * u) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = β * Real.exp (k' * v) + a₃ * v + b₄)
    (hZ_ode : ∀ w ∈ negSumSet U V, deriv Z w = -k' * Z w) :
    Λ' = 0 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      (∀ u ∈ U, X u = α * Real.exp (k' * u) + a₄) ∧
      (∀ v ∈ V, Y v = β * Real.exp (k' * v) - a₄) ∧
      (∀ w ∈ negSumSet U V, Z w = c₁ * Real.exp (-k' * w)) := by
  rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, hUc, hV, hVc, _, _, _, _, hZ, hZpos, hsum, heq0⟩
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV; have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  obtain ⟨c₁, hc₁⟩ := exists_exp_of_deriv_eq_mul hW₁ (ordConnected_negSumSet hUc hVc)
    ((hZ.mono hW₁sub).of_le (by norm_num)) (-k') hZ_ode
  obtain ⟨w₀, hw₀⟩ := nonempty_negSumSet hUne hVne
  have hc₁pos : 0 < c₁ :=
    pos_of_mul_pos_left (hc₁ w₀ hw₀ ▸ hZpos w₀ (hW₁sub hw₀)) (Real.exp_pos _).le
  have hX' := (exp_combo_derivs hU (f := X) (α₁ := α) (α₂ := 0) (a₃ := a₃) (a₄ := a₄) (k := k')
    fun u hu ↦ by rw [hX_eq u hu, zero_mul, add_zero]).1
  have hY' := (exp_combo_derivs hV (f := Y) (α₁ := β) (α₂ := 0) (a₃ := a₃) (a₄ := b₄) (k := k')
    fun v hv ↦ by rw [hY_eq v hv, zero_mul, add_zero]).1
  have hvan : ∀ w ∈ W₁, (2 * a₃ - k' * (a₄ + b₄)) + (a₃ * k') * w +
      (Λ' * √c₁) * Real.exp ((-k' / 2) * w) = 0 := by
    rintro w hw; have hww := hw; rw [mem_negSumSet_iff] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩; set ww := -u - v
    have he0 := heq0 u hu v hv; have huv : u + v = -ww := by ring
    rw [hX' u hu, hX_eq u hu, hY' v hv, hY_eq v hv, hc₁ ww hww, hZ_ode ww hww, hc₁ ww hww,
      mul_exp_rpow_three_halves hc₁pos.le] at he0
    exact (mul_eq_zero.mp (by linear_combination he0 - c₁ * Real.exp (-k' * ww) * a₃ * k' * huv :
      c₁ * Real.exp (-k' * ww) * ((2 * a₃ - k' * (a₄ + b₄)) + (a₃ * k') * ww +
        (Λ' * √c₁) * Real.exp ((-k' / 2) * ww)) = 0)).resolve_left
      (mul_ne_zero hc₁pos.ne' (Real.exp_ne_zero _))
  obtain ⟨hA, hB, hC⟩ := eq_zero_of_const_add_mul_add_exp_eq_zero hW₁ ⟨w₀, hw₀⟩
    (fun hz ↦ hk' (by linarith)) hvan
  have ha3 : a₃ = 0 := (mul_eq_zero.mp hB).resolve_right hk'
  have hb4 : b₄ = -a₄ := by
    rw [ha3, mul_zero, zero_sub] at hA
    linarith [(mul_eq_zero.mp (neg_eq_zero.mp hA)).resolve_left hk']
  exact ⟨(mul_eq_zero.mp hC).resolve_right (Real.sqrt_pos.mpr hc₁pos).ne', c₁, hc₁pos,
    fun u hu ↦ by rw [hX_eq u hu, ha3, zero_mul, add_zero],
    fun v hv ↦ by rw [hY_eq v hv, ha3, zero_mul, add_zero, hb4]; ring, hc₁⟩

private lemma hyp_elim_a3_Lambda_b4 {U V : Set ℝ} {Z : ℝ → ℝ} {Λ' k D a₃ a₄ b₄ c₁ s : ℝ}
    (hV : IsOpen V) (hUne : U.Nonempty) (hVne : V.Nonempty) (hk : k ≠ 0) (hc₁ : 0 < c₁)
    (hZpos : ∀ w ∈ negSumSet U V, 0 < Z w)
    (hZ_eq : ∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + D) + s))
    (hP_eq : ∀ w ∈ negSumSet U V,
      c₁ * (a₃ * (2 * Real.cosh (k * w + D) + 2 * s - k * w * Real.sinh (k * w + D)) +
        (a₄ + b₄) * k * Real.sinh (k * w + D)) + Λ' * (Z w) ^ (3 / 2 : ℝ) = 0) :
    Λ' = 0 ∧ a₃ = 0 ∧ b₄ = -a₄ := by
  let P : ℝ → ℝ := fun w ↦ c₁ * (a₃ * (2 * Real.cosh (k * w + D) + 2 * s -
    k * w * Real.sinh (k * w + D)) + (a₄ + b₄) * k * Real.sinh (k * w + D))
  let Φ : ℝ → ℝ := fun w ↦ P w ^ 2 - Λ' ^ 2 * c₁ ^ 3 * (Real.cosh (k * w + D) + s) ^ 3
  have hlin_an : AnalyticOnNhd ℝ (fun w ↦ k * w + D) Set.univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have hcosh_an := Real.analyticOnNhd_cosh.comp hlin_an (mapsTo_univ _ _)
  have hsinh_an := Real.analyticOnNhd_sinh.comp hlin_an (mapsTo_univ _ _)
  have hP_an : AnalyticOnNhd ℝ P Set.univ :=
    (analyticOnNhd_const (v := c₁)).mul (((analyticOnNhd_const (v := a₃)).mul
      (((analyticOnNhd_const.mul hcosh_an).add analyticOnNhd_const).sub
        ((analyticOnNhd_const.mul analyticOnNhd_id).mul hsinh_an))).add
      ((analyticOnNhd_const (v := (a₄ + b₄) * k)).mul hsinh_an))
  have hΦ_all := analytic_eq_zero_univ_of_eq_zero_on (isOpen_negSumSet hV)
    (nonempty_negSumSet hUne hVne) ((hP_an.pow 2).sub ((analyticOnNhd_const (v := Λ' ^ 2 *
      c₁ ^ 3)).mul ((hcosh_an.add analyticOnNhd_const).pow 3))) fun w hw ↦
    sq_sub_mul_pow_three_eq_zero (hZpos w hw).le (hZ_eq w hw) (hP_eq w hw)
  let Q : ℝ → ℝ := fun t ↦ c₁ * (a₃ * ((1 + Real.exp (-2 * t)) + 2 * s * Real.exp (-t) -
    (t - D) * (1 - Real.exp (-2 * t)) / 2) + (a₄ + b₄) * k * ((1 - Real.exp (-2 * t)) / 2))
  let S : ℝ → ℝ := fun t ↦ (1 + Real.exp (-2 * t)) / 2 + s * Real.exp (-t)
  have harg (t : ℝ) : k * ((t - D) / k) + D = t := by rw [mul_div_cancel₀ _ hk]; ring
  have he1 (t : ℝ) : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hP_t (t : ℝ) : P ((t - D) / k) = Real.exp t * Q t := by
    dsimp [P, Q]; rw [harg t, mul_div_cancel₀ _ hk, Real.cosh_eq, Real.sinh_eq]
    linear_combination -c₁ * (a₃ * (1 + (t - D) / 2) - (a₄ + b₄) * k / 2) * he1 t -
      2 * c₁ * a₃ * s * exp_add_neg t
  have hR_t (t : ℝ) : Real.cosh (k * ((t - D) / k) + D) + s = Real.exp t * S t := by
    dsimp [S]; rw [harg t, Real.cosh_eq]; linear_combination -s * exp_add_neg t - he1 t / 2
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 := tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hQt : Tendsto (fun t : ℝ ↦ Q t / t) atTop (𝓝 (c₁ * (a₃ * (-1 / 2)))) := by
    have heq : (fun t : ℝ ↦ Q t / t) =ᶠ[atTop] fun t ↦ c₁ * (a₃ * ((1 + Real.exp (-2 * t)) *
        t⁻¹ + 2 * s * Real.exp (-t) * t⁻¹ - (1 - D * t⁻¹) * (1 - Real.exp (-2 * t)) / 2) +
        (a₄ + b₄) * k * ((1 - Real.exp (-2 * t)) * t⁻¹ / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp [Q]; field_simp [ht.ne']
    have hlim := (((((h2.const_add 1).mul hinv).add ((h1.const_mul (2 * s)).mul hinv)).sub
      ((((hinv.const_mul D).const_sub 1).mul (h2.const_sub 1)).div_const 2)).const_mul a₃ |>.add
      ((((h2.const_sub 1).mul hinv).div_const 2).const_mul ((a₄ + b₄) * k))).const_mul c₁
    rw [show c₁ * (a₃ * ((1 + (0 : ℝ)) * 0 + 2 * s * 0 * 0 - (1 - D * 0) * (1 - 0) / 2) +
      (a₄ + b₄) * k * ((1 - 0) * 0 / 2)) = c₁ * (a₃ * (-1 / 2)) by ring] at hlim
    exact hlim.congr' heq.symm
  have hLHS : Tendsto (fun t : ℝ ↦ Real.exp (-t) * Q t ^ 2) atTop (𝓝 0) := by
    have hmul : (fun t : ℝ ↦ Real.exp (-t) * Q t ^ 2) =ᶠ[atTop]
        fun t ↦ (t ^ 2 * Real.exp (-t)) * (Q t / t) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).mul (hQt.pow 2)
    rw [zero_mul] at h0; exact h0.congr' hmul.symm
  have hRHS_eq (t : ℝ) : Real.exp (-t) * Q t ^ 2 = Λ' ^ 2 * c₁ ^ 3 * S t ^ 3 := by
    have h0 := hΦ_all ((t - D) / k); dsimp [Φ] at h0; rw [hP_t, hR_t] at h0
    have hmul : Real.exp t ^ 3 * (Real.exp (-t) * Q t ^ 2 - Λ' ^ 2 * c₁ ^ 3 * S t ^ 3) = 0 := by
      linear_combination h0 + Real.exp t ^ 2 * Q t ^ 2 * exp_add_neg t
    linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 (Real.exp_ne_zero _))]
  have hRHS := ((((h2.const_add 1).div_const 2).add (h1.const_mul s)).pow 3).const_mul
    (Λ' ^ 2 * c₁ ^ 3)
  have hlim_eq := tendsto_nhds_unique (hLHS.congr hRHS_eq) hRHS
  rw [show ((1 + (0 : ℝ)) / 2 + s * 0) ^ 3 = (1 / 2 : ℝ) ^ 3 by ring] at hlim_eq
  have hΛ : Λ' = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
    hlim_eq.symm).resolve_right (by norm_num))).resolve_right (pow_ne_zero 3 hc₁.ne'))
  have ha3 : a₃ = 0 := by
    have hdiv : (fun t : ℝ ↦ Q t / t) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards with t
      have h0 := hΦ_all ((t - D) / k); dsimp [Φ] at h0
      rw [hΛ, zero_pow two_ne_zero, zero_mul, zero_mul, sub_zero, sq_eq_zero_iff, hP_t] at h0
      rw [(mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _), zero_div]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (tendsto_nhds_unique hQt
      (tendsto_const_nhds.congr' hdiv.symm))).resolve_left hc₁.ne')).resolve_right (by norm_num)
  have hb4 : b₄ = -a₄ := by
    have h0 := hΦ_all ((1 - D) / k); dsimp [Φ, P] at h0
    rw [hΛ, zero_pow two_ne_zero, zero_mul, zero_mul, sub_zero, sq_eq_zero_iff, harg 1, ha3,
      zero_mul, zero_add] at h0
    have h1' := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc₁.ne')).resolve_right
      (Real.sinh_pos_iff.mpr one_pos).ne'
    linarith [(mul_eq_zero.mp h1').resolve_right hk]
  exact ⟨hΛ, ha3, hb4⟩

private lemma cosh_add_s_eq_sq {s : ℝ} (hs2 : s ^ 2 = 1) (k w d₁ d₂ : ℝ) :
    2 * Real.exp (-d₁) * Real.exp (d₂ + k * w) * (Real.cosh (k * w + d₁ + d₂) + s) =
      (Real.exp (-d₁) + s * Real.exp (d₂ + k * w)) ^ 2 ∧
    2 * Real.exp (-d₁) * Real.exp (d₂ + k * w) * Real.sinh (k * w + d₁ + d₂) =
      -(Real.exp (-d₁) - s * Real.exp (d₂ + k * w)) *
        (Real.exp (-d₁) + s * Real.exp (d₂ + k * w)) := by
  have he1 : Real.exp (k * w + d₁ + d₂) * Real.exp (-d₁) = Real.exp (d₂ + k * w) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(k * w + d₁ + d₂)) * Real.exp (d₂ + k * w) = Real.exp (-d₁) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.sinh_eq]
  exact ⟨by linear_combination Real.exp (d₂ + k * w) * he1 + Real.exp (-d₁) * he2 -
      Real.exp (d₂ + k * w) ^ 2 * hs2,
    by linear_combination Real.exp (d₂ + k * w) * he1 - Real.exp (-d₁) * he2 -
      Real.exp (d₂ + k * w) ^ 2 * hs2⟩

private lemma hyp_Z_of_A_eq {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k d₁ d₂ s : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : k ≠ 0) (hs : s = 1 ∨ s = -1)
    (hA : ∀ w ∈ negSumSet U V, k * Z w * (Real.exp (-d₁) - s * Real.exp (d₂ + k * w)) +
      deriv Z w * (Real.exp (-d₁) + s * Real.exp (d₂ + k * w)) = 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) + s) := by
  rw [planeSectionZero_iff] at h
  rcases h with ⟨_, hUc, hV, hVc, _, _, _, _, hZ, hZpos, hsum, _⟩
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV; have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsum_ne : ∀ w ∈ W₁, Real.exp (-d₁) + s * Real.exp (d₂ + k * w) ≠ 0 := fun w hw h0 ↦ by
    have hdiff : Real.exp (-d₁) - s * Real.exp (d₂ + k * w) = 2 * Real.exp (-d₁) := by linarith
    have he := hA w hw; rw [h0, mul_zero, add_zero, hdiff] at he
    exact mul_ne_zero (mul_ne_zero hk (hZpos w (hW₁sub hw)).ne')
      (mul_pos two_pos (Real.exp_pos _)).ne' he
  have hden_pos : ∀ w ∈ W₁, 0 < Real.cosh (k * w + d₁ + d₂) + s := fun w hw ↦ by
    have h1 := (cosh_add_s_eq_sq hs2 k w d₁ d₂).1
    have h2 : 0 < 2 * Real.exp (-d₁) * Real.exp (d₂ + k * w) := by positivity
    have h3 : 0 < (Real.exp (-d₁) + s * Real.exp (d₂ + k * w)) ^ 2 :=
      sq_pos_of_ne_zero (hsum_ne w hw)
    nlinarith
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hW₁ (ordConnected_negSumSet hUc hVc)
    (g := fun w ↦ Z w / (Real.cosh (k * w + d₁ + d₂) + s)) fun w hw ↦ by
      have hden : HasDerivAt (fun t ↦ Real.cosh (k * t + d₁ + d₂) + s)
          (k * Real.sinh (k * w + d₁ + d₂)) w :=
        ((hasDerivAt_aff_add k d₁ d₂ w).cosh.add_const s).congr_deriv (by ring)
      refine ((hasDerivAt_of_cd4 hW₁ (hZ.mono hW₁sub) hw).div hden
        (hden_pos w hw).ne').congr_deriv ?_
      obtain ⟨hc, hsh⟩ := cosh_add_s_eq_sq hs2 k w d₁ d₂
      have huvpos : 0 < 2 * Real.exp (-d₁) * Real.exp (d₂ + k * w) := by positivity
      have hmul : 2 * Real.exp (-d₁) * Real.exp (d₂ + k * w) * (deriv Z w *
          (Real.cosh (k * w + d₁ + d₂) + s) - Z w * (k * Real.sinh (k * w + d₁ + d₂))) = 0 := by
        linear_combination deriv Z w * hc - k * Z w * hsh +
          (Real.exp (-d₁) + s * Real.exp (d₂ + k * w)) * hA w hw
      rw [(mul_eq_zero.mp hmul).resolve_left huvpos.ne', zero_div]
  obtain ⟨w₀, hw₀⟩ := nonempty_negSumSet hUne hVne
  exact ⟨c₁, (hc₁ w₀ hw₀) ▸ div_pos (hZpos w₀ (hW₁sub hw₀)) (hden_pos w₀ hw₀),
    fun w hw ↦ (div_eq_iff (hden_pos w hw).ne').mp (hc₁ w hw)⟩

private lemma hyp_exp_opp_solve {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k' α β a₃ a₄ b₄ : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk' : k' ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = α * Real.exp (k' * u) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = β * Real.exp (-k' * v) + a₃ * v + b₄)
    (hZ_ode : ∀ w ∈ negSumSet U V, k' * Z w * (α - β * Real.exp (k' * w)) +
      deriv Z w * (α + β * Real.exp (k' * w)) = 0) :
    Λ' = 0 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      (∀ u ∈ U, X u = α * Real.exp (k' * u) + a₄) ∧
      (∀ v ∈ V, Y v = β * Real.exp (-k' * v) - a₄) ∧
      (∀ w ∈ negSumSet U V,
        Z w = c₁ * (α * Real.exp (-k' / 2 * w) + β * Real.exp (k' / 2 * w)) ^ 2) := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, _, hV, _, _, _, _, _, _, hZpos, hsum, heq0⟩
  have hsg (x : ℝ) (hx : x ≠ 0) : ∃ sg : ℝ, sg ^ 2 = 1 ∧ sg * x = |x| := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos h, one_mul]⟩
  obtain ⟨s₁, hs₁2, hs₁α⟩ := hsg α hα; obtain ⟨s₂, hs₂2, hs₂β⟩ := hsg β hβ
  let s : ℝ := s₁ * s₂; let d₁ : ℝ := -Real.log |α|; let d₂ : ℝ := Real.log |β|
  have hs2 : s ^ 2 = 1 := by dsimp [s]; rw [mul_pow, hs₁2, hs₂2, mul_one]
  have hs₁β : s₁ * β = s * |β| := by dsimp [s]; rw [← hs₂β]; linear_combination -s₁ * β * hs₂2
  have hed1 : Real.exp (-d₁) = |α| := by rw [neg_neg, Real.exp_log (abs_pos.mpr hα)]
  have hed2 : Real.exp d₂ = |β| := Real.exp_log (abs_pos.mpr hβ)
  have hed1' : Real.exp d₁ = |α|⁻¹ := by
    dsimp [d₁]; rw [Real.exp_neg, Real.exp_log (abs_pos.mpr hα)]
  obtain ⟨c₁', hc₁'pos, hZ_eq⟩ := hyp_Z_of_A_eq (d₁ := d₁) (d₂ := d₂) hP hUne hVne hk'
    (sq_eq_one_iff.mp hs2) fun w hw ↦ by
      have hmul : s₁ * (k' * Z w * (α - β * Real.exp (k' * w)) +
          deriv Z w * (α + β * Real.exp (k' * w))) = 0 := by rw [hZ_ode w hw, mul_zero]
      rw [Real.exp_add, hed1, hed2]
      linear_combination hmul - (k' * Z w + deriv Z w) * hs₁α +
        (k' * Z w - deriv Z w) * Real.exp (k' * w) * hs₁β
  have hX' := (exp_combo_derivs hU (f := X) (α₁ := α) (α₂ := 0) (a₃ := a₃) (a₄ := a₄) (k := k')
    fun u hu ↦ by rw [hX_eq u hu, zero_mul, add_zero]).1
  have hY' := (exp_combo_derivs hV (f := Y) (α₁ := 0) (α₂ := β) (a₃ := a₃) (a₄ := b₄) (k := k')
    fun v hv ↦ by rw [hY_eq v hv, zero_mul, zero_add]).1
  have hZ' : ∀ w ∈ negSumSet U V, deriv Z w = c₁' * k' * Real.sinh (k' * w + d₁ + d₂) :=
    fun w hw ↦ by
      rw [deriv_eq_on_open (isOpen_negSumSet hV) hZ_eq hw]
      exact (((hasDerivAt_aff_add k' d₁ d₂ w).cosh.add_const s).const_mul c₁').deriv.trans
        (by ring)
  have hαs : α * |β| = s * β * |α| := by
    dsimp [s]; rw [← hs₁α, ← hs₂β]; linear_combination -s₂ * α * β * hs₁2
  have hαs' : β * |α| = s * α * |β| := by
    dsimp [s]; rw [← hs₁α, ← hs₂β]; linear_combination -s₁ * α * β * hs₂2
  have hP_eq : ∀ w ∈ negSumSet U V, c₁' * (a₃ * (2 * Real.cosh (k' * w + (d₁ + d₂)) + 2 * s -
      k' * w * Real.sinh (k' * w + (d₁ + d₂))) + (a₄ + b₄) * k' * Real.sinh (k' * w + (d₁ + d₂))) +
      Λ' * (Z w) ^ (3 / 2 : ℝ) = 0 := by
    rintro w hw; have hww := hw; rw [mem_negSumSet_iff] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩; set ww := -u - v; set θ := k' * ww + d₁ + d₂
    have huv : u + v = -ww := by ring
    have hev : Real.exp (-k' * v) = Real.exp (k' * u) * Real.exp (k' * ww) := by
      rw [← Real.exp_add]; congr 1; linear_combination k' * huv
    have hθp : Real.exp θ = (|β| / |α|) * Real.exp (k' * ww) := by
      dsimp [θ]; rw [show k' * ww + d₁ + d₂ = d₁ + d₂ + k' * ww by ring,
        Real.exp_add, Real.exp_add, hed1', hed2, div_eq_inv_mul]
    have hθm : Real.exp (-θ) = (|α| / |β|) * Real.exp (-k' * ww) := by
      rw [Real.exp_neg, hθp, mul_inv, ← Real.exp_neg, inv_div, neg_mul]
    have hα1 : α * (|β| / |α|) = s * β := by
      field_simp [abs_ne_zero.mpr hα]; linear_combination hαs
    have hα2 : β * (|α| / |β|) = s * α := by
      field_simp [abs_ne_zero.mpr hβ]; linear_combination hαs'
    have he0 := heq0 u hu v hv
    rw [hX' u hu, hX_eq u hu, hY' v hv, hY_eq v hv, hZ_eq ww hww, hZ' ww hww, hev] at he0
    rw [hZ_eq ww hww, show k' * ww + (d₁ + d₂) = θ by dsimp [θ]; ring]
    rw [Real.cosh_eq, Real.sinh_eq] at he0 ⊢; rw [hθp, hθm] at he0 ⊢
    linear_combination he0 - c₁' * k' * a₃ * ((|β| / |α|) * Real.exp (k' * ww) -
      (|α| / |β|) * Real.exp (-k' * ww)) / 2 * huv -
      c₁' * k' * Real.exp (k' * u) *
        (Real.exp (k' * ww) * hα1 - hα2 - β * (|α| / |β|) * exp_neg_mul_cancel k' ww)
  obtain ⟨hΛ, ha3, hb4⟩ := hyp_elim_a3_Lambda_b4 hV hUne hVne hk' hc₁'pos
    (fun w hw ↦ hZpos w (negSumSet_subset hsum hw)) (fun w hw ↦ by rw [hZ_eq w hw, add_assoc])
    hP_eq
  let c₁ : ℝ := c₁' / (2 * |α| * |β|)
  have hab : 0 < 2 * |α| * |β| := mul_pos (mul_pos two_pos (abs_pos.mpr hα)) (abs_pos.mpr hβ)
  refine ⟨hΛ, c₁, div_pos hc₁'pos hab,
    fun u hu ↦ by rw [hX_eq u hu, ha3, zero_mul, add_zero],
    fun v hv ↦ by rw [hY_eq v hv, ha3, zero_mul, add_zero, hb4]; ring, fun w hw ↦ ?_⟩
  have hcos : 2 * |α| * |β| * (Real.cosh (k' * w + d₁ + d₂) + s) =
      (α * Real.exp (-k' / 2 * w) + β * Real.exp (k' / 2 * w)) ^ 2 := by
    have hrel := (cosh_add_s_eq_sq hs2 k' w d₁ d₂).1
    rw [Real.exp_add, hed1, hed2] at hrel
    have hE1 : Real.exp (k' * w) * Real.exp (-k' / 2 * w) = Real.exp (k' / 2 * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE2 : Real.exp (k' * w) * Real.exp (-k' / 2 * w) ^ 2 = 1 := by
      rw [sq, ← mul_assoc, hE1, ← Real.exp_add, show k' / 2 * w + -k' / 2 * w = 0 by ring,
        Real.exp_zero]
    have h1 := congrArg (· * Real.exp (-k' / 2 * w) ^ 2) hrel
    rw [show 2 * |α| * (|β| * Real.exp (k' * w)) * (Real.cosh (k' * w + d₁ + d₂) + s) *
        Real.exp (-k' / 2 * w) ^ 2 = 2 * |α| * |β| * (Real.cosh (k' * w + d₁ + d₂) + s) *
          (Real.exp (k' * w) * Real.exp (-k' / 2 * w) ^ 2) by ring,
      hE2, mul_one, ← mul_pow, add_mul, mul_assoc s, mul_assoc |β|, hE1, ← mul_assoc s] at h1
    have hR : s₁ * (|α| * Real.exp (-k' / 2 * w) + s * |β| * Real.exp (k' / 2 * w)) =
        α * Real.exp (-k' / 2 * w) + β * Real.exp (k' / 2 * w) := by
      rw [← hs₁α, ← hs₁β]
      linear_combination (α * Real.exp (-k' / 2 * w) + β * Real.exp (k' / 2 * w)) * hs₁2
    rw [← hR, mul_pow, hs₁2, one_mul, ← h1]
  rw [hZ_eq w hw, ← hcos]; dsimp [c₁]; field_simp [hab.ne']

private lemma exp_combo_eq_hyp_shift {a b k u ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hab : 0 < ε * (a * b)) :
    let r := (if 0 < a then (1 : ℝ) else -1) * (2 * √(ε * (a * b)))
    let d := (1 / 2) * Real.log (ε * b / a)
    a * Real.exp (k * u) + b * Real.exp (-k * u) =
      r * ((Real.exp (k * u - d) + ε * Real.exp (-(k * u - d))) / 2) := by
  intro r d
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul, mul_zero] at hab; exact lt_irrefl 0 hab
  have hba : 0 < ε * b / a :=
    (show ε * b / a = (ε * (a * b)) / a ^ 2 by field_simp [ha0]) ▸
      div_pos hab (sq_pos_of_ne_zero ha0)
  have hed : Real.exp d = √(ε * b / a) :=
    ((Real.sqrt_eq_iff_mul_self_eq hba.le (Real.exp_pos _).le).mpr
      (by rw [← Real.exp_add, show d + d = Real.log (ε * b / a) by dsimp [d]; ring,
        Real.exp_log hba])).symm
  have hsqrt : √(ε * b / a) = √(ε * (a * b)) / |a| := by
    rw [show ε * b / a = (ε * (a * b)) / a ^ 2 by field_simp [ha0],
      Real.sqrt_div hab.le, Real.sqrt_sq_eq_abs]
  let sg : ℝ := if 0 < a then 1 else -1
  have hsga : sg * a = |a| := by
    dsimp [sg]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) ha0)]; ring
  have hsg2 : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
  have hr1' : r / 2 * Real.exp (-d) = a := by
    dsimp [r]; rw [Real.exp_neg, hed, hsqrt, inv_div]
    rw [show (if 0 < a then (1 : ℝ) else -1) * (2 * √(ε * (a * b))) / 2 *
        (|a| / √(ε * (a * b))) = sg * |a| * (√(ε * (a * b)) / √(ε * (a * b))) by
        dsimp [sg]; ring, div_self (Real.sqrt_pos.mpr hab).ne', mul_one, ← hsga]
    linear_combination a * hsg2
  have hr2' : ε * r / 2 * Real.exp d = b := by
    dsimp [r]; rw [hed, hsqrt, show ε * ((if 0 < a then (1 : ℝ) else -1) *
        (2 * √(ε * (a * b)))) / 2 * (√(ε * (a * b)) / |a|) =
        ε * sg * (√(ε * (a * b)) ^ 2) / |a| by dsimp [sg]; ring,
      Real.sq_sqrt hab.le, div_eq_iff (abs_ne_zero.mpr ha0), ← hsga]
    linear_combination sg * a * b * hε2
  rw [show k * u - d = -d + k * u by ring, show -(-d + k * u) = d + (-k * u) by ring,
    Real.exp_add, Real.exp_add,
    show r * ((Real.exp (-d) * Real.exp (k * u) + ε * (Real.exp d * Real.exp (-k * u))) / 2) =
      (r / 2 * Real.exp (-d)) * Real.exp (k * u) + (ε * r / 2 * Real.exp d) * Real.exp (-k * u) by
      ring, hr1', hr2']

private lemma hyp_cosh_sinh_branch {U V W : Set ℝ} {X Y Z : ℝ → ℝ}
    {Λ' k r d₁ d₂ a₃ a₄ b₄ ε sy : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : 0 < k) (hr : r ≠ 0) (hε : ε = 1 ∨ ε = -1) (hsy : sy = 1 ∨ sy = -1)
    (hX_eq : ∀ u ∈ U, X u = r * ((Real.exp (k * u - d₁) +
      ε * Real.exp (-(k * u - d₁))) / 2) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = sy * r * ((Real.exp (k * v - d₂) +
      ε * Real.exp (-(k * v - d₂))) / 2) + a₃ * v + b₄) :
    Λ' = 0 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ a₃ = 0 ∧ b₄ = -a₄ ∧
      ∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) + ε * sy) := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, _, hV, _, _, _, _, _, _, hZpos, hsum, heq0⟩
  have hsp (x d : ℝ) : Real.exp (k * x - d) = Real.exp (-d) * Real.exp (k * x) ∧
      Real.exp (-(k * x - d)) = Real.exp d * Real.exp (-k * x) :=
    ⟨by rw [show k * x - d = -d + k * x by ring, Real.exp_add],
     by rw [show -(k * x - d) = d + -k * x by ring, Real.exp_add]⟩
  have hXe : ∀ u ∈ U, X u = (r / 2 * Real.exp (-d₁)) * Real.exp (k * u) +
      (ε * r / 2 * Real.exp d₁) * Real.exp (-k * u) + a₃ * u + a₄ := fun u hu ↦ by
    rw [hX_eq u hu, (hsp u d₁).1, (hsp u d₁).2]; ring
  have hYe : ∀ v ∈ V, Y v = (sy * r / 2 * Real.exp (-d₂)) * Real.exp (k * v) +
      (ε * sy * r / 2 * Real.exp d₂) * Real.exp (-k * v) + a₃ * v + b₄ := fun v hv ↦ by
    rw [hY_eq v hv, (hsp v d₂).1, (hsp v d₂).2]; ring
  have hsys := hyp_eq32_exp_system hP hk.ne' hXe hYe
  have hsy_sgn : ε * sy = 1 ∨ ε * sy = -1 := by
    rcases hε with rfl | rfl <;> rcases hsy with rfl | rfl <;> norm_num
  obtain ⟨c₁, hc₁pos, hZ_eq⟩ := hyp_Z_of_A_eq hP hUne hVne hk.ne' hsy_sgn fun w hw ↦ by
    have h0 := (hsys w hw).1; rw [Real.exp_add] at ⊢
    exact (mul_eq_zero.mp (by linear_combination h0 : (r / 2) * (k * Z w * (Real.exp (-d₁) -
      (ε * sy) * (Real.exp d₂ * Real.exp (k * w))) + deriv Z w * (Real.exp (-d₁) +
      (ε * sy) * (Real.exp d₂ * Real.exp (k * w)))) = 0)).resolve_left (div_ne_zero hr two_ne_zero)
  obtain ⟨hX', _, _⟩ := exp_combo_derivs hU hXe; obtain ⟨hY', _, _⟩ := exp_combo_derivs hV hYe
  have hZ' : ∀ w ∈ negSumSet U V, deriv Z w = c₁ * k * Real.sinh (k * w + d₁ + d₂) :=
    fun w hw ↦ by
      rw [deriv_eq_on_open (isOpen_negSumSet hV) hZ_eq hw]
      exact (((hasDerivAt_aff_add k d₁ d₂ w).cosh.add_const (ε * sy)).const_mul c₁ |>.congr_deriv
        (by ring)).deriv
  have hP_eq : ∀ w ∈ negSumSet U V, c₁ * (a₃ * (2 * Real.cosh (k * w + (d₁ + d₂)) + 2 * (ε * sy) -
      k * w * Real.sinh (k * w + (d₁ + d₂))) + (a₄ + b₄) * k * Real.sinh (k * w + (d₁ + d₂))) +
      Λ' * (Z w) ^ (3 / 2 : ℝ) = 0 := by
    rintro w hw; have hww := hw; rw [mem_negSumSet_iff] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩; set ww := -u - v; set θ := k * ww + d₁ + d₂
    have huv : u + v = -ww := by ring
    have hekv : Real.exp (k * v) =
        Real.exp (-k * u) * Real.exp d₁ * Real.exp d₂ * Real.exp (-θ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [θ]; linarith
    have hemkv : Real.exp (-k * v) =
        Real.exp (k * u) * Real.exp (-d₁) * Real.exp (-d₂) * Real.exp θ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [θ]; linarith
    have hd₂ : Real.exp (-d₂) * Real.exp d₂ = 1 := by simpa using exp_add_neg (-d₂)
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsy2 : sy ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
    have hεsy2 : ε ^ 2 * sy ^ 2 = 1 := by rw [hε2, hsy2, mul_one]
    have he0 := heq0 u hu v hv
    rw [hX' u hu, hXe u hu, hY' v hv, hYe v hv, hZ_eq ww hww, hZ' ww hww, hekv, hemkv] at he0
    rw [hZ_eq ww hww, show k * ww + (d₁ + d₂) = θ by dsimp [θ]; ring]
    rw [Real.cosh_eq, Real.sinh_eq] at he0 ⊢
    linear_combination he0 - c₁ * k * a₃ * (Real.exp θ - Real.exp (-θ)) / 2 * huv +
      c₁ * k * r / 2 * Real.exp (k * u) * Real.exp (-d₁) *
        (Real.exp θ * hεsy2 + ε * sy * exp_add_neg θ) -
      c₁ * k * r / 2 * Real.exp (-k * u) * Real.exp d₁ *
        (ε * Real.exp (-θ) * hsy2 - sy * hε2 + sy * exp_add_neg θ) +
      c₁ * k * r / 2 * (Real.exp θ * Real.exp (-θ) * ε * sy * Real.exp (k * u) *
        Real.exp (-d₁) - Real.exp θ * Real.exp (-θ) * sy * Real.exp (-k * u) * Real.exp d₁ +
        Real.exp θ * ε ^ 2 * sy ^ 2 * Real.exp (k * u) * Real.exp (-d₁) -
        Real.exp (-θ) * ε * sy ^ 2 * Real.exp (-k * u) * Real.exp d₁) * hd₂
  obtain ⟨hΛ, ha3, hb4⟩ := hyp_elim_a3_Lambda_b4 hV hUne hVne hk.ne' hc₁pos
    (fun w hw ↦ hZpos w (negSumSet_subset hsum hw)) (fun w hw ↦ by rw [hZ_eq w hw, add_assoc])
    hP_eq
  exact ⟨hΛ, c₁, hc₁pos, ha3, hb4, hZ_eq⟩

private lemma hyp_cosh_or_sinh_solve {U V W : Set ℝ} {X Y Z : ℝ → ℝ}
    {Λ' k α₁ α₂ a₃ a₄ β₁ β₂ b₄ ε : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hk : 0 < k) (hε : ε = 1 ∨ ε = -1) (hprod : α₁ * α₂ = β₁ * β₂) (hpos : 0 < ε * (α₁ * α₂))
    (hX_eq : ∀ u ∈ U, X u = α₁ * Real.exp (k * u) + α₂ * Real.exp (-k * u) + a₃ * u + a₄)
    (hY_eq : ∀ v ∈ V, Y v = β₁ * Real.exp (k * v) + β₂ * Real.exp (-k * v) + a₃ * v + b₄) :
    Λ' = 0 ∧ ((∃ r d₁ d₂ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
      (∀ u ∈ U, X u = r * ((Real.exp (k * u - d₁) + ε * Real.exp (-(k * u - d₁))) / 2) + a₄) ∧
      (∀ v ∈ V, Y v = r * ((Real.exp (k * v - d₂) + ε * Real.exp (-(k * v - d₂))) / 2) - a₄) ∧
      (∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) + ε))) ∨
    (∃ r d₁ d₂ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
      (∀ u ∈ U, X u = r * ((Real.exp (k * u - d₁) + ε * Real.exp (-(k * u - d₁))) / 2) + a₄) ∧
      (∀ v ∈ V, Y v = -r * ((Real.exp (k * v - d₂) + ε * Real.exp (-(k * v - d₂))) / 2) - a₄) ∧
      (∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) - ε)))) := by
  have hprod2 : 0 < ε * (β₁ * β₂) := hprod ▸ hpos
  let r₁ := (if 0 < α₁ then (1 : ℝ) else -1) * (2 * √(ε * (α₁ * α₂)))
  let r₂ := (if 0 < β₁ then (1 : ℝ) else -1) * (2 * √(ε * (β₁ * β₂)))
  let d₁ := (1 / 2) * Real.log (ε * α₂ / α₁); let d₂ := (1 / 2) * Real.log (ε * β₂ / β₁)
  have hr1 : r₁ ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num)
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  have hXh : ∀ u ∈ U, X u = r₁ * ((Real.exp (k * u - d₁) +
      ε * Real.exp (-(k * u - d₁))) / 2) + a₃ * u + a₄ := fun u hu ↦ by
    have he := exp_combo_eq_hyp_shift (k := k) (u := u) hε hpos
    dsimp only at he; rw [hX_eq u hu, he]
  have hYh : ∀ v ∈ V, Y v = r₂ * ((Real.exp (k * v - d₂) +
      ε * Real.exp (-(k * v - d₂))) / 2) + a₃ * v + b₄ := fun v hv ↦ by
    have he := exp_combo_eq_hyp_shift (k := k) (u := v) hε hprod2
    dsimp only at he; rw [hY_eq v hv, he]
  have ⟨sy, hsy, hr21⟩ : ∃ sy : ℝ, (sy = 1 ∨ sy = -1) ∧ r₂ = sy * r₁ := by
    dsimp [r₁, r₂]; rw [hprod]
    split_ifs <;> [exact ⟨1, Or.inl rfl, by ring⟩; exact ⟨-1, Or.inr rfl, by ring⟩;
      exact ⟨-1, Or.inr rfl, by ring⟩; exact ⟨1, Or.inl rfl, by ring⟩]
  obtain ⟨hΛ, c₁, hc₁, ha3, hb4, hZ'⟩ := hyp_cosh_sinh_branch (d₁ := d₁) (d₂ := d₂)
    (a₃ := a₃) (a₄ := a₄) (b₄ := b₄) h hUne hVne hk hr1 hε hsy hXh
    (fun v hv ↦ by rw [hYh v hv, hr21])
  have hXf : ∀ u ∈ U, X u = r₁ * ((Real.exp (k * u - d₁) + ε * Real.exp (-(k * u - d₁))) / 2) +
      a₄ := fun u hu ↦ by rw [hXh u hu, ha3, zero_mul, add_zero]
  rcases hsy with rfl | rfl
  · exact ⟨hΛ, Or.inl ⟨r₁, d₁, d₂, c₁, hr1, hc₁, hXf,
      fun v hv ↦ by rw [hYh v hv, hr21, ha3, zero_mul, add_zero, hb4]; ring,
      fun w hw ↦ by rw [hZ' w hw, mul_one]⟩⟩
  · exact ⟨hΛ, Or.inr ⟨r₁, d₁, d₂, c₁, hr1, hc₁, hXf,
      fun v hv ↦ by rw [hYh v hv, hr21, ha3, zero_mul, add_zero, hb4]; ring,
      fun w hw ↦ by rw [hZ' w hw]; ring⟩⟩

private lemma classification_step2_m_gt_zero_pos {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u ≠ 0) (hY'' : ∀ v ∈ V, deriv (deriv Y) v ≠ 0)
    (hk : 0 < k)
    (hX4 : ∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = k ^ 2 * deriv (deriv X) u)
    (hY4 : ∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = k ^ 2 * deriv (deriv Y) v) :
    Λ' = 0 ∧
      ((∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.cosh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = r * Real.cosh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cosh (k * w + d₁ + d₂)))) ∨
      (∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.cosh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = -r * Real.cosh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) - 1))) ∨
      (∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.sinh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = r * Real.sinh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) - 1))) ∨
      (∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.sinh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = -r * Real.sinh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cosh (k * w + d₁ + d₂)))) ∨
      (∃ k' α β a₄ c₁ : ℝ, k' ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = α * Real.exp (k' * u) + a₄) ∧
        (∀ v ∈ V, Y v = β * Real.exp (-k' * v) - a₄) ∧
        (∀ w ∈ negSumSet U V,
          Z w = c₁ * (α * Real.exp (-k' / 2 * w) + β * Real.exp (k' / 2 * w)) ^ 2)) ∨
      (∃ k' α β a₄ c₁ : ℝ, k' ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = α * Real.exp (k' * u) + a₄) ∧
        (∀ v ∈ V, Y v = β * Real.exp (k' * v) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * Real.exp (-k' * w)))) := by
  have hP := h; rw [planeSectionZero_iff] at h
  rcases h with ⟨hU, hUc, hV, hVc, _, _, hX, hY, _, _, _, _⟩
  obtain ⟨α₁, α₂, a₃, a₄, hX_eq⟩ := exists_exp_affine_of_deriv4_eq_sq hU hUc hX hk.ne' hX4
  obtain ⟨β₁, β₂, b₃, b₄, hY_eq0⟩ := exists_exp_affine_of_deriv4_eq_sq hV hVc hY hk.ne' hY4
  obtain ⟨u₀, hu₀⟩ := id hUne; obtain ⟨v₀, hv₀⟩ := id hVne
  have hα : α₁ ≠ 0 ∨ α₂ ≠ 0 := by
    by_contra h0; push Not at h0
    have hX2 := (exp_combo_derivs hU hX_eq).2.1 u₀ hu₀
    rw [h0.1, h0.2] at hX2; exact hX'' u₀ hu₀ (by simpa using hX2)
  have hβ : β₁ ≠ 0 ∨ β₂ ≠ 0 := by
    by_contra h0; push Not at h0
    have hY2 := (exp_combo_derivs hV hY_eq0).2.1 v₀ hv₀
    rw [h0.1, h0.2] at hY2; exact hY'' v₀ hv₀ (by simpa using hY2)
  obtain ⟨hb3, hprod⟩ := hyp_coeffs_of_eq33 hP hUne hVne hk.ne' hα hX_eq hY_eq0
  have hY_eq : ∀ v ∈ V, Y v = β₁ * Real.exp (k * v) + β₂ * Real.exp (-k * v) + a₃ * v + b₄ :=
    fun v hv ↦ by rw [hY_eq0 v hv, hb3]
  rcases lt_trichotomy (α₁ * α₂) 0 with hneg | hzero | hpos
  · obtain ⟨hΛ, ⟨r, d₁, d₂, c₁, hr, hc₁, hX', hY', hZ'⟩ |
        ⟨r, d₁, d₂, c₁, hr, hc₁, hX', hY', hZ'⟩⟩ :=
      hyp_cosh_or_sinh_solve hP hUne hVne hk (Or.inr rfl) hprod (by linarith) hX_eq hY_eq
    · exact ⟨hΛ, Or.inr <| Or.inr <| Or.inl ⟨r, d₁, d₂, a₄, c₁, hr, hc₁,
        fun u hu ↦ by rw [hX' u hu, Real.sinh_eq]; ring,
        fun v hv ↦ by rw [hY' v hv, Real.sinh_eq]; ring, fun w hw ↦ by rw [hZ' w hw]; ring⟩⟩
    · exact ⟨hΛ, Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨r, d₁, d₂, a₄, c₁, hr, hc₁,
        fun u hu ↦ by rw [hX' u hu, Real.sinh_eq]; ring,
        fun v hv ↦ by rw [hY' v hv, Real.sinh_eq]; ring, fun w hw ↦ by rw [hZ' w hw]; ring⟩⟩
  · have hprod_zero : β₁ * β₂ = 0 := hprod ▸ hzero
    have hsys := hyp_eq32_exp_system hP hk.ne' hX_eq hY_eq
    rcases mul_eq_zero.mp hzero with rfl | rfl <;> rcases mul_eq_zero.mp hprod_zero with rfl | rfl
    · have hβ₂ := hβ.resolve_left (not_not.mpr rfl)
      obtain ⟨hΛ, c₁, hc₁, hX', hY', hZ'⟩ := hyp_exp_same_solve hP hUne hVne
        (neg_ne_zero.mpr hk.ne') (fun u hu ↦ by simpa using hX_eq u hu)
        (fun v hv ↦ by simpa using hY_eq v hv) fun w hw ↦ by
          have h0 := (hsys w hw).1; simp only [zero_sub, zero_add] at h0
          have hm : (β₂ * Real.exp (k * w)) * (deriv Z w - k * Z w) = 0 := by
            linear_combination h0
          linarith [(mul_eq_zero.mp hm).resolve_left (mul_ne_zero hβ₂ (Real.exp_ne_zero _))]
      exact ⟨hΛ, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨-k, α₂, β₂, a₄, c₁,
        neg_ne_zero.mpr hk.ne', hα.resolve_left (not_not.mpr rfl), hβ₂, hc₁, hX', hY', hZ'⟩⟩
    · obtain ⟨hΛ, c₁, hc₁, hX', hY', hZ'⟩ := hyp_exp_opp_solve hP hUne hVne
        (neg_ne_zero.mpr hk.ne') (hα.resolve_left (not_not.mpr rfl))
        (hβ.resolve_right (not_not.mpr rfl)) (fun u hu ↦ by simpa using hX_eq u hu)
        (fun v hv ↦ by simpa using hY_eq v hv) fun w hw ↦ by linear_combination (hsys w hw).2
      exact ⟨hΛ, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨-k, α₂, β₁, a₄, c₁,
        neg_ne_zero.mpr hk.ne', hα.resolve_left (not_not.mpr rfl),
        hβ.resolve_right (not_not.mpr rfl), hc₁, hX', hY', hZ'⟩⟩
    · obtain ⟨hΛ, c₁, hc₁, hX', hY', hZ'⟩ := hyp_exp_opp_solve hP hUne hVne hk.ne'
        (hα.resolve_right (not_not.mpr rfl)) (hβ.resolve_left (not_not.mpr rfl))
        (fun u hu ↦ by simpa using hX_eq u hu) (fun v hv ↦ by simpa using hY_eq v hv)
        fun w hw ↦ (hsys w hw).1
      exact ⟨hΛ, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨k, α₁, β₂, a₄, c₁, hk.ne',
        hα.resolve_right (not_not.mpr rfl), hβ.resolve_left (not_not.mpr rfl), hc₁, hX', hY', hZ'⟩⟩
    · have hβ₁ := hβ.resolve_right (not_not.mpr rfl)
      obtain ⟨hΛ, c₁, hc₁, hX', hY', hZ'⟩ := hyp_exp_same_solve hP hUne hVne hk.ne'
        (fun u hu ↦ by simpa using hX_eq u hu) (fun v hv ↦ by simpa using hY_eq v hv)
        fun w hw ↦ by
          have h0 := (hsys w hw).2; simp only [neg_zero, zero_add] at h0
          have hm : (β₁ * Real.exp (-k * w)) * (k * Z w + deriv Z w) = 0 := by
            linear_combination h0
          linarith [(mul_eq_zero.mp hm).resolve_left (mul_ne_zero hβ₁ (Real.exp_ne_zero _))]
      exact ⟨hΛ, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨k, α₁, β₁, a₄, c₁, hk.ne',
        hα.resolve_right (not_not.mpr rfl), hβ₁, hc₁, hX', hY', hZ'⟩⟩
  · obtain ⟨hΛ, ⟨r, d₁, d₂, c₁, hr, hc₁, hX', hY', hZ'⟩ |
        ⟨r, d₁, d₂, c₁, hr, hc₁, hX', hY', hZ'⟩⟩ :=
      hyp_cosh_or_sinh_solve hP hUne hVne hk (Or.inl rfl) hprod (by linarith) hX_eq hY_eq
    · exact ⟨hΛ, Or.inl ⟨r, d₁, d₂, a₄, c₁, hr, hc₁,
        fun u hu ↦ by rw [hX' u hu, Real.cosh_eq]; ring,
        fun v hv ↦ by rw [hY' v hv, Real.cosh_eq]; ring, fun w hw ↦ by rw [hZ' w hw]; ring⟩⟩
    · exact ⟨hΛ, Or.inr <| Or.inl ⟨r, d₁, d₂, a₄, c₁, hr, hc₁,
        fun u hu ↦ by rw [hX' u hu, Real.cosh_eq]; ring,
        fun v hv ↦ by rw [hY' v hv, Real.cosh_eq]; ring, fun w hw ↦ by rw [hZ' w hw]⟩⟩

/-- **Section 4.3 classification (`m = k² > 0`)**: under `PlaneSectionZero U V W X Y Z Λ'`
with `U, V` nonempty, `X'' ≠ 0` on `U`, `Y'' ≠ 0` on `V`, `k ≠ 0`, and `X'''' = k² X''`,
`Y'''' = k² Y''`, we must have `Λ' = 0` and `(X, Y, Z)` belongs to one of six explicit hyperbolic
or exponential families, including `\eqref{ss2}`. -/
theorem classification_step2_m_gt_zero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' k : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u ≠ 0) (hY'' : ∀ v ∈ V, deriv (deriv Y) v ≠ 0)
    (hk : k ≠ 0)
    (hX4 : ∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = k ^ 2 * deriv (deriv X) u)
    (hY4 : ∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = k ^ 2 * deriv (deriv Y) v) :
    Λ' = 0 ∧
      ((∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.cosh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = r * Real.cosh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cosh (k * w + d₁ + d₂)))) ∨
      (∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.cosh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = -r * Real.cosh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) - 1))) ∨
      (∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.sinh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = r * Real.sinh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (Real.cosh (k * w + d₁ + d₂) - 1))) ∨
      (∃ r d₁ d₂ a₄ c₁ : ℝ, r ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = r * Real.sinh (k * u - d₁) + a₄) ∧
        (∀ v ∈ V, Y v = -r * Real.sinh (k * v - d₂) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * (1 + Real.cosh (k * w + d₁ + d₂)))) ∨
      (∃ k' α β a₄ c₁ : ℝ, k' ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = α * Real.exp (k' * u) + a₄) ∧
        (∀ v ∈ V, Y v = β * Real.exp (-k' * v) - a₄) ∧
        (∀ w ∈ negSumSet U V,
          Z w = c₁ * (α * Real.exp (-k' / 2 * w) + β * Real.exp (k' / 2 * w)) ^ 2)) ∨
      (∃ k' α β a₄ c₁ : ℝ, k' ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < c₁ ∧
        (∀ u ∈ U, X u = α * Real.exp (k' * u) + a₄) ∧
        (∀ v ∈ V, Y v = β * Real.exp (k' * v) - a₄) ∧
        (∀ w ∈ negSumSet U V, Z w = c₁ * Real.exp (-k' * w)))) := by
  rcases lt_or_gt_of_ne hk with hkneg | hkpos
  · have hpos := classification_step2_m_gt_zero_pos h hUne hVne hX'' hY'' (neg_pos.mpr hkneg)
      (fun u hu ↦ by rw [hX4 u hu, neg_sq]) (fun v hv ↦ by rw [hY4 v hv, neg_sq])
    have hc (d x : ℝ) : Real.cosh (-k * x - d) = Real.cosh (k * x - -d) := by
      rw [show -k * x - d = -(k * x - -d) by ring, Real.cosh_neg]
    have hs (d x : ℝ) : Real.sinh (-k * x - d) = -Real.sinh (k * x - -d) := by
      rw [show -k * x - d = -(k * x - -d) by ring, Real.sinh_neg]
    have hcz (d₁ d₂ w : ℝ) : Real.cosh (-k * w + d₁ + d₂) = Real.cosh (k * w + -d₁ + -d₂) := by
      rw [show -k * w + d₁ + d₂ = -(k * w + -d₁ + -d₂) by ring, Real.cosh_neg]
    refine ⟨hpos.1, ?_⟩
    rcases hpos.2 with ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX, hY, hZ⟩ |
      ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX, hY, hZ⟩ | ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX, hY, hZ⟩ |
      ⟨r, d₁, d₂, a₄, c₁, hr, hc₁, hX, hY, hZ⟩ | h5 | h6
    · exact Or.inl ⟨r, -d₁, -d₂, a₄, c₁, hr, hc₁, fun u hu ↦ by rw [hX u hu, hc],
        fun v hv ↦ by rw [hY v hv, hc], fun w hw ↦ by rw [hZ w hw, hcz]⟩
    · exact Or.inr <| Or.inl ⟨r, -d₁, -d₂, a₄, c₁, hr, hc₁, fun u hu ↦ by rw [hX u hu, hc],
        fun v hv ↦ by rw [hY v hv, hc], fun w hw ↦ by rw [hZ w hw, hcz]⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨-r, -d₁, -d₂, a₄, c₁, neg_ne_zero.mpr hr, hc₁,
        fun u hu ↦ by rw [hX u hu, hs]; ring, fun v hv ↦ by rw [hY v hv, hs]; ring,
        fun w hw ↦ by rw [hZ w hw, hcz]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨-r, -d₁, -d₂, a₄, c₁, neg_ne_zero.mpr hr, hc₁,
        fun u hu ↦ by rw [hX u hu, hs]; ring, fun v hv ↦ by rw [hY v hv, hs]; ring,
        fun w hw ↦ by rw [hZ w hw, hcz]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h5
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr h6
  · exact classification_step2_m_gt_zero_pos h hUne hVne hX'' hY'' hkpos hX4 hY4

end HyperbolicClassification

/-! ### Part 3: Concrete non-vacuity witnesses for all solution branches -/

section SharpnessWitnesses

private lemma planeSectionZero_of_explicit {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hW1 : a₃ ≤ -b₁ - b₂) (hW2 : -a₁ - a₂ ≤ b₃) {X Y Z : ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hZpos : ∀ w ∈ Set.Ioo a₃ b₃, 0 < Z w)
    (heq : ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂,
      (deriv X u + deriv Y v) * Z (-u - v) + (X u + Y v) * deriv Z (-u - v) = 0) :
    PlaneSectionZero (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) (Set.Ioo a₃ b₃) X Y Z 0 := by
  rw [planeSectionZero_iff]
  exact ⟨isOpen_Ioo, ordConnected_Ioo, isOpen_Ioo, ordConnected_Ioo, isOpen_Ioo,
    ordConnected_Ioo, (hX.of_le (by simp)).contDiffOn, (hY.of_le (by simp)).contDiffOn,
    (hZ.of_le (by simp)).contDiffOn, hZpos,
    fun u hu v hv ↦ ⟨by linarith [hu.2, hv.2], by linarith [hu.1, hv.1]⟩,
    fun u hu v hv ↦ by simp [heq u hu v hv]⟩

/-- Non-vacuous `PlaneSectionZero` witness for the Section 4.2 (`m = -1 < 0`) family:
`X(u) = cos u`, `Y(v) = cos v`, `Z(w) = 1 + cos w` on `(-1/2, 1/2)` with `X, Y, Z > 0`. -/
theorem exists_planeSectionZero_m_lt_zero_witness :
    ∃ U V W : Set ℝ, ∃ X Y Z : ℝ → ℝ,
      U.Nonempty ∧ V.Nonempty ∧ PlaneSectionZero U V W X Y Z 0 ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) ∧
      (∀ u ∈ U, deriv (deriv (deriv (deriv X))) u = -deriv (deriv X) u) ∧
      (∀ v ∈ V, deriv (deriv (deriv (deriv Y))) v = -deriv (deriv Y) v) := by
  let U := Set.Ioo (-1 / 2 : ℝ) (1 / 2); let W := Set.Ioo (-1 : ℝ) 1
  have h2 : deriv (deriv Real.cos) = fun t ↦ -Real.cos t := by
    rw [Real.deriv_cos']; exact funext fun t ↦ (Real.hasDerivAt_sin t).neg.deriv
  have h3 : deriv (deriv (deriv Real.cos)) = Real.sin := by
    rw [h2]; exact funext fun t ↦ ((Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)).deriv
  have hcos : ∀ t ∈ W, 0 < Real.cos t := fun t ht ↦ Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi, ht.1], by linarith [Real.two_le_pi, ht.2]⟩
  have hne : ∀ u ∈ U, deriv (deriv Real.cos) u ≠ 0 := fun u hu ↦ by
    rw [h2]; exact neg_ne_zero.mpr (hcos u ⟨by linarith [hu.1], by linarith [hu.2]⟩).ne'
  have h4 : ∀ u ∈ U, deriv (deriv (deriv (deriv Real.cos))) u = -deriv (deriv Real.cos) u :=
    fun _ _ ↦ by rw [h3, Real.deriv_sin, h2]; dsimp; ring
  refine ⟨U, U, W, Real.cos, Real.cos, fun w ↦ 1 + Real.cos w,
    ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
    planeSectionZero_of_explicit (by norm_num) (by norm_num) Real.contDiff_cos Real.contDiff_cos
      (contDiff_const.add Real.contDiff_cos) (fun w hw ↦ by linarith [hcos w hw])
      (fun u _ v _ ↦ ?_), hne, hne, h4, h4⟩
  rw [Real.deriv_cos', ((Real.hasDerivAt_cos (-u - v)).const_add 1).deriv,
    show -u - v = -(u + v) by ring, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add]
  linear_combination Real.sin v * Real.cos_sq_add_sin_sq u + Real.sin u * Real.cos_sq_add_sin_sq v

/-- Non-vacuous `PlaneSectionZero` witness for the Section 4.3 (`m = 1 > 0`) `cosh`-opposite
branch: `X(u) = cosh u - 2`, `Y(v) = 2 - cosh v`, `Z(w) = cosh w - 1` with `X, Y, Z > 0`. -/
theorem exists_planeSectionZero_cosh_opp_witness :
    ∃ U V W : Set ℝ, ∃ X Y Z : ℝ → ℝ,
      U.Nonempty ∧ V.Nonempty ∧ PlaneSectionZero U V W X Y Z 0 ∧
      (∀ u ∈ U, 0 < X u) ∧ (∀ v ∈ V, 0 < Y v) ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) := by
  let U := Set.Ioo (2 : ℝ) 3; let V := Set.Ioo (-1 / 3 : ℝ) (1 / 3); let W := Set.Ioo (-4 : ℝ) (-1)
  let X : ℝ → ℝ := fun u ↦ Real.cosh u - 2; let Y : ℝ → ℝ := fun v ↦ 2 - Real.cosh v
  have hX' : deriv X = Real.sinh := funext fun u ↦ ((Real.hasDerivAt_cosh u).sub_const 2).deriv
  have hY' : deriv Y = -Real.sinh := funext fun v ↦ ((Real.hasDerivAt_cosh v).const_sub 2).deriv
  refine ⟨U, V, W, X, Y, fun w ↦ Real.cosh w - 1,
    ⟨5 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
    planeSectionZero_of_explicit (by norm_num) (by norm_num)
      (Real.contDiff_cosh.sub contDiff_const) (contDiff_const.sub Real.contDiff_cosh)
      (Real.contDiff_cosh.sub contDiff_const)
      (fun w hw ↦ by linarith [Real.one_lt_cosh.mpr (by linarith [hw.2] : w ≠ 0)])
      (fun u _ v _ ↦ ?_), fun u hu ↦ ?_, fun v hv ↦ ?_,
    fun _ _ ↦ by rw [hX', Real.deriv_sinh]; exact (Real.cosh_pos _).ne',
    fun v _ ↦ by
      rw [hY', (Real.hasDerivAt_sinh v).neg.deriv]; exact neg_ne_zero.mpr (Real.cosh_pos _).ne'⟩
  · dsimp [X, Y]; rw [hX', hY', Pi.neg_apply, ((Real.hasDerivAt_cosh (-u - v)).sub_const 1).deriv,
      show -u - v = -(u + v) by ring, Real.cosh_neg, Real.sinh_neg, Real.cosh_add, Real.sinh_add]
    linear_combination Real.sinh u * Real.cosh_sq_sub_sinh_sq v -
      Real.sinh v * Real.cosh_sq_sub_sinh_sq u
  · have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have he2 : 4 < Real.exp u := (by nlinarith : (4 : ℝ) < Real.exp 1 * Real.exp 1).trans_eq
      (by rw [← Real.exp_add]; norm_num) |>.trans (Real.exp_lt_exp.mpr hu.1)
    dsimp [X]; rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  · have hub (t : ℝ) (ht : t < 1 / 3) : Real.exp t < 3 / 2 := (Real.exp_lt_exp.mpr ht).trans_le
      (by
        rw [← inv_inv (Real.exp (1 / 3)), ← Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]))
    dsimp [Y]; rw [Real.cosh_eq]; linarith [hub v hv.2, hub (-v) (by linarith [hv.1])]

/-- Non-vacuous `PlaneSectionZero` witness for the Section 4.3 (`m = 1 > 0`) `sinh`-same
branch: `X(u) = sinh u`, `Y(v) = sinh v`, `Z(w) = cosh w - 1` with `X, Y, Z > 0`. -/
theorem exists_planeSectionZero_sinh_same_witness :
    ∃ U V W : Set ℝ, ∃ X Y Z : ℝ → ℝ,
      U.Nonempty ∧ V.Nonempty ∧ PlaneSectionZero U V W X Y Z 0 ∧
      (∀ u ∈ U, 0 < X u) ∧ (∀ v ∈ V, 0 < Y v) ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) := by
  let U := Set.Ioo (1 : ℝ) 2; let W := Set.Ioo (-4 : ℝ) (-2)
  have hpos : ∀ u ∈ U, 0 < Real.sinh u := fun u hu ↦ Real.sinh_pos_iff.mpr (by linarith [hu.1])
  have h2 : ∀ u ∈ U, deriv (deriv Real.sinh) u ≠ 0 := fun u hu ↦ by
    rw [Real.deriv_sinh, Real.deriv_cosh]; exact (hpos u hu).ne'
  refine ⟨U, U, W, Real.sinh, Real.sinh, fun w ↦ Real.cosh w - 1,
    ⟨3 / 2, by norm_num, by norm_num⟩, ⟨3 / 2, by norm_num, by norm_num⟩,
    planeSectionZero_of_explicit (by norm_num) (by norm_num) Real.contDiff_sinh Real.contDiff_sinh
      (Real.contDiff_cosh.sub contDiff_const)
      (fun w hw ↦ by linarith [Real.one_lt_cosh.mpr (by linarith [hw.2] : w ≠ 0)])
      (fun u _ v _ ↦ ?_), hpos, hpos, h2, h2⟩
  rw [Real.deriv_sinh, ((Real.hasDerivAt_cosh (-u - v)).sub_const 1).deriv,
    show -u - v = -(u + v) by ring, Real.cosh_neg, Real.sinh_neg, Real.cosh_add, Real.sinh_add]
  linear_combination Real.cosh u * Real.cosh_sq_sub_sinh_sq v +
    Real.cosh v * Real.cosh_sq_sub_sinh_sq u

/-- Non-vacuous `PlaneSectionZero` witness for the Section 4.3 (`m = 1 > 0`) `sinh`-opposite
branch: `X(u) = sinh u`, `Y(v) = -sinh v`, `Z(w) = cosh w + 1` with `X, Y, Z > 0`. -/
theorem exists_planeSectionZero_sinh_opp_witness :
    ∃ U V W : Set ℝ, ∃ X Y Z : ℝ → ℝ,
      U.Nonempty ∧ V.Nonempty ∧ PlaneSectionZero U V W X Y Z 0 ∧
      (∀ u ∈ U, 0 < X u) ∧ (∀ v ∈ V, 0 < Y v) ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) := by
  let U := Set.Ioo (1 : ℝ) 2; let V := Set.Ioo (-2 : ℝ) (-1); let W := Set.Ioo (-1 : ℝ) 1
  let Y : ℝ → ℝ := fun v ↦ -Real.sinh v
  have hY' : deriv Y = -Real.cosh := funext fun v ↦ (Real.hasDerivAt_sinh v).neg.deriv
  have hXpos : ∀ u ∈ U, 0 < Real.sinh u := fun u hu ↦ Real.sinh_pos_iff.mpr (by linarith [hu.1])
  have hYpos : ∀ v ∈ V, 0 < Y v := fun v hv ↦ by
    dsimp [Y]; rw [← Real.sinh_neg]; exact Real.sinh_pos_iff.mpr (by linarith [hv.2])
  refine ⟨U, V, W, Real.sinh, Y, fun w ↦ Real.cosh w + 1,
    ⟨3 / 2, by norm_num, by norm_num⟩, ⟨-3 / 2, by norm_num, by norm_num⟩,
    planeSectionZero_of_explicit (by norm_num) (by norm_num) Real.contDiff_sinh
      Real.contDiff_sinh.neg (Real.contDiff_cosh.add contDiff_const)
      (fun _ _ ↦ by positivity) (fun u _ v _ ↦ ?_), hXpos, hYpos,
    fun u hu ↦ by rw [Real.deriv_sinh, Real.deriv_cosh]; exact (hXpos u hu).ne',
    fun v hv ↦ by rw [hY', (Real.hasDerivAt_cosh v).neg.deriv]; exact (hYpos v hv).ne'⟩
  dsimp [Y]; rw [Real.deriv_sinh, hY', Pi.neg_apply,
    ((Real.hasDerivAt_cosh (-u - v)).add_const 1).deriv, show -u - v = -(u + v) by ring,
    Real.cosh_neg, Real.sinh_neg, Real.cosh_add, Real.sinh_add]
  linear_combination Real.cosh v * Real.cosh_sq_sub_sinh_sq u -
    Real.cosh u * Real.cosh_sq_sub_sinh_sq v

/-- Non-vacuous `PlaneSectionZero` witness for the Section 4.3 (`m = 4 > 0`) `exp`-opposite
branch: `X(u) = exp(2u)`, `Y(v) = exp(-2v)`, `Z(w) = (exp(-w) + exp w)²` with `X, Y, Z > 0`. -/
theorem exists_planeSectionZero_exp_opp_witness :
    ∃ U V W : Set ℝ, ∃ X Y Z : ℝ → ℝ,
      U.Nonempty ∧ V.Nonempty ∧ PlaneSectionZero U V W X Y Z 0 ∧
      (∀ u ∈ U, 0 < X u) ∧ (∀ v ∈ V, 0 < Y v) ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) := by
  let U := Set.Ioo (0 : ℝ) 1; let W := Set.Ioo (-2 : ℝ) 0
  let X : ℝ → ℝ := fun u ↦ Real.exp (2 * u); let Y : ℝ → ℝ := fun v ↦ Real.exp (-2 * v)
  let Z : ℝ → ℝ := fun w ↦ (Real.exp (-w) + Real.exp w) ^ 2
  have hX' : deriv X = fun u ↦ 2 * Real.exp (2 * u) :=
    funext fun u ↦ (((hasDerivAt_id' u).const_mul 2).exp.congr_deriv (by ring)).deriv
  have hY' : deriv Y = fun v ↦ -2 * Real.exp (-2 * v) :=
    funext fun v ↦ (((hasDerivAt_id' v).const_mul (-2)).exp.congr_deriv (by ring)).deriv
  have hZ' : ∀ w, deriv Z w = 2 * (Real.exp (-w) + Real.exp w) * (-Real.exp (-w) + Real.exp w) :=
    fun w ↦ ((((hasDerivAt_neg' w).exp).add (Real.hasDerivAt_exp w)).pow 2 |>.congr_deriv
      (by dsimp; ring)).deriv
  refine ⟨U, U, W, X, Y, Z, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    planeSectionZero_of_explicit (by norm_num) (by norm_num)
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      (((Real.contDiff_exp.comp contDiff_id.neg).add Real.contDiff_exp).pow 2)
      (fun _ _ ↦ sq_pos_of_ne_zero (by positivity)) (fun u _ v _ ↦ ?_),
    fun _ _ ↦ Real.exp_pos _, fun _ _ ↦ Real.exp_pos _,
    fun u _ ↦ by rw [hX', (((hasDerivAt_id' u).const_mul 2).exp.const_mul 2).deriv]; positivity,
    fun v _ ↦ by
      rw [hY', (((hasDerivAt_id' v).const_mul (-2)).exp.const_mul (-2)).deriv]
      nlinarith [Real.exp_pos (-2 * v)]⟩
  dsimp [X, Y, Z]; rw [hX', hY', hZ']; dsimp only
  rw [show Real.exp (-(-u - v)) = Real.exp u * Real.exp v by rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-u - v) = Real.exp (-u) * Real.exp (-v) by rw [← Real.exp_add]; congr 1,
    show Real.exp (2 * u) = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    show Real.exp (-2 * v) = Real.exp (-v) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
  linear_combination 4 * (Real.exp u * Real.exp v + Real.exp (-u) * Real.exp (-v)) *
    Real.exp u * Real.exp (-v) * (exp_add_neg u - exp_add_neg v)

/-- Non-vacuous `PlaneSectionZero` witness for the Section 4.3 (`m = 1 > 0`) `exp`-same
branch: `X(u) = exp u - 1`, `Y(v) = exp v + 1`, `Z(w) = exp(-w)` with `X, Y, Z > 0`. -/
theorem exists_planeSectionZero_exp_same_witness :
    ∃ U V W : Set ℝ, ∃ X Y Z : ℝ → ℝ,
      U.Nonempty ∧ V.Nonempty ∧ PlaneSectionZero U V W X Y Z 0 ∧
      (∀ u ∈ U, 0 < X u) ∧ (∀ v ∈ V, 0 < Y v) ∧
      (∀ u ∈ U, deriv (deriv X) u ≠ 0) ∧ (∀ v ∈ V, deriv (deriv Y) v ≠ 0) := by
  let U := Set.Ioo (1 : ℝ) 2; let V := Set.Ioo (-1 : ℝ) 1; let W := Set.Ioo (-3 : ℝ) 0
  let X : ℝ → ℝ := fun u ↦ Real.exp u - 1; let Y : ℝ → ℝ := fun v ↦ Real.exp v + 1
  have hX' : deriv X = Real.exp := funext fun u ↦ ((Real.hasDerivAt_exp u).sub_const 1).deriv
  have hY' : deriv Y = Real.exp := funext fun v ↦ ((Real.hasDerivAt_exp v).add_const 1).deriv
  refine ⟨U, V, W, X, Y, fun w ↦ Real.exp (-w),
    ⟨3 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
    planeSectionZero_of_explicit (by norm_num) (by norm_num)
      (Real.contDiff_exp.sub contDiff_const) (Real.contDiff_exp.add contDiff_const)
      (Real.contDiff_exp.comp contDiff_id.neg) (fun _ _ ↦ Real.exp_pos _) (fun u _ v _ ↦ ?_),
    fun u hu ↦ by dsimp [X]; linarith [Real.exp_lt_exp.mpr hu.1, Real.add_one_lt_exp one_ne_zero],
    fun _ _ ↦ by dsimp [Y]; positivity,
    fun u _ ↦ by rw [hX', Real.deriv_exp]; positivity,
    fun v _ ↦ by rw [hY', Real.deriv_exp]; positivity⟩
  dsimp [X, Y]; rw [hX', hY', ((hasDerivAt_neg' (-u - v)).exp).deriv]; ring

end SharpnessWitnesses

end Papers.arxiv_2605_13033
