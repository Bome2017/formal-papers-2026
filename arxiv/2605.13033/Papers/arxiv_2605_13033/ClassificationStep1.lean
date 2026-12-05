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

public import Papers.arxiv_2605_13033.Definitions
public import Papers.arxiv_2605_13033.SpecialSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Separable Critical Points of the Dirichlet Energy: Classification Step 1

Reduction of the Dirichlet PDE `\Delta \varphi = \Lambda / 2` for an implicit separable surface
`f(x) + g(y) + h(z) = 0` to the reparameterized ODE system on `(X, Y, Z)`, Lemma `\ref{le1}` on
plane sections `u + v + w = 0`, the higher-order differential consequences, and the complete
ODE classification of the case `X'' = 0` (including `X' = 0`), formalized in Lean with standard
axioms from Section 3 of Rafael López, *"Separable surfaces that are critical points of the
Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.eq2_of_implicit_pde`: second-order implicit equation `\eqref{eq2}`.
- `Papers.arxiv_2605_13033.exists_reparam_of_deriv_ne_zero`, `eq0_of_eq2`: smooth 1D inverse
  reparameterization and reduction to `(X, Y, Z)` in `\eqref{eq0}` with sign `\sigma = \pm 1`.
- `Papers.arxiv_2605_13033.planeSection_deriv_eq`: Lemma `\ref{le1}` on `u + v + w = 0`.
- `Papers.arxiv_2605_13033.PlaneSectionZero`, `exists_open_box_planeSectionZero`,
  `eq3_of_planeSectionZero`, `eq32_of_planeSectionZero`, `eq33_of_planeSectionZero`,
  `eq4_of_planeSectionZero`: differential system `\eqref{eq3}`–`\eqref{eq4}`.
- `Papers.arxiv_2605_13033.step1_of_deriv_X_eq_zero`, `y2_of_planeSectionZero`,
  `step1_of_deriv_deriv_X_eq_zero`: complete ODE classification for `X' = 0` and `X'' = 0`.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 3 ("First step of
  the proof of Theorem \ref{t1}"), lines 253–342: Eqs. `\eqref{eq2}`, `\eqref{eq0}`, Lemma
  `\ref{le1}`, Eqs. `\eqref{eq3}`–`\eqref{eq4}`, `\eqref{y2}`, and the case `X'' = 0`.

## Formalization Notes
- None formalized as standalone errata in this module; note that when `X` and `Y` are both
  constant with `\Lambda \neq 0`, the resulting surface is an oblique cylindrical paraboloid
  `(a x + d y + c_0)^2 + \dots`, and when `X` is constant with `Y(v) = \alpha e^{kv} - X_0`,
  `Z(w) = c_1 e^{-kw}` (`\Lambda = 0`), the resulting surface is a vertically shifted homothetical
  surface `z = p(x) q(y) + c_0`. Both cases are tracked explicitly here.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Private calculus, interval, and ODE helpers -/

section Helpers

private lemma hasDerivAt_of_cd1 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  exact ((hf.differentiableOn hn0).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_deriv_of_cd2 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  hasDerivAt_of_cd1 hs le_rfl (hf.deriv_of_isOpen hs (m := 1) (by norm_num)) hx

private lemma hasDerivAt_deriv2_of_cd3 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
  hasDerivAt_of_cd1 hs le_rfl
    ((hf.deriv_of_isOpen hs (m := 2) (by norm_num)).deriv_of_isOpen hs (m := 1) (by norm_num)) hx

private lemma hasDerivAt_deriv3_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv (deriv (deriv f))) (deriv (deriv (deriv (deriv f))) x) x :=
  hasDerivAt_of_cd1 hs le_rfl
    (((hf.deriv_of_isOpen hs (m := 3) (by norm_num)).deriv_of_isOpen hs (m := 2)
      (by norm_num)).deriv_of_isOpen hs (m := 1) (by norm_num)) hx

private lemma hasDerivAt_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) : HasDerivAt f (deriv f x) x :=
  hasDerivAt_of_cd1 hs (by norm_num) hf hx

private lemma hasDerivAt_deriv_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  hasDerivAt_deriv_of_cd2 hs (hf.of_le (by norm_num)) hx

private lemma hasDerivAt_deriv2_of_cd4 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
  hasDerivAt_deriv2_of_cd3 hs (hf.of_le (by norm_num)) hx

private lemma mul_exp_rpow_three_halves {c k w : ℝ} (hc : 0 ≤ c) :
    (c * Real.exp (k * w)) ^ (3 / 2 : ℝ) =
      c * Real.exp (k * w) * (√c * Real.exp ((k / 2) * w)) := by
  have hexp_half : Real.exp ((k / 2) * w) ^ 2 = Real.exp (k * w) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hbase : (√c * Real.exp ((k / 2) * w)) ^ 2 = c * Real.exp (k * w) := by
    rw [mul_pow, Real.sq_sqrt hc, hexp_half]
  have h1 : (c * Real.exp (k * w)) ^ (3 / 2 : ℝ) =
      ((√c * Real.exp ((k / 2) * w)) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_two, hbase]
  rw [h1, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    pow_succ', hbase]
  ring

private lemma deriv_eq_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (h : ∀ x ∈ s, f x = g x) {x : ℝ} (hx : x ∈ s) : deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (eventually_of_mem (hs.mem_nhds hx) h)

private lemma exists_const_of_hasDerivAt_zero {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {g : ℝ → ℝ} (hg : ∀ x ∈ s, HasDerivAt g 0 x) : ∃ c : ℝ, ∀ x ∈ s, g x = c :=
  hs.exists_is_const_of_deriv_eq_zero hsc.convex.isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)

private lemma exists_affine_of_deriv_eq_const {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f s) (c : ℝ) (hc : ∀ x ∈ s, deriv f x = c) :
    ∃ b : ℝ, ∀ x ∈ s, f x = c * x + b := by
  obtain ⟨b, hb⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := fun x ↦ f x - c * x)
    fun x hx ↦ ((hasDerivAt_of_cd1 hs le_rfl hf hx).sub
      ((hasDerivAt_id x).const_mul c)).congr_deriv (by rw [hc x hx]; ring)
  exact ⟨b, fun x hx ↦ by linarith [hb x hx]⟩

private lemma exists_affine_of_deriv_deriv_eq_zero {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f s)
    (hc : ∀ x ∈ s, deriv (deriv f) x = 0) : ∃ a₁ a₂ : ℝ, ∀ x ∈ s, f x = a₁ * x + a₂ := by
  obtain ⟨a₁, ha₁⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := deriv f) fun x hx ↦ by
    simpa [hc x hx] using hasDerivAt_deriv_of_cd2 hs hf hx
  obtain ⟨a₂, ha₂⟩ := exists_affine_of_deriv_eq_const hs hsc (hf.of_le (by norm_num)) a₁ ha₁
  exact ⟨a₁, a₂, ha₂⟩

private lemma exists_quadratic_of_deriv_deriv_eq_const {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f s) (c : ℝ)
    (hc : ∀ x ∈ s, deriv (deriv f) x = c) :
    ∃ a₁ a₂ : ℝ, ∀ x ∈ s, f x = (c / 2) * x ^ 2 + a₁ * x + a₂ := by
  obtain ⟨a₁, ha₁⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := fun x ↦ deriv f x - c * x)
    fun x hx ↦ ((hasDerivAt_deriv_of_cd2 hs hf hx).sub
      ((hasDerivAt_id x).const_mul c)).congr_deriv (by rw [hc x hx]; ring)
  obtain ⟨a₂, ha₂⟩ := exists_const_of_hasDerivAt_zero hs hsc
    (g := fun x ↦ f x - ((c / 2) * x ^ 2 + a₁ * x)) fun x hx ↦ by
      have hfx : deriv f x = c * x + a₁ := by linarith [ha₁ x hx]
      exact ((hasDerivAt_of_cd1 hs (by norm_num) hf hx).sub
        ((((hasDerivAt_id x).pow 2).const_mul (c / 2)).add
          ((hasDerivAt_id x).const_mul a₁))).congr_deriv (by rw [hfx]; simp only [id_eq]; ring)
  exact ⟨a₁, a₂, fun x hx ↦ by linarith [ha₂ x hx]⟩

private lemma exists_exp_of_deriv_eq_mul {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g s) (k : ℝ) (hk : ∀ x ∈ s, deriv g x = k * g x) :
    ∃ c : ℝ, ∀ x ∈ s, g x = c * Real.exp (k * x) := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (-k * t)) (Real.exp (-k * x) * (-k)) x :=
    fun x ↦ (((hasDerivAt_id x).const_mul (-k)).exp).congr_deriv (by simp only [id_eq]; ring)
  obtain ⟨c, hc⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := fun x ↦ g x * Real.exp (-k * x))
    fun x hx ↦ ((hasDerivAt_of_cd1 hs le_rfl hg hx).mul (hexp x)).congr_deriv
      (by rw [hk x hx]; ring)
  refine ⟨c, fun x hx ↦ ?_⟩
  calc g x = (g x * Real.exp (-k * x)) * Real.exp (k * x) := by
        rw [mul_assoc, ← Real.exp_add, show -k * x + k * x = 0 by ring, Real.exp_zero, mul_one]
    _ = c * Real.exp (k * x) := by rw [hc x hx]

private lemma exists_log_linear_of_rot_ode {Λ : ℝ} {R : Set ℝ} (hR : IsOpen R)
    (hRc : R.OrdConnected) (hRne : R.Nonempty) (hRpos : R ⊆ Set.Ioi 0) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ R)
    (heq : ∀ r ∈ R, 4 * deriv ρ r + 4 * r * deriv (deriv ρ) r = Λ / 2) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂ := by
  obtain ⟨_, _⟩ := hRne
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hR hRc
    (g := fun r ↦ r * deriv ρ r - (Λ / 8) * r) fun r hr ↦
      (((hasDerivAt_id r).mul (hasDerivAt_deriv_of_cd2 hR hρ hr)).sub
        ((hasDerivAt_id r).const_mul (Λ / 8))).congr_deriv
        (by simp only [id_eq]; linarith [heq r hr])
  obtain ⟨c₂, hc₂⟩ := exists_const_of_hasDerivAt_zero hR hRc
    (g := fun r ↦ ρ r - (c₁ * Real.log r + (Λ / 8) * r)) fun r hr ↦ by
      have hrp : 0 < r := hRpos hr
      refine ((hasDerivAt_of_cd1 hR (by norm_num) hρ hr).sub
        (((Real.hasDerivAt_log hrp.ne').const_mul c₁).add
          ((hasDerivAt_id r).const_mul (Λ / 8)))).congr_deriv ?_
      have := hc₁ r hr; field_simp [hrp.ne']; linarith
  exact ⟨c₁, c₂, fun r hr ↦ by linarith [hc₂ r hr]⟩

private lemma eq_zero_of_const_add_mul_add_exp_eq_zero {s : Set ℝ} (hs : IsOpen s)
    (hne : s.Nonempty) {α β γ r : ℝ} (hr : r ≠ 0)
    (h : ∀ w ∈ s, α + β * w + γ * Real.exp (r * w) = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨w₀, hw₀⟩ := hne
  let Φ : ℝ → ℝ := fun w ↦ α + β * w + γ * Real.exp (r * w)
  have hΦd : ∀ w : ℝ, HasDerivAt Φ (β + γ * r * Real.exp (r * w)) w := fun w ↦ by
    have h1d : HasDerivAt (fun t ↦ α + β * t) β w := by
      simpa using ((hasDerivAt_id w).const_mul β).const_add α
    have h2d : HasDerivAt (fun t ↦ γ * Real.exp (r * t)) (γ * (Real.exp (r * w) * r)) w :=
      (((hasDerivAt_id w).const_mul r).exp.const_mul γ).congr_deriv (by simp only [id_eq]; ring)
    exact (h1d.add h2d).congr_deriv (by ring)
  have h1 : ∀ w ∈ s, β + γ * r * Real.exp (r * w) = 0 := fun w hw ↦ by
    have hev : Φ =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := eventually_of_mem (hs.mem_nhds hw) h
    have hd := (hΦd w).deriv; rw [hev.deriv_eq, deriv_const'] at hd; linarith
  have hΨd : HasDerivAt (fun w ↦ β + γ * r * Real.exp (r * w))
      (γ * r ^ 2 * Real.exp (r * w₀)) w₀ := by
    have h2d : HasDerivAt (fun t ↦ γ * r * Real.exp (r * t))
        (γ * r * (Real.exp (r * w₀) * r)) w₀ :=
      (((hasDerivAt_id w₀).const_mul r).exp.const_mul (γ * r)).congr_deriv
        (by simp only [id_eq]; ring)
    exact (h2d.const_add β).congr_deriv (by ring)
  have hevΨ : (fun w ↦ β + γ * r * Real.exp (r * w)) =ᶠ[𝓝 w₀] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (hs.mem_nhds hw₀) h1
  have h2 := hΨd.deriv; rw [hevΨ.deriv_eq, deriv_const'] at h2
  have hγ : γ = 0 :=
    (mul_eq_zero.mp (by linarith : γ * (r ^ 2 * Real.exp (r * w₀)) = 0)).resolve_right
      (mul_ne_zero (pow_ne_zero 2 hr) (Real.exp_ne_zero _))
  have hβ : β = 0 := by simpa [hγ] using h1 w₀ hw₀
  exact ⟨by simpa [hβ, hγ] using h w₀ hw₀, hβ, hγ⟩

private lemma exists_open_interval_nhds_of_ne {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) {x₀ a : ℝ} (hx₀ : x₀ ∈ s) (hne : f x₀ ≠ a) :
    ∃ s₀ : Set ℝ, IsOpen s₀ ∧ s₀.OrdConnected ∧ x₀ ∈ s₀ ∧ s₀ ⊆ s ∧ ∀ x ∈ s₀, f x ≠ a := by
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ s ∧ f x ≠ a :=
    Filter.inter_mem (hs.mem_nhds hx₀) ((hf.continuousAt (hs.mem_nhds hx₀)).eventually_ne hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨Set.Ioo (x₀ - δ) (x₀ + δ), isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
    fun x hx ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
      by linarith [hx.2]⟩)).1,
    fun x hx ↦ (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
      by linarith [hx.2]⟩)).2⟩

private lemma exists_open_interval_nhds_sub {s : Set ℝ} (hs : IsOpen s) {x₀ : ℝ} (hx₀ : x₀ ∈ s) :
    ∃ s₀ : Set ℝ, IsOpen s₀ ∧ s₀.OrdConnected ∧ x₀ ∈ s₀ ∧ s₀ ⊆ s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  exact ⟨Set.Ioo (x₀ - δ) (x₀ + δ), isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
    fun x hx ↦ hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
      by linarith [hx.2]⟩)⟩

private lemma deriv_sign_const_on_interval {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hf' : ∀ x ∈ s, deriv f x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ s, 0 < σ * deriv f x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun _ h ↦ h.elim⟩
  have hcont : ContinuousOn (deriv f) s := (hf.deriv_of_isOpen hs (m := 1) (by simp)).continuousOn
  have hpre : IsPreconnected s := hsc.convex.isPreconnected
  rcases lt_or_gt_of_ne (hf' x₀ hx₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    have hlt : deriv f x < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx₀ hx hcont ⟨hneg.le, hge⟩
      exact hf' c hc hc0
    linarith
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    have hgt : 0 < deriv f x := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx hx₀ hcont ⟨hle, hpos.le⟩
      exact hf' c hc hc0
    linarith

private lemma contDiff_pt_fst (y : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ pt t y) := by
  rw [show (fun t : ℝ ↦ pt t y) = fun t ↦ pt 0 y + t • EuclideanSpace.single 0 (1 : ℝ) by
    ext t i; fin_cases i <;> simp]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma contDiff_pt_snd (x : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ pt x s) := by
  rw [show (fun s : ℝ ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) by
    ext s i; fin_cases i <;> simp]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma hasDerivAt_pdX {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {I₀ J₀ : Set ℝ}
    (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀) (hφ : ContDiffOn ℝ 2 φ (rect I₀ J₀))
    {x y : ℝ} (hx : x ∈ I₀) (hy : y ∈ J₀) : HasDerivAt (fun t ↦ pdX φ t y) (pdXX φ x y) x := by
  have hev : (fun t ↦ pdX φ t y) =ᶠ[𝓝 x]
      fun t ↦ fderiv ℝ φ (pt t y) (EuclideanSpace.single 0 1) := by
    filter_upwards [hI₀.mem_nhds hx] with t ht
    exact pdX_eq_fderiv ((hφ.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_rect hI₀ hJ₀).mem_nhds ((mem_rect_iff I₀ J₀ (pt t y)).mpr ⟨by simpa using ht,
        by simpa using hy⟩)))
  have hφ_at := hφ.contDiffAt ((isOpen_rect hI₀ hJ₀).mem_nhds
    ((mem_rect_iff I₀ J₀ (pt x y)).mpr ⟨by simpa using hx, by simpa using hy⟩))
  have hfd1 : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single 0 (1 : ℝ))) (pt x y) :=
    ((hφ_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hpt_d : HasDerivAt (fun t ↦ pt t y) (EuclideanSpace.single 0 (1 : ℝ)) x := by
    rw [show (fun t ↦ pt t y) = fun t ↦ pt 0 y + t • EuclideanSpace.single 0 (1 : ℝ) by
      ext t i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add
      (pt 0 y)
  have hd := hfd1.hasFDerivAt.comp_hasDerivAt x hpt_d
  rw [← pdXX_eq_fderiv_fderiv hφ_at] at hd
  exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_pdY {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {I₀ J₀ : Set ℝ}
    (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀) (hφ : ContDiffOn ℝ 2 φ (rect I₀ J₀))
    {x y : ℝ} (hx : x ∈ I₀) (hy : y ∈ J₀) : HasDerivAt (fun s ↦ pdY φ x s) (pdYY φ x y) y := by
  have hev : (fun s ↦ pdY φ x s) =ᶠ[𝓝 y]
      fun s ↦ fderiv ℝ φ (pt x s) (EuclideanSpace.single 1 1) := by
    filter_upwards [hJ₀.mem_nhds hy] with s hs
    exact pdY_eq_fderiv ((hφ.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_rect hI₀ hJ₀).mem_nhds ((mem_rect_iff I₀ J₀ (pt x s)).mpr ⟨by simpa using hx,
        by simpa using hs⟩)))
  have hφ_at := hφ.contDiffAt ((isOpen_rect hI₀ hJ₀).mem_nhds
    ((mem_rect_iff I₀ J₀ (pt x y)).mpr ⟨by simpa using hx, by simpa using hy⟩))
  have hfd1 : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single 1 (1 : ℝ))) (pt x y) :=
    ((hφ_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hpt_d : HasDerivAt (fun s ↦ pt x s) (EuclideanSpace.single 1 (1 : ℝ)) y := by
    rw [show (fun s ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) by
      ext s i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (pt x 0)
  have hd := hfd1.hasFDerivAt.comp_hasDerivAt y hpt_d
  rw [← pdYY_eq_fderiv_fderiv hφ_at] at hd
  exact hd.congr_of_eventuallyEq hev

end Helpers

/-! ### Part 1: Eq. (eq2), 1D inverse reparameterization, and Eq. (eq0) -/

section Reparameterization

/-- **Second-order implicit equation `\eqref{eq2}`**: if `z = \varphi(x, y)` solves the Dirichlet
PDE `\Delta \varphi = \Lambda / 2` on `I_0 \times J_0` and satisfies `f(x) + g(y) + h(z) = 0`,
then `(f''(x) + g''(y)) h'(z)^2 + (f'(x)^2 + g'(y)^2) h''(z) + (\Lambda / 2) h'(z)^3 = 0`. -/
theorem eq2_of_implicit_pde {Λ : ℝ} {I J K I₀ J₀ : Set ℝ}
    (hK : IsOpen K) (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀) (hI₀I : I₀ ⊆ I) (hJ₀J : J₀ ⊆ J)
    {f g h : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g J) (hh : ContDiffOn ℝ ∞ h K)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ)
    (himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K ∧ f x + g y + h (φ (pt x y)) = 0) :
    ∀ x ∈ I₀, ∀ y ∈ J₀,
      (deriv (deriv f) x + deriv (deriv g) y) * (deriv h (φ (pt x y))) ^ 2 +
        ((deriv f x) ^ 2 + (deriv g y) ^ 2) * deriv (deriv h) (φ (pt x y)) +
        (Λ / 2) * (deriv h (φ (pt x y))) ^ 3 = 0 := by
  have hf2 : ContDiffOn ℝ 2 f I₀ := (hf.mono hI₀I).of_le (by simp)
  have hg2 : ContDiffOn ℝ 2 g J₀ := (hg.mono hJ₀J).of_le (by simp)
  have hh2 : ContDiffOn ℝ 2 h K := hh.of_le (by simp)
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI₀ hJ₀)] at hPDE
  rcases hPDE with ⟨hφ2, hlap⟩
  intro x hx y hy
  set z := φ (pt x y)
  have hφx : ∀ s ∈ I₀, HasDerivAt (fun t ↦ φ (pt t y)) (pdX φ s y) s := fun s hs ↦ by
    have hcd : ContDiffAt ℝ 2 (fun t ↦ φ (pt t y)) s :=
      (hφ2.contDiffAt ((isOpen_rect hI₀ hJ₀).mem_nhds
        ((mem_rect_iff _ _ _).mpr ⟨by simpa using hs, by simpa using hy⟩))).comp s
        (((contDiff_pt_fst y).of_le (by simp)).contDiffAt)
    rw [pdX_def]
    exact (hcd.differentiableAt (by norm_num)).hasDerivAt
  have h1x : ∀ s ∈ I₀, deriv f s + deriv h (φ (pt s y)) * pdX φ s y = 0 := fun s hs ↦ by
    let F : ℝ → ℝ := fun t ↦ f t + g y + h (φ (pt t y))
    have hF_d : HasDerivAt F (deriv f s + deriv h (φ (pt s y)) * pdX φ s y) s := by
      have hfd := hasDerivAt_of_cd1 hI₀ (by norm_num) hf2 hs
      have hhd := (hasDerivAt_of_cd1 hK (by norm_num) hh2 (himpl s hs y hy).1).comp s (hφx s hs)
      exact ((hfd.add_const (g y)).add hhd).congr_deriv (by ring)
    have hev : F =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (hI₀.mem_nhds hs) fun t ht ↦ (himpl t ht y hy).2
    have hd := hF_d.deriv
    rw [hev.deriv_eq, deriv_const'] at hd
    linarith
  have hx_eq : deriv (deriv f) x + deriv (deriv h) z * (pdX φ x y) ^ 2 +
      deriv h z * pdXX φ x y = 0 := by
    let F₁ : ℝ → ℝ := fun s ↦ deriv f s + deriv h (φ (pt s y)) * pdX φ s y
    have hF₁_d : HasDerivAt F₁ (deriv (deriv f) x +
        (deriv (deriv h) z * pdX φ x y) * pdX φ x y + deriv h z * pdXX φ x y) x := by
      have hf'd := hasDerivAt_deriv_of_cd2 hI₀ hf2 hx
      have hh'd := (hasDerivAt_deriv_of_cd2 hK hh2 (himpl x hx y hy).1).comp x (hφx x hx)
      have hpdXd := hasDerivAt_pdX hI₀ hJ₀ hφ2 hx hy
      exact (hf'd.add (hh'd.mul hpdXd)).congr_deriv (by simp [z]; ring)
    have hev : F₁ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := eventually_of_mem (hI₀.mem_nhds hx) h1x
    have hd := hF₁_d.deriv
    rw [hev.deriv_eq, deriv_const'] at hd
    linarith
  have hφy : ∀ s ∈ J₀, HasDerivAt (fun t ↦ φ (pt x t)) (pdY φ x s) s := fun s hs ↦ by
    have hcd : ContDiffAt ℝ 2 (fun t ↦ φ (pt x t)) s :=
      (hφ2.contDiffAt ((isOpen_rect hI₀ hJ₀).mem_nhds
        ((mem_rect_iff _ _ _).mpr ⟨by simpa using hx, by simpa using hs⟩))).comp s
        (((contDiff_pt_snd x).of_le (by simp)).contDiffAt)
    rw [pdY_def]
    exact (hcd.differentiableAt (by norm_num)).hasDerivAt
  have h1y : ∀ s ∈ J₀, deriv g s + deriv h (φ (pt x s)) * pdY φ x s = 0 := fun s hs ↦ by
    let G : ℝ → ℝ := fun t ↦ f x + g t + h (φ (pt x t))
    have hG_d : HasDerivAt G (deriv g s + deriv h (φ (pt x s)) * pdY φ x s) s := by
      have hgd := hasDerivAt_of_cd1 hJ₀ (by norm_num) hg2 hs
      have hhd := (hasDerivAt_of_cd1 hK (by norm_num) hh2 (himpl x hx s hs).1).comp s (hφy s hs)
      exact ((hgd.const_add (f x)).add hhd).congr_deriv (by ring)
    have hev : G =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (hJ₀.mem_nhds hs) fun t ht ↦ (himpl x hx t ht).2
    have hd := hG_d.deriv
    rw [hev.deriv_eq, deriv_const'] at hd
    linarith
  have hy_eq : deriv (deriv g) y + deriv (deriv h) z * (pdY φ x y) ^ 2 +
      deriv h z * pdYY φ x y = 0 := by
    let G₁ : ℝ → ℝ := fun s ↦ deriv g s + deriv h (φ (pt x s)) * pdY φ x s
    have hG₁_d : HasDerivAt G₁ (deriv (deriv g) y +
        (deriv (deriv h) z * pdY φ x y) * pdY φ x y + deriv h z * pdYY φ x y) y := by
      have hg'd := hasDerivAt_deriv_of_cd2 hJ₀ hg2 hy
      have hh'd := (hasDerivAt_deriv_of_cd2 hK hh2 (himpl x hx y hy).1).comp y (hφy y hy)
      have hpdYd := hasDerivAt_pdY hI₀ hJ₀ hφ2 hx hy
      exact (hg'd.add (hh'd.mul hpdYd)).congr_deriv (by simp [z]; ring)
    have hev : G₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := eventually_of_mem (hJ₀.mem_nhds hy) h1y
    have hd := hG₁_d.deriv
    rw [hev.deriv_eq, deriv_const'] at hd
    linarith
  have hfx_rel : deriv h z * pdX φ x y = -deriv f x := by linarith [h1x x hx]
  have hgy_rel : deriv h z * pdY φ x y = -deriv g y := by linarith [h1y y hy]
  have hlap_xy : pdXX φ x y + pdYY φ x y = Λ / 2 :=
    hlap x y ((mem_rect_iff _ _ _).mpr ⟨by simpa using hx, by simpa using hy⟩)
  calc
    (deriv (deriv f) x + deriv (deriv g) y) * (deriv h z) ^ 2 +
        ((deriv f x) ^ 2 + (deriv g y) ^ 2) * deriv (deriv h) z +
        (Λ / 2) * (deriv h z) ^ 3
      = (deriv (deriv f) x + deriv (deriv g) y) * (deriv h z) ^ 2 +
          ((-deriv f x) ^ 2 + (-deriv g y) ^ 2) * deriv (deriv h) z +
          (pdXX φ x y + pdYY φ x y) * (deriv h z) ^ 3 := by
        rw [hlap_xy]; ring
    _ = (deriv h z) ^ 2 * (deriv (deriv f) x + deriv (deriv h) z * (pdX φ x y) ^ 2 +
          deriv h z * pdXX φ x y) +
        (deriv h z) ^ 2 * (deriv (deriv g) y + deriv (deriv h) z * (pdY φ x y) ^ 2 +
          deriv h z * pdYY φ x y) := by
        rw [← hfx_rel, ← hgy_rel]; ring
    _ = 0 := by rw [hx_eq, hy_eq]; ring

/-- **Smooth 1D inverse reparameterization**: if `f` is `C^∞` on a nonempty open interval `I` with
`deriv f ≠ 0` on `I`, then `U := f '' I` is a nonempty open interval and `f` has a `C^∞` inverse
`fInv` on `U` such that `X u := (deriv f (fInv u))^2` is positive and `C^∞` on `U` and satisfies
`deriv X (f x) = 2 * deriv (deriv f) x`. -/
theorem exists_reparam_of_deriv_ne_zero {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hIne : I.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    IsOpen (f '' I) ∧ (f '' I).OrdConnected ∧ (f '' I).Nonempty ∧
      ∃ fInv : ℝ → ℝ,
        ContDiffOn ℝ ∞ fInv (f '' I) ∧
        (∀ x ∈ I, fInv (f x) = x) ∧
        (∀ u ∈ f '' I, f (fInv u) = u) ∧
        (∀ u ∈ f '' I, 0 < (deriv f (fInv u)) ^ 2) ∧
        ContDiffOn ℝ ∞ (fun u ↦ (deriv f (fInv u)) ^ 2) (f '' I) ∧
        ∀ x ∈ I, deriv (fun u ↦ (deriv f (fInv u)) ^ 2) (f x) = 2 * deriv (deriv f) x := by
  classical
  let U : Set ℝ := f '' I
  have hU_ne : U.Nonempty := hIne.image f
  have hU_ord : U.OrdConnected :=
    (hIc.convex.isPreconnected.image _ hf.continuousOn).ordConnected
  have hU_open : IsOpen U := by
    have hinv : ∀ x ∈ interior I, (fderiv ℝ f x).IsInvertible := fun x hx ↦ by
      rw [hI.interior_eq] at hx
      have hne : deriv f x ≠ 0 := hf' x hx
      let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x) hne)
      refine ⟨e, ?_⟩
      have hfd : fderiv ℝ f x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x) :=
        (hasDerivAt_of_cd1 hI (by simp) hf hx).hasFDerivAt.fderiv
      rw [hfd]
      ext
      simp [e, smul_eq_mul, mul_comm]
    have hmaps := (mapsTo_image f I).interior_of_contDiffOn hf (by simp) hinv
    rw [hI.interior_eq] at hmaps
    exact isOpen_iff_mem_nhds.mpr fun u ⟨x, hx, hfx⟩ ↦
      hfx ▸ mem_interior_iff_mem_nhds.mp (hmaps hx)
  obtain ⟨σ, hσ, hσpos⟩ := deriv_sign_const_on_interval hI hIc hf hf'
  have hf_inj : InjOn f I := by
    rcases hσ with rfl | rfl
    · refine (strictMonoOn_of_deriv_pos hIc.convex hf.continuousOn fun x hx ↦ ?_).injOn
      rw [hI.interior_eq] at hx
      simpa using hσpos x hx
    · refine (strictAntiOn_of_deriv_neg hIc.convex hf.continuousOn fun x hx ↦ ?_).injOn
      rw [hI.interior_eq] at hx
      linarith [hσpos x hx]
  let fInv : ℝ → ℝ := Function.invFunOn f I
  have hleft : ∀ x ∈ I, fInv (f x) = x := fun x hx ↦ hf_inj.leftInvOn_invFunOn hx
  have hright : ∀ u ∈ U, f (fInv u) = u := fun u hu ↦ Function.invFunOn_eq hu
  have hInv_mem : ∀ u ∈ U, fInv u ∈ I := fun u hu ↦ Function.invFunOn_mem hu
  have hInv_cd : ContDiffOn ℝ ∞ fInv U := by
    intro u₀ hu₀
    let x₀ := fInv u₀
    have hx₀ : x₀ ∈ I := hInv_mem u₀ hu₀
    have hne₀ : deriv f x₀ ≠ 0 := hf' x₀ hx₀
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x₀) hne₀)
    have he : (e : ℝ →L[ℝ] ℝ) = fderiv ℝ f x₀ := by
      have hfd : fderiv ℝ f x₀ = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x₀) :=
        (hasDerivAt_of_cd1 hI (by simp) hf hx₀).hasFDerivAt.fderiv
      rw [hfd]
      ext
      simp [e, smul_eq_mul, mul_comm]
    obtain ⟨Θ, hΘ, hx₀Θ, hΘI, hΘ_cd⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hI hx₀ (by simp) he
    have hu₀Θ : u₀ ∈ Θ.target := by
      have : Θ x₀ = u₀ := by rw [hΘ]; exact hright u₀ hu₀
      rw [← this]
      exact Θ.map_source hx₀Θ
    have heq : fInv =ᶠ[𝓝 u₀] Θ.symm := by
      filter_upwards [Θ.open_target.mem_nhds hu₀Θ] with u hu
      have hxΘ : Θ.symm u ∈ I := hΘI (Θ.map_target hu)
      have hfu : f (Θ.symm u) = u := by rw [← hΘ]; exact Θ.right_inv hu
      calc
        fInv u = fInv (f (Θ.symm u)) := by rw [hfu]
        _ = Θ.symm u := hleft _ hxΘ
    exact (hΘ_cd.contDiffAt (Θ.open_target.mem_nhds hu₀Θ)).congr_of_eventuallyEq heq
      |>.contDiffWithinAt
  have hf'_cd : ContDiffOn ℝ ∞ (deriv f) I :=
    hf.deriv_of_isOpen hI (m := ∞) (by simp)
  have hX_cd : ContDiffOn ℝ ∞ (fun u ↦ (deriv f (fInv u)) ^ 2) U :=
    (hf'_cd.comp hInv_cd fun u hu ↦ hInv_mem u hu).pow 2
  have hX_pos : ∀ u ∈ U, 0 < (deriv f (fInv u)) ^ 2 :=
    fun u hu ↦ sq_pos_of_ne_zero (hf' (fInv u) (hInv_mem u hu))
  have hX_deriv : ∀ x ∈ I, deriv (fun u ↦ (deriv f (fInv u)) ^ 2) (f x) =
      2 * deriv (deriv f) x := fun x hx ↦ by
    let X : ℝ → ℝ := fun u ↦ (deriv f (fInv u)) ^ 2
    have hfx : f x ∈ U := mem_image_of_mem f hx
    have hXd : HasDerivAt X (deriv X (f x)) (f x) :=
      hasDerivAt_of_cd1 hU_open (by simp) hX_cd hfx
    have hfd : HasDerivAt f (deriv f x) x :=
      hasDerivAt_of_cd1 hI (by simp) hf hx
    have hcomp : HasDerivAt (fun t ↦ X (f t)) (deriv X (f x) * deriv f x) x :=
      hXd.comp x hfd
    have hsq : HasDerivAt (fun t ↦ (deriv f t) ^ 2)
        (2 * deriv f x * deriv (deriv f) x) x := by
      have hd := (hasDerivAt_of_cd1 hI (by simp) hf'_cd hx).pow 2
      exact hd.congr_deriv (by ring)
    have hev : (fun t ↦ (deriv f t) ^ 2) =ᶠ[𝓝 x] fun t ↦ X (f t) := by
      filter_upwards [hI.mem_nhds hx] with t ht
      simp [X, hleft t ht]
    have heq_d : deriv X (f x) * deriv f x = 2 * deriv f x * deriv (deriv f) x :=
      (hcomp.congr_of_eventuallyEq hev).unique hsq
    exact mul_right_cancel₀ (hf' x hx) (by linarith)
  exact ⟨hU_open, hU_ord, hU_ne, fInv, hInv_cd, hleft, hright, hX_pos, hX_cd, hX_deriv⟩

/-- **Reduction to Eq. `\eqref{eq0}`**: under nonvanishing `f', g', h'` on open intervals
`I₀, J₀, K₀`, the inverse reparameterizations `X, Y, Z` satisfy Eq. `\eqref{eq0}` with constant
sign `\sigma \in \{1, -1\}` of `h'` on `K₀`. -/
theorem eq0_of_eq2 {Λ : ℝ} {I J K I₀ J₀ K₀ : Set ℝ}
    (hK : IsOpen K) (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀) (hK₀ : IsOpen K₀)
    (hK₀c : K₀.OrdConnected) (hI₀I : I₀ ⊆ I) (hJ₀J : J₀ ⊆ J) (hK₀K : K₀ ⊆ K)
    {f g h : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g J) (hh : ContDiffOn ℝ ∞ h K)
    (hh' : ∀ z ∈ K₀, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ)
    (himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    {fInv gInv hInv : ℝ → ℝ}
    (hfInv : (∀ x ∈ I₀, fInv (f x) = x) ∧ (∀ u ∈ f '' I₀, f (fInv u) = u) ∧
      ∀ x ∈ I₀, deriv (fun u ↦ (deriv f (fInv u)) ^ 2) (f x) = 2 * deriv (deriv f) x)
    (hgInv : (∀ y ∈ J₀, gInv (g y) = y) ∧ (∀ v ∈ g '' J₀, g (gInv v) = v) ∧
      ∀ y ∈ J₀, deriv (fun v ↦ (deriv g (gInv v)) ^ 2) (g y) = 2 * deriv (deriv g) y)
    (hhInv : (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w) ∧
      ∀ z ∈ K₀, deriv (fun w ↦ (deriv h (hInv w)) ^ 2) (h z) = 2 * deriv (deriv h) z) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ z ∈ K₀, 0 < σ * deriv h z) ∧
      ∀ u ∈ f '' I₀, ∀ v ∈ g '' J₀, ∀ w ∈ h '' K₀, u + v + w = 0 →
        let X := fun u ↦ (deriv f (fInv u)) ^ 2
        let Y := fun v ↦ (deriv g (gInv v)) ^ 2
        let Z := fun w ↦ (deriv h (hInv w)) ^ 2
        (deriv X u + deriv Y v) * Z w + (X u + Y v) * deriv Z w +
          (σ * Λ) * (Z w) ^ (3 / 2 : ℝ) = 0 := by
  obtain ⟨σ, hσ, hσpos⟩ := deriv_sign_const_on_interval hK₀ hK₀c (hh.mono hK₀K) hh'
  have hh_inj : InjOn h K₀ := by
    have hh_cont : ContinuousOn h K₀ := (hh.mono hK₀K).continuousOn
    rcases hσ with rfl | rfl
    · exact (strictMonoOn_of_deriv_pos hK₀c.convex hh_cont fun z hz ↦ by
        rw [hK₀.interior_eq] at hz; simpa using hσpos z hz).injOn
    · exact (strictAntiOn_of_deriv_neg hK₀c.convex hh_cont fun z hz ↦ by
        rw [hK₀.interior_eq] at hz; linarith [hσpos z hz]).injOn
  have heq2 := eq2_of_implicit_pde hK hI₀ hJ₀ hI₀I hJ₀J hf hg hh hPDE
    fun x hx y hy ↦ ⟨hK₀K (himpl x hx y hy).1, (himpl x hx y hy).2⟩
  refine ⟨σ, hσ, hσpos, ?_⟩
  rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ w ⟨z', hz', rfl⟩ hsum
  dsimp only
  have himp_xy := himpl x hx y hy
  have hz_eq : h z' = h (φ (pt x y)) := by linarith [himp_xy.2]
  have hz'_eq : z' = φ (pt x y) := hh_inj hz' himp_xy.1 hz_eq
  subst hz'_eq
  set z := φ (pt x y)
  have hzK₀ : z ∈ K₀ := himp_xy.1
  have hX : (deriv f (fInv (f x))) ^ 2 = (deriv f x) ^ 2 := by rw [hfInv.1 x hx]
  have hY : (deriv g (gInv (g y))) ^ 2 = (deriv g y) ^ 2 := by rw [hgInv.1 y hy]
  have hZ : (deriv h (hInv (h z))) ^ 2 = (deriv h z) ^ 2 := by rw [hhInv.1 z hzK₀]
  have hX' : deriv (fun u ↦ (deriv f (fInv u)) ^ 2) (f x) = 2 * deriv (deriv f) x :=
    hfInv.2.2 x hx
  have hY' : deriv (fun v ↦ (deriv g (gInv v)) ^ 2) (g y) = 2 * deriv (deriv g) y :=
    hgInv.2.2 y hy
  have hZ' : deriv (fun w ↦ (deriv h (hInv w)) ^ 2) (h z) = 2 * deriv (deriv h) z :=
    hhInv.2.2 z hzK₀
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs_pos : 0 < σ * deriv h z := hσpos z hzK₀
  have hpow : ((deriv h z) ^ 2) ^ (3 / 2 : ℝ) = (σ * deriv h z) ^ 3 := by
    have hsq : (deriv h z) ^ 2 = (σ * deriv h z) ^ 2 := by
      calc (deriv h z) ^ 2 = 1 * (deriv h z) ^ 2 := by ring
        _ = σ ^ 2 * (deriv h z) ^ 2 := by rw [hσsq]
        _ = (σ * deriv h z) ^ 2 := by ring
    rw [hsq, ← Real.rpow_natCast (σ * deriv h z) 2, ← Real.rpow_mul hs_pos.le]
    have h3 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  have hcube : σ * ((deriv h z) ^ 2) ^ (3 / 2 : ℝ) = (deriv h z) ^ 3 := by
    rw [hpow]
    calc
      σ * (σ * deriv h z) ^ 3 = (σ ^ 2) ^ 2 * (deriv h z) ^ 3 := by ring
      _ = (deriv h z) ^ 3 := by rw [hσsq]; ring
  rw [hX, hY, hZ, hX', hY', hZ']
  have h2 := heq2 x hx y hy
  calc
    (2 * deriv (deriv f) x + 2 * deriv (deriv g) y) * (deriv h z) ^ 2 +
        ((deriv f x) ^ 2 + (deriv g y) ^ 2) * (2 * deriv (deriv h) z) +
        (σ * Λ) * ((deriv h z) ^ 2) ^ (3 / 2 : ℝ)
      = 2 * ((deriv (deriv f) x + deriv (deriv g) y) * (deriv h z) ^ 2 +
          ((deriv f x) ^ 2 + (deriv g y) ^ 2) * deriv (deriv h) z) +
          Λ * (σ * ((deriv h z) ^ 2) ^ (3 / 2 : ℝ)) := by ring
    _ = 2 * ((deriv (deriv f) x + deriv (deriv g) y) * (deriv h z) ^ 2 +
          ((deriv f x) ^ 2 + (deriv g y) ^ 2) * deriv (deriv h) z +
          (Λ / 2) * (deriv h z) ^ 3) := by rw [hcube]; ring
    _ = 0 := by rw [h2, mul_zero]

end Reparameterization

/-! ### Part 2: Lemma (le1) on plane sections and Eqs. (eq3)-(eq4) -/

section PlaneSectionSystem

/-- **Lemma `\ref{le1}` (plane-section partial derivative identity)**: if `Q : ℝ × ℝ × ℝ → ℝ` is
differentiable at `(u, v, w) \in \Omega` (`IsOpen \Omega`), `u + v + w = 0`, and `Q` vanishes on
`{p \in \Omega | p.1 + p.2.1 + p.2.2 = 0}`, then the three partial derivatives `Q_u`, `Q_v`, and
`Q_w` at `(u, v, w)` are all equal. -/
theorem planeSection_deriv_eq {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Q : ℝ × ℝ × ℝ → ℝ} {u v w : ℝ} (hp : (u, v, w) ∈ Ω) (hsum : u + v + w = 0)
    (hQ : DifferentiableAt ℝ Q (u, v, w))
    (hvan : ∀ p ∈ Ω, p.1 + p.2.1 + p.2.2 = 0 → Q p = 0) :
    deriv (fun t ↦ Q (t, v, w)) u = deriv (fun s ↦ Q (u, s, w)) v ∧
      deriv (fun s ↦ Q (u, s, w)) v = deriv (fun r ↦ Q (u, v, r)) w := by
  have hw : w = -u - v := by linarith
  have hQu : deriv (fun t ↦ Q (t, v, w)) u = fderiv ℝ Q (u, v, w) (1, 0, 0) := by
    have hγ : HasDerivAt (fun t : ℝ ↦ (t, v, w)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk ((hasDerivAt_const u v).prodMk (hasDerivAt_const u w))
    exact (hQ.hasFDerivAt.comp_hasDerivAt u hγ).deriv
  have hQv : deriv (fun s ↦ Q (u, s, w)) v = fderiv ℝ Q (u, v, w) (0, 1, 0) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ (u, s, w)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) v :=
      (hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v w))
    exact (hQ.hasFDerivAt.comp_hasDerivAt v hγ).deriv
  have hQw : deriv (fun r ↦ Q (u, v, r)) w = fderiv ℝ Q (u, v, w) (0, 0, 1) := by
    have hγ : HasDerivAt (fun r : ℝ ↦ (u, v, r)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) w :=
      (hasDerivAt_const w u).prodMk ((hasDerivAt_const w v).prodMk (hasDerivAt_id w))
    exact (hQ.hasFDerivAt.comp_hasDerivAt w hγ).deriv
  have huw : fderiv ℝ Q (u, v, w) ((1 : ℝ), (0 : ℝ), (-1 : ℝ)) = 0 := by
    let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, v, -t - v)
    have hγu : γ u = (u, v, w) := by simp [γ, hw]
    have hγ3 : HasDerivAt (fun t : ℝ ↦ -t - v) (-1 : ℝ) u :=
      ((hasDerivAt_id u).neg.sub_const v).congr_deriv (by ring)
    have hγ_d : HasDerivAt γ ((1 : ℝ), (0 : ℝ), (-1 : ℝ)) u :=
      (hasDerivAt_id u).prodMk ((hasDerivAt_const u v).prodMk hγ3)
    have hQ' : HasFDerivAt Q (fderiv ℝ Q (u, v, w)) (γ u) := hγu.symm ▸ hQ.hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ Q (γ t)) (fderiv ℝ Q (u, v, w) (1, 0, -1)) u :=
      hQ'.comp_hasDerivAt u hγ_d
    have hγ_cont : ContinuousAt γ u := continuousAt_id.prodMk
      (continuousAt_const.prodMk (continuousAt_id.neg.sub continuousAt_const))
    have hmem : γ ⁻¹' Ω ∈ 𝓝 u := hγ_cont.preimage_mem_nhds (hγu.symm ▸ hΩ.mem_nhds hp)
    have hev : (fun t ↦ Q (γ t)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun t ht ↦ hvan (γ t) ht (by dsimp [γ]; ring)
    have hd := hcomp.deriv; rw [hev.deriv_eq, deriv_const'] at hd; exact hd.symm
  have hvw : fderiv ℝ Q (u, v, w) ((0 : ℝ), (1 : ℝ), (-1 : ℝ)) = 0 := by
    let γ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (u, s, -u - s)
    have hγv : γ v = (u, v, w) := by simp [γ, hw]
    have hγ3 : HasDerivAt (fun s : ℝ ↦ -u - s) (-1 : ℝ) v :=
      ((hasDerivAt_id v).const_sub (-u)).congr_deriv (by ring)
    have hγ_d : HasDerivAt γ ((0 : ℝ), (1 : ℝ), (-1 : ℝ)) v :=
      (hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk hγ3)
    have hQ' : HasFDerivAt Q (fderiv ℝ Q (u, v, w)) (γ v) := hγv.symm ▸ hQ.hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ Q (γ s)) (fderiv ℝ Q (u, v, w) (0, 1, -1)) v :=
      hQ'.comp_hasDerivAt v hγ_d
    have hγ_cont : ContinuousAt γ v := continuousAt_const.prodMk
      (continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id))
    have hmem : γ ⁻¹' Ω ∈ 𝓝 v := hγ_cont.preimage_mem_nhds (hγv.symm ▸ hΩ.mem_nhds hp)
    have hev : (fun s ↦ Q (γ s)) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun s hs ↦ hvan (γ s) hs (by dsimp [γ]; ring)
    have hd := hcomp.deriv; rw [hev.deriv_eq, deriv_const'] at hd; exact hd.symm
  have h1 : fderiv ℝ Q (u, v, w) (1, 0, 0) - fderiv ℝ Q (u, v, w) (0, 0, 1) = 0 := by
    rw [← (fderiv ℝ Q (u, v, w)).map_sub]; simpa [Prod.mk_sub_mk] using huw
  have h2 : fderiv ℝ Q (u, v, w) (0, 1, 0) - fderiv ℝ Q (u, v, w) (0, 0, 1) = 0 := by
    rw [← (fderiv ℝ Q (u, v, w)).map_sub]; simpa [Prod.mk_sub_mk] using hvw
  rw [hQu, hQv, hQw]; constructor <;> linarith

/-- **Plane-section hypothesis bundle for Eq. `\eqref{eq0}`**: `(X, Y, Z)` are `C^4` on open
intervals `U, V, W` with `Z > 0` on `W`, `-u - v \in W` for all `u \in U, v \in V`, and
`(X'(u) + Y'(v)) Z(-u - v) + (X(u) + Y(v)) Z'(-u - v) + \Lambda' Z(-u - v)^{3/2} = 0`. -/
def PlaneSectionZero (U V W : Set ℝ) (X Y Z : ℝ → ℝ) (Λ' : ℝ) : Prop :=
  IsOpen U ∧ U.OrdConnected ∧ IsOpen V ∧ V.OrdConnected ∧ IsOpen W ∧ W.OrdConnected ∧
  ContDiffOn ℝ 4 X U ∧ ContDiffOn ℝ 4 Y V ∧ ContDiffOn ℝ 4 Z W ∧
  (∀ w ∈ W, 0 < Z w) ∧ (∀ u ∈ U, ∀ v ∈ V, -u - v ∈ W) ∧
  ∀ u ∈ U, ∀ v ∈ V,
    (deriv X u + deriv Y v) * Z (-u - v) + (X u + Y v) * deriv Z (-u - v) +
      Λ' * (Z (-u - v)) ^ (3 / 2 : ℝ) = 0

/-- Unfolding identity for `PlaneSectionZero`. -/
theorem planeSectionZero_def (U V W : Set ℝ) (X Y Z : ℝ → ℝ) (Λ' : ℝ) :
    PlaneSectionZero U V W X Y Z Λ' ↔
      IsOpen U ∧ U.OrdConnected ∧ IsOpen V ∧ V.OrdConnected ∧ IsOpen W ∧ W.OrdConnected ∧
      ContDiffOn ℝ 4 X U ∧ ContDiffOn ℝ 4 Y V ∧ ContDiffOn ℝ 4 Z W ∧
      (∀ w ∈ W, 0 < Z w) ∧ (∀ u ∈ U, ∀ v ∈ V, -u - v ∈ W) ∧
      ∀ u ∈ U, ∀ v ∈ V,
        (deriv X u + deriv Y v) * Z (-u - v) + (X u + Y v) * deriv Z (-u - v) +
          Λ' * (Z (-u - v)) ^ (3 / 2 : ℝ) = 0 := Iff.rfl

/-- Characterization of `PlaneSectionZero`. -/
@[simp, grind =] theorem planeSectionZero_iff (U V W : Set ℝ) (X Y Z : ℝ → ℝ) (Λ' : ℝ) :
    PlaneSectionZero U V W X Y Z Λ' ↔
      IsOpen U ∧ U.OrdConnected ∧ IsOpen V ∧ V.OrdConnected ∧ IsOpen W ∧ W.OrdConnected ∧
      ContDiffOn ℝ 4 X U ∧ ContDiffOn ℝ 4 Y V ∧ ContDiffOn ℝ 4 Z W ∧
      (∀ w ∈ W, 0 < Z w) ∧ (∀ u ∈ U, ∀ v ∈ V, -u - v ∈ W) ∧
      ∀ u ∈ U, ∀ v ∈ V,
        (deriv X u + deriv Y v) * Z (-u - v) + (X u + Y v) * deriv Z (-u - v) +
          Λ' * (Z (-u - v)) ^ (3 / 2 : ℝ) = 0 := Iff.rfl

/-- Restriction of `PlaneSectionZero` to open subintervals `U₁ ⊆ U`, `V₁ ⊆ V`, `W₁ ⊆ W`. -/
theorem PlaneSectionZero.mono {U V W U₁ V₁ W₁ : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hU₁ : IsOpen U₁) (hU₁c : U₁.OrdConnected)
    (hV₁ : IsOpen V₁) (hV₁c : V₁.OrdConnected) (hW₁ : IsOpen W₁) (hW₁c : W₁.OrdConnected)
    (hUU : U₁ ⊆ U) (hVV : V₁ ⊆ V) (hWW : W₁ ⊆ W)
    (hsum : ∀ u ∈ U₁, ∀ v ∈ V₁, -u - v ∈ W₁) : PlaneSectionZero U₁ V₁ W₁ X Y Z Λ' := by
  rcases h with ⟨_, _, _, _, _, _, hX, hY, hZ, hZpos, _, heq⟩
  exact ⟨hU₁, hU₁c, hV₁, hV₁c, hW₁, hW₁c, hX.mono hUU, hY.mono hVV, hZ.mono hWW,
    fun w hw ↦ hZpos w (hWW hw), hsum, fun u hu v hv ↦ heq u (hUU hu) v (hVV hv)⟩

/-- Symmetry of `PlaneSectionZero` under swapping `(U, X)` and `(V, Y)`. -/
theorem PlaneSectionZero.symm {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') : PlaneSectionZero V U W Y X Z Λ' := by
  rcases h with ⟨hU, hUc, hV, hVc, hW, hWc, hX, hY, hZ, hZpos, hsum, heq⟩
  refine ⟨hV, hVc, hU, hUc, hW, hWc, hY, hX, hZ, hZpos,
    fun v hv u hu ↦ by simpa [sub_eq_add_neg, add_comm] using hsum u hu v hv,
    fun v hv u hu ↦ ?_⟩
  have he := heq u hu v hv; rw [show -v - u = -u - v by ring]; linarith

/-- **Sub-rectangle extraction**: around any `(u₀, v₀, w₀) ∈ U ×ˢ V ×ˢ W` with `u₀ + v₀ + w₀ = 0`
where Eq. `\eqref{eq0}` holds on the plane section `{p ∈ U ×ˢ V ×ˢ W | p.1 + p.2.1 + p.2.2 = 0}`,
there exist open intervals `U₀ ⊆ U, V₀ ⊆ V, W₀ ⊆ W` around `(u₀, v₀, w₀)` satisfying
`PlaneSectionZero U₀ V₀ W₀ X Y Z Λ'`. -/
theorem exists_open_box_planeSectionZero {U V W : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    {X Y Z : ℝ → ℝ} (hX : ContDiffOn ℝ 4 X U) (hY : ContDiffOn ℝ 4 Y V)
    (hZ : ContDiffOn ℝ 4 Z W) (hZpos : ∀ w ∈ W, 0 < Z w) {Λ' : ℝ}
    (heq0 : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, u + v + w = 0 →
      (deriv X u + deriv Y v) * Z w + (X u + Y v) * deriv Z w +
        Λ' * (Z w) ^ (3 / 2 : ℝ) = 0)
    {u₀ v₀ w₀ : ℝ} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) (hw₀ : w₀ ∈ W) (hsum : u₀ + v₀ + w₀ = 0) :
    ∃ U₀ V₀ W₀ : Set ℝ,
      u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ v₀ ∈ V₀ ∧ V₀ ⊆ V ∧ w₀ ∈ W₀ ∧ W₀ ⊆ W ∧
      PlaneSectionZero U₀ V₀ W₀ X Y Z Λ' := by
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.isOpen_iff.mp hW w₀ hw₀
  let δ : ℝ := min δ₁ (min δ₂ (δ₃ / 2))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (half_pos hδ₃))
  let U₀ := Set.Ioo (u₀ - δ) (u₀ + δ); let V₀ := Set.Ioo (v₀ - δ) (v₀ + δ)
  let W₀ := Set.Ioo (w₀ - 2 * δ) (w₀ + 2 * δ)
  have hU₀sub : U₀ ⊆ U := fun u hu ↦ hb₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δ ≤ δ₁ := min_le_left δ₁ _; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hV₀sub : V₀ ⊆ V := fun v hv ↦ hb₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δ ≤ δ₂ := (min_le_right δ₁ _).trans (min_le_left δ₂ _)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hW₀sub : W₀ ⊆ W := fun w hw ↦ hb₃ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δ ≤ δ₃ / 2 := (min_le_right δ₁ _).trans (min_le_right δ₂ _)
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hbox : ∀ u ∈ U₀, ∀ v ∈ V₀, -u - v ∈ W₀ := fun u hu v hv ↦
    ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
  exact ⟨U₀, V₀, W₀, ⟨by linarith, by linarith⟩, hU₀sub, ⟨by linarith, by linarith⟩, hV₀sub,
    ⟨by linarith, by linarith⟩, hW₀sub,
    isOpen_Ioo, ordConnected_Ioo, isOpen_Ioo, ordConnected_Ioo, isOpen_Ioo, ordConnected_Ioo,
    hX.mono hU₀sub, hY.mono hV₀sub, hZ.mono hW₀sub, fun w hw ↦ hZpos w (hW₀sub hw), hbox,
    fun u hu v hv ↦ heq0 u (hU₀sub hu) v (hV₀sub hv) (-u - v) (hW₀sub (hbox u hu v hv)) (by ring)⟩

/-- **Equation `\eqref{eq3}`**: under `PlaneSectionZero`, for all `u ∈ U, v ∈ V, w = -u - v`,
`Z w * (X'' u - Y'' v) + Z' w * (X' u - Y' v) = 0`. -/
theorem eq3_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') {u v : ℝ} (hu : u ∈ U) (hv : v ∈ V) :
    let w := -u - v
    Z w * (deriv (deriv X) u - deriv (deriv Y) v) +
      deriv Z w * (deriv X u - deriv Y v) = 0 := by
  rcases h with ⟨hU, _, hV, _, hW, _, hX, hY, hZ, hZpos, hsum, heq0⟩
  let Q : ℝ × ℝ × ℝ → ℝ := fun p ↦ (deriv X p.1 + deriv Y p.2.1) * Z p.2.2 +
    (X p.1 + Y p.2.1) * deriv Z p.2.2 + Λ' * (Z p.2.2) ^ (3 / 2 : ℝ)
  set w := -u - v; have hw : w ∈ W := hsum u hu v hv
  have hp1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) (u, v, w) := differentiableAt_fst
  have hp2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (u, v, w) :=
    differentiableAt_fst.comp (u, v, w) differentiableAt_snd
  have hp3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (u, v, w) :=
    differentiableAt_snd.comp (u, v, w) differentiableAt_snd
  have hZd := (hasDerivAt_of_cd4 hW hZ hw).differentiableAt
  have hQ : DifferentiableAt ℝ Q (u, v, w) :=
    (((((hasDerivAt_deriv_of_cd4 hU hX hu).differentiableAt.comp (u, v, w) hp1).add
        ((hasDerivAt_deriv_of_cd4 hV hY hv).differentiableAt.comp (u, v, w) hp2)).mul
        (hZd.comp (u, v, w) hp3)).add
      ((((hasDerivAt_of_cd4 hU hX hu).differentiableAt.comp (u, v, w) hp1).add
        ((hasDerivAt_of_cd4 hV hY hv).differentiableAt.comp (u, v, w) hp2)).mul
        ((hasDerivAt_deriv_of_cd4 hW hZ hw).differentiableAt.comp (u, v, w) hp3))).add
      (((hZd.comp (u, v, w) hp3).rpow_const (Or.inl (hZpos w hw).ne')).const_mul Λ')
  have hle := (planeSection_deriv_eq (hU.prod (hV.prod hW)) ⟨hu, hv, hw⟩ (by simp) hQ
    fun p hpΩ hpsum ↦ by
      simpa [Q, show p.2.2 = -p.1 - p.2.1 by linarith] using heq0 p.1 hpΩ.1 p.2.1 hpΩ.2.1).1
  have ht1 : HasDerivAt (fun t ↦ (deriv X t + deriv Y v) * Z w) (deriv (deriv X) u * Z w) u :=
    (((hasDerivAt_deriv_of_cd4 hU hX hu).add_const (deriv Y v)).mul_const (Z w)).congr_deriv
      (by ring)
  have ht2 : HasDerivAt (fun t ↦ (X t + Y v) * deriv Z w) (deriv X u * deriv Z w) u :=
    (((hasDerivAt_of_cd4 hU hX hu).add_const (Y v)).mul_const (deriv Z w)).congr_deriv (by ring)
  have hs1 : HasDerivAt (fun s ↦ (deriv X u + deriv Y s) * Z w) (deriv (deriv Y) v * Z w) v :=
    (((hasDerivAt_deriv_of_cd4 hV hY hv).const_add (deriv X u)).mul_const (Z w)).congr_deriv
      (by ring)
  have hs2 : HasDerivAt (fun s ↦ (X u + Y s) * deriv Z w) (deriv Y v * deriv Z w) v :=
    (((hasDerivAt_of_cd4 hV hY hv).const_add (X u)).mul_const (deriv Z w)).congr_deriv (by ring)
  have hQu : deriv (fun t ↦ Q (t, v, w)) u = deriv (deriv X) u * Z w + deriv X u * deriv Z w :=
    ((ht1.add ht2).add_const (Λ' * (Z w) ^ (3 / 2 : ℝ))).deriv
  have hQv : deriv (fun s ↦ Q (u, s, w)) v = deriv (deriv Y) v * Z w + deriv Y v * deriv Z w :=
    ((hs1.add hs2).add_const (Λ' * (Z w) ^ (3 / 2 : ℝ))).deriv
  rw [hQu, hQv] at hle; dsimp only; linarith

/-- **Equation `\eqref{eq32}`**: under `PlaneSectionZero`, for all `u ∈ U, v ∈ V, w = -u - v`,
`Z w * (X''' u + Y''' v) + Z' w * (X'' u + Y'' v) = 0`. -/
theorem eq32_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') {u v : ℝ} (hu : u ∈ U) (hv : v ∈ V) :
    let w := -u - v
    Z w * (deriv (deriv (deriv X)) u + deriv (deriv (deriv Y)) v) +
      deriv Z w * (deriv (deriv X) u + deriv (deriv Y) v) = 0 := by
  have heq3 : ∀ u' ∈ U, ∀ v' ∈ V, Z (-u' - v') * (deriv (deriv X) u' - deriv (deriv Y) v') +
      deriv Z (-u' - v') * (deriv X u' - deriv Y v') = 0 :=
    fun u' hu' v' hv' ↦ eq3_of_planeSectionZero h hu' hv'
  rcases h with ⟨hU, _, hV, _, hW, _, hX, hY, hZ, _, hsum, _⟩
  let Q : ℝ × ℝ × ℝ → ℝ := fun p ↦ Z p.2.2 * (deriv (deriv X) p.1 - deriv (deriv Y) p.2.1) +
    deriv Z p.2.2 * (deriv X p.1 - deriv Y p.2.1)
  set w := -u - v; have hw : w ∈ W := hsum u hu v hv
  have hp1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) (u, v, w) := differentiableAt_fst
  have hp2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (u, v, w) :=
    differentiableAt_fst.comp (u, v, w) differentiableAt_snd
  have hp3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (u, v, w) :=
    differentiableAt_snd.comp (u, v, w) differentiableAt_snd
  have hQ : DifferentiableAt ℝ Q (u, v, w) :=
    (((hasDerivAt_of_cd4 hW hZ hw).differentiableAt.comp (u, v, w) hp3).mul
      (((hasDerivAt_deriv2_of_cd4 hU hX hu).differentiableAt.comp (u, v, w) hp1).sub
        ((hasDerivAt_deriv2_of_cd4 hV hY hv).differentiableAt.comp (u, v, w) hp2))).add
      (((hasDerivAt_deriv_of_cd4 hW hZ hw).differentiableAt.comp (u, v, w) hp3).mul
        (((hasDerivAt_deriv_of_cd4 hU hX hu).differentiableAt.comp (u, v, w) hp1).sub
          ((hasDerivAt_deriv_of_cd4 hV hY hv).differentiableAt.comp (u, v, w) hp2)))
  have hle := (planeSection_deriv_eq (hU.prod (hV.prod hW)) ⟨hu, hv, hw⟩ (by simp) hQ
    fun p hpΩ hpsum ↦ by
      simpa [Q, show p.2.2 = -p.1 - p.2.1 by linarith] using heq3 p.1 hpΩ.1 p.2.1 hpΩ.2.1).1
  have ht1 : HasDerivAt (fun t ↦ Z w * (deriv (deriv X) t - deriv (deriv Y) v))
      (Z w * deriv (deriv (deriv X)) u) u :=
    (((hasDerivAt_deriv2_of_cd4 hU hX hu).sub_const (deriv (deriv Y) v)).const_mul
      (Z w)).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun t ↦ deriv Z w * (deriv X t - deriv Y v))
      (deriv Z w * deriv (deriv X) u) u :=
    (((hasDerivAt_deriv_of_cd4 hU hX hu).sub_const (deriv Y v)).const_mul
      (deriv Z w)).congr_deriv (by ring)
  have hs1 : HasDerivAt (fun s ↦ Z w * (deriv (deriv X) u - deriv (deriv Y) s))
      (-(Z w * deriv (deriv (deriv Y)) v)) v :=
    (((hasDerivAt_deriv2_of_cd4 hV hY hv).const_sub (deriv (deriv X) u)).const_mul
      (Z w)).congr_deriv (by ring)
  have hs2 : HasDerivAt (fun s ↦ deriv Z w * (deriv X u - deriv Y s))
      (-(deriv Z w * deriv (deriv Y) v)) v :=
    (((hasDerivAt_deriv_of_cd4 hV hY hv).const_sub (deriv X u)).const_mul
      (deriv Z w)).congr_deriv (by ring)
  have hQu : deriv (fun t ↦ Q (t, v, w)) u =
      Z w * deriv (deriv (deriv X)) u + deriv Z w * deriv (deriv X) u := (ht1.add ht2).deriv
  have hQv : deriv (fun s ↦ Q (u, s, w)) v =
      -(Z w * deriv (deriv (deriv Y)) v + deriv Z w * deriv (deriv Y) v) :=
    ((hs1.add hs2).congr_deriv (by ring)).deriv
  rw [hQu, hQv] at hle; dsimp only; linarith

/-- **Equation `\eqref{eq33}`**: eliminating `(Z, Z')` between `\eqref{eq3}` and `\eqref{eq32}`
using `Z > 0` yields `X''(u)^2 - Y''(v)^2 - (X'(u) - Y'(v)) (X'''(u) + Y'''(v)) = 0`. -/
theorem eq33_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') {u v : ℝ} (hu : u ∈ U) (hv : v ∈ V) :
    (deriv (deriv X) u) ^ 2 - (deriv (deriv Y) v) ^ 2 -
      (deriv X u - deriv Y v) * (deriv (deriv (deriv X)) u + deriv (deriv (deriv Y)) v) = 0 := by
  have he3 := eq3_of_planeSectionZero h hu hv; have he32 := eq32_of_planeSectionZero h hu hv
  have hZw : 0 < Z (-u - v) := h.2.2.2.2.2.2.2.2.2.1 _ (h.2.2.2.2.2.2.2.2.2.2.1 u hu v hv)
  have hmul : Z (-u - v) * ((deriv (deriv X) u) ^ 2 - (deriv (deriv Y) v) ^ 2 -
      (deriv X u - deriv Y v) * (deriv (deriv (deriv X)) u + deriv (deriv (deriv Y)) v)) = 0 := by
    calc _ = (Z (-u - v) * (deriv (deriv X) u - deriv (deriv Y) v) +
            deriv Z (-u - v) * (deriv X u - deriv Y v)) * (deriv (deriv X) u + deriv (deriv Y) v) -
          (Z (-u - v) * (deriv (deriv (deriv X)) u + deriv (deriv (deriv Y)) v) +
            deriv Z (-u - v) * (deriv (deriv X) u + deriv (deriv Y) v)) *
            (deriv X u - deriv Y v) := by ring
      _ = 0 := by rw [he3, he32]; ring
  exact (mul_eq_zero.mp hmul).resolve_left hZw.ne'

/-- **Equation `\eqref{eq4}`**: differentiating `\eqref{eq33}` with respect to `u` and `v` yields
`X''''(u) Y''(v) - Y''''(v) X''(u) = 0`. -/
theorem eq4_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') {u v : ℝ} (hu : u ∈ U) (hv : v ∈ V) :
    deriv (deriv (deriv (deriv X))) u * deriv (deriv Y) v -
      deriv (deriv (deriv (deriv Y))) v * deriv (deriv X) u = 0 := by
  have he33 : ∀ u' ∈ U, ∀ v' ∈ V, (deriv (deriv X) u') ^ 2 - (deriv (deriv Y) v') ^ 2 -
      (deriv X u' - deriv Y v') * (deriv (deriv (deriv X)) u' + deriv (deriv (deriv Y)) v') = 0 :=
    fun u' hu' v' hv' ↦ eq33_of_planeSectionZero h hu' hv'
  rcases h with ⟨hU, _, hV, _, _, _, hX, hY, _, _, _, _⟩
  have he_u : ∀ u' ∈ U, ∀ v' ∈ V,
      deriv (deriv X) u' * (deriv (deriv (deriv X)) u' - deriv (deriv (deriv Y)) v') -
        (deriv X u' - deriv Y v') * deriv (deriv (deriv (deriv X))) u' = 0 :=
    fun u' hu' v' hv' ↦ by
      let F : ℝ → ℝ := fun t ↦ (deriv (deriv X) t) ^ 2 - (deriv (deriv Y) v') ^ 2 -
        (deriv X t - deriv Y v') * (deriv (deriv (deriv X)) t + deriv (deriv (deriv Y)) v')
      have h1 := ((hasDerivAt_deriv2_of_cd4 hU hX hu').pow 2).sub_const ((deriv (deriv Y) v') ^ 2)
      have h2 := ((hasDerivAt_deriv_of_cd4 hU hX hu').sub_const (deriv Y v')).mul
        ((hasDerivAt_deriv3_of_cd4 hU hX hu').add_const (deriv (deriv (deriv Y)) v'))
      have hFd : HasDerivAt F (2 * deriv (deriv X) u' * deriv (deriv (deriv X)) u' -
          (deriv (deriv X) u' * (deriv (deriv (deriv X)) u' + deriv (deriv (deriv Y)) v') +
            (deriv X u' - deriv Y v') * deriv (deriv (deriv (deriv X))) u')) u' :=
        (h1.sub h2).congr_deriv (by ring)
      have hd := hFd.deriv
      rw [deriv_eq_on_open hU (fun t ht ↦ he33 t ht v' hv') hu', deriv_const'] at hd; linarith
  let G : ℝ → ℝ := fun s ↦ deriv (deriv X) u * (deriv (deriv (deriv X)) u -
    deriv (deriv (deriv Y)) s) - (deriv X u - deriv Y s) * deriv (deriv (deriv (deriv X))) u
  have h1 := ((hasDerivAt_deriv3_of_cd4 hV hY hv).const_sub
    (deriv (deriv (deriv X)) u)).const_mul (deriv (deriv X) u)
  have h2 := ((hasDerivAt_deriv_of_cd4 hV hY hv).const_sub (deriv X u)).mul_const
    (deriv (deriv (deriv (deriv X))) u)
  have hGd : HasDerivAt G (-(deriv (deriv X) u * deriv (deriv (deriv (deriv Y))) v) +
      deriv (deriv Y) v * deriv (deriv (deriv (deriv X))) u) v :=
    (h1.sub h2).congr_deriv (by ring)
  have hd := hGd.deriv
  rw [deriv_eq_on_open hV (fun s hs ↦ he_u u hu s hs) hv, deriv_const'] at hd; linarith

end PlaneSectionSystem

/-! ### Part 3: Section 3 ODE classification for `X' = 0` and `X'' = 0` -/

section ClassificationStep1ODE

/-- The Minkowski negative-sum set `\{-u - v \mid u \in U, v \in V\}` appearing as the domain of `Z`
along the plane section `u + v + w = 0`. -/
def negSumSet (U V : Set ℝ) : Set ℝ := {w : ℝ | ∃ u ∈ U, ∃ v ∈ V, w = -u - v}

/-- Unfolding identity for `negSumSet`. -/
theorem negSumSet_def (U V : Set ℝ) :
    negSumSet U V = {w : ℝ | ∃ u ∈ U, ∃ v ∈ V, w = -u - v} := by rfl

/-- Membership characterization for `negSumSet`. -/
@[simp, grind =] theorem mem_negSumSet_iff (U V : Set ℝ) (w : ℝ) :
    w ∈ negSumSet U V ↔ ∃ u ∈ U, ∃ v ∈ V, w = -u - v := Iff.rfl

theorem isOpen_negSumSet {U V : Set ℝ} (hV : IsOpen V) :
    IsOpen (negSumSet U V) := by
  have heq : negSumSet U V = ⋃ u ∈ U, (fun v ↦ -u - v) '' V := by
    ext w
    simp only [mem_negSumSet_iff, mem_iUnion, mem_image]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
  rw [heq]
  refine isOpen_biUnion fun u _ ↦ ?_
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun v ↦ -u - v
      invFun := fun w ↦ -u - w
      left_inv := fun v ↦ by ring
      right_inv := fun w ↦ by ring }
  exact e.isOpen_image.mpr hV

theorem ordConnected_negSumSet {U V : Set ℝ} (hUc : U.OrdConnected) (hVc : V.OrdConnected) :
    (negSumSet U V).OrdConnected := by
  have heq : negSumSet U V = (fun p : ℝ × ℝ ↦ -p.1 - p.2) '' (U ×ˢ V) := by
    ext w; simp only [mem_negSumSet_iff, mem_image, mem_prod, Prod.exists]; tauto
  rw [heq]
  exact ((hUc.convex.isPreconnected.prod hVc.convex.isPreconnected).image _
    (continuous_fst.neg.sub continuous_snd).continuousOn).ordConnected

theorem nonempty_negSumSet {U V : Set ℝ} (hUne : U.Nonempty) (hVne : V.Nonempty) :
    (negSumSet U V).Nonempty := by
  obtain ⟨u, hu⟩ := hUne; obtain ⟨v, hv⟩ := hVne; exact ⟨-u - v, u, hu, v, hv, rfl⟩

theorem negSumSet_subset {U V W : Set ℝ} (hsum : ∀ u ∈ U, ∀ v ∈ V, -u - v ∈ W) :
    negSumSet U V ⊆ W := by rintro w ⟨u, hu, v, hv, rfl⟩; exact hsum u hu v hv

/-- **Step 1 ODE classification when `X' = 0` identically on `U`**:
under `PlaneSectionZero U V W X Y Z Λ'` with `U, V` nonempty and `X > 0, Y > 0`, either:
1. `Y' = 0` on `V` and `Λ' = 0` (`X, Y, Z` are all constant on `U, V, negSumSet U V`),
2. `Y' = 0` on `V` and `Λ' ≠ 0` (`X = c_x > 0, Y = c_y > 0`, and `(c_x + c_y) Z' + Λ' Z^{3/2} = 0`),
3. or `∃ V₁ ⊆ V` nonempty open interval such that either `Z' = 0` on `negSumSet U V₁`, or `Λ' = 0`
   with `Y(v) = α e^{kv} + β`, `Z(w) = c₁ e^{-kw}` (`k ≠ 0, α ≠ 0, c₁ > 0`), and `X₀ + β = 0`. -/
theorem step1_of_deriv_X_eq_zero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hXpos : ∀ u ∈ U, 0 < X u) (hYpos : ∀ v ∈ V, 0 < Y v)
    (hX' : ∀ u ∈ U, deriv X u = 0) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ (∀ u ∈ U, X u = X₀) ∧
      (((∃ Y₀ : ℝ, 0 < Y₀ ∧ (∀ v ∈ V, Y v = Y₀) ∧ Λ' = 0 ∧
          ∀ w ∈ negSumSet U V, deriv Z w = 0)) ∨
        ((∃ Y₀ : ℝ, 0 < Y₀ ∧ (∀ v ∈ V, Y v = Y₀) ∧ Λ' ≠ 0 ∧
          ∀ w ∈ negSumSet U V, (X₀ + Y₀) * deriv Z w + Λ' * (Z w) ^ (3 / 2 : ℝ) = 0)) ∨
        (∃ V₁ : Set ℝ, IsOpen V₁ ∧ V₁.OrdConnected ∧ V₁.Nonempty ∧ V₁ ⊆ V ∧
          ((∀ w ∈ negSumSet U V₁, deriv Z w = 0) ∨
            (Λ' = 0 ∧ ∃ k α β c₁ : ℝ, k ≠ 0 ∧ α ≠ 0 ∧ 0 < c₁ ∧
              (∀ v ∈ V₁, Y v = α * Real.exp (k * v) + β) ∧
              (∀ w ∈ negSumSet U V₁, Z w = c₁ * Real.exp (-k * w)) ∧
              X₀ + β = 0)))) := by
  have hP := h
  rcases h with ⟨hU, hUc, hV, hVc, hW, _, hX, hY, hZ, hZpos, hsum, heq0⟩
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨X₀, hX₀⟩ := exists_const_of_hasDerivAt_zero hU hUc (g := X) fun u hu ↦ by
    simpa [hX' u hu] using hasDerivAt_of_cd4 hU hX hu
  have hX₀pos : 0 < X₀ := hX₀ u₀ hu₀ ▸ hXpos u₀ hu₀
  have hX'' : ∀ u ∈ U, deriv (deriv X) u = 0 := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX' hu, deriv_const']
  have hX''' : ∀ u ∈ U, deriv (deriv (deriv X)) u = 0 := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX'' hu, deriv_const']
  refine ⟨X₀, hX₀pos, hX₀, ?_⟩
  by_cases hY'zero : ∀ v ∈ V, deriv Y v = 0
  · obtain ⟨v₀, hv₀⟩ := hVne
    obtain ⟨Y₀, hY₀⟩ := exists_const_of_hasDerivAt_zero hV hVc (g := Y) fun v hv ↦ by
      simpa [hY'zero v hv] using hasDerivAt_of_cd4 hV hY hv
    have hY₀pos : 0 < Y₀ := hY₀ v₀ hv₀ ▸ hYpos v₀ hv₀
    have hZeq : ∀ w ∈ negSumSet U V, (X₀ + Y₀) * deriv Z w + Λ' * (Z w) ^ (3 / 2 : ℝ) = 0 := by
      rintro w ⟨u, hu, v, hv, rfl⟩
      have h0 := heq0 u hu v hv; rw [hX' u hu, hY'zero v hv, hX₀ u hu, hY₀ v hv] at h0; linarith
    by_cases hΛ' : Λ' = 0
    · refine Or.inl ⟨Y₀, hY₀pos, hY₀, hΛ', fun w hw ↦ ?_⟩
      have h0 := hZeq w hw; rw [hΛ', zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by linarith)
    · exact Or.inr (Or.inl ⟨Y₀, hY₀pos, hY₀, hΛ', hZeq⟩)
  · push Not at hY'zero; obtain ⟨v₁, hv₁, hv₁ne⟩ := hY'zero
    obtain ⟨V₁, hV₁, hV₁c, hv₁V₁, hV₁V, hY'ne⟩ := exists_open_interval_nhds_of_ne hV
      (hY.deriv_of_isOpen hV (m := 1) (by norm_num)).continuousOn hv₁ hv₁ne
    refine Or.inr (Or.inr ⟨V₁, hV₁, hV₁c, ⟨v₁, hv₁V₁⟩, hV₁V, ?_⟩)
    have he33 : ∀ v ∈ V₁, deriv Y v * deriv (deriv (deriv Y)) v - (deriv (deriv Y) v) ^ 2 = 0 :=
      fun v hv ↦ by
        have h0 := eq33_of_planeSectionZero hP hu₀ (hV₁V hv)
        rw [hX' u₀ hu₀, hX'' u₀ hu₀, hX''' u₀ hu₀] at h0; linarith
    obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ v ∈ V₁, deriv (deriv Y) v = k * deriv Y v := by
      obtain ⟨k, hk⟩ := exists_const_of_hasDerivAt_zero hV₁ hV₁c
        (g := fun v ↦ deriv (deriv Y) v / deriv Y v) fun v hv ↦
          ((hasDerivAt_deriv2_of_cd4 hV hY (hV₁V hv)).div (hasDerivAt_deriv_of_cd4 hV hY (hV₁V hv))
            (hY'ne v hv)).congr_deriv (by
            have h0 := he33 v hv; field_simp [hY'ne v hv]; linarith)
      exact ⟨k, fun v hv ↦ (div_eq_iff (hY'ne v hv)).mp (hk v hv)⟩
    by_cases hk0 : k = 0
    · left; rintro w ⟨u, hu, v, hv, rfl⟩
      have he3 := eq3_of_planeSectionZero hP hu (hV₁V hv)
      rw [hX' u hu, hX'' u hu, hk v hv, hk0, zero_mul] at he3
      exact (mul_eq_zero.mp (by linarith : deriv Z (-u - v) * deriv Y v = 0)).resolve_right
        (hY'ne v hv)
    · right
      obtain ⟨c₀, hc₀⟩ := exists_exp_of_deriv_eq_mul hV₁ hV₁c
        ((hY.deriv_of_isOpen hV (m := 1) (by norm_num)).mono hV₁V) k hk
      let α : ℝ := c₀ / k
      have hαne : α ≠ 0 := div_ne_zero
        (fun hz ↦ hY'ne v₁ hv₁V₁ (by rw [hc₀ v₁ hv₁V₁, hz, zero_mul])) hk0
      obtain ⟨β, hβ⟩ := exists_const_of_hasDerivAt_zero hV₁ hV₁c
        (g := fun v ↦ Y v - α * Real.exp (k * v)) fun v hv ↦ by
          have hexp : HasDerivAt (fun t ↦ α * Real.exp (k * t))
              (α * (Real.exp (k * v) * k)) v :=
            (((hasDerivAt_id v).const_mul k).exp.const_mul α).congr_deriv
              (by simp only [id_eq]; ring)
          refine ((hasDerivAt_of_cd4 hV hY (hV₁V hv)).sub hexp).congr_deriv ?_
          rw [hc₀ v hv]; dsimp [α]; field_simp [hk0]; ring
      have hY_eq : ∀ v ∈ V₁, Y v = α * Real.exp (k * v) + β := fun v hv ↦ by linarith [hβ v hv]
      let W₁ : Set ℝ := negSumSet U V₁
      have hW₁ : IsOpen W₁ := isOpen_negSumSet hV₁
      have hW₁sub : W₁ ⊆ W := negSumSet_subset fun u hu v hv ↦ hsum u hu v (hV₁V hv)
      have hZ_ode : ∀ w ∈ W₁, deriv Z w = -k * Z w := by
        rintro w ⟨u, hu, v, hv, rfl⟩
        have he3 := eq3_of_planeSectionZero hP hu (hV₁V hv)
        rw [hX' u hu, hX'' u hu, hk v hv] at he3
        linarith [(mul_eq_zero.mp (by linarith :
          deriv Y v * (k * Z (-u - v) + deriv Z (-u - v)) = 0)).resolve_left
          (hY'ne v hv)]
      obtain ⟨c₁, hc₁⟩ := exists_exp_of_deriv_eq_mul hW₁ (ordConnected_negSumSet hUc hV₁c)
        ((hZ.mono hW₁sub).of_le (by norm_num)) (-k) hZ_ode
      obtain ⟨w₀, hw₀⟩ := nonempty_negSumSet ⟨u₀, hu₀⟩ ⟨v₁, hv₁V₁⟩
      have hc₁pos : 0 < c₁ :=
        pos_of_mul_pos_left (hc₁ w₀ hw₀ ▸ hZpos w₀ (hW₁sub hw₀)) (Real.exp_pos _).le
      have hvan : ∀ w ∈ W₁,
          (-(X₀ + β) * k) + 0 * w + (Λ' * √c₁) * Real.exp ((-k / 2) * w) = 0 := by
        rintro w ⟨u, hu, v, hv, rfl⟩
        set ww := -u - v; have hww : ww ∈ W₁ := ⟨u, hu, v, hv, rfl⟩
        have he0 := heq0 u hu v (hV₁V hv)
        have hY'v : deriv Y v = α * k * Real.exp (k * v) := by
          rw [hc₀ v hv]; dsimp [α]; field_simp [hk0]
        rw [hX' u hu, hX₀ u hu, hY_eq v hv, hY'v, hc₁ ww hww, hZ_ode ww hww, hc₁ ww hww,
          mul_exp_rpow_three_halves (k := -k) (w := ww) hc₁pos.le] at he0
        have hfac : c₁ * Real.exp (-k * ww) *
            ((-(X₀ + β) * k) + 0 * ww + (Λ' * √c₁) * Real.exp ((-k / 2) * ww)) = 0 := by
          calc _ = (0 + α * k * Real.exp (k * v)) * (c₁ * Real.exp (-k * ww)) +
                (X₀ + (α * Real.exp (k * v) + β)) * (-k * (c₁ * Real.exp (-k * ww))) +
                Λ' * (c₁ * Real.exp (-k * ww) * (√c₁ * Real.exp ((-k / 2) * ww))) := by ring
            _ = 0 := he0
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc₁pos.ne' (Real.exp_ne_zero _))
      obtain ⟨hA, -, hC⟩ := eq_zero_of_const_add_mul_add_exp_eq_zero hW₁ ⟨w₀, hw₀⟩
        (fun hz ↦ hk0 (by linarith)) hvan
      exact ⟨(mul_eq_zero.mp hC).resolve_right (Real.sqrt_pos.mpr hc₁pos).ne', k, α, β, c₁, hk0,
        hαne, hc₁pos, hY_eq, hc₁, by linarith [(mul_eq_zero.mp hA).resolve_right hk0]⟩

/-- **Equation `\eqref{y2}`**: when `X'' = 0` on `U` (`X' = a₁` constant), Eq. `\eqref{eq33}`
reduces to `(Y'(v) - a₁) Y'''(v) - Y''(v)^2 = 0` on `V`. -/
theorem y2_of_planeSectionZero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) {a₁ : ℝ}
    (hX' : ∀ u ∈ U, deriv X u = a₁) :
    ∀ v ∈ V, (deriv Y v - a₁) * deriv (deriv (deriv Y)) v - (deriv (deriv Y) v) ^ 2 = 0 := by
  obtain ⟨u₀, hu₀⟩ := hUne
  have hX'' : ∀ u ∈ U, deriv (deriv X) u = 0 := fun u hu ↦ by
    rw [deriv_eq_on_open h.1 hX' hu, deriv_const']
  have hX''' : deriv (deriv (deriv X)) u₀ = 0 := by
    rw [deriv_eq_on_open h.1 hX'' hu₀, deriv_const']
  intro v hv; have he33 := eq33_of_planeSectionZero h hu₀ hv
  rw [hX' u₀ hu₀, hX'' u₀ hu₀, hX'''] at he33; linarith

/-- **Impossibility of the exponential `b₁ ≠ 0` branch when `X'' = 0, X' = a₁ ≠ 0`**:
under `PlaneSectionZero U V W X Y Z Λ'` with `U, V` nonempty, if `X(u) = a₁ u + a₂` (`a₁ ≠ 0`) and
`Y(v) = a₁ v + b₀ e^{b₁ v} + b₃` (`b₀ ≠ 0, b₁ ≠ 0`), Eq. `\eqref{eq32}` and Eq. `\eqref{eq0}`
force `a₁ * b₁ = 0` via linear independence of `{1, w, e^{-b₁ w / 2}}`, contradiction. -/
theorem not_planeSectionZero_linear_X_exp_Y {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty) (hVne : V.Nonempty)
    {a₁ a₂ b₀ b₁ b₃ : ℝ} (ha₁ : a₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0)
    (hX_eq : ∀ u ∈ U, X u = a₁ * u + a₂)
    (hY_eq : ∀ v ∈ V, Y v = a₁ * v + b₀ * Real.exp (b₁ * v) + b₃) : False := by
  have hP := h
  rcases h with ⟨hU, hUc, hV, hVc, _, _, _, _, hZ, hZpos, hsum, heq0⟩
  have hX' : ∀ u ∈ U, deriv X u = a₁ := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX_eq hu]
    exact (((hasDerivAt_id u).const_mul a₁).add_const a₂).deriv.trans (by ring)
  have hX'' : ∀ u ∈ U, deriv (deriv X) u = 0 := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX' hu, deriv_const']
  have hX''' : ∀ u ∈ U, deriv (deriv (deriv X)) u = 0 := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX'' hu, deriv_const']
  have hY' : ∀ v ∈ V, deriv Y v = a₁ + b₀ * b₁ * Real.exp (b₁ * v) := fun v hv ↦ by
    rw [deriv_eq_on_open hV hY_eq hv]
    have hd1 : HasDerivAt (fun s ↦ a₁ * s) a₁ v := by
      simpa using (hasDerivAt_id v).const_mul a₁
    have hd2 : HasDerivAt (fun s ↦ b₀ * Real.exp (b₁ * s)) (b₀ * (Real.exp (b₁ * v) * b₁)) v :=
      (((hasDerivAt_id v).const_mul b₁).exp.const_mul b₀).congr_deriv (by simp only [id_eq]; ring)
    exact ((hd1.add hd2).add_const b₃).deriv.trans (by ring)
  have hY'' : ∀ v ∈ V, deriv (deriv Y) v = b₀ * b₁ ^ 2 * Real.exp (b₁ * v) := fun v hv ↦ by
    rw [deriv_eq_on_open hV hY' hv]
    have hd : HasDerivAt (fun s ↦ a₁ + b₀ * b₁ * Real.exp (b₁ * s))
        (b₀ * b₁ * (Real.exp (b₁ * v) * b₁)) v :=
      ((((hasDerivAt_id v).const_mul b₁).exp.const_mul (b₀ * b₁)).const_add a₁).congr_deriv
        (by simp only [id_eq]; ring)
    exact hd.deriv.trans (by ring)
  have hY''' : ∀ v ∈ V, deriv (deriv (deriv Y)) v = b₀ * b₁ ^ 3 * Real.exp (b₁ * v) :=
    fun v hv ↦ by
      rw [deriv_eq_on_open hV hY'' hv]
      have hd : HasDerivAt (fun s ↦ b₀ * b₁ ^ 2 * Real.exp (b₁ * s))
          (b₀ * b₁ ^ 2 * (Real.exp (b₁ * v) * b₁)) v :=
        (((hasDerivAt_id v).const_mul b₁).exp.const_mul (b₀ * b₁ ^ 2)).congr_deriv
          (by simp only [id_eq]; ring)
      exact hd.deriv.trans (by ring)
  let W₁ : Set ℝ := negSumSet U V
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hV
  have hW₁sub : W₁ ⊆ W := negSumSet_subset hsum
  have hZ_ode : ∀ w ∈ W₁, deriv Z w = -b₁ * Z w := by
    rintro w ⟨u, hu, v, hv, rfl⟩
    have he32 := eq32_of_planeSectionZero hP hu hv
    rw [hX'' u hu, hX''' u hu, hY'' v hv, hY''' v hv] at he32
    have hlin := (mul_eq_zero.mp (by linarith :
      b₀ * b₁ ^ 2 * Real.exp (b₁ * v) * (b₁ * Z (-u - v) + deriv Z (-u - v)) = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero hb₀ (pow_ne_zero 2 hb₁)) (Real.exp_ne_zero _))
    linarith
  obtain ⟨c₁, hc₁⟩ := exists_exp_of_deriv_eq_mul hW₁ (ordConnected_negSumSet hUc hVc)
    ((hZ.mono hW₁sub).of_le (by norm_num)) (-b₁) hZ_ode
  obtain ⟨w₀, hw₀⟩ := nonempty_negSumSet hUne hVne
  have hc₁pos : 0 < c₁ :=
    pos_of_mul_pos_left (hc₁ w₀ hw₀ ▸ hZpos w₀ (hW₁sub hw₀)) (Real.exp_pos _).le
  have hvan : ∀ w ∈ W₁,
      (2 * a₁ - b₁ * (a₂ + b₃)) + (a₁ * b₁) * w + (Λ' * √c₁) * Real.exp ((-b₁ / 2) * w) = 0 := by
    rintro w ⟨u, hu, v, hv, rfl⟩
    set ww := -u - v; have hww : ww ∈ W₁ := ⟨u, hu, v, hv, rfl⟩
    have he0 := heq0 u hu v hv
    rw [hX' u hu, hX_eq u hu, hY' v hv, hY_eq v hv, hc₁ ww hww, hZ_ode ww hww, hc₁ ww hww,
      mul_exp_rpow_three_halves (k := -b₁) (w := ww) hc₁pos.le] at he0
    have huv : u + v = -ww := by ring
    have hfac : c₁ * Real.exp (-b₁ * ww) *
        ((2 * a₁ - b₁ * (a₂ + b₃)) + (a₁ * b₁) * ww + (Λ' * √c₁) * Real.exp ((-b₁ / 2) * ww)) =
        0 := by
      calc c₁ * Real.exp (-b₁ * ww) * ((2 * a₁ - b₁ * (a₂ + b₃)) + (a₁ * b₁) * ww +
              (Λ' * √c₁) * Real.exp ((-b₁ / 2) * ww))
          = (a₁ + (a₁ + b₀ * b₁ * Real.exp (b₁ * v))) * (c₁ * Real.exp (-b₁ * ww)) +
            (a₁ * u + a₂ + (a₁ * v + b₀ * Real.exp (b₁ * v) + b₃)) *
              (-b₁ * (c₁ * Real.exp (-b₁ * ww))) +
            Λ' * (c₁ * Real.exp (-b₁ * ww) * (√c₁ * Real.exp ((-b₁ / 2) * ww))) := by
              linear_combination c₁ * Real.exp (-b₁ * ww) * a₁ * b₁ * huv
        _ = 0 := he0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc₁pos.ne' (Real.exp_ne_zero _))
  obtain ⟨-, hB, -⟩ := eq_zero_of_const_add_mul_add_exp_eq_zero hW₁ ⟨w₀, hw₀⟩
    (fun hz ↦ hb₁ (by linarith)) hvan
  exact mul_ne_zero ha₁ hb₁ hB

/-- **Step 1 ODE classification when `X'' = 0` identically on `U` and `X' ≠ 0`**:
under `PlaneSectionZero U V W X Y Z Λ'` with `U` nonempty, `X'' = 0` on `U`, and
`∃ u₁ ∈ U, X' u₁ ≠ 0`, we have `X(u) = a₁ u + a₂` (`a₁ ≠ 0`) and either:
1. `Y(v) = a₁ v + b₂` on `V` (rotational case), or
2. on a nonempty open subinterval `V₁ ⊆ V`, `Y(v) = c v + b₃` with `c ≠ a₁` and `Z'(w) = 0` on
   `negSumSet U V₁` (translation case).
The exponential branch (`b₁ ≠ 0`) of `\eqref{y2}` is eliminated as impossible. -/
theorem step1_of_deriv_deriv_X_eq_zero {U V W : Set ℝ} {X Y Z : ℝ → ℝ} {Λ' : ℝ}
    (h : PlaneSectionZero U V W X Y Z Λ') (hUne : U.Nonempty)
    (hX'' : ∀ u ∈ U, deriv (deriv X) u = 0) (hX'nz : ∃ u₁ ∈ U, deriv X u₁ ≠ 0) :
    ∃ a₁ a₂ : ℝ, a₁ ≠ 0 ∧ (∀ u ∈ U, X u = a₁ * u + a₂) ∧
      ((∃ b₂ : ℝ, ∀ v ∈ V, Y v = a₁ * v + b₂) ∨
        (∃ V₁ : Set ℝ, IsOpen V₁ ∧ V₁.OrdConnected ∧ V₁.Nonempty ∧ V₁ ⊆ V ∧
          (∃ c b₃ : ℝ, c ≠ a₁ ∧ ∀ v ∈ V₁, Y v = c * v + b₃) ∧
          ∀ w ∈ negSumSet U V₁, deriv Z w = 0)) := by
  have hP := h
  rcases h with ⟨hU, hUc, hV, hVc, hW, hWc, hX, hY, hZ, _, hsum, _⟩
  obtain ⟨a₁, a₂, hX_eq⟩ := exists_affine_of_deriv_deriv_eq_zero hU hUc
    (hX.of_le (by norm_num)) hX''
  have hX' : ∀ u ∈ U, deriv X u = a₁ := fun u hu ↦ by
    rw [deriv_eq_on_open hU hX_eq hu]
    exact (((hasDerivAt_id u).const_mul a₁).add_const a₂).deriv.trans (by ring)
  obtain ⟨u₁, hu₁, hu₁ne⟩ := hX'nz
  have ha₁ : a₁ ≠ 0 := by rwa [hX' u₁ hu₁] at hu₁ne
  refine ⟨a₁, a₂, ha₁, hX_eq, ?_⟩
  by_cases hY'eq : ∀ v ∈ V, deriv Y v = a₁
  · obtain ⟨b₂, hb₂⟩ := exists_affine_of_deriv_eq_const hV hVc (hY.of_le (by norm_num)) a₁ hY'eq
    exact Or.inl ⟨b₂, hb₂⟩
  · push Not at hY'eq; obtain ⟨v₁, hv₁, hv₁ne⟩ := hY'eq
    obtain ⟨V₁, hV₁, hV₁c, hv₁V₁, hV₁V, hY'ne⟩ := exists_open_interval_nhds_of_ne hV
      (hY.deriv_of_isOpen hV (m := 1) (by norm_num)).continuousOn hv₁ hv₁ne
    have hy2 := y2_of_planeSectionZero hP hUne hX'
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, ∀ v ∈ V₁, deriv (deriv Y) v = b₁ * (deriv Y v - a₁) := by
      obtain ⟨b₁, hb₁⟩ := exists_const_of_hasDerivAt_zero hV₁ hV₁c
        (g := fun v ↦ deriv (deriv Y) v / (deriv Y v - a₁)) fun v hv ↦
          ((hasDerivAt_deriv2_of_cd4 hV hY (hV₁V hv)).div
            ((hasDerivAt_deriv_of_cd4 hV hY (hV₁V hv)).sub_const a₁)
            (sub_ne_zero.mpr (hY'ne v hv))).congr_deriv (by
              have h0 := hy2 v (hV₁V hv); have := sub_ne_zero.mpr (hY'ne v hv)
              field_simp; linarith)
      exact ⟨b₁, fun v hv ↦ (div_eq_iff (sub_ne_zero.mpr (hY'ne v hv))).mp (hb₁ v hv)⟩
    by_cases hb₁0 : b₁ = 0
    · have hY''0 : ∀ v ∈ V₁, deriv (deriv Y) v = 0 := fun v hv ↦ by rw [hb₁ v hv, hb₁0, zero_mul]
      obtain ⟨c, b₃, hY_eq⟩ := exists_affine_of_deriv_deriv_eq_zero hV₁ hV₁c
        ((hY.mono hV₁V).of_le (by norm_num)) hY''0
      have hY'c : ∀ v ∈ V₁, deriv Y v = c := fun v hv ↦ by
        rw [deriv_eq_on_open hV₁ hY_eq hv]
        exact (((hasDerivAt_id v).const_mul c).add_const b₃).deriv.trans (by ring)
      have hcne : c ≠ a₁ := by rw [← hY'c v₁ hv₁V₁]; exact hY'ne v₁ hv₁V₁
      refine Or.inr ⟨V₁, hV₁, hV₁c, ⟨v₁, hv₁V₁⟩, hV₁V, ⟨c, b₃, hcne, hY_eq⟩, ?_⟩
      rintro w ⟨u, hu, v, hv, rfl⟩
      have he3 := eq3_of_planeSectionZero hP hu (hV₁V hv)
      rw [hX'' u hu, hY''0 v hv, hX' u hu, hY'c v hv] at he3
      exact (mul_eq_zero.mp (by linarith : deriv Z (-u - v) * (a₁ - c) = 0)).resolve_right
        (sub_ne_zero.mpr hcne.symm)
    · exfalso
      obtain ⟨C, hC⟩ := exists_exp_of_deriv_eq_mul hV₁ hV₁c
        (((hY.deriv_of_isOpen hV (m := 1) (by norm_num)).mono hV₁V).sub contDiffOn_const) b₁
        fun v hv ↦ by
          rw [((hasDerivAt_deriv_of_cd4 hV hY (hV₁V hv)).sub_const a₁).deriv, hb₁ v hv]
      let b₀ : ℝ := C / b₁
      have hb₀ne : b₀ ≠ 0 := div_ne_zero
        (fun hz ↦ sub_ne_zero.mpr (hY'ne v₁ hv₁V₁) (by rw [hC v₁ hv₁V₁, hz, zero_mul])) hb₁0
      obtain ⟨b₃, hb₃⟩ := exists_const_of_hasDerivAt_zero hV₁ hV₁c
        (g := fun v ↦ Y v - (a₁ * v + b₀ * Real.exp (b₁ * v))) fun v hv ↦ by
          have hd1 : HasDerivAt (fun s ↦ a₁ * s) a₁ v := by
            simpa using (hasDerivAt_id v).const_mul a₁
          have hd2 : HasDerivAt (fun s ↦ b₀ * Real.exp (b₁ * s))
              (b₀ * (Real.exp (b₁ * v) * b₁)) v :=
            (((hasDerivAt_id v).const_mul b₁).exp.const_mul b₀).congr_deriv
              (by simp only [id_eq]; ring)
          refine ((hasDerivAt_of_cd4 hV hY (hV₁V hv)).sub (hd1.add hd2)).congr_deriv ?_
          have hYv : deriv Y v = a₁ + C * Real.exp (b₁ * v) := by linarith [hC v hv]
          rw [hYv]; dsimp [b₀]; field_simp [hb₁0]; ring
      have hY_eq : ∀ v ∈ V₁, Y v = a₁ * v + b₀ * Real.exp (b₁ * v) + b₃ :=
        fun v hv ↦ by linarith [hb₃ v hv]
      exact not_planeSectionZero_linear_X_exp_Y
        (hP.mono hU hUc hV₁ hV₁c hW hWc Subset.rfl hV₁V Subset.rfl
          fun u hu v hv ↦ hsum u hu v (hV₁V hv))
        hUne ⟨v₁, hv₁V₁⟩ ha₁ hb₀ne hb₁0 hX_eq hY_eq

end ClassificationStep1ODE

end Papers.arxiv_2605_13033
