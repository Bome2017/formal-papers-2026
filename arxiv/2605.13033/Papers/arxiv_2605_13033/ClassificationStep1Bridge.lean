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
public import Papers.arxiv_2605_13033.ClassificationStep1

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Separable Critical Points of the Dirichlet Energy: Classification Step 1 Bridges

Geometric PDE bridges connecting the Section 3 ODE classification in `ClassificationStep1`
(specifically `X' = 0` and `X'' = 0`) to explicit surface families on rectangular planar domains
`rect I₁ J₁`: cylindrical translation surfaces (`f' = 0` or `g' = 0`), general translation
surfaces (`Z' = 0`), oblique parabolic cylinders (`X, Y` constant with `Λ ≠ 0`), vertically
shifted trig-exp homothetical surfaces (`Z = c₁ exp(-k w)` with `Λ = 0`), and shifted-axis
rotational surfaces (`X(u) = a₁ u + a₂, Y(v) = a₁ v + b₂`), together with the master Step-1
bridge theorem `classification_step1_of_deriv_deriv_zero`.

## Main declarations
- `Papers.arxiv_2605_13033.bridge_cylindrical_of_deriv_f_eq_zero`,
  `Papers.arxiv_2605_13033.bridge_cylindrical_of_deriv_g_eq_zero`: degenerate cylindrical cases.
- `Papers.arxiv_2605_13033.bridge_translation_of_deriv_Z_eq_zero`: `Z' = 0` translation bridge.
- `Papers.arxiv_2605_13033.bridge_oblique_cylinder_of_const_X_Y`: constant `(X, Y)` bridge.
- `Papers.arxiv_2605_13033.bridge_shifted_homothetical_of_exp_Z`,
  `Papers.arxiv_2605_13033.bridge_shifted_homothetical_of_const_X_exp_Z`: vertically shifted
  homothetical bridges (`Λ = 0`).
- `Papers.arxiv_2605_13033.bridge_rotational_of_linear_X_Y`: shifted-axis rotational bridge.
- `Papers.arxiv_2605_13033.classification_step1_of_deriv_deriv_X_zero`,
  `Papers.arxiv_2605_13033.classification_step1_of_deriv_deriv_zero`: master Step-1 bridges.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 1 (Proposition 1.2)
  and Section 3 ("First step of the proof of Theorem \ref{t1}"), lines 123–164 and 253–342.

## Formalization Notes
None formalized in this module; the oblique parabolic cylinder (`X, Y` constant, `Λ ≠ 0`) and
vertically shifted trig-exp homothetical (`X` constant, `Z` exponential, `Λ = 0`) outcomes are
explicitly included in `classification_step1_of_deriv_deriv_zero`.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Private calculus, PDE, and domain helpers -/

section PrivateHelpers

private lemma hasDerivAt_of_cd1 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  exact ((hf.differentiableOn hn0).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_deriv_of_cd2 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  hasDerivAt_of_cd1 hs le_rfl (hf.deriv_of_isOpen hs (m := 1) (by norm_num)) hx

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

private lemma exists_trig_of_deriv_deriv_eq_neg_sq {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u s) {k : ℝ} (hk : k ≠ 0)
    (heq : ∀ x ∈ s, deriv (deriv u) x = -(k ^ 2) * u x) :
    ∃ a₁ a₂ : ℝ, ∀ x ∈ s, u x = a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x) := by
  let A : ℝ → ℝ := fun x ↦ deriv u x * Real.cos (k * x) + k * u x * Real.sin (k * x)
  let B : ℝ → ℝ := fun x ↦ deriv u x * Real.sin (k * x) - k * u x * Real.cos (k * x)
  have hcos : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.cos (k * t)) (-Real.sin (k * x) * k) x := fun x ↦
    (((hasDerivAt_id x).const_mul k).cos).congr_deriv (by simp only [id_eq]; ring)
  have hsin : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sin (k * t)) (Real.cos (k * x) * k) x := fun x ↦
    (((hasDerivAt_id x).const_mul k).sin).congr_deriv (by simp only [id_eq]; ring)
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := A) fun x hx ↦
    (((hasDerivAt_deriv_of_cd2 hs hu hx).mul (hcos x)).add (((hasDerivAt_of_cd1 hs (by norm_num)
      hu hx).const_mul k).mul (hsin x))).congr_deriv (by rw [heq x hx]; ring)
  obtain ⟨c₂, hc₂⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := B) fun x hx ↦
    (((hasDerivAt_deriv_of_cd2 hs hu hx).mul (hsin x)).sub (((hasDerivAt_of_cd1 hs (by norm_num)
      hu hx).const_mul k).mul (hcos x))).congr_deriv (by rw [heq x hx]; ring)
  refine ⟨-c₂ / k, c₁ / k, fun x hx ↦ ?_⟩
  have hcomb : k * u x = c₁ * Real.sin (k * x) - c₂ * Real.cos (k * x) := by
    calc k * u x = k * u x * (Real.sin (k * x) ^ 2 + Real.cos (k * x) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = A x * Real.sin (k * x) - B x * Real.cos (k * x) := by simp only [A, B]; ring
      _ = c₁ * Real.sin (k * x) - c₂ * Real.cos (k * x) := by rw [hc₁ x hx, hc₂ x hx]
  field_simp; linarith

private lemma exists_log_linear_of_rot_ode {Λ : ℝ} {R : Set ℝ} (hR : IsOpen R)
    (hRc : R.OrdConnected) (hRpos : R ⊆ Set.Ioi 0) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ R)
    (heq : ∀ r ∈ R, 4 * deriv ρ r + 4 * r * deriv (deriv ρ) r = Λ / 2) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂ := by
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

private lemma continuous_const_sign_on_interval {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ s) (hφne : ∀ x ∈ s, φ x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ s, 0 < σ * φ x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun _ h ↦ h.elim⟩
  have hpre : IsPreconnected s := hsc.convex.isPreconnected
  rcases lt_or_gt_of_ne (hφne x₀ hx₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    have hlt : φ x < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx₀ hx hφ ⟨hneg.le, hge⟩
      exact hφne c hc hc0
    linarith
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    have hgt : 0 < φ x := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hc0⟩ := hpre.intermediate_value hx hx₀ hφ ⟨hle, hpos.le⟩
      exact hφne c hc hc0
    linarith

private lemma strictMono_or_strictAnti_of_deriv_ne_zero {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hf' : ∀ x ∈ s, deriv f x ≠ 0) :
    StrictMonoOn f s ∨ StrictAntiOn f s := by
  obtain ⟨σ, hσ, hσpos⟩ := continuous_const_sign_on_interval hs hsc
    (hf.deriv_of_isOpen hs (m := 1) (by simp)).continuousOn hf'
  rcases hσ with rfl | rfl
  · left; refine strictMonoOn_of_deriv_pos hsc.convex hf.continuousOn fun x hx ↦ ?_
    rw [hs.interior_eq] at hx; simpa using hσpos x hx
  · right; refine strictAntiOn_of_deriv_neg hsc.convex hf.continuousOn fun x hx ↦ ?_
    rw [hs.interior_eq] at hx; linarith [hσpos x hx]

private lemma injOn_of_deriv_ne_zero {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hf' : ∀ x ∈ s, deriv f x ≠ 0) : InjOn f s := by
  rcases strictMono_or_strictAnti_of_deriv_ne_zero hs hsc hf hf' with hm | ha
  · exact hm.injOn
  · exact ha.injOn

private lemma deriv_eq_const_of_sq_eq {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f s) {c : ℝ} (hc : 0 < c)
    (hsq : ∀ x ∈ s, (deriv f x) ^ 2 = c) :
    ∃ a : ℝ, a ≠ 0 ∧ a ^ 2 = c ∧ ∀ x ∈ s, deriv f x = a := by
  have hf' : ∀ x ∈ s, deriv f x ≠ 0 := fun x hx hz ↦ by
    have := hsq x hx; rw [hz, zero_pow two_ne_zero] at this; linarith
  obtain ⟨σ, hσ, hσpos⟩ := continuous_const_sign_on_interval hs hsc
    (hf.deriv_of_isOpen hs (m := 1) (by simp)).continuousOn hf'
  let a : ℝ := σ * √c
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha_sq : a ^ 2 = c := by
    calc a ^ 2 = σ ^ 2 * (√c) ^ 2 := by dsimp [a]; ring
      _ = c := by rw [hσsq, Real.sq_sqrt hc.le, one_mul]
  have ha_ne : a ≠ 0 := fun hz ↦ by rw [hz, zero_pow two_ne_zero] at ha_sq; linarith
  refine ⟨a, ha_ne, ha_sq, fun x hx ↦ ?_⟩
  have hpos1 : 0 < σ * deriv f x := hσpos x hx
  have hpos2 : 0 < √c := Real.sqrt_pos.mpr hc
  have hsq' : (σ * deriv f x) ^ 2 = (√c) ^ 2 := by
    calc (σ * deriv f x) ^ 2 = σ ^ 2 * (deriv f x) ^ 2 := by ring
      _ = c := by rw [hσsq, hsq x hx, one_mul]
      _ = (√c) ^ 2 := (Real.sq_sqrt hc.le).symm
  have heq : σ * deriv f x = √c :=
    (sq_eq_sq₀ hpos1.le hpos2.le).mp hsq'
  calc deriv f x = σ ^ 2 * deriv f x := by rw [hσsq, one_mul]
    _ = σ * (σ * deriv f x) := by ring
    _ = a := by rw [heq]

private lemma ordConnected_inter_preimage {I U : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hUc : U.OrdConnected) :
    (I ∩ f ⁻¹' U).OrdConnected := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ x hx ↦ ?_⟩
  have hxI : x ∈ I := hIc.out hx₁.1 hx₂.1 hx
  refine ⟨hxI, ?_⟩
  rcases strictMono_or_strictAnti_of_deriv_ne_zero hI hIc hf hf' with hm | ha
  · exact hUc.out hx₁.2 hx₂.2 ⟨hm.monotoneOn hx₁.1 hxI hx.1, hm.monotoneOn hxI hx₂.1 hx.2⟩
  · exact hUc.out hx₂.2 hx₁.2 ⟨ha.antitoneOn hxI hx₂.1 hx.2, ha.antitoneOn hx₁.1 hxI hx.1⟩

private lemma continuous_pt_fst (y : ℝ) : Continuous (fun t : ℝ ↦ pt t y) := by
  rw [show (fun t : ℝ ↦ pt t y) = fun t ↦ pt 0 y + t • EuclideanSpace.single 0 (1 : ℝ) by
    ext t i; fin_cases i <;> simp]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma continuous_pt_snd (x : ℝ) : Continuous (fun s : ℝ ↦ pt x s) := by
  rw [show (fun s : ℝ ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) by
    ext s i; fin_cases i <;> simp]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma contDiff_pt_snd (x : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ pt x s) := by
  rw [show (fun s : ℝ ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) by
    ext s i; fin_cases i <;> simp]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma satisfiesDirichletPDE_congr {Λ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hEq : Set.EqOn φ ψ Ω)
    (hψ : SatisfiesDirichletPDE Λ Ω ψ) : SatisfiesDirichletPDE Λ Ω φ := by
  rw [satisfiesDirichletPDE_pt_iff hΩ] at hψ ⊢
  refine ⟨hψ.1.congr hEq, fun x y hxy ↦ ?_⟩
  have hX : (fun t ↦ pdX φ t y) =ᶠ[𝓝 x] fun t ↦ pdX ψ t y := by
    filter_upwards [(hΩ.preimage (continuous_pt_fst y)).mem_nhds hxy] with t ht
    have hline : (fun s ↦ φ (pt s y)) =ᶠ[𝓝 t] fun s ↦ ψ (pt s y) := by
      filter_upwards [(hΩ.preimage (continuous_pt_fst y)).mem_nhds ht] with s hs; exact hEq hs
    rw [pdX_def, pdX_def, hline.deriv_eq]
  have hY : (fun s ↦ pdY φ x s) =ᶠ[𝓝 y] fun s ↦ pdY ψ x s := by
    filter_upwards [(hΩ.preimage (continuous_pt_snd x)).mem_nhds hxy] with s hs
    have hline : (fun r ↦ φ (pt x r)) =ᶠ[𝓝 s] fun r ↦ ψ (pt x r) := by
      filter_upwards [(hΩ.preimage (continuous_pt_snd x)).mem_nhds hs] with r hr; exact hEq hr
    rw [pdY_def, pdY_def, hline.deriv_eq]
  rw [pdXX_def, hX.deriv_eq, ← pdXX_def, pdYY_def, hY.deriv_eq, ← pdYY_def]
  exact hψ.2 x y hxy

private lemma satisfiesDirichletPDE_sub_const {Λ z₀ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : SatisfiesDirichletPDE Λ Ω φ) :
    SatisfiesDirichletPDE Λ Ω (fun p ↦ φ p - z₀) := by
  rw [satisfiesDirichletPDE_pt_iff hΩ] at hφ ⊢
  refine ⟨hφ.1.sub contDiffOn_const, fun x y hxy ↦ ?_⟩
  have hX : (fun t ↦ pdX (fun p ↦ φ p - z₀) t y) = fun t ↦ pdX φ t y := by
    funext t; rw [pdX_def, pdX_def, deriv_sub_const]
  have hY : (fun s ↦ pdY (fun p ↦ φ p - z₀) x s) = fun s ↦ pdY φ x s := by
    funext s; rw [pdY_def, pdY_def, deriv_sub_const]
  rw [pdXX_def, hX, ← pdXX_def, pdYY_def, hY, ← pdYY_def]
  exact hφ.2 x y hxy

private lemma satisfiesDirichletPDE_swap {Λ : ℝ} {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : SatisfiesDirichletPDE Λ (rect I J) φ) :
    SatisfiesDirichletPDE Λ (rect J I) (fun q ↦ φ (pt (q 1) (q 0))) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ (pt (q 1) (q 0))
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI hJ)] at hφ
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hJ hI)]
  have hmap : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ pt (q 1) (q 0)) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ pt (q 1) (q 0)) =
        fun q ↦ (q 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (q 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
      ext q i; fin_cases i <;> simp]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul contDiff_const)
  refine ⟨hφ.1.comp (hmap.of_le (by simp)).contDiffOn fun q hq ↦ ?_, fun y x hyx ↦ ?_⟩
  · have hq' := (mem_rect_iff J I q).mp hq
    exact (mem_rect_iff I J _).mpr ⟨by simpa using hq'.2, by simpa using hq'.1⟩
  · have hyx' := (mem_rect_iff J I _).mp hyx
    simp only [pt_zero, pt_one] at hyx'
    have hxy : pt x y ∈ rect I J := (mem_rect_iff I J _).mpr ⟨by simpa using hyx'.2,
      by simpa using hyx'.1⟩
    have hX : (fun t ↦ pdX ψ t x) = fun t ↦ pdY φ x t := by
      funext t; simp [ψ, pdX_def, pdY_def]
    have hY : (fun s ↦ pdY ψ y s) = fun s ↦ pdX φ s y := by
      funext s; simp [ψ, pdY_def, pdX_def]
    have h1 : pdXX ψ y x = pdYY φ x y := by rw [pdXX_def, hX, ← pdYY_def]
    have h2 : pdYY ψ y x = pdXX φ x y := by rw [pdYY_def, hY, ← pdXX_def]
    change pdXX ψ y x + pdYY ψ y x = Λ / 2
    rw [h1, h2, add_comm]
    exact hφ.2 x y hxy

private lemma pdXX_eq_of_eqOn_rect {I J : Set ℝ} (hI : IsOpen I)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hEq : ∀ x ∈ I, ∀ y ∈ J, φ (pt x y) = ψ (pt x y))
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) : pdXX φ x y = pdXX ψ x y := by
  have hX : (fun t ↦ pdX φ t y) =ᶠ[𝓝 x] fun t ↦ pdX ψ t y := by
    filter_upwards [hI.mem_nhds hx] with t ht
    have hline : (fun s ↦ φ (pt s y)) =ᶠ[𝓝 t] fun s ↦ ψ (pt s y) := by
      filter_upwards [hI.mem_nhds ht] with s hs; exact hEq s hs y hy
    rw [pdX_def, pdX_def, hline.deriv_eq]
  rw [pdXX_def, hX.deriv_eq, ← pdXX_def]

private lemma pdYY_eq_of_eqOn_rect {I J : Set ℝ} (hJ : IsOpen J)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hEq : ∀ x ∈ I, ∀ y ∈ J, φ (pt x y) = ψ (pt x y))
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) : pdYY φ x y = pdYY ψ x y := by
  have hY : (fun s ↦ pdY φ x s) =ᶠ[𝓝 y] fun s ↦ pdY ψ x s := by
    filter_upwards [hJ.mem_nhds hy] with s hs
    have hline : (fun r ↦ φ (pt x r)) =ᶠ[𝓝 s] fun r ↦ ψ (pt x r) := by
      filter_upwards [hJ.mem_nhds hs] with r hr; exact hEq x hx r hr
    rw [pdY_def, pdY_def, hline.deriv_eq]
  rw [pdYY_def, hY.deriv_eq, ← pdYY_def]

private lemma pdXX_rotational {x₀ y₀ : ℝ} {R : Set ℝ} (hR : IsOpen R) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ R) {x y : ℝ} (hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ∈ R) :
    pdXX (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) x y =
      2 * deriv ρ ((x - x₀) ^ 2 + (y - y₀) ^ 2) +
        4 * (x - x₀) ^ 2 * deriv (deriv ρ) ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
  let q : ℝ → ℝ := fun t ↦ (t - x₀) ^ 2 + (y - y₀) ^ 2
  have hq_d : ∀ t : ℝ, HasDerivAt q (2 * (t - x₀)) t := fun t ↦
    ((((hasDerivAt_id t).sub_const x₀).pow 2).add_const ((y - y₀) ^ 2)).congr_deriv
      (by simp only [id_eq]; ring)
  have hev : (fun t ↦ pdX (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) t y) =ᶠ[𝓝 x]
      fun t ↦ 2 * (t - x₀) * deriv ρ (q t) := by
    filter_upwards [(hR.preimage (((continuous_id.sub continuous_const).pow 2).add
      continuous_const)).mem_nhds hr] with t ht
    rw [pdX_def]; simp only [pt_zero, pt_one]
    exact ((hasDerivAt_of_cd1 hR (by norm_num) hρ ht).comp t (hq_d t)).deriv.trans (mul_comm _ _)
  have hdA : HasDerivAt (fun t ↦ 2 * (t - x₀)) 2 x :=
    (((hasDerivAt_id x).sub_const x₀).const_mul 2).congr_deriv (by ring)
  have hrq : q x ∈ R := hr
  have hdB : HasDerivAt (fun t ↦ deriv ρ (q t)) (deriv (deriv ρ) (q x) * (2 * (x - x₀))) x :=
    (hasDerivAt_deriv_of_cd2 hR hρ hrq).comp x (hq_d x)
  rw [pdXX_def, hev.deriv_eq]; exact (hdA.mul hdB).deriv.trans (by ring)

private lemma pdYY_rotational {x₀ y₀ : ℝ} {R : Set ℝ} (hR : IsOpen R) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ R) {x y : ℝ} (hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ∈ R) :
    pdYY (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) x y =
      2 * deriv ρ ((x - x₀) ^ 2 + (y - y₀) ^ 2) +
        4 * (y - y₀) ^ 2 * deriv (deriv ρ) ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
  let q : ℝ → ℝ := fun s ↦ (x - x₀) ^ 2 + (s - y₀) ^ 2
  have hq_d : ∀ s : ℝ, HasDerivAt q (2 * (s - y₀)) s := fun s ↦
    ((((hasDerivAt_id s).sub_const y₀).pow 2).const_add ((x - x₀) ^ 2)).congr_deriv
      (by simp only [id_eq]; ring)
  have hev : (fun s ↦ pdY (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) x s) =ᶠ[𝓝 y]
      fun s ↦ 2 * (s - y₀) * deriv ρ (q s) := by
    filter_upwards [(hR.preimage (continuous_const.add
      ((continuous_id.sub continuous_const).pow 2))).mem_nhds hr] with s hs
    rw [pdY_def]; simp only [pt_zero, pt_one]
    exact ((hasDerivAt_of_cd1 hR (by norm_num) hρ hs).comp s (hq_d s)).deriv.trans (mul_comm _ _)
  have hdA : HasDerivAt (fun s ↦ 2 * (s - y₀)) 2 y :=
    (((hasDerivAt_id y).sub_const y₀).const_mul 2).congr_deriv (by ring)
  have hrq : q y ∈ R := hr
  have hdB : HasDerivAt (fun s ↦ deriv ρ (q s)) (deriv (deriv ρ) (q y) * (2 * (y - y₀))) y :=
    (hasDerivAt_deriv_of_cd2 hR hρ hrq).comp y (hq_d y)
  rw [pdYY_def, hev.deriv_eq]; exact (hdA.mul hdB).deriv.trans (by ring)

end PrivateHelpers

/-! ### Part 1: Degenerate cylindrical bridges (`f' = 0` or `g' = 0`) -/

section CylindricalBridges

/-- **Degenerate cylindrical bridge (`f' = 0`)**: if `f' = 0` on `I₀` and `h' ≠ 0` on `K`, then
the implicit graph `φ` solving `f(x) + g(y) + h(φ(x, y)) = 0` and `Δ φ = Λ / 2` is independent of
`x` and hence has the translation form `\eqref{sol2}` on `rect I₀ J₀`. -/
theorem bridge_cylindrical_of_deriv_f_eq_zero {Λ : ℝ} {I₀ J₀ K : Set ℝ}
    (hK : IsOpen K) (hKc : K.OrdConnected)
    (hI₀ : IsOpen I₀) (hI₀c : I₀.OrdConnected) (hI₀ne : I₀.Nonempty)
    (hJ₀ : IsOpen J₀) (hJ₀c : J₀.OrdConnected) (hJ₀ne : J₀.Nonempty)
    {f g h : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I₀) (hh : ContDiffOn ℝ ∞ h K)
    (hh' : ∀ z ∈ K, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ)
    (himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K ∧ f x + g y + h (φ (pt x y)) = 0)
    (hf' : ∀ x ∈ I₀, deriv f x = 0) :
    ∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₀ J₀,
      φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂) := by
  obtain ⟨x₀, hx₀⟩ := hI₀ne
  obtain ⟨c₀, hc₀⟩ := exists_const_of_hasDerivAt_zero hI₀ hI₀c (g := f) fun x hx ↦ by
    simpa [hf' x hx] using hasDerivAt_of_cd1 hI₀ (by simp) hf hx
  have hh_inj : InjOn h K := injOn_of_deriv_ne_zero hK hKc hh hh'
  let ψ : ℝ → ℝ := fun y ↦ φ (pt x₀ y)
  have hφ_indep : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) = ψ y := fun x hx y hy ↦ by
    have h1 := himpl x hx y hy
    have h0 := himpl x₀ hx₀ y hy
    have hheq : h (φ (pt x y)) = h (φ (pt x₀ y)) := by
      have hfx : f x = f x₀ := by rw [hc₀ x hx, hc₀ x₀ hx₀]
      linarith [h1.2, h0.2]
    exact hh_inj h1.1 h0.1 hheq
  have hφ2 : ContDiffOn ℝ 2 φ (rect I₀ J₀) :=
    ((satisfiesDirichletPDE_pt_iff (isOpen_rect hI₀ hJ₀)).mp hPDE).1
  have hψ2 : ContDiffOn ℝ 2 ψ J₀ :=
    hφ2.comp ((contDiff_pt_snd x₀).of_le (by simp)).contDiffOn fun y hy ↦
      (mem_rect_iff I₀ J₀ _).mpr ⟨by simpa using hx₀, by simpa using hy⟩
  have hpde_sum : SatisfiesDirichletPDE Λ (rect I₀ J₀)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (fun _ : ℝ ↦ (0 : ℝ)) (p 0) + ψ (p 1)) :=
    satisfiesDirichletPDE_congr (isOpen_rect hI₀ hJ₀)
      (fun p hp ↦ by
        have hp' := (mem_rect_iff I₀ J₀ p).mp hp
        dsimp only
        rw [zero_add, ← hφ_indep (p 0) hp'.1 (p 1) hp'.2, pt_eta])
      hPDE
  obtain ⟨m, a₁, a₂, b₁, b₂, h0_eq, hψ_eq⟩ :=
    (prop1_translation hI₀ hI₀c ⟨x₀, hx₀⟩ hJ₀ hJ₀c hJ₀ne contDiffOn_const hψ2).mp hpde_sum
  refine ⟨m, a₁, a₂, b₁, b₂, fun p hp ↦ ?_⟩
  have hp' := (mem_rect_iff I₀ J₀ p).mp hp
  calc φ p = φ (pt (p 0) (p 1)) := by rw [pt_eta]
    _ = 0 + ψ (p 1) := by rw [zero_add, hφ_indep (p 0) hp'.1 (p 1) hp'.2]
    _ = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂) := by
      rw [← h0_eq (p 0) hp'.1, ← hψ_eq (p 1) hp'.2]

/-- **Degenerate cylindrical bridge (`g' = 0`)**: symmetric counterpart of
`bridge_cylindrical_of_deriv_f_eq_zero` when `g' = 0` on `J₀`. -/
theorem bridge_cylindrical_of_deriv_g_eq_zero {Λ : ℝ} {I₀ J₀ K : Set ℝ}
    (hK : IsOpen K) (hKc : K.OrdConnected)
    (hI₀ : IsOpen I₀) (hI₀c : I₀.OrdConnected) (hI₀ne : I₀.Nonempty)
    (hJ₀ : IsOpen J₀) (hJ₀c : J₀.OrdConnected) (hJ₀ne : J₀.Nonempty)
    {f g h : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J₀) (hh : ContDiffOn ℝ ∞ h K)
    (hh' : ∀ z ∈ K, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ)
    (himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K ∧ f x + g y + h (φ (pt x y)) = 0)
    (hg' : ∀ y ∈ J₀, deriv g y = 0) :
    ∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₀ J₀,
      φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂) := by
  let φs : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ (pt (q 1) (q 0))
  have hPDEs : SatisfiesDirichletPDE Λ (rect J₀ I₀) φs :=
    satisfiesDirichletPDE_swap hI₀ hJ₀ hPDE
  have himpls : ∀ y ∈ J₀, ∀ x ∈ I₀, φs (pt y x) ∈ K ∧ g y + f x + h (φs (pt y x)) = 0 :=
    fun y hy x hx ↦ by
      have h1 := himpl x hx y hy
      dsimp only [φs]; simp only [pt_zero, pt_one]
      exact ⟨h1.1, by linarith [h1.2]⟩
  obtain ⟨m', a₁', a₂', b₁', b₂', hφs⟩ := bridge_cylindrical_of_deriv_f_eq_zero
    hK hKc hJ₀ hJ₀c hJ₀ne hI₀ hI₀c hI₀ne hg hh hh' hPDEs himpls hg'
  refine ⟨-(Λ + 2 * m') / 2, b₁', b₂', a₁', a₂', fun p hp ↦ ?_⟩
  have hp' := (mem_rect_iff I₀ J₀ p).mp hp
  have hq : pt (p 1) (p 0) ∈ rect J₀ I₀ :=
    (mem_rect_iff J₀ I₀ _).mpr ⟨by simpa using hp'.2, by simpa using hp'.1⟩
  have hval := hφs (pt (p 1) (p 0)) hq
  simp only [φs, pt_zero, pt_one] at hval
  calc φ p = φ (pt (p 0) (p 1)) := by rw [pt_eta]
    _ = ((Λ + 2 * m') / 4 * p 1 ^ 2 + a₁' * p 1 + a₂') +
          (-m' / 2 * p 0 ^ 2 + b₁' * p 0 + b₂') := hval
    _ = ((Λ + 2 * (-(Λ + 2 * m') / 2)) / 4 * p 0 ^ 2 + b₁' * p 0 + b₂') +
          (-( -(Λ + 2 * m') / 2) / 2 * p 1 ^ 2 + a₁' * p 1 + a₂') := by ring

end CylindricalBridges

/-! ### Part 2: `Z' = 0` translation bridge -/

section TranslationBridge

private lemma hInv_mem_and_deriv_mul_eq_one {K₀ W₁ : Set ℝ} (hK₀ : IsOpen K₀) (hW₁ : IsOpen W₁)
    {h hInv : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h K₀)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : W₁ ⊆ h '' K₀) :
    (∀ w ∈ W₁, hInv w ∈ K₀) ∧
      (∀ w ∈ W₁, deriv h (hInv w) * deriv hInv w = 1) := by
  have hmem : ∀ w ∈ W₁, hInv w ∈ K₀ := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hWsub hw
    rwa [hhInv.2.1 z hz]
  refine ⟨hmem, fun w hw ↦ ?_⟩
  have hInv_d : HasDerivAt hInv (deriv hInv w) w :=
    hasDerivAt_of_cd1 hW₁ (by simp) (hhInv.1.mono hWsub) hw
  have hh_d : HasDerivAt h (deriv h (hInv w)) (hInv w) :=
    hasDerivAt_of_cd1 hK₀ (by simp) hh (hmem w hw)
  have hcomp : HasDerivAt (fun w' ↦ h (hInv w')) (deriv h (hInv w) * deriv hInv w) w :=
    hh_d.comp w hInv_d
  have hev : (fun w' ↦ h (hInv w')) =ᶠ[𝓝 w] id := by
    filter_upwards [hW₁.mem_nhds hw] with w' hw'
    exact hhInv.2.2 w' (hWsub hw')
  have hd := hcomp.deriv
  rw [hev.deriv_eq, (hasDerivAt_id w).deriv] at hd
  exact hd.symm

/-- **`Z' = 0` translation bridge**: when `(deriv h (hInv w)) ^ 2` has vanishing derivative on
`negSumSet (f '' I₁) (g '' J₁)`, `hInv` is affine linear on that image, `φ` is a translation
surface `\eqref{sol2}` on `rect I₁ J₁`, and `h(φ(x, y)) = α φ(x, y) + β` (`α ≠ 0`). -/
theorem bridge_translation_of_deriv_Z_eq_zero {Λ : ℝ} {I₁ J₁ K₀ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : I₁.OrdConnected) (hI₁ne : I₁.Nonempty)
    (hJ₁ : IsOpen J₁) (hJ₁c : J₁.OrdConnected) (hJ₁ne : J₁.Nonempty) (hK₀ : IsOpen K₀)
    {f g h hInv : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I₁) (hg : ContDiffOn ℝ ∞ g J₁) (hh : ContDiffOn ℝ ∞ h K₀)
    (hf' : ∀ x ∈ I₁, deriv f x ≠ 0) (hg' : ∀ y ∈ J₁, deriv g y ≠ 0)
    (hh' : ∀ z ∈ K₀, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ)
    (himpl : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀)
    (hZ' : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁), deriv (fun w' ↦ (deriv h (hInv w')) ^ 2) w = 0) :
    (∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₁ J₁,
      φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∧
    (∃ α β : ℝ, α ≠ 0 ∧ ∀ x ∈ I₁, ∀ y ∈ J₁, h (φ (pt x y)) = α * φ (pt x y) + β) := by
  have hf_rep := exists_reparam_of_deriv_ne_zero hI₁ hI₁c hI₁ne hf hf'
  have hg_rep := exists_reparam_of_deriv_ne_zero hJ₁ hJ₁c hJ₁ne hg hg'
  let U₁ := f '' I₁
  let V₁ := g '' J₁
  let W₁ := negSumSet U₁ V₁
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hg_rep.1
  have hW₁c : W₁.OrdConnected := ordConnected_negSumSet hf_rep.2.1 hg_rep.2.1
  have hW₁ne : W₁.Nonempty := nonempty_negSumSet hf_rep.2.2.1 hg_rep.2.2.1
  obtain ⟨hmem, hmul⟩ := hInv_mem_and_deriv_mul_eq_one hK₀ hW₁ hh hhInv hWsub
  let Z : ℝ → ℝ := fun w ↦ (deriv h (hInv w)) ^ 2
  have hZ_cd : ContDiffOn ℝ ∞ Z W₁ :=
    ((hh.deriv_of_isOpen hK₀ (m := ∞) (by simp)).comp (hhInv.1.mono hWsub) hmem).pow 2
  obtain ⟨w₀, hw₀⟩ := hW₁ne
  obtain ⟨c, hc⟩ := exists_const_of_hasDerivAt_zero hW₁ hW₁c (g := Z) fun w hw ↦ by
    simpa [Z, hZ' w hw] using hasDerivAt_of_cd1 hW₁ (by simp) hZ_cd hw
  have hcpos : 0 < c := by
    rw [← hc w₀ hw₀]
    exact sq_pos_of_ne_zero (hh' (hInv w₀) (hmem w₀ hw₀))
  have hInv_sq : ∀ w ∈ W₁, (deriv hInv w) ^ 2 = c⁻¹ := fun w hw ↦ by
    have h1 := hmul w hw
    have hZeq : (deriv h (hInv w)) ^ 2 = c := hc w hw
    have hd_sq : (deriv h (hInv w)) ^ 2 * (deriv hInv w) ^ 2 = 1 := by
      calc (deriv h (hInv w)) ^ 2 * (deriv hInv w) ^ 2 =
            (deriv h (hInv w) * deriv hInv w) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [h1]
        _ = 1 := one_pow 2
    rw [hZeq] at hd_sq
    exact eq_inv_of_mul_eq_one_right hd_sq
  obtain ⟨r₀, hr₀, _, hr₀_eq⟩ :=
    deriv_eq_const_of_sq_eq hW₁ hW₁c (hhInv.1.mono hWsub) (inv_pos.mpr hcpos) hInv_sq
  obtain ⟨r₁, hr₁⟩ := exists_affine_of_deriv_eq_const hW₁ hW₁c
    ((hhInv.1.mono hWsub).of_le (by simp)) r₀ hr₀_eq
  have hφ_decomp : ∀ x ∈ I₁, ∀ y ∈ J₁,
      φ (pt x y) = (-r₀ * f x) + (-r₀ * g y + r₁) := fun x hx y hy ↦ by
    have h1 := himpl x hx y hy
    have hw : -f x - g y ∈ W₁ :=
      (mem_negSumSet_iff U₁ V₁ _).mpr
        ⟨f x, mem_image_of_mem f hx, g y, mem_image_of_mem g hy, rfl⟩
    have hh_eq : h (φ (pt x y)) = -f x - g y := by linarith [h1.2]
    calc φ (pt x y) = hInv (h (φ (pt x y))) := (hhInv.2.1 _ h1.1).symm
      _ = hInv (-f x - g y) := by rw [hh_eq]
      _ = r₀ * (-f x - g y) + r₁ := hr₁ _ hw
      _ = (-r₀ * f x) + (-r₀ * g y + r₁) := by ring
  have hpde_sum : SatisfiesDirichletPDE Λ (rect I₁ J₁)
      (fun p ↦ (-r₀ * f (p 0)) + (-r₀ * g (p 1) + r₁)) :=
    satisfiesDirichletPDE_congr (isOpen_rect hI₁ hJ₁)
      (fun p hp ↦ by
        have hp' := (mem_rect_iff I₁ J₁ p).mp hp
        dsimp only
        rw [← hφ_decomp (p 0) hp'.1 (p 1) hp'.2, pt_eta])
      hPDE
  have hf_cd2 : ContDiffOn ℝ 2 (fun x ↦ -r₀ * f x) I₁ :=
    (contDiffOn_const.mul (hf.of_le (by simp)))
  have hg_cd2 : ContDiffOn ℝ 2 (fun y ↦ -r₀ * g y + r₁) J₁ :=
    ((contDiffOn_const.mul (hg.of_le (by simp))).add contDiffOn_const)
  obtain ⟨m, a₁, a₂, b₁, b₂, hf_eq, hg_eq⟩ :=
    (prop1_translation hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne hf_cd2 hg_cd2).mp hpde_sum
  refine ⟨⟨m, a₁, a₂, b₁, b₂, fun p hp ↦ ?_⟩,
    ⟨r₀⁻¹, -r₁ / r₀, inv_ne_zero hr₀, fun x hx y hy ↦ ?_⟩⟩
  · have hp' := (mem_rect_iff I₁ J₁ p).mp hp
    calc φ p = φ (pt (p 0) (p 1)) := by rw [pt_eta]
      _ = (-r₀ * f (p 0)) + (-r₀ * g (p 1) + r₁) := hφ_decomp (p 0) hp'.1 (p 1) hp'.2
      _ = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) +
            (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂) := by
          rw [hf_eq (p 0) hp'.1, hg_eq (p 1) hp'.2]
  · have h1 := himpl x hx y hy
    have hw : -f x - g y ∈ W₁ :=
      (mem_negSumSet_iff U₁ V₁ _).mpr
        ⟨f x, mem_image_of_mem f hx, g y, mem_image_of_mem g hy, rfl⟩
    have hh_eq : h (φ (pt x y)) = -f x - g y := by linarith [h1.2]
    have hφ_eq : φ (pt x y) = r₀ * (-f x - g y) + r₁ := by
      calc φ (pt x y) = hInv (h (φ (pt x y))) := (hhInv.2.1 _ h1.1).symm
        _ = hInv (-f x - g y) := by rw [hh_eq]
        _ = r₀ * (-f x - g y) + r₁ := hr₁ _ hw
    rw [hh_eq, hφ_eq]
    field_simp [hr₀]
    ring

end TranslationBridge

/-! ### Part 3: Constant `(X, Y)` oblique parabolic cylinder bridge -/

section ObliqueCylinderBridge

/-- **Oblique parabolic cylinder bridge**: when `(f')^2 = X₀ > 0` on `I₁` and `(g')^2 = Y₀ > 0`
on `J₁`, `f` and `g` are affine linear (`f x = a x + a₀`, `g y = b y + b₀`), and `φ` reduces to a
quadratic function of the linear combination `a x + b y`. -/
theorem bridge_oblique_cylinder_of_const_X_Y {Λ : ℝ} {I₁ J₁ K₀ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : I₁.OrdConnected) (hJ₁ : IsOpen J₁) (hJ₁c : J₁.OrdConnected)
    {f g h hInv : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I₁) (hg : ContDiffOn ℝ ∞ g J₁)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ)
    (himpl : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀)
    {X₀ Y₀ : ℝ} (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀)
    (hXconst : ∀ x ∈ I₁, (deriv f x) ^ 2 = X₀) (hYconst : ∀ y ∈ J₁, (deriv g y) ^ 2 = Y₀) :
    ∃ a b α β a₀ b₀ : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 = X₀ ∧ b ^ 2 = Y₀ ∧
      (∀ x ∈ I₁, f x = a * x + a₀) ∧ (∀ y ∈ J₁, g y = b * y + b₀) ∧
      ∀ p ∈ rect I₁ J₁,
        φ p = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 +
          α * (a * p 0 + b * p 1) + β := by
  obtain ⟨a, ha, ha_sq, hfa'⟩ := deriv_eq_const_of_sq_eq hI₁ hI₁c hf hX₀ hXconst
  obtain ⟨b, hb, hb_sq, hgb'⟩ := deriv_eq_const_of_sq_eq hJ₁ hJ₁c hg hY₀ hYconst
  obtain ⟨a₀, ha₀⟩ := exists_affine_of_deriv_eq_const hI₁ hI₁c (hf.of_le (by simp)) a hfa'
  obtain ⟨b₀, hb₀⟩ := exists_affine_of_deriv_eq_const hJ₁ hJ₁c (hg.of_le (by simp)) b hgb'
  let S : Set ℝ := {t : ℝ | ∃ x ∈ I₁, ∃ y ∈ J₁, t = a * x + b * y}
  have hS_open : IsOpen S := by
    have heq : S = ⋃ y ∈ J₁, (fun x ↦ a * x + b * y) '' I₁ := by
      ext t
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact mem_iUnion₂.mpr ⟨y, hy, x, hx, rfl⟩
      · intro ht
        obtain ⟨y, hy, x, hx, rfl⟩ := mem_iUnion₂.mp ht
        exact ⟨x, hx, y, hy, rfl⟩
    rw [heq]
    refine isOpen_biUnion fun y _ ↦ ?_
    let e : ℝ ≃ₜ ℝ :=
      { toFun := fun x ↦ a * x + b * y
        invFun := fun t ↦ (t - b * y) / a
        left_inv := fun x ↦ by field_simp [ha]; ring
        right_inv := fun t ↦ by field_simp [ha]; ring }
    exact e.isOpen_image.mpr hI₁
  have hS_ord : S.OrdConnected := by
    have heq : S = (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) '' (I₁ ×ˢ J₁) := by
      ext t
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
    rw [heq]
    exact ((hI₁c.convex.isPreconnected.prod hJ₁c.convex.isPreconnected).image _
      ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).continuousOn).ordConnected
  have hS_sub : ∀ t ∈ S, -t - a₀ - b₀ ∈ h '' K₀ := by
    rintro t ⟨x, hx, y, hy, rfl⟩
    refine hWsub ((mem_negSumSet_iff _ _ _).mpr
      ⟨f x, mem_image_of_mem f hx, g y, mem_image_of_mem g hy, ?_⟩)
    rw [ha₀ x hx, hb₀ y hy]; ring
  let ψ : ℝ → ℝ := fun t ↦ hInv (-t - a₀ - b₀)
  have hψ_cd : ContDiffOn ℝ ∞ ψ S :=
    hhInv.1.comp ((contDiff_neg.sub contDiff_const).sub contDiff_const).contDiffOn hS_sub
  have hψ_cd2 : ContDiffOn ℝ 2 ψ S := hψ_cd.of_le (by simp)
  have hφ_eq : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) = ψ (a * x + b * y) := fun x hx y hy ↦ by
    have h1 := himpl x hx y hy
    have hheq : h (φ (pt x y)) = -(a * x + b * y) - a₀ - b₀ := by
      linarith [h1.2, ha₀ x hx, hb₀ y hy]
    calc φ (pt x y) = hInv (h (φ (pt x y))) := (hhInv.2.1 _ h1.1).symm
      _ = ψ (a * x + b * y) := by rw [hheq]
  have hφ_eq' : ∀ x' ∈ I₁, ∀ y' ∈ J₁, φ (pt x' y') = ψ (a * pt x' y' 0 + b * pt x' y' 1) :=
    fun x' hx' y' hy' ↦ by simpa only [pt_zero, pt_one] using hφ_eq x' hx' y' hy'
  have hpdXX : ∀ x ∈ I₁, ∀ y ∈ J₁,
      pdXX φ x y = a ^ 2 * deriv (deriv ψ) (a * x + b * y) := fun x hx y hy ↦ by
    rw [pdXX_eq_of_eqOn_rect hI₁ (φ := φ) (ψ := fun p ↦ ψ (a * p 0 + b * p 1)) hφ_eq' hx hy]
    let q : ℝ → ℝ := fun t ↦ a * t + b * y
    have hq_d : ∀ t : ℝ, HasDerivAt q a t := fun t ↦
      (((hasDerivAt_id t).const_mul a).add_const (b * y)).congr_deriv (by ring)
    have hq_mem : ∀ t ∈ I₁, q t ∈ S := fun t ht ↦ ⟨t, ht, y, hy, rfl⟩
    have hev : (fun t ↦ pdX (fun p ↦ ψ (a * p 0 + b * p 1)) t y) =ᶠ[𝓝 x]
        fun t ↦ a * deriv ψ (q t) := by
      filter_upwards [hI₁.mem_nhds hx] with t ht
      rw [pdX_def]; simp only [pt_zero, pt_one]
      exact ((hasDerivAt_of_cd1 hS_open (by norm_num) hψ_cd2 (hq_mem t ht)).comp t
        (hq_d t)).deriv.trans (mul_comm _ _)
    have hqx : q x ∈ S := hq_mem x hx
    have hd : HasDerivAt (fun t ↦ a * deriv ψ (q t))
        (a * (deriv (deriv ψ) (q x) * a)) x :=
      ((hasDerivAt_deriv_of_cd2 hS_open hψ_cd2 hqx).comp x (hq_d x)).const_mul a
    rw [pdXX_def, hev.deriv_eq, hd.deriv]; ring
  have hpdYY : ∀ x ∈ I₁, ∀ y ∈ J₁,
      pdYY φ x y = b ^ 2 * deriv (deriv ψ) (a * x + b * y) := fun x hx y hy ↦ by
    rw [pdYY_eq_of_eqOn_rect hJ₁ (φ := φ) (ψ := fun p ↦ ψ (a * p 0 + b * p 1)) hφ_eq' hx hy]
    let q : ℝ → ℝ := fun s ↦ a * x + b * s
    have hq_d : ∀ s : ℝ, HasDerivAt q b s := fun s ↦
      (((hasDerivAt_id s).const_mul b).const_add (a * x)).congr_deriv (by ring)
    have hq_mem : ∀ s ∈ J₁, q s ∈ S := fun s hs ↦ ⟨x, hx, s, hs, rfl⟩
    have hev : (fun s ↦ pdY (fun p ↦ ψ (a * p 0 + b * p 1)) x s) =ᶠ[𝓝 y]
        fun s ↦ b * deriv ψ (q s) := by
      filter_upwards [hJ₁.mem_nhds hy] with s hs
      rw [pdY_def]; simp only [pt_zero, pt_one]
      exact ((hasDerivAt_of_cd1 hS_open (by norm_num) hψ_cd2 (hq_mem s hs)).comp s
        (hq_d s)).deriv.trans (mul_comm _ _)
    have hqy : q y ∈ S := hq_mem y hy
    have hd : HasDerivAt (fun s ↦ b * deriv ψ (q s))
        (b * (deriv (deriv ψ) (q y) * b)) y :=
      ((hasDerivAt_deriv_of_cd2 hS_open hψ_cd2 hqy).comp y (hq_d y)).const_mul b
    rw [pdYY_def, hev.deriv_eq, hd.deriv]; ring
  have hlap := ((satisfiesDirichletPDE_pt_iff (isOpen_rect hI₁ hJ₁)).mp hPDE).2
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have hψ'' : ∀ t ∈ S, deriv (deriv ψ) t = Λ / (2 * (a ^ 2 + b ^ 2)) := by
    rintro t ⟨x, hx, y, hy, rfl⟩
    have hxy := hlap x y ((mem_rect_iff I₁ J₁ _).mpr ⟨by simpa using hx, by simpa using hy⟩)
    rw [hpdXX x hx y hy, hpdYY x hx y hy] at hxy
    have hsum : (a ^ 2 + b ^ 2) * deriv (deriv ψ) (a * x + b * y) = Λ / 2 := by linarith
    field_simp [hab_pos.ne']; linarith
  obtain ⟨α, β, hψ_quad⟩ := exists_quadratic_of_deriv_deriv_eq_const hS_open hS_ord hψ_cd2
    (Λ / (2 * (a ^ 2 + b ^ 2))) hψ''
  refine ⟨a, b, α, β, a₀, b₀, ha, hb, ha_sq, hb_sq, ha₀, hb₀, fun p hp ↦ ?_⟩
  have hp' := (mem_rect_iff I₁ J₁ p).mp hp
  have hpt_S : a * p 0 + b * p 1 ∈ S := ⟨p 0, hp'.1, p 1, hp'.2, rfl⟩
  calc φ p = φ (pt (p 0) (p 1)) := by rw [pt_eta]
    _ = ψ (a * p 0 + b * p 1) := hφ_eq (p 0) hp'.1 (p 1) hp'.2
    _ = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 + α * (a * p 0 + b * p 1) + β := by
        rw [hψ_quad _ hpt_S]; field_simp [hab_pos.ne']; ring

end ObliqueCylinderBridge

/-! ### Part 4: Vertically shifted homothetical bridges (`Z = c₁ exp(-k w)`, `Λ = 0`) -/

section HomotheticalBridges

private lemma shifted_homothetical_hInv_form {I₁ J₁ K₀ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : I₁.OrdConnected) (hI₁ne : I₁.Nonempty)
    (hJ₁ : IsOpen J₁) (hJ₁c : J₁.OrdConnected) (hJ₁ne : J₁.Nonempty) (hK₀ : IsOpen K₀)
    {f g h hInv : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I₁) (hg : ContDiffOn ℝ ∞ g J₁) (hh : ContDiffOn ℝ ∞ h K₀)
    (hf' : ∀ x ∈ I₁, deriv f x ≠ 0) (hg' : ∀ y ∈ J₁, deriv g y ≠ 0)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀)
    {k c₁ : ℝ} (hk : k ≠ 0) (hc₁ : 0 < c₁)
    (hZexp : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁),
      (deriv h (hInv w)) ^ 2 = c₁ * Real.exp (-k * w)) :
    ∃ z₀ A : ℝ, A ≠ 0 ∧ ∀ w ∈ negSumSet (f '' I₁) (g '' J₁),
      hInv w = z₀ + A * Real.exp ((k / 2) * w) := by
  have hf_rep := exists_reparam_of_deriv_ne_zero hI₁ hI₁c hI₁ne hf hf'
  have hg_rep := exists_reparam_of_deriv_ne_zero hJ₁ hJ₁c hJ₁ne hg hg'
  let W₁ := negSumSet (f '' I₁) (g '' J₁)
  have hW₁ : IsOpen W₁ := isOpen_negSumSet hg_rep.1
  have hW₁c : W₁.OrdConnected := ordConnected_negSumSet hf_rep.2.1 hg_rep.2.1
  obtain ⟨_, hmul⟩ := hInv_mem_and_deriv_mul_eq_one hK₀ hW₁ hh hhInv hWsub
  have hInv_ne : ∀ w ∈ W₁, deriv hInv w ≠ 0 := fun w hw hz ↦ by
    have h1 := hmul w hw; rw [hz, mul_zero] at h1; exact one_ne_zero h1.symm
  obtain ⟨σ, hσ, hσpos⟩ := continuous_const_sign_on_interval hW₁ hW₁c
    ((hhInv.1.mono hWsub).deriv_of_isOpen hW₁ (m := 1) (by simp)).continuousOn hInv_ne
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let r₀ : ℝ := σ / √c₁
  have hr₀ : r₀ ≠ 0 := div_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
    (Real.sqrt_pos.mpr hc₁).ne'
  have hInv_deriv : ∀ w ∈ W₁, deriv hInv w = r₀ * Real.exp ((k / 2) * w) := fun w hw ↦ by
    have h1 := hmul w hw
    have hZ := hZexp w hw
    have hd_sq : (deriv hInv w) ^ 2 = (c₁ * Real.exp (-k * w))⁻¹ := by
      have hprod : (deriv h (hInv w)) ^ 2 * (deriv hInv w) ^ 2 = 1 := by
        calc (deriv h (hInv w)) ^ 2 * (deriv hInv w) ^ 2 =
              (deriv h (hInv w) * deriv hInv w) ^ 2 := by ring
          _ = 1 := by rw [h1, one_pow]
      rw [hZ] at hprod
      exact eq_inv_of_mul_eq_one_right hprod
    have hpos1 : 0 < σ * deriv hInv w := hσpos w hw
    have hpos2 : 0 < (1 / √c₁) * Real.exp ((k / 2) * w) :=
      mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hc₁)) (Real.exp_pos _)
    have hexp_sq : (Real.exp ((k / 2) * w)) ^ 2 = (Real.exp (-k * w))⁻¹ := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring
    have hsq_eq : (σ * deriv hInv w) ^ 2 = ((1 / √c₁) * Real.exp ((k / 2) * w)) ^ 2 := by
      calc (σ * deriv hInv w) ^ 2 = σ ^ 2 * (deriv hInv w) ^ 2 := by ring
        _ = (c₁ * Real.exp (-k * w))⁻¹ := by rw [hσsq, one_mul, hd_sq]
        _ = c₁⁻¹ * (Real.exp (-k * w))⁻¹ := by rw [mul_inv_rev, mul_comm]
        _ = (1 / √c₁) ^ 2 * (Real.exp ((k / 2) * w)) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt hc₁.le, hexp_sq, one_div]
        _ = ((1 / √c₁) * Real.exp ((k / 2) * w)) ^ 2 := by ring
    have heq : σ * deriv hInv w = (1 / √c₁) * Real.exp ((k / 2) * w) :=
      (sq_eq_sq₀ hpos1.le hpos2.le).mp hsq_eq
    calc deriv hInv w = σ ^ 2 * deriv hInv w := by rw [hσsq, one_mul]
      _ = σ * (σ * deriv hInv w) := by ring
      _ = σ * ((1 / √c₁) * Real.exp ((k / 2) * w)) := by rw [heq]
      _ = r₀ * Real.exp ((k / 2) * w) := by dsimp [r₀]; ring
  let A : ℝ := (2 * r₀) / k
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hr₀) hk
  obtain ⟨z₀, hz₀⟩ := exists_const_of_hasDerivAt_zero hW₁ hW₁c
    (g := fun w ↦ hInv w - A * Real.exp ((k / 2) * w)) fun w hw ↦ by
      have hexp_d : HasDerivAt (fun t ↦ A * Real.exp ((k / 2) * t))
          (A * (Real.exp ((k / 2) * w) * (k / 2))) w :=
        (((hasDerivAt_id w).const_mul (k / 2)).exp.const_mul A).congr_deriv
          (by simp only [id_eq]; ring)
      refine ((hasDerivAt_of_cd1 hW₁ (by simp) (hhInv.1.mono hWsub) hw).sub hexp_d).congr_deriv ?_
      rw [hInv_deriv w hw]
      dsimp [A]
      field_simp [hk]
      ring
  exact ⟨z₀, A, hA, fun w hw ↦ by linarith [hz₀ w hw]⟩

/-- **Vertically shifted homothetical bridge (`Z = c₁ exp(-k w)`, `Λ = 0`)**: if `φ` is harmonic
on `rect I₁ J₁` and `(h'(hInv w))^2 = c₁ exp(-k w)` on `negSumSet (f '' I₁) (g '' J₁)`, then
`φ(x, y) = z₀ + p(x) q(y)` with `C^∞` nonvanishing factors `p, q` solving `Δ(p q) = 0`. -/
theorem bridge_shifted_homothetical_of_exp_Z {I₁ J₁ K₀ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : I₁.OrdConnected) (hI₁ne : I₁.Nonempty)
    (hJ₁ : IsOpen J₁) (hJ₁c : J₁.OrdConnected) (hJ₁ne : J₁.Nonempty) (hK₀ : IsOpen K₀)
    {f g h hInv : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I₁) (hg : ContDiffOn ℝ ∞ g J₁) (hh : ContDiffOn ℝ ∞ h K₀)
    (hf' : ∀ x ∈ I₁, deriv f x ≠ 0) (hg' : ∀ y ∈ J₁, deriv g y ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE 0 (rect I₁ J₁) φ)
    (himpl : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀)
    {k c₁ : ℝ} (hk : k ≠ 0) (hc₁ : 0 < c₁)
    (hZexp : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁),
      (deriv h (hInv w)) ^ 2 = c₁ * Real.exp (-k * w)) :
    ∃ z₀ : ℝ, ∃ p q : ℝ → ℝ, ContDiffOn ℝ ∞ p I₁ ∧ ContDiffOn ℝ ∞ q J₁ ∧
      (∀ x ∈ I₁, p x ≠ 0) ∧ (∀ y ∈ J₁, q y ≠ 0) ∧
      SatisfiesDirichletPDE 0 (rect I₁ J₁) (fun r ↦ p (r 0) * q (r 1)) ∧
      ∀ r ∈ rect I₁ J₁, φ r = z₀ + p (r 0) * q (r 1) := by
  obtain ⟨z₀, A, hA, hInv_eq⟩ := shifted_homothetical_hInv_form hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne
    hK₀ hf hg hh hf' hg' hhInv hWsub hk hc₁ hZexp
  let p : ℝ → ℝ := fun x ↦ A * Real.exp (-(k / 2) * f x)
  let q : ℝ → ℝ := fun y ↦ Real.exp (-(k / 2) * g y)
  have hp_cd : ContDiffOn ℝ ∞ p I₁ :=
    contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf))
  have hq_cd : ContDiffOn ℝ ∞ q J₁ :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hg)
  have hφ_eq : ∀ r ∈ rect I₁ J₁, φ r = z₀ + p (r 0) * q (r 1) := fun r hr ↦ by
    have hr' := (mem_rect_iff I₁ J₁ r).mp hr
    have h1 := himpl (r 0) hr'.1 (r 1) hr'.2
    have hw : -f (r 0) - g (r 1) ∈ negSumSet (f '' I₁) (g '' J₁) :=
      (mem_negSumSet_iff _ _ _).mpr
        ⟨f (r 0), mem_image_of_mem f hr'.1, g (r 1), mem_image_of_mem g hr'.2, rfl⟩
    have hheq : h (φ (pt (r 0) (r 1))) = -f (r 0) - g (r 1) := by linarith [h1.2]
    calc φ r = φ (pt (r 0) (r 1)) := by rw [pt_eta]
      _ = hInv (h (φ (pt (r 0) (r 1)))) := (hhInv.2.1 _ h1.1).symm
      _ = z₀ + A * Real.exp ((k / 2) * (-f (r 0) - g (r 1))) := by rw [hheq, hInv_eq _ hw]
      _ = z₀ + p (r 0) * q (r 1) := by
          dsimp [p, q]
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hPDE_prod : SatisfiesDirichletPDE 0 (rect I₁ J₁) (fun r ↦ p (r 0) * q (r 1)) :=
    satisfiesDirichletPDE_congr (isOpen_rect hI₁ hJ₁)
      (fun r hr ↦ by dsimp only; linarith [hφ_eq r hr])
      (satisfiesDirichletPDE_sub_const (z₀ := z₀) (isOpen_rect hI₁ hJ₁) hPDE)
  exact ⟨z₀, p, q, hp_cd, hq_cd, fun _ _ ↦ mul_ne_zero hA (Real.exp_ne_zero _),
    fun _ _ ↦ Real.exp_ne_zero _, hPDE_prod, hφ_eq⟩

/-- **Vertically shifted trig-exp homothetical bridge**: if in addition `(f')^2 = X₀ > 0` on
`I₁`, then `φ` has the explicit trig-exponential form
`z₀ + exp(μ x) (b₁ cos(μ y) + b₂ sin(μ y))` (`μ ≠ 0`, `b₁² + b₂² ≠ 0`). -/
theorem bridge_shifted_homothetical_of_const_X_exp_Z {I₁ J₁ K₀ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : I₁.OrdConnected) (hI₁ne : I₁.Nonempty)
    (hJ₁ : IsOpen J₁) (hJ₁c : J₁.OrdConnected) (hJ₁ne : J₁.Nonempty) (hK₀ : IsOpen K₀)
    {f g h hInv : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I₁) (hg : ContDiffOn ℝ ∞ g J₁) (hh : ContDiffOn ℝ ∞ h K₀)
    (hf' : ∀ x ∈ I₁, deriv f x ≠ 0) (hg' : ∀ y ∈ J₁, deriv g y ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE 0 (rect I₁ J₁) φ)
    (himpl : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀)
    {X₀ k c₁ : ℝ} (hX₀ : 0 < X₀) (hXconst : ∀ x ∈ I₁, (deriv f x) ^ 2 = X₀)
    (hk : k ≠ 0) (hc₁ : 0 < c₁)
    (hZexp : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁),
      (deriv h (hInv w)) ^ 2 = c₁ * Real.exp (-k * w)) :
    ∃ z₀ μ b₁ b₂ : ℝ, μ ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
      ∀ p ∈ rect I₁ J₁,
        φ p = z₀ + Real.exp (μ * p 0) * (b₁ * Real.cos (μ * p 1) + b₂ * Real.sin (μ * p 1)) := by
  obtain ⟨z₀, A, hA, hInv_eq⟩ := shifted_homothetical_hInv_form hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne
    hK₀ hf hg hh hf' hg' hhInv hWsub hk hc₁ hZexp
  obtain ⟨a, ha, _, hfa'⟩ := deriv_eq_const_of_sq_eq hI₁ hI₁c hf hX₀ hXconst
  obtain ⟨a₀, ha₀⟩ := exists_affine_of_deriv_eq_const hI₁ hI₁c (hf.of_le (by simp)) a hfa'
  let μ : ℝ := -(k / 2) * a
  have hμ : μ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hk two_ne_zero)) ha
  let C : ℝ := A * Real.exp (-(k / 2) * a₀)
  have hC : C ≠ 0 := mul_ne_zero hA (Real.exp_ne_zero _)
  let p : ℝ → ℝ := fun x ↦ C * Real.exp (μ * x)
  let q : ℝ → ℝ := fun y ↦ Real.exp (-(k / 2) * g y)
  have hq_cd : ContDiffOn ℝ 2 q J₁ :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hg)).of_le (by simp)
  have hφ_eq : ∀ r ∈ rect I₁ J₁, φ r = z₀ + p (r 0) * q (r 1) := fun r hr ↦ by
    have hr' := (mem_rect_iff I₁ J₁ r).mp hr
    have h1 := himpl (r 0) hr'.1 (r 1) hr'.2
    have hw : -f (r 0) - g (r 1) ∈ negSumSet (f '' I₁) (g '' J₁) :=
      (mem_negSumSet_iff _ _ _).mpr
        ⟨f (r 0), mem_image_of_mem f hr'.1, g (r 1), mem_image_of_mem g hr'.2, rfl⟩
    have hheq : h (φ (pt (r 0) (r 1))) = -f (r 0) - g (r 1) := by linarith [h1.2]
    calc φ r = φ (pt (r 0) (r 1)) := by rw [pt_eta]
      _ = hInv (h (φ (pt (r 0) (r 1)))) := (hhInv.2.1 _ h1.1).symm
      _ = z₀ + A * Real.exp ((k / 2) * (-f (r 0) - g (r 1))) := by rw [hheq, hInv_eq _ hw]
      _ = z₀ + A * Real.exp ((k / 2) * (-(a * r 0 + a₀) - g (r 1))) := by
          rw [ha₀ (r 0) hr'.1]
      _ = z₀ + p (r 0) * q (r 1) := by
          have hexp_eq : A * Real.exp ((k / 2) * (-(a * r 0 + a₀) - g (r 1))) =
              (A * Real.exp (-(k / 2) * a₀)) * Real.exp (μ * r 0) *
                Real.exp (-(k / 2) * g (r 1)) := by
            have hprod : (A * Real.exp (-(k / 2) * a₀)) * Real.exp (μ * r 0) *
                Real.exp (-(k / 2) * g (r 1)) =
                A * Real.exp (-(k / 2) * a₀ + (μ * r 0 + -(k / 2) * g (r 1))) := by
              rw [Real.exp_add, Real.exp_add]; ring
            rw [hprod]; congr 2; dsimp [μ]; ring
          exact congrArg (z₀ + ·) hexp_eq
  have hPDE_prod : SatisfiesDirichletPDE 0 (rect I₁ J₁) (fun r ↦ p (r 0) * q (r 1)) :=
    satisfiesDirichletPDE_congr (isOpen_rect hI₁ hJ₁)
      (fun r hr ↦ by dsimp only; linarith [hφ_eq r hr])
      (satisfiesDirichletPDE_sub_const (z₀ := z₀) (isOpen_rect hI₁ hJ₁) hPDE)
  have hlap := ((satisfiesDirichletPDE_pt_iff (isOpen_rect hI₁ hJ₁)).mp hPDE_prod).2
  obtain ⟨x₀, hx₀⟩ := hI₁ne
  obtain ⟨y₀, hy₀⟩ := hJ₁ne
  have hp_cd2 : ContDiffOn ℝ 2 p I₁ :=
    contDiffOn_const.mul
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
  have hp_dd : deriv (deriv p) x₀ = μ ^ 2 * p x₀ := by
    have hp1 : deriv p = fun t ↦ C * μ * Real.exp (μ * t) := funext fun t ↦
      (((hasDerivAt_id t).const_mul μ).exp.const_mul C).deriv.trans
        (by simp only [id_eq]; ring)
    rw [hp1]
    exact (((hasDerivAt_id x₀).const_mul μ).exp.const_mul (C * μ)).deriv.trans
      (by simp only [id_eq, p]; ring)
  have hq_ode : ∀ y ∈ J₁, deriv (deriv q) y = -(μ ^ 2) * q y := fun y hy ↦ by
    have hxy := hlap x₀ y ((mem_rect_iff I₁ J₁ _).mpr ⟨by simpa using hx₀, by simpa using hy⟩)
    have hpdXX : pdXX (fun r ↦ p (r 0) * q (r 1)) x₀ y = deriv (deriv p) x₀ * q y := by
      have hev : (fun t ↦ pdX (fun r ↦ p (r 0) * q (r 1)) t y) =ᶠ[𝓝 x₀]
          fun t ↦ deriv p t * q y := by
        filter_upwards [hI₁.mem_nhds hx₀] with t ht
        rw [pdX_def]; simp only [pt_zero, pt_one]
        exact ((hasDerivAt_of_cd1 hI₁ (by norm_num) hp_cd2 ht).mul_const _).deriv
      rw [pdXX_def, hev.deriv_eq]
      exact ((hasDerivAt_deriv_of_cd2 hI₁ hp_cd2 hx₀).mul_const _).deriv
    have hpdYY : pdYY (fun r ↦ p (r 0) * q (r 1)) x₀ y = p x₀ * deriv (deriv q) y := by
      have hev : (fun s ↦ pdY (fun r ↦ p (r 0) * q (r 1)) x₀ s) =ᶠ[𝓝 y]
          fun s ↦ p x₀ * deriv q s := by
        filter_upwards [hJ₁.mem_nhds hy] with s hs
        rw [pdY_def]; simp only [pt_zero, pt_one]
        exact ((hasDerivAt_of_cd1 hJ₁ (by norm_num) hq_cd hs).const_mul _).deriv
      rw [pdYY_def, hev.deriv_eq]
      exact ((hasDerivAt_deriv_of_cd2 hJ₁ hq_cd hy).const_mul _).deriv
    rw [hpdXX, hpdYY, hp_dd, zero_div] at hxy
    have hpx₀ : p x₀ ≠ 0 := mul_ne_zero hC (Real.exp_ne_zero _)
    exact (mul_eq_zero.mp (by linarith : p x₀ * (μ ^ 2 * q y + deriv (deriv q) y) = 0)).elim
      (fun h ↦ (hpx₀ h).elim) fun h ↦ by linarith
  obtain ⟨b₁', b₂', hq_trig⟩ := exists_trig_of_deriv_deriv_eq_neg_sq hJ₁ hJ₁c hq_cd hμ hq_ode
  have hq₀ : q y₀ ≠ 0 := Real.exp_ne_zero _
  have hb'_ne : b₁' ^ 2 + b₂' ^ 2 ≠ 0 := fun hsum ↦ by
    have hb1 : b₁' = 0 := by nlinarith [sq_nonneg b₁', sq_nonneg b₂']
    have hb2 : b₂' = 0 := by nlinarith [sq_nonneg b₁', sq_nonneg b₂']
    exact hq₀ (by simp [hq_trig y₀ hy₀, hb1, hb2])
  refine ⟨z₀, μ, C * b₁', C * b₂', hμ, ?_, fun r hr ↦ ?_⟩
  · rw [show (C * b₁') ^ 2 + (C * b₂') ^ 2 = C ^ 2 * (b₁' ^ 2 + b₂' ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hC) hb'_ne
  · have hr' := (mem_rect_iff I₁ J₁ r).mp hr
    rw [hφ_eq r hr, hq_trig (r 1) hr'.2]
    dsimp [p]
    ring

end HomotheticalBridges

/-! ### Part 5: Shifted-axis rotational bridge (`X = a₁ u + a₂, Y = a₁ v + b₂`) -/

section RotationalBridge

private lemma solve_quad_of_deriv_sq_eq_linear {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hIne : I.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (hsq : ∀ x ∈ I, (deriv f x) ^ 2 = a₁ * f x + a₂) :
    ∃ x₀ : ℝ, (∀ x ∈ I, x ≠ x₀) ∧ ∀ x ∈ I, f x = (a₁ / 4) * (x - x₀) ^ 2 - a₂ / a₁ := by
  have hf'_cd : ContDiffOn ℝ ∞ (deriv f) I := hf.deriv_of_isOpen hI (m := ∞) (by simp)
  have hdd : ∀ x ∈ I, deriv (deriv f) x = a₁ / 2 := fun x hx ↦ by
    have hL : HasDerivAt (fun t ↦ (deriv f t) ^ 2) (2 * deriv f x * deriv (deriv f) x) x :=
      ((hasDerivAt_of_cd1 hI (by simp) hf'_cd hx).pow 2).congr_deriv (by ring)
    have hR : HasDerivAt (fun t ↦ a₁ * f t + a₂) (a₁ * deriv f x) x :=
      ((hasDerivAt_of_cd1 hI (by simp) hf hx).const_mul a₁).add_const a₂
    have hev : (fun t ↦ a₁ * f t + a₂) =ᶠ[𝓝 x] fun t ↦ (deriv f t) ^ 2 :=
      eventually_of_mem (hI.mem_nhds hx) fun t ht ↦ (hsq t ht).symm
    have heq := (hL.congr_of_eventuallyEq hev).unique hR
    have hcancel := mul_right_cancel₀ (hf' x hx) (by linarith :
      (2 * deriv (deriv f) x) * deriv f x = a₁ * deriv f x)
    linarith
  obtain ⟨c₀, hc₀⟩ := exists_affine_of_deriv_eq_const hI hIc (hf'_cd.of_le (by simp)) (a₁ / 2) hdd
  let x₀ : ℝ := -(2 * c₀) / a₁
  have hderiv_eq : ∀ x ∈ I, deriv f x = (a₁ / 2) * (x - x₀) := fun x hx ↦ by
    rw [hc₀ x hx]; dsimp [x₀]; field_simp [ha₁]; ring
  have hne : ∀ x ∈ I, x ≠ x₀ := fun x hx hxx₀ ↦
    hf' x hx (by rw [hderiv_eq x hx, hxx₀, sub_self, mul_zero])
  obtain ⟨d₀, hd₀⟩ := exists_const_of_hasDerivAt_zero hI hIc
    (g := fun x ↦ f x - (a₁ / 4) * (x - x₀) ^ 2) fun x hx ↦ by
      have hdq : HasDerivAt (fun t ↦ (a₁ / 4) * (t - x₀) ^ 2) ((a₁ / 2) * (x - x₀)) x :=
        ((((hasDerivAt_id x).sub_const x₀).pow 2).const_mul (a₁ / 4)).congr_deriv
          (by simp only [id_eq]; ring)
      exact ((hasDerivAt_of_cd1 hI (by simp) hf hx).sub hdq).congr_deriv
        (by rw [hderiv_eq x hx]; ring)
  obtain ⟨x₁, hx₁⟩ := hIne
  have hd₀_val : d₀ = -(a₂ / a₁) := by
    have hsq1 := hsq x₁ hx₁
    have hd1 := hderiv_eq x₁ hx₁
    have hf1 : f x₁ = (a₁ / 4) * (x₁ - x₀) ^ 2 + d₀ := by linarith [hd₀ x₁ hx₁]
    rw [hd1, hf1] at hsq1
    have hlin : a₁ * d₀ + a₂ = 0 := by linarith
    field_simp [ha₁]; linarith
  exact ⟨x₀, hne, fun x hx ↦ by linarith [hd₀ x hx, hd₀_val, neg_div a₂ a₁]⟩

private lemma isOpen_rotRadius {I J : Set ℝ} (hI : IsOpen I) (x₀ y₀ : ℝ)
    (hx₀ : ∀ x ∈ I, x ≠ x₀) :
    IsOpen {r : ℝ | ∃ x ∈ I, ∃ y ∈ J, r = (x - x₀) ^ 2 + (y - y₀) ^ 2} := by
  let R : Set ℝ := {r : ℝ | ∃ x ∈ I, ∃ y ∈ J, r = (x - x₀) ^ 2 + (y - y₀) ^ 2}
  rw [Metric.isOpen_iff]
  rintro r ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hI x₁ hx₁
  have hne : x₁ ≠ x₀ := hx₀ x₁ hx₁
  let δ : ℝ := min (δ₀ / 2) (|x₁ - x₀| / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  let q : ℝ → ℝ := fun x ↦ (x - x₀) ^ 2 + (y₁ - y₀) ^ 2
  have hq_cont : Continuous q := ((continuous_id.sub continuous_const).pow 2).add continuous_const
  have hIcc_sub : Icc (x₁ - δ) (x₁ + δ) ⊆ I := fun x hx ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ δ₀ / 2 := min_le_left _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hle_half : δ ≤ |x₁ - x₀| / 2 := min_le_right _ _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt1 : q (x₁ + δ) < q x₁ := by
      have : x₁ + δ - x₀ < 0 := by
        rw [abs_of_neg (sub_neg.mpr hlt)] at hle_half; linarith
      dsimp [q]; nlinarith
    have hlt2 : q x₁ < q (x₁ - δ) := by
      have : x₁ - δ - x₀ < 0 := by
        rw [abs_of_neg (sub_neg.mpr hlt)] at hle_half; linarith
      dsimp [q]; nlinarith
    refine ⟨min (q x₁ - q (x₁ + δ)) (q (x₁ - δ) - q x₁), lt_min (by linarith) (by linarith),
      fun r' hr' ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
    have hmem : r' ∈ Icc (q (x₁ + δ)) (q (x₁ - δ)) :=
      ⟨by linarith [hr'.1, min_le_left (q x₁ - q (x₁ + δ)) (q (x₁ - δ) - q x₁)],
       by linarith [hr'.2, min_le_right (q x₁ - q (x₁ + δ)) (q (x₁ - δ) - q x₁)]⟩
    obtain ⟨x, hxIcc, hqx⟩ := intermediate_value_Icc' (by linarith : x₁ - δ ≤ x₁ + δ)
      hq_cont.continuousOn hmem
    exact ⟨x, hIcc_sub hxIcc, y₁, hy₁, hqx.symm⟩
  · have hlt1 : q (x₁ - δ) < q x₁ := by
      have : 0 < x₁ - δ - x₀ := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at hle_half; linarith
      dsimp [q]; nlinarith
    have hlt2 : q x₁ < q (x₁ + δ) := by
      have : 0 < x₁ + δ - x₀ := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at hle_half; linarith
      dsimp [q]; nlinarith
    refine ⟨min (q x₁ - q (x₁ - δ)) (q (x₁ + δ) - q x₁), lt_min (by linarith) (by linarith),
      fun r' hr' ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
    have hmem : r' ∈ Icc (q (x₁ - δ)) (q (x₁ + δ)) :=
      ⟨by linarith [hr'.1, min_le_left (q x₁ - q (x₁ - δ)) (q (x₁ + δ) - q x₁)],
       by linarith [hr'.2, min_le_right (q x₁ - q (x₁ - δ)) (q (x₁ + δ) - q x₁)]⟩
    obtain ⟨x, hxIcc, hqx⟩ := intermediate_value_Icc (by linarith : x₁ - δ ≤ x₁ + δ)
      hq_cont.continuousOn hmem
    exact ⟨x, hIcc_sub hxIcc, y₁, hy₁, hqx.symm⟩

/-- **Shifted-axis rotational bridge**: when `(f')^2 = a₁ f + a₂` on `I₁` and
`(g')^2 = a₁ g + b₂` on `J₁` (`a₁ ≠ 0`), `f` and `g` are quadratic around an axis `(x₀, y₀)`
avoiding `I₁ × J₁`, and `φ` is a shifted rotational critical surface `\eqref{sol4}` about
`(x₀, y₀)` on `rect I₁ J₁`. -/
theorem bridge_rotational_of_linear_X_Y {Λ : ℝ} {I₁ J₁ K₀ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : I₁.OrdConnected) (hI₁ne : I₁.Nonempty)
    (hJ₁ : IsOpen J₁) (hJ₁c : J₁.OrdConnected) (hJ₁ne : J₁.Nonempty)
    {f g h hInv : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I₁) (hg : ContDiffOn ℝ ∞ g J₁)
    (hf' : ∀ x ∈ I₁, deriv f x ≠ 0) (hg' : ∀ y ∈ J₁, deriv g y ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ)
    (himpl : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hWsub : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀)
    {a₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0)
    (hX_lin : ∀ x ∈ I₁, (deriv f x) ^ 2 = a₁ * f x + a₂)
    (hY_lin : ∀ y ∈ J₁, (deriv g y) ^ 2 = a₁ * g y + b₂) :
    ∃ x₀ y₀ c₁ c₂ : ℝ, (∀ x ∈ I₁, x ≠ x₀) ∧ (∀ y ∈ J₁, y ≠ y₀) ∧
      ∀ p ∈ rect I₁ J₁,
        φ p = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
          (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂ := by
  obtain ⟨x₀, hx₀_ne, hf_quad⟩ :=
    solve_quad_of_deriv_sq_eq_linear hI₁ hI₁c hI₁ne hf hf' ha₁ hX_lin
  obtain ⟨y₀, hy₀_ne, hg_quad⟩ :=
    solve_quad_of_deriv_sq_eq_linear hJ₁ hJ₁c hJ₁ne hg hg' ha₁ hY_lin
  let R : Set ℝ := {r : ℝ | ∃ x ∈ I₁, ∃ y ∈ J₁, r = (x - x₀) ^ 2 + (y - y₀) ^ 2}
  have hR_open : IsOpen R := isOpen_rotRadius hI₁ x₀ y₀ hx₀_ne
  have hR_ord : R.OrdConnected := by
    have heq : R = (fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) '' (I₁ ×ˢ J₁) := by
      ext r
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
    rw [heq]
    exact ((hI₁c.convex.isPreconnected.prod hJ₁c.convex.isPreconnected).image _
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)).continuousOn).ordConnected
  have hR_pos : R ⊆ Set.Ioi 0 := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    have hxsq : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx₀_ne x hx))
    have hysq : 0 ≤ (y - y₀) ^ 2 := sq_nonneg _
    exact mem_Ioi.mpr (by linarith)
  have hR_sub : ∀ r ∈ R, -(a₁ / 4) * r + (a₂ + b₂) / a₁ ∈ h '' K₀ := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    refine hWsub ((mem_negSumSet_iff _ _ _).mpr
      ⟨f x, mem_image_of_mem f hx, g y, mem_image_of_mem g hy, ?_⟩)
    rw [hf_quad x hx, hg_quad y hy]
    field_simp [ha₁]; ring
  let ρ : ℝ → ℝ := fun r ↦ hInv (-(a₁ / 4) * r + (a₂ + b₂) / a₁)
  have hρ_cd : ContDiffOn ℝ 2 ρ R :=
    ((hhInv.1.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
      hR_sub).of_le (by simp))
  have hφ_eq : ∀ x ∈ I₁, ∀ y ∈ J₁, φ (pt x y) = ρ ((x - x₀) ^ 2 + (y - y₀) ^ 2) :=
    fun x hx y hy ↦ by
      have h1 := himpl x hx y hy
      have hheq :
          h (φ (pt x y)) = -(a₁ / 4) * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + (a₂ + b₂) / a₁ := by
        have hsum := h1.2
        rw [hf_quad x hx, hg_quad y hy] at hsum
        field_simp [ha₁] at hsum ⊢; linarith
      calc φ (pt x y) = hInv (h (φ (pt x y))) := (hhInv.2.1 _ h1.1).symm
        _ = ρ ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by rw [hheq]
  have hlap := ((satisfiesDirichletPDE_pt_iff (isOpen_rect hI₁ hJ₁)).mp hPDE).2
  have hode : ∀ r ∈ R, 4 * deriv ρ r + 4 * r * deriv (deriv ρ) r = Λ / 2 := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    have hrR : (x - x₀) ^ 2 + (y - y₀) ^ 2 ∈ R := ⟨x, hx, y, hy, rfl⟩
    have hxy := hlap x y ((mem_rect_iff I₁ J₁ _).mpr ⟨by simpa using hx, by simpa using hy⟩)
    have hφ_eq' : ∀ x' ∈ I₁, ∀ y' ∈ J₁,
        φ (pt x' y') = ρ ((pt x' y' 0 - x₀) ^ 2 + (pt x' y' 1 - y₀) ^ 2) :=
      fun x' hx' y' hy' ↦ by simpa only [pt_zero, pt_one] using hφ_eq x' hx' y' hy'
    rw [pdXX_eq_of_eqOn_rect hI₁ (φ := φ)
        (ψ := fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) hφ_eq' hx hy,
      pdYY_eq_of_eqOn_rect hJ₁ (φ := φ)
        (ψ := fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) hφ_eq' hx hy,
      pdXX_rotational hR_open hρ_cd hrR, pdYY_rotational hR_open hρ_cd hrR] at hxy
    linarith
  obtain ⟨c₁, c₂, hρ_eq⟩ := exists_log_linear_of_rot_ode hR_open hR_ord hR_pos hρ_cd hode
  refine ⟨x₀, y₀, c₁, c₂, hx₀_ne, hy₀_ne, fun p hp ↦ ?_⟩
  have hp' := (mem_rect_iff I₁ J₁ p).mp hp
  have hrR : (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 ∈ R := ⟨p 0, hp'.1, p 1, hp'.2, rfl⟩
  calc φ p = φ (pt (p 0) (p 1)) := by rw [pt_eta]
    _ = ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) := hφ_eq (p 0) hp'.1 (p 1) hp'.2
    _ = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
          (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂ := hρ_eq _ hrR

end RotationalBridge

/-! ### Part 6: Master Step-1 bridge (`X'' = 0` or `Y'' = 0`) -/

section MasterStep1Bridge

private lemma pullback_interval_of_subset_image {I U : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hU : IsOpen U) (hUc : U.OrdConnected) (hUne : U.Nonempty) (hUI : U ⊆ f '' I) :
    let I₁ := I ∩ f ⁻¹' U
    IsOpen I₁ ∧ I₁.OrdConnected ∧ I₁.Nonempty ∧ I₁ ⊆ I ∧ f '' I₁ = U := by
  refine ⟨hf.continuousOn.isOpen_inter_preimage hI hU,
    ordConnected_inter_preimage hI hIc hf hf' hUc, ?_, inter_subset_left, ?_⟩
  · obtain ⟨u, hu⟩ := hUne
    obtain ⟨x, hx, rfl⟩ := hUI hu
    exact ⟨x, hx, hu⟩
  · ext u
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hu
      obtain ⟨x, hx, rfl⟩ := hUI hu
      exact ⟨x, ⟨hx, hu⟩, rfl⟩

private lemma satisfiesDirichletPDE_mono_rect {Λ : ℝ} {I₀ J₀ I₁ J₁ : Set ℝ}
    (hI : I₁ ⊆ I₀) (hJ : J₁ ⊆ J₀) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ) :
    SatisfiesDirichletPDE Λ (rect I₁ J₁) φ := by
  rw [satisfiesDirichletPDE_iff] at hPDE ⊢
  have hsub : rect I₁ J₁ ⊆ rect I₀ J₀ := fun p hp ↦
    (mem_rect_iff I₀ J₀ p).mpr ⟨hI ((mem_rect_iff I₁ J₁ p).mp hp).1,
      hJ ((mem_rect_iff I₁ J₁ p).mp hp).2⟩
  exact ⟨hPDE.1.mono hsub, fun p hp ↦ hPDE.2 p (hsub hp)⟩

/-- **Master Step-1 bridge (`X'' = 0` branch)**: given `PlaneSectionZero U₀ V₀ W₀ X Y Z (σ * Λ)`
with `σ ∈ {1, -1}` and `X'' = 0` identically on `U₀`, there exist nonempty open intervals
`I₁ ⊆ I₀`, `J₁ ⊆ J₀` on whose rectangle `φ` is one of (1) a translation surface `\eqref{sol2}`,
(2) a shifted rotational surface `\eqref{sol4}`, (3) an oblique parabolic cylinder (`Λ ≠ 0`), or
(4) a vertically shifted trig-exp homothetical surface (`Λ = 0`). -/
theorem classification_step1_of_deriv_deriv_X_zero {Λ : ℝ} {I₀ J₀ K₀ U₀ V₀ W₀ : Set ℝ}
    (hI₀ : IsOpen I₀) (hI₀c : I₀.OrdConnected)
    (hJ₀ : IsOpen J₀) (hJ₀c : J₀.OrdConnected) (hK₀ : IsOpen K₀)
    {f g h : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I₀) (hg : ContDiffOn ℝ ∞ g J₀) (hh : ContDiffOn ℝ ∞ h K₀)
    (hf' : ∀ x ∈ I₀, deriv f x ≠ 0) (hg' : ∀ y ∈ J₀, deriv g y ≠ 0)
    (hh' : ∀ z ∈ K₀, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ)
    (himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    {fInv gInv hInv : ℝ → ℝ}
    (hfInv : ∀ x ∈ I₀, fInv (f x) = x) (hgInv : ∀ y ∈ J₀, gInv (g y) = y)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hU₀sub : U₀ ⊆ f '' I₀) (hV₀sub : V₀ ⊆ g '' J₀) (hW₀sub : W₀ ⊆ h '' K₀)
    (hU₀ne : U₀.Nonempty) (hV₀ne : V₀.Nonempty) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hPlane : PlaneSectionZero U₀ V₀ W₀
      (fun u ↦ (deriv f (fInv u)) ^ 2) (fun v ↦ (deriv g (gInv v)) ^ 2)
      (fun w ↦ (deriv h (hInv w)) ^ 2) (σ * Λ))
    (hX'' : ∀ u ∈ U₀, deriv (deriv (fun u' ↦ (deriv f (fInv u')) ^ 2)) u = 0) :
    ∃ I₁ J₁ : Set ℝ,
      IsOpen I₁ ∧ I₁.OrdConnected ∧ I₁.Nonempty ∧ I₁ ⊆ I₀ ∧
      IsOpen J₁ ∧ J₁.OrdConnected ∧ J₁.Nonempty ∧ J₁ ⊆ J₀ ∧
      ((∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₁ J₁,
          φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) +
            (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∨
       (∃ x₀ y₀ c₁ c₂ : ℝ, (∀ x ∈ I₁, x ≠ x₀) ∧ (∀ y ∈ J₁, y ≠ y₀) ∧
          ∀ p ∈ rect I₁ J₁,
            φ p = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
              (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂) ∨
       (Λ ≠ 0 ∧ ∃ a b α β : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
          ∀ p ∈ rect I₁ J₁,
            φ p = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 +
              α * (a * p 0 + b * p 1) + β) ∨
       (Λ = 0 ∧ ∃ z₀ μ b₁ b₂ : ℝ, μ ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
          ((∀ p ∈ rect I₁ J₁,
              φ p = z₀ + Real.exp (μ * p 0) *
                (b₁ * Real.cos (μ * p 1) + b₂ * Real.sin (μ * p 1))) ∨
           (∀ p ∈ rect I₁ J₁,
              φ p = z₀ + Real.exp (μ * p 1) *
                (b₁ * Real.cos (μ * p 0) + b₂ * Real.sin (μ * p 0)))))) := by
  let X : ℝ → ℝ := fun u ↦ (deriv f (fInv u)) ^ 2
  let Y : ℝ → ℝ := fun v ↦ (deriv g (gInv v)) ^ 2
  let Z : ℝ → ℝ := fun w ↦ (deriv h (hInv w)) ^ 2
  obtain ⟨hU₀, hU₀c, hV₀, hV₀c, _, _, _, _, _, _, hWsum, _⟩ :=
    (planeSectionZero_iff _ _ _ _ _ _ _).mp hPlane
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hXpos : ∀ u ∈ U₀, 0 < X u := fun u hu ↦ by
    obtain ⟨x, hx, rfl⟩ := hU₀sub hu
    dsimp [X]; rw [hfInv x hx]; exact sq_pos_of_ne_zero (hf' x hx)
  have hYpos : ∀ v ∈ V₀, 0 < Y v := fun v hv ↦ by
    obtain ⟨y, hy, rfl⟩ := hV₀sub hv
    dsimp [Y]; rw [hgInv y hy]; exact sq_pos_of_ne_zero (hg' y hy)
  obtain ⟨hI₁, hI₁c, hI₁ne, hI₁sub, hfI₁⟩ :=
    pullback_interval_of_subset_image hI₀ hI₀c hf hf' hU₀ hU₀c hU₀ne hU₀sub
  set I₁ := I₀ ∩ f ⁻¹' U₀
  have hf₁ := hf.mono hI₁sub
  have hf₁' : ∀ x ∈ I₁, deriv f x ≠ 0 := fun x hx ↦ hf' x (hI₁sub hx)
  by_cases hX' : ∀ u ∈ U₀, deriv X u = 0
  · obtain ⟨X₀, hX₀pos, hX₀_eq, hcases⟩ :=
      step1_of_deriv_X_eq_zero hPlane hU₀ne hV₀ne hXpos hYpos hX'
    rcases hcases with ⟨Y₀, _, hY₀_eq, hΛ', hZ'⟩ |
        ⟨Y₀, hY₀pos, hY₀_eq, hΛ', _⟩ |
        ⟨V₁, hV₁, hV₁c, hV₁ne, hV₁sub, hsub⟩
    · obtain ⟨hJ₁, hJ₁c, hJ₁ne, hJ₁sub, hgJ₁⟩ :=
        pullback_interval_of_subset_image hJ₀ hJ₀c hg hg' hV₀ hV₀c hV₀ne hV₀sub
      set J₁ := J₀ ∩ g ⁻¹' V₀
      have hWsub₁ : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀ := by
        rw [hfI₁, hgJ₁]; exact (negSumSet_subset hWsum).trans hW₀sub
      have hZ'₁ : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁), deriv Z w = 0 := fun w hw ↦ by
        rw [hfI₁, hgJ₁] at hw; exact hZ' w hw
      have hPDE₁ : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ :=
        satisfiesDirichletPDE_mono_rect hI₁sub hJ₁sub hPDE
      obtain ⟨⟨m, a₁, a₂, b₁, b₂, hsol⟩, _⟩ := bridge_translation_of_deriv_Z_eq_zero
        hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne hK₀ hf₁ (hg.mono hJ₁sub) hh hf₁'
        (fun y hy ↦ hg' y (hJ₁sub hy)) hh' hPDE₁
        (fun x hx y hy ↦ himpl x (hI₁sub hx) y (hJ₁sub hy)) hhInv hWsub₁ hZ'₁
      exact ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub,
        Or.inl ⟨m, a₁, a₂, b₁, b₂, hsol⟩⟩
    · obtain ⟨hJ₁, hJ₁c, hJ₁ne, hJ₁sub, hgJ₁⟩ :=
        pullback_interval_of_subset_image hJ₀ hJ₀c hg hg' hV₀ hV₀c hV₀ne hV₀sub
      set J₁ := J₀ ∩ g ⁻¹' V₀
      have hWsub₁ : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀ := by
        rw [hfI₁, hgJ₁]; exact (negSumSet_subset hWsum).trans hW₀sub
      have hPDE₁ : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ :=
        satisfiesDirichletPDE_mono_rect hI₁sub hJ₁sub hPDE
      have hXconst : ∀ x ∈ I₁, (deriv f x) ^ 2 = X₀ := fun x hx ↦ by
        calc (deriv f x) ^ 2 = (deriv f (fInv (f x))) ^ 2 := by rw [hfInv x (hI₁sub hx)]
          _ = X₀ := hX₀_eq (f x) hx.2
      have hYconst : ∀ y ∈ J₁, (deriv g y) ^ 2 = Y₀ := fun y hy ↦ by
        calc (deriv g y) ^ 2 = (deriv g (gInv (g y))) ^ 2 := by rw [hgInv y (hJ₁sub hy)]
          _ = Y₀ := hY₀_eq (g y) hy.2
      obtain ⟨a, b, α, β, _, _, ha, hb, _, _, _, _, hsol⟩ :=
        bridge_oblique_cylinder_of_const_X_Y hI₁ hI₁c hJ₁ hJ₁c hf₁ (hg.mono hJ₁sub) hPDE₁
          (fun x hx y hy ↦ himpl x (hI₁sub hx) y (hJ₁sub hy)) hhInv hWsub₁
          hX₀pos hY₀pos hXconst hYconst
      have hΛne : Λ ≠ 0 := fun hz ↦ hΛ' (by rw [hz, mul_zero])
      exact ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub,
        Or.inr (Or.inr (Or.inl ⟨hΛne, a, b, α, β, ha, hb, hsol⟩))⟩
    · obtain ⟨hJ₁, hJ₁c, hJ₁ne, hJ₁sub, hgJ₁⟩ :=
        pullback_interval_of_subset_image hJ₀ hJ₀c hg hg' hV₁ hV₁c hV₁ne (hV₁sub.trans hV₀sub)
      set J₁ := J₀ ∩ g ⁻¹' V₁
      have hWsub₁ : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀ := by
        rw [hfI₁, hgJ₁]
        exact (negSumSet_subset fun u hu v hv ↦ hWsum u hu v (hV₁sub hv)).trans hW₀sub
      have hPDE₁ : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ :=
        satisfiesDirichletPDE_mono_rect hI₁sub hJ₁sub hPDE
      rcases hsub with hZ' | ⟨hΛ', k, α, β, c₁, hk, _, hc₁, _, hZexp, _⟩
      · have hZ'₁ : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁), deriv Z w = 0 := fun w hw ↦ by
          rw [hfI₁, hgJ₁] at hw; exact hZ' w hw
        obtain ⟨⟨m, a₁, a₂, b₁, b₂, hsol⟩, _⟩ := bridge_translation_of_deriv_Z_eq_zero
          hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne hK₀ hf₁ (hg.mono hJ₁sub) hh hf₁'
          (fun y hy ↦ hg' y (hJ₁sub hy)) hh' hPDE₁
          (fun x hx y hy ↦ himpl x (hI₁sub hx) y (hJ₁sub hy)) hhInv hWsub₁ hZ'₁
        exact ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub,
          Or.inl ⟨m, a₁, a₂, b₁, b₂, hsol⟩⟩
      · have hΛ0 : Λ = 0 := (mul_eq_zero.mp hΛ').resolve_left hσne
        subst hΛ0
        have hXconst : ∀ x ∈ I₁, (deriv f x) ^ 2 = X₀ := fun x hx ↦ by
          calc (deriv f x) ^ 2 = (deriv f (fInv (f x))) ^ 2 := by rw [hfInv x (hI₁sub hx)]
            _ = X₀ := hX₀_eq (f x) hx.2
        have hZexp₁ : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁),
            (deriv h (hInv w)) ^ 2 = c₁ * Real.exp (-k * w) := fun w hw ↦ by
          rw [hfI₁, hgJ₁] at hw; exact hZexp w hw
        obtain ⟨z₀, μ, b₁, b₂, hμ, hb, hsol⟩ := bridge_shifted_homothetical_of_const_X_exp_Z
          hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne hK₀ hf₁ (hg.mono hJ₁sub) hh hf₁'
          (fun y hy ↦ hg' y (hJ₁sub hy)) hPDE₁
          (fun x hx y hy ↦ himpl x (hI₁sub hx) y (hJ₁sub hy)) hhInv hWsub₁
          hX₀pos hXconst hk hc₁ hZexp₁
        exact ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub,
          Or.inr (Or.inr (Or.inr ⟨rfl, z₀, μ, b₁, b₂, hμ, hb, Or.inl hsol⟩))⟩
  · push Not at hX'
    obtain ⟨a₁, a₂, ha₁, hX_eq, hcases⟩ :=
      step1_of_deriv_deriv_X_eq_zero hPlane hU₀ne hX'' hX'
    rcases hcases with ⟨b₂, hY_eq⟩ | ⟨V₁, hV₁, hV₁c, hV₁ne, hV₁sub, ⟨_, _, _, _⟩, hZ'⟩
    · obtain ⟨hJ₁, hJ₁c, hJ₁ne, hJ₁sub, hgJ₁⟩ :=
        pullback_interval_of_subset_image hJ₀ hJ₀c hg hg' hV₀ hV₀c hV₀ne hV₀sub
      set J₁ := J₀ ∩ g ⁻¹' V₀
      have hWsub₁ : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀ := by
        rw [hfI₁, hgJ₁]; exact (negSumSet_subset hWsum).trans hW₀sub
      have hPDE₁ : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ :=
        satisfiesDirichletPDE_mono_rect hI₁sub hJ₁sub hPDE
      have hX_lin : ∀ x ∈ I₁, (deriv f x) ^ 2 = a₁ * f x + a₂ := fun x hx ↦ by
        calc (deriv f x) ^ 2 = (deriv f (fInv (f x))) ^ 2 := by rw [hfInv x (hI₁sub hx)]
          _ = a₁ * f x + a₂ := hX_eq (f x) hx.2
      have hY_lin : ∀ y ∈ J₁, (deriv g y) ^ 2 = a₁ * g y + b₂ := fun y hy ↦ by
        calc (deriv g y) ^ 2 = (deriv g (gInv (g y))) ^ 2 := by rw [hgInv y (hJ₁sub hy)]
          _ = a₁ * g y + b₂ := hY_eq (g y) hy.2
      obtain ⟨x₀, y₀, c₁, c₂, hx₀_ne, hy₀_ne, hsol⟩ := bridge_rotational_of_linear_X_Y
        hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne hf₁ (hg.mono hJ₁sub) hf₁'
        (fun y hy ↦ hg' y (hJ₁sub hy)) hPDE₁
        (fun x hx y hy ↦ himpl x (hI₁sub hx) y (hJ₁sub hy)) hhInv hWsub₁ ha₁ hX_lin hY_lin
      exact ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub,
        Or.inr (Or.inl ⟨x₀, y₀, c₁, c₂, hx₀_ne, hy₀_ne, hsol⟩)⟩
    · obtain ⟨hJ₁, hJ₁c, hJ₁ne, hJ₁sub, hgJ₁⟩ :=
        pullback_interval_of_subset_image hJ₀ hJ₀c hg hg' hV₁ hV₁c hV₁ne (hV₁sub.trans hV₀sub)
      set J₁ := J₀ ∩ g ⁻¹' V₁
      have hWsub₁ : negSumSet (f '' I₁) (g '' J₁) ⊆ h '' K₀ := by
        rw [hfI₁, hgJ₁]
        exact (negSumSet_subset fun u hu v hv ↦ hWsum u hu v (hV₁sub hv)).trans hW₀sub
      have hZ'₁ : ∀ w ∈ negSumSet (f '' I₁) (g '' J₁), deriv Z w = 0 := fun w hw ↦ by
        rw [hfI₁, hgJ₁] at hw; exact hZ' w hw
      have hPDE₁ : SatisfiesDirichletPDE Λ (rect I₁ J₁) φ :=
        satisfiesDirichletPDE_mono_rect hI₁sub hJ₁sub hPDE
      obtain ⟨⟨m, a₁', a₂', b₁', b₂', hsol⟩, _⟩ := bridge_translation_of_deriv_Z_eq_zero
        hI₁ hI₁c hI₁ne hJ₁ hJ₁c hJ₁ne hK₀ hf₁ (hg.mono hJ₁sub) hh hf₁'
        (fun y hy ↦ hg' y (hJ₁sub hy)) hh' hPDE₁
        (fun x hx y hy ↦ himpl x (hI₁sub hx) y (hJ₁sub hy)) hhInv hWsub₁ hZ'₁
      exact ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub,
        Or.inl ⟨m, a₁', a₂', b₁', b₂', hsol⟩⟩

/-- **Master Step-1 bridge (`X'' = 0` or `Y'' = 0`)**: symmetric completion of
`classification_step1_of_deriv_deriv_X_zero` covering both `(∀ u ∈ U₀, X'' u = 0)` and
`(∀ v ∈ V₀, Y'' v = 0)` by swapping `(x, y)` via `φ_swap(y, x) = φ(x, y)`. -/
theorem classification_step1_of_deriv_deriv_zero {Λ : ℝ} {I₀ J₀ K₀ U₀ V₀ W₀ : Set ℝ}
    (hI₀ : IsOpen I₀) (hI₀c : I₀.OrdConnected)
    (hJ₀ : IsOpen J₀) (hJ₀c : J₀.OrdConnected) (hK₀ : IsOpen K₀)
    {f g h : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I₀) (hg : ContDiffOn ℝ ∞ g J₀) (hh : ContDiffOn ℝ ∞ h K₀)
    (hf' : ∀ x ∈ I₀, deriv f x ≠ 0) (hg' : ∀ y ∈ J₀, deriv g y ≠ 0)
    (hh' : ∀ z ∈ K₀, deriv h z ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hPDE : SatisfiesDirichletPDE Λ (rect I₀ J₀) φ)
    (himpl : ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K₀ ∧ f x + g y + h (φ (pt x y)) = 0)
    {fInv gInv hInv : ℝ → ℝ}
    (hfInv : ∀ x ∈ I₀, fInv (f x) = x) (hgInv : ∀ y ∈ J₀, gInv (g y) = y)
    (hhInv : ContDiffOn ℝ ∞ hInv (h '' K₀) ∧
      (∀ z ∈ K₀, hInv (h z) = z) ∧ (∀ w ∈ h '' K₀, h (hInv w) = w))
    (hU₀sub : U₀ ⊆ f '' I₀) (hV₀sub : V₀ ⊆ g '' J₀) (hW₀sub : W₀ ⊆ h '' K₀)
    (hU₀ne : U₀.Nonempty) (hV₀ne : V₀.Nonempty) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hPlane : PlaneSectionZero U₀ V₀ W₀
      (fun u ↦ (deriv f (fInv u)) ^ 2) (fun v ↦ (deriv g (gInv v)) ^ 2)
      (fun w ↦ (deriv h (hInv w)) ^ 2) (σ * Λ))
    (hvan : (∀ u ∈ U₀, deriv (deriv (fun u' ↦ (deriv f (fInv u')) ^ 2)) u = 0) ∨
      (∀ v ∈ V₀, deriv (deriv (fun v' ↦ (deriv g (gInv v')) ^ 2)) v = 0)) :
    ∃ I₁ J₁ : Set ℝ,
      IsOpen I₁ ∧ I₁.OrdConnected ∧ I₁.Nonempty ∧ I₁ ⊆ I₀ ∧
      IsOpen J₁ ∧ J₁.OrdConnected ∧ J₁.Nonempty ∧ J₁ ⊆ J₀ ∧
      ((∃ m a₁ a₂ b₁ b₂ : ℝ, ∀ p ∈ rect I₁ J₁,
          φ p = ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) +
            (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∨
       (∃ x₀ y₀ c₁ c₂ : ℝ, (∀ x ∈ I₁, x ≠ x₀) ∧ (∀ y ∈ J₁, y ≠ y₀) ∧
          ∀ p ∈ rect I₁ J₁,
            φ p = c₁ * Real.log ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) +
              (Λ / 8) * ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2) + c₂) ∨
       (Λ ≠ 0 ∧ ∃ a b α β : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
          ∀ p ∈ rect I₁ J₁,
            φ p = (Λ / (4 * (a ^ 2 + b ^ 2))) * (a * p 0 + b * p 1) ^ 2 +
              α * (a * p 0 + b * p 1) + β) ∨
       (Λ = 0 ∧ ∃ z₀ μ b₁ b₂ : ℝ, μ ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
          ((∀ p ∈ rect I₁ J₁,
              φ p = z₀ + Real.exp (μ * p 0) *
                (b₁ * Real.cos (μ * p 1) + b₂ * Real.sin (μ * p 1))) ∨
           (∀ p ∈ rect I₁ J₁,
              φ p = z₀ + Real.exp (μ * p 1) *
                (b₁ * Real.cos (μ * p 0) + b₂ * Real.sin (μ * p 0)))))) := by
  rcases hvan with hX'' | hY''
  · exact classification_step1_of_deriv_deriv_X_zero hI₀ hI₀c hJ₀ hJ₀c hK₀
      hf hg hh hf' hg' hh' hPDE himpl hfInv hgInv hhInv
      hU₀sub hV₀sub hW₀sub hU₀ne hV₀ne hσ hPlane hX''
  · let φs : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ (pt (q 1) (q 0))
    have hPDEs : SatisfiesDirichletPDE Λ (rect J₀ I₀) φs :=
      satisfiesDirichletPDE_swap hI₀ hJ₀ hPDE
    have himpls : ∀ y ∈ J₀, ∀ x ∈ I₀, φs (pt y x) ∈ K₀ ∧ g y + f x + h (φs (pt y x)) = 0 :=
      fun y hy x hx ↦ by
        have h1 := himpl x hx y hy
        dsimp only [φs]; simp only [pt_zero, pt_one]
        exact ⟨h1.1, by linarith [h1.2]⟩
    obtain ⟨J₁, I₁, hJ₁, hJ₁c, hJ₁ne, hJ₁sub, hI₁, hI₁c, hI₁ne, hI₁sub, hres⟩ :=
      classification_step1_of_deriv_deriv_X_zero hJ₀ hJ₀c hI₀ hI₀c hK₀
        hg hf hh hg' hf' hh' hPDEs himpls hgInv hfInv hhInv
        hV₀sub hU₀sub hW₀sub hV₀ne hU₀ne hσ hPlane.symm hY''
    refine ⟨I₁, J₁, hI₁, hI₁c, hI₁ne, hI₁sub, hJ₁, hJ₁c, hJ₁ne, hJ₁sub, ?_⟩
    have hswap_pt : ∀ p ∈ rect I₁ J₁, pt (p 1) (p 0) ∈ rect J₁ I₁ ∧ φ p = φs (pt (p 1) (p 0)) :=
      fun p hp ↦ by
        have hp' := (mem_rect_iff I₁ J₁ p).mp hp
        exact ⟨(mem_rect_iff J₁ I₁ _).mpr ⟨by simpa using hp'.2, by simpa using hp'.1⟩,
          by simp [φs]⟩
    rcases hres with ⟨m', a₁', a₂', b₁', b₂', hsol⟩ |
        ⟨y₀, x₀, c₁, c₂, hy₀, hx₀, hsol⟩ |
        ⟨hΛne, b, a, α, β, hb, ha, hsol⟩ |
        ⟨hΛ0, z₀, μ, b₁, b₂, hμ, hb, hsol⟩
    · refine Or.inl ⟨-(Λ + 2 * m') / 2, b₁', b₂', a₁', a₂', fun p hp ↦ ?_⟩
      have hval := hsol _ (hswap_pt p hp).1
      rw [(hswap_pt p hp).2, hval]
      simp only [pt_zero, pt_one]; ring
    · refine Or.inr (Or.inl ⟨x₀, y₀, c₁, c₂, hx₀, hy₀, fun p hp ↦ ?_⟩)
      have hval := hsol _ (hswap_pt p hp).1
      rw [(hswap_pt p hp).2, hval]
      simp only [pt_zero, pt_one, add_comm ((p 0 - x₀) ^ 2)]
    · refine Or.inr (Or.inr (Or.inl ⟨hΛne, a, b, α, β, ha, hb, fun p hp ↦ ?_⟩))
      have hval := hsol _ (hswap_pt p hp).1
      rw [(hswap_pt p hp).2, hval]
      simp only [pt_zero, pt_one]
      rw [show b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 by ring,
        show b * p 1 + a * p 0 = a * p 0 + b * p 1 by ring]
    · refine Or.inr (Or.inr (Or.inr ⟨hΛ0, z₀, μ, b₁, b₂, hμ, hb, ?_⟩))
      rcases hsol with hsol1 | hsol2
      · right; intro p hp
        have hval := hsol1 _ (hswap_pt p hp).1
        rw [(hswap_pt p hp).2, hval]
        simp only [pt_zero, pt_one]
      · left; intro p hp
        have hval := hsol2 _ (hswap_pt p hp).1
        rw [(hswap_pt p hp).2, hval]
        simp only [pt_zero, pt_one]

end MasterStep1Bridge

end Papers.arxiv_2605_13033
