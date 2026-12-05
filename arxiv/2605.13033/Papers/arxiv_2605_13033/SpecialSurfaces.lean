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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_13033.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Classification of Special Separable Critical Points of the Dirichlet Energy

Classification of the three special families of separable surfaces satisfying `Δ φ = Λ / 2` —
translation, homothetical, and rotational surfaces — together with their overlaps, entire-graph
domains, and complex representations for `Λ = 0`, formalized under standard Lean axioms from
Rafael López, *"Separable surfaces that are critical points of the Dirichlet energy"*
(`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.rect`, `Papers.arxiv_2605_13033.rotDomain`: planar domains.
- `Papers.arxiv_2605_13033.prop1_translation`,
  `Papers.arxiv_2605_13033.prop1_homothetical_zero`,
  `Papers.arxiv_2605_13033.prop1_homothetical_ne_zero`,
  `Papers.arxiv_2605_13033.prop1_rotational_axis`,
  `Papers.arxiv_2605_13033.prop1_rotational`,
  `Papers.arxiv_2605_13033.prop1_rotational_origin_smooth`: Proposition 1.2 classifications.
- `Papers.arxiv_2605_13033.rem1_cylindrical`, `Papers.arxiv_2605_13033.rem1_rotational_special`,
  `Papers.arxiv_2605_13033.rem1_wulff_shape`, `Papers.arxiv_2605_13033.rem1_entire_domains`,
  `Papers.arxiv_2605_13033.complex_translation_repr`,
  `Papers.arxiv_2605_13033.complex_homothetical_repr`: Remark 1.3 and complex representations.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 1 (Proposition 1.2,
  Remark 1.3) and Section 2 (Proof of Proposition 1.2 and complex-notation remark), lines 123–251.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_13033

open Set Filter Topology
open scoped ContDiff

/-! ### Part 1: Rectangular and rotational domains -/

section Domains

/-- The rectangular planar domain `I × J` in `EuclideanSpace ℝ (Fin 2)`. -/
def rect (I J : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ I ∧ p 1 ∈ J}

/-- Unfolding identity for `rect`. -/
theorem rect_def (I J : Set ℝ) :
    rect I J = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ I ∧ p 1 ∈ J} := by rfl

/-- Membership characterization for `rect`. -/
@[simp, grind =] theorem mem_rect_iff (I J : Set ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rect I J ↔ p 0 ∈ I ∧ p 1 ∈ J := Iff.rfl

/-- A product of two open subsets of `ℝ` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_rect {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) : IsOpen (rect I J) :=
  (hI.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- The rotational planar domain `{(x, y) : (x - x₀)² + (y - y₀)² ∈ R}`. -/
def rotDomain (x₀ y₀ : ℝ) (R : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 ∈ R}

/-- Unfolding identity for `rotDomain`. -/
theorem rotDomain_def (x₀ y₀ : ℝ) (R : Set ℝ) :
    rotDomain x₀ y₀ R = {p : EuclideanSpace ℝ (Fin 2) | (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 ∈ R} := by
  rfl

/-- Membership characterization for `rotDomain`. -/
@[simp, grind =] theorem mem_rotDomain_iff (x₀ y₀ : ℝ) (R : Set ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rotDomain x₀ y₀ R ↔ (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 ∈ R := Iff.rfl

/-- The preimage of an open set `R ⊆ ℝ` under `(x, y) ↦ (x - x₀)² + (y - y₀)²` is open. -/
theorem isOpen_rotDomain (x₀ y₀ : ℝ) {R : Set ℝ} (hR : IsOpen R) :
    IsOpen (rotDomain x₀ y₀ R) :=
  hR.preimage <|
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).pow 2)

end Domains

/-! ### Private 1D calculus and PDE helpers -/

section PrivateHelpers

private lemma hasDerivAt_of_cd2 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_deriv_of_cd2 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (((hf.deriv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
    (hs.mem_nhds hx)).hasDerivAt

private lemma exists_const_of_hasDerivAt_zero {s : Set ℝ} (hs : IsOpen s) (hsc : s.OrdConnected)
    {g : ℝ → ℝ} (hg : ∀ x ∈ s, HasDerivAt g 0 x) : ∃ c : ℝ, ∀ x ∈ s, g x = c :=
  hs.exists_is_const_of_deriv_eq_zero hsc.convex.isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)

private lemma deriv_deriv_quad (a b c x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c)) x = 2 * a := by
  have hd1 : deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) = fun t ↦ 2 * a * t + b :=
    funext fun t ↦ ((((hasDerivAt_id t).pow 2).const_mul a).add
      ((hasDerivAt_id t).const_mul b)).add_const c |>.deriv.trans (by simp only [id_eq]; ring)
  rw [hd1]
  exact (((hasDerivAt_id x).const_mul (2 * a)).add_const b).deriv.trans (by ring)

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
      exact ((hasDerivAt_of_cd2 hs hf hx).sub ((((hasDerivAt_id x).pow 2).const_mul (c / 2)).add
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
    (((hasDerivAt_deriv_of_cd2 hs hu hx).mul (hcos x)).add (((hasDerivAt_of_cd2 hs hu hx).const_mul
      k).mul (hsin x))).congr_deriv (by rw [heq x hx]; ring)
  obtain ⟨c₂, hc₂⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := B) fun x hx ↦
    (((hasDerivAt_deriv_of_cd2 hs hu hx).mul (hsin x)).sub (((hasDerivAt_of_cd2 hs hu hx).const_mul
      k).mul (hcos x))).congr_deriv (by rw [heq x hx]; ring)
  refine ⟨-c₂ / k, c₁ / k, fun x hx ↦ ?_⟩
  have hcomb : k * u x = c₁ * Real.sin (k * x) - c₂ * Real.cos (k * x) := by
    calc k * u x = k * u x * (Real.sin (k * x) ^ 2 + Real.cos (k * x) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = A x * Real.sin (k * x) - B x * Real.cos (k * x) := by simp only [A, B]; ring
      _ = c₁ * Real.sin (k * x) - c₂ * Real.cos (k * x) := by rw [hc₁ x hx, hc₂ x hx]
  field_simp; linarith

private lemma exists_hyp_of_deriv_deriv_eq_sq {s : Set ℝ} (hs : IsOpen s)
    (hsc : s.OrdConnected) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u s) {k : ℝ} (hk : k ≠ 0)
    (heq : ∀ x ∈ s, deriv (deriv u) x = k ^ 2 * u x) :
    ∃ b₁ b₂ : ℝ, ∀ x ∈ s, u x = b₁ * Real.cosh (k * x) + b₂ * Real.sinh (k * x) := by
  let C : ℝ → ℝ := fun x ↦ (deriv u x - k * u x) * Real.exp (k * x)
  let D : ℝ → ℝ := fun x ↦ (deriv u x + k * u x) * Real.exp (-(k * x))
  have hexp1 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (k * t)) (Real.exp (k * x) * k) x := fun x ↦
    (((hasDerivAt_id x).const_mul k).exp).congr_deriv (by simp only [id_eq]; ring)
  have hexp2 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (-(k * t))) (Real.exp (-(k * x)) * (-k)) x :=
    fun x ↦ (((hasDerivAt_id x).const_mul k).neg.exp).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)
  obtain ⟨c₁, hc₁⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := C) fun x hx ↦
    (((hasDerivAt_deriv_of_cd2 hs hu hx).sub ((hasDerivAt_of_cd2 hs hu hx).const_mul k)).mul
      (hexp1 x)).congr_deriv (by simp only [Pi.sub_apply, heq x hx]; ring)
  obtain ⟨c₂, hc₂⟩ := exists_const_of_hasDerivAt_zero hs hsc (g := D) fun x hx ↦
    (((hasDerivAt_deriv_of_cd2 hs hu hx).add ((hasDerivAt_of_cd2 hs hu hx).const_mul k)).mul
      (hexp2 x)).congr_deriv (by simp only [Pi.add_apply, heq x hx]; ring)
  refine ⟨(c₂ - c₁) / (2 * k), (c₂ + c₁) / (2 * k), fun x hx ↦ ?_⟩
  have hC : deriv u x - k * u x = c₁ * Real.exp (-(k * x)) := by
    calc deriv u x - k * u x = C x * Real.exp (-(k * x)) := by
          simp only [C, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = c₁ * Real.exp (-(k * x)) := by rw [hc₁ x hx]
  have hD : deriv u x + k * u x = c₂ * Real.exp (k * x) := by
    calc deriv u x + k * u x = D x * Real.exp (k * x) := by
          simp only [D, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = c₂ * Real.exp (k * x) := by rw [hc₂ x hx]
  have hsub : 2 * k * u x = c₂ * Real.exp (k * x) - c₁ * Real.exp (-(k * x)) := by linarith
  rw [← Real.cosh_add_sinh (k * x), ← Real.cosh_sub_sinh (k * x)] at hsub; field_simp; linarith

private lemma exists_log_linear_of_rot_ode {Λ : ℝ} {R : Set ℝ} (hR : IsOpen R)
    (hRc : R.OrdConnected) (hRne : R.Nonempty) (hRpos : R ⊆ Set.Ioi 0) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ R)
    (heq : ∀ r ∈ R, 4 * deriv ρ r + 4 * r * deriv (deriv ρ) r = Λ / 2) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂ := by
  obtain ⟨r₀, hr₀⟩ := hRne
  let H : ℝ → ℝ := fun r ↦ r * deriv ρ r - (Λ / 8) * r
  have hHd : ∀ r ∈ R, deriv H r = 0 := fun r hr ↦
    (((hasDerivAt_id r).mul (hasDerivAt_deriv_of_cd2 hR hρ hr)).sub
      ((hasDerivAt_id r).const_mul (Λ / 8))).deriv.trans (by simp only [id_eq]; linarith [heq r hr])
  have hH_diff : DifferentiableOn ℝ H R := fun r hr ↦
    ((differentiableAt_id.mul (hasDerivAt_deriv_of_cd2 hR hρ hr).differentiableAt).sub
      (differentiableAt_id.const_mul (Λ / 8))).differentiableWithinAt
  have hc₁ : ∀ r ∈ R, H r = H r₀ := fun r hr ↦
    hR.is_const_of_deriv_eq_zero hRc.convex.isPreconnected hH_diff hHd hr hr₀
  let K : ℝ → ℝ := fun r ↦ ρ r - (H r₀ * Real.log r + (Λ / 8) * r)
  have hKd : ∀ r ∈ R, deriv K r = 0 := fun r hr ↦ by
    have hrpos : (0 : ℝ) < r := hRpos hr
    have hHr : r * deriv ρ r - (Λ / 8) * r = H r₀ := hc₁ r hr
    refine ((hasDerivAt_of_cd2 hR hρ hr).sub (((Real.hasDerivAt_log hrpos.ne').const_mul
      (H r₀)).add ((hasDerivAt_id r).const_mul (Λ / 8)))).deriv.trans ?_
    field_simp [hrpos.ne']; linarith
  have hK_diff : DifferentiableOn ℝ K R := fun r hr ↦
    ((hasDerivAt_of_cd2 hR hρ hr).differentiableAt.sub (((Real.hasDerivAt_log
      (hRpos hr).ne').differentiableAt.const_mul (H r₀)).add
        (differentiableAt_id.const_mul (Λ / 8)))).differentiableWithinAt
  refine ⟨H r₀, K r₀, fun r hr ↦ ?_⟩
  have hKr := hR.is_const_of_deriv_eq_zero hRc.convex.isPreconnected hK_diff hKd hr hr₀
  linarith [show K r = ρ r - (H r₀ * Real.log r + (Λ / 8) * r) from rfl]

private lemma continuous_pt_fst (y : ℝ) : Continuous (fun t : ℝ ↦ pt t y) := by
  rw [show (fun t : ℝ ↦ pt t y) = fun t ↦ pt 0 y + t • EuclideanSpace.single 0 (1 : ℝ) by
    ext t i; fin_cases i <;> simp]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma continuous_pt_snd (x : ℝ) : Continuous (fun s : ℝ ↦ pt x s) := by
  rw [show (fun s : ℝ ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) by
    ext s i; fin_cases i <;> simp]
  exact continuous_const.add (continuous_id.smul continuous_const)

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

private lemma pdXX_translation {I : Set ℝ} (hI : IsOpen I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) {x y : ℝ} (hx : x ∈ I) :
    pdXX (fun p ↦ f (p 0) + g (p 1)) x y = deriv (deriv f) x := by
  have hev : (fun t ↦ pdX (fun p ↦ f (p 0) + g (p 1)) t y) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [hI.mem_nhds hx] with t ht
    rw [pdX_def]; simp only [pt_zero, pt_one]
    exact ((hasDerivAt_of_cd2 hI hf ht).add_const _).deriv
  rw [pdXX_def, hev.deriv_eq]

private lemma pdYY_translation {J : Set ℝ} (hJ : IsOpen J)
    {f g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g J) {x y : ℝ} (hy : y ∈ J) :
    pdYY (fun p ↦ f (p 0) + g (p 1)) x y = deriv (deriv g) y := by
  have hev : (fun s ↦ pdY (fun p ↦ f (p 0) + g (p 1)) x s) =ᶠ[𝓝 y] deriv g := by
    filter_upwards [hJ.mem_nhds hy] with s hs
    rw [pdY_def]; simp only [pt_zero, pt_one]
    exact ((hasDerivAt_of_cd2 hJ hg hs).const_add _).deriv
  rw [pdYY_def, hev.deriv_eq]

private lemma pdXX_homothetical {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {x y : ℝ} (hx : x ∈ I) :
    pdXX (fun p ↦ f (p 0) * g (p 1)) x y = deriv (deriv f) x * g y := by
  have hev : (fun t ↦ pdX (fun p ↦ f (p 0) * g (p 1)) t y) =ᶠ[𝓝 x] fun t ↦ deriv f t * g y := by
    filter_upwards [hI.mem_nhds hx] with t ht
    rw [pdX_def]; simp only [pt_zero, pt_one]
    exact ((hasDerivAt_of_cd2 hI hf ht).mul_const _).deriv
  rw [pdXX_def, hev.deriv_eq]; exact ((hasDerivAt_deriv_of_cd2 hI hf hx).mul_const _).deriv

private lemma pdYY_homothetical {J : Set ℝ} (hJ : IsOpen J) {f g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g J) {x y : ℝ} (hy : y ∈ J) :
    pdYY (fun p ↦ f (p 0) * g (p 1)) x y = f x * deriv (deriv g) y := by
  have hev : (fun s ↦ pdY (fun p ↦ f (p 0) * g (p 1)) x s) =ᶠ[𝓝 y] fun s ↦ f x * deriv g s := by
    filter_upwards [hJ.mem_nhds hy] with s hs
    rw [pdY_def]; simp only [pt_zero, pt_one]
    exact ((hasDerivAt_of_cd2 hJ hg hs).const_mul _).deriv
  rw [pdYY_def, hev.deriv_eq]; exact ((hasDerivAt_deriv_of_cd2 hJ hg hy).const_mul _).deriv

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
    exact ((hasDerivAt_of_cd2 hR hρ ht).comp t (hq_d t)).deriv.trans (mul_comm _ _)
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
    exact ((hasDerivAt_of_cd2 hR hρ hs).comp s (hq_d s)).deriv.trans (mul_comm _ _)
  have hdA : HasDerivAt (fun s ↦ 2 * (s - y₀)) 2 y :=
    (((hasDerivAt_id y).sub_const y₀).const_mul 2).congr_deriv (by ring)
  have hrq : q y ∈ R := hr
  have hdB : HasDerivAt (fun s ↦ deriv ρ (q s)) (deriv (deriv ρ) (q y) * (2 * (y - y₀))) y :=
    (hasDerivAt_deriv_of_cd2 hR hρ hrq).comp y (hq_d y)
  rw [pdYY_def, hev.deriv_eq]; exact (hdA.mul hdB).deriv.trans (by ring)

end PrivateHelpers

/-! ### Part 2: Classification of translation surfaces -/

section TranslationSurfaces

private lemma contDiff_quad (a b c : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ a * t ^ 2 + b * t + c) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
    contDiff_const

/-- Any translation surface whose factors agree on `I` and `J` with the quadratic polynomials of
the translation classification is `C^∞` on `I × J`. -/
theorem contDiffOn_translation_of_eq {Λ m a₁ a₂ b₁ b₂ : ℝ} {I J : Set ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x ∈ I, f x = (Λ + 2 * m) / 4 * x ^ 2 + a₁ * x + a₂)
    (hg : ∀ y ∈ J, g y = -m / 2 * y ^ 2 + b₁ * y + b₂) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ f (p 0) + g (p 1)) (rect I J) :=
  ((contDiff_quad ((Λ + 2 * m) / 4) a₁ a₂).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff |>.add
    ((contDiff_quad (-m / 2) b₁ b₂).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).contDiffOn.congr
    fun p hp ↦ by simp [hf (p 0) hp.1, hg (p 1) hp.2]

/-- Any translation surface whose factors agree on open `I` and `J` with the quadratic
polynomials of the translation classification satisfies `Δ φ = Λ / 2` on `I × J`. -/
theorem satisfiesDirichletPDE_translation_of_eq {Λ m a₁ a₂ b₁ b₂ : ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ I, f x = (Λ + 2 * m) / 4 * x ^ 2 + a₁ * x + a₂)
    (hg : ∀ y ∈ J, g y = -m / 2 * y ^ 2 + b₁ * y + b₂) :
    SatisfiesDirichletPDE Λ (rect I J)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ f (p 0) + g (p 1)) := by
  let f₀ : ℝ → ℝ := fun x ↦ (Λ + 2 * m) / 4 * x ^ 2 + a₁ * x + a₂
  let g₀ : ℝ → ℝ := fun y ↦ -m / 2 * y ^ 2 + b₁ * y + b₂
  refine satisfiesDirichletPDE_congr (ψ := fun p ↦ f₀ (p 0) + g₀ (p 1)) (isOpen_rect hI hJ)
    (fun p hp ↦ by simp only [f₀, g₀, hf (p 0) hp.1, hg (p 1) hp.2]) ?_
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI hJ)]
  refine ⟨(contDiffOn_translation_of_eq (Λ := Λ) (m := m) (a₁ := a₁) (a₂ := a₂) (b₁ := b₁)
    (b₂ := b₂) (I := I) (J := J) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).of_le (by simp), fun x y _ ↦ ?_⟩
  rw [pdXX_translation isOpen_univ ((contDiff_quad _ a₁ a₂).of_le (by simp)).contDiffOn trivial,
    pdYY_translation isOpen_univ ((contDiff_quad _ b₁ b₂).of_le (by simp)).contDiffOn trivial]
  simp only [deriv_deriv_quad]; ring

/-- **Classification of translation critical surfaces**: on a nonempty open rectangle `I × J`,
`z = f(x) + g(y)` satisfies `Δ φ = Λ / 2` iff `f` and `g` are quadratic polynomials whose
second-order coefficients sum to `Λ / 2`. -/
theorem prop1_translation {Λ : ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hIne : I.Nonempty)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hJne : J.Nonempty)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hg : ContDiffOn ℝ 2 g J) :
    SatisfiesDirichletPDE Λ (rect I J) (fun p ↦ f (p 0) + g (p 1)) ↔
      ∃ m a₁ a₂ b₁ b₂ : ℝ,
        (∀ x ∈ I, f x = (Λ + 2 * m) / 4 * x ^ 2 + a₁ * x + a₂) ∧
        (∀ y ∈ J, g y = -m / 2 * y ^ 2 + b₁ * y + b₂) := by
  refine ⟨fun hpde ↦ ?_, fun ⟨m, a₁, a₂, b₁, b₂, hf_eq, hg_eq⟩ ↦
    satisfiesDirichletPDE_translation_of_eq hI hJ hf_eq hg_eq⟩
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI hJ)] at hpde
  obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
  have hpde' : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f) x + deriv (deriv g) y = Λ / 2 :=
    fun x hx y hy ↦ by
      have hxy := hpde.2 x y (by simp [hx, hy])
      rwa [pdXX_translation hI hf hx, pdYY_translation hJ hg hy] at hxy
  let m : ℝ := -deriv (deriv g) y₀
  obtain ⟨a₁, a₂, ha⟩ := exists_quadratic_of_deriv_deriv_eq_const hI hIc hf (Λ / 2 + m)
    fun x hx ↦ by linarith [hpde' x hx y₀ hy₀, show m = -deriv (deriv g) y₀ from rfl]
  obtain ⟨b₁, b₂, hb⟩ := exists_quadratic_of_deriv_deriv_eq_const hJ hJc hg (-m)
    fun y hy ↦ by linarith [hpde' x₀ hx₀ y hy, hpde' x₀ hx₀ y₀ hy₀,
      show m = -deriv (deriv g) y₀ from rfl]
  exact ⟨m, a₁, a₂, b₁, b₂, fun x hx ↦ by rw [ha x hx]; ring, fun y hy ↦ by rw [hb y hy]⟩

end TranslationSurfaces

/-! ### Part 3: Classification of homothetical surfaces -/

section HomotheticalSurfaces

private lemma contDiff_trig_lincomb (k a₁ a₂ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x)) :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma contDiff_hyp_lincomb (k b₁ b₂ : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ b₁ * Real.cosh (k * y) + b₂ * Real.sinh (k * y)) :=
  (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))

private lemma deriv_deriv_trig_lincomb (k a₁ a₂ x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a₁ * Real.cos (k * t) + a₂ * Real.sin (k * t))) x =
      -(k ^ 2) * (a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x)) := by
  rw [show deriv (fun t : ℝ ↦ a₁ * Real.cos (k * t) + a₂ * Real.sin (k * t)) = fun t ↦
      -a₁ * k * Real.sin (k * t) + a₂ * k * Real.cos (k * t) from funext fun t ↦
    (((((hasDerivAt_id t).const_mul k).cos).const_mul a₁).add
      ((((hasDerivAt_id t).const_mul k).sin).const_mul a₂)).deriv.trans
      (by simp only [id_eq]; ring)]
  exact (((((hasDerivAt_id x).const_mul k).sin).const_mul (-a₁ * k)).add
    ((((hasDerivAt_id x).const_mul k).cos).const_mul (a₂ * k))).deriv.trans
    (by simp only [id_eq]; ring)

private lemma deriv_deriv_hyp_lincomb (k b₁ b₂ y : ℝ) :
    deriv (deriv (fun s : ℝ ↦ b₁ * Real.cosh (k * s) + b₂ * Real.sinh (k * s))) y =
      k ^ 2 * (b₁ * Real.cosh (k * y) + b₂ * Real.sinh (k * y)) := by
  rw [show deriv (fun s : ℝ ↦ b₁ * Real.cosh (k * s) + b₂ * Real.sinh (k * s)) = fun s ↦
      b₁ * k * Real.sinh (k * s) + b₂ * k * Real.cosh (k * s) from funext fun s ↦
    (((((hasDerivAt_id s).const_mul k).cosh).const_mul b₁).add
      ((((hasDerivAt_id s).const_mul k).sinh).const_mul b₂)).deriv.trans
      (by simp only [id_eq]; ring)]
  exact (((((hasDerivAt_id y).const_mul k).sinh).const_mul (b₁ * k)).add
    ((((hasDerivAt_id y).const_mul k).cosh).const_mul (b₂ * k))).deriv.trans
    (by simp only [id_eq]; ring)

private lemma sq_add_sq_ne_zero_of_ne {c₁ c₂ u v w : ℝ} (hw : w ≠ 0)
    (heq : w = c₁ * u + c₂ * v) : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := fun _ ↦
  hw (by
    have h1 : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    have h2 : c₂ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    simp [heq, h1, h2])

private lemma homothetical_trig_hyp_branch {I J : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hJ : IsOpen J) (hJc : J.OrdConnected) {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I)
    (hv : ContDiffOn ℝ 2 v J) {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J) (hux₀ : u x₀ ≠ 0)
    (hvy₀ : v y₀ ≠ 0) {μ : ℝ} (hμ : μ < 0) (hu'' : ∀ x ∈ I, deriv (deriv u) x = μ * u x)
    (hv'' : ∀ y ∈ J, deriv (deriv v) y = -μ * v y) :
    ∃ k ≠ (0 : ℝ), ∃ a₁ a₂ b₁ b₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
      (∀ x ∈ I, u x = a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x)) ∧
      (∀ y ∈ J, v y = b₁ * Real.cosh (k * y) + b₂ * Real.sinh (k * y)) := by
  let k : ℝ := √(-μ)
  have hk_ne : k ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ)).ne'
  have hk_sq : k ^ 2 = -μ := Real.sq_sqrt (neg_pos.mpr hμ).le
  obtain ⟨a₁, a₂, ha⟩ := exists_trig_of_deriv_deriv_eq_neg_sq hI hIc hu hk_ne
    fun x hx ↦ by rw [hu'' x hx, hk_sq]; ring
  obtain ⟨b₁, b₂, hb⟩ := exists_hyp_of_deriv_deriv_eq_sq hJ hJc hv hk_ne
    fun y hy ↦ by rw [hv'' y hy, hk_sq]
  exact ⟨k, hk_ne, a₁, a₂, b₁, b₂, sq_add_sq_ne_zero_of_ne hux₀ (ha x₀ hx₀),
    sq_add_sq_ne_zero_of_ne hvy₀ (hb y₀ hy₀), ha, hb⟩

private lemma satisfiesDirichletPDE_homothetical_product {Λ : ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) {f g f₀ g₀ : ℝ → ℝ}
    (hf_eq : ∀ x ∈ I, f x = f₀ x) (hg_eq : ∀ y ∈ J, g y = g₀ y)
    (hf₀ : ContDiff ℝ ∞ f₀) (hg₀ : ContDiff ℝ ∞ g₀)
    (hpde : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f₀) x * g₀ y + f₀ x * deriv (deriv g₀) y = Λ / 2) :
    SatisfiesDirichletPDE Λ (rect I J) (fun p ↦ f (p 0) * g (p 1)) := by
  have hψcd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ f₀ (p 0) * g₀ (p 1)) :=
    (hf₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (hg₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  refine satisfiesDirichletPDE_congr (ψ := fun p ↦ f₀ (p 0) * g₀ (p 1)) (isOpen_rect hI hJ)
    (fun p hp ↦ by simp only [hf_eq (p 0) hp.1, hg_eq (p 1) hp.2]) ?_
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI hJ)]
  refine ⟨(hψcd.of_le (by simp)).contDiffOn, fun x y hxy ↦ ?_⟩
  rw [pdXX_homothetical isOpen_univ (hf₀.of_le (by simp)).contDiffOn trivial,
    pdYY_homothetical isOpen_univ (hg₀.of_le (by simp)).contDiffOn trivial]
  exact hpde x (by simpa using hxy.1) y (by simpa using hxy.2)

private lemma homothetical_solve_const {Λ : ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hJ : IsOpen J) (hJne : J.Nonempty)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) {q₀ : ℝ} (hq₀ : q₀ ≠ 0)
    (hg_const : ∀ y ∈ J, g y = q₀)
    (hpde' : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f) x * g y + f x * deriv (deriv g) y = Λ / 2) :
    ∃ a₁ a₂ : ℝ, ∀ x ∈ I, f x = Λ / (4 * q₀) * x ^ 2 + a₁ * x + a₂ := by
  obtain ⟨y₀, hy₀⟩ := hJne
  have hdg_nhds : deriv g =ᶠ[𝓝 y₀] fun _ ↦ 0 := by
    filter_upwards [hJ.mem_nhds hy₀] with y hy
    rw [(eventuallyEq_iff_exists_mem.mpr ⟨J, hJ.mem_nhds hy, hg_const⟩).deriv_eq, deriv_const']
  have hddg : deriv (deriv g) y₀ = 0 := by rw [hdg_nhds.deriv_eq, deriv_const']
  obtain ⟨a₁, a₂, ha⟩ := exists_quadratic_of_deriv_deriv_eq_const hI hIc hf (Λ / (2 * q₀))
    fun x hx ↦ by
      have h0 := hpde' x hx y₀ hy₀
      rw [hg_const y₀ hy₀, hddg, mul_zero, add_zero] at h0; field_simp [hq₀]; linarith
  exact ⟨a₁, a₂, fun x hx ↦ by rw [ha x hx]; ring⟩

private lemma homothetical_ne_zero_vanish {Λ : ℝ} (hΛ : Λ ≠ 0) {I J : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hJ : IsOpen J) (hJne : J.Nonempty)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I)
    (hpde' : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f) x * g y + f x * deriv (deriv g) y = Λ / 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hfx₀ : f x₀ = 0) :
    ∃ q₀ ≠ (0 : ℝ), ∃ a₁ a₂ : ℝ, (∀ y ∈ J, g y = q₀) ∧
      (∀ x ∈ I, f x = Λ / (4 * q₀) * x ^ 2 + a₁ * x + a₂) := by
  have hddx₀ : deriv (deriv f) x₀ ≠ 0 := fun hz ↦ by
    have ⟨y₀, hy₀⟩ := hJne; have h0 := hpde' x₀ hx₀ y₀ hy₀
    rw [hz, hfx₀, zero_mul, zero_mul, zero_add] at h0; exact hΛ (by linarith)
  let q₀ : ℝ := (Λ / 2) / deriv (deriv f) x₀
  have hq₀ : q₀ ≠ 0 := div_ne_zero (div_ne_zero hΛ two_ne_zero) hddx₀
  have hg_const : ∀ y ∈ J, g y = q₀ := fun y hy ↦ by
    have h0 := hpde' x₀ hx₀ y hy; rw [hfx₀, zero_mul, add_zero] at h0
    exact (eq_div_iff_mul_eq hddx₀).mpr (by linarith)
  obtain ⟨a₁, a₂, ha⟩ := homothetical_solve_const hI hIc hJ hJne hf hq₀ hg_const hpde'
  exact ⟨q₀, hq₀, a₁, a₂, hg_const, ha⟩

/-- **Classification of harmonic homothetical surfaces (`Λ = 0`)**: on an open rectangle `I × J`,
a non-identically-zero product `z = f(x) g(y)` is harmonic iff either both `f` and `g` are affine
linear, or one factor is a nonzero trigonometric combination `a₁ cos(kx) + a₂ sin(kx)` and the
other is a nonzero hyperbolic combination `b₁ cosh(ky) + b₂ sinh(ky)` with `k ≠ 0`. -/
theorem prop1_homothetical_zero {I J : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hJ : IsOpen J) (hJc : J.OrdConnected)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hg : ContDiffOn ℝ 2 g J)
    (hfnz : ∃ x ∈ I, f x ≠ 0) (hgnz : ∃ y ∈ J, g y ≠ 0) :
    SatisfiesDirichletPDE 0 (rect I J) (fun p ↦ f (p 0) * g (p 1)) ↔
      ((∃ a₁ a₂ : ℝ, ∀ x ∈ I, f x = a₁ * x + a₂) ∧
        (∃ b₁ b₂ : ℝ, ∀ y ∈ J, g y = b₁ * y + b₂)) ∨
      (∃ k ≠ (0 : ℝ), ∃ a₁ a₂ b₁ b₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 ∧
        (((∀ x ∈ I, f x = a₁ * Real.cos (k * x) + a₂ * Real.sin (k * x)) ∧
          (∀ y ∈ J, g y = b₁ * Real.cosh (k * y) + b₂ * Real.sinh (k * y))) ∨
         ((∀ x ∈ I, f x = b₁ * Real.cosh (k * x) + b₂ * Real.sinh (k * x)) ∧
          (∀ y ∈ J, g y = a₁ * Real.cos (k * y) + a₂ * Real.sin (k * y))))) := by
  constructor
  · intro hpde
    rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI hJ)] at hpde
    obtain ⟨x₀, hx₀, hfx₀⟩ := hfnz; obtain ⟨y₀, hy₀, hgy₀⟩ := hgnz
    have hpde' : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f) x * g y + f x * deriv (deriv g) y = 0 :=
      fun x hx y hy ↦ by
        have hxy := hpde.2 x y (by simp [hx, hy])
        rwa [pdXX_homothetical hI hf hx, pdYY_homothetical hJ hg hy, zero_div] at hxy
    let m : ℝ := -deriv (deriv g) y₀ / g y₀
    have hf'' : ∀ x ∈ I, deriv (deriv f) x = m * f x := fun x hx ↦ by
      have h0 := hpde' x hx y₀ hy₀; simp only [m]; field_simp [hgy₀]; linarith
    have hg'' : ∀ y ∈ J, deriv (deriv g) y = -m * g y := fun y hy ↦ by
      have h0 := hpde' x₀ hx₀ y hy; rw [hf'' x₀ hx₀] at h0
      exact (mul_eq_zero.mp (by linarith : f x₀ * (m * g y + deriv (deriv g) y) = 0)).elim
        (fun h ↦ (hfx₀ h).elim) fun h ↦ by linarith
    rcases lt_trichotomy m 0 with hm_neg | hm0 | hm_pos
    · obtain ⟨k, hk, a₁, a₂, b₁, b₂, ha0, hb0, ha, hb⟩ := homothetical_trig_hyp_branch hI hIc hJ
        hJc hf hg hx₀ hy₀ hfx₀ hgy₀ hm_neg hf'' hg''
      exact Or.inr ⟨k, hk, a₁, a₂, b₁, b₂, ha0, hb0, Or.inl ⟨ha, hb⟩⟩
    · obtain ⟨a₁, a₂, ha⟩ := exists_quadratic_of_deriv_deriv_eq_const hI hIc hf 0
        fun x hx ↦ by simp [hf'' x hx, hm0]
      obtain ⟨b₁, b₂, hb⟩ := exists_quadratic_of_deriv_deriv_eq_const hJ hJc hg 0
        fun y hy ↦ by simp [hg'' y hy, hm0]
      exact Or.inl ⟨⟨a₁, a₂, fun x hx ↦ by simpa using ha x hx⟩,
        ⟨b₁, b₂, fun y hy ↦ by simpa using hb y hy⟩⟩
    · obtain ⟨k, hk, a₁, a₂, b₁, b₂, ha0, hb0, ha, hb⟩ := homothetical_trig_hyp_branch hJ hJc hI
        hIc hg hf hy₀ hx₀ hgy₀ hfx₀ (neg_neg_of_pos hm_pos) hg''
        fun x hx ↦ by rw [hf'' x hx]; ring
      exact Or.inr ⟨k, hk, a₁, a₂, b₁, b₂, ha0, hb0, Or.inr ⟨hb, ha⟩⟩
  · rintro (⟨⟨a₁, a₂, ha⟩, ⟨b₁, b₂, hb⟩⟩ | ⟨k, -, a₁, a₂, b₁, b₂, -, -, hcases⟩)
    · refine satisfiesDirichletPDE_homothetical_product hI hJ ha hb
        ((contDiff_const.mul contDiff_id).add contDiff_const)
        ((contDiff_const.mul contDiff_id).add contDiff_const) fun x _ y _ ↦ ?_
      rw [show deriv (deriv (fun t ↦ a₁ * t + a₂)) x = 0 by simp,
        show deriv (deriv (fun s ↦ b₁ * s + b₂)) y = 0 by simp]; ring
    · rcases hcases with ⟨hf_eq, hg_eq⟩ | ⟨hf_eq, hg_eq⟩
      · refine satisfiesDirichletPDE_homothetical_product hI hJ hf_eq hg_eq
          (contDiff_trig_lincomb k a₁ a₂) (contDiff_hyp_lincomb k b₁ b₂) fun x _ y _ ↦ ?_
        rw [deriv_deriv_trig_lincomb, deriv_deriv_hyp_lincomb]; ring
      · refine satisfiesDirichletPDE_homothetical_product hI hJ hf_eq hg_eq
          (contDiff_hyp_lincomb k b₁ b₂) (contDiff_trig_lincomb k a₁ a₂) fun x _ y _ ↦ ?_
        rw [deriv_deriv_hyp_lincomb, deriv_deriv_trig_lincomb]; ring

/-- **Classification of non-harmonic homothetical critical surfaces (`Λ ≠ 0`)**: on a nonempty
open rectangle `I × J`, `z = f(x) g(y)` satisfies `Δ φ = Λ / 2` iff one factor is a nonzero
constant and the other is a quadratic polynomial matching `Λ / 2`. -/
theorem prop1_homothetical_ne_zero {Λ : ℝ} (hΛ : Λ ≠ 0) {I J : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hIne : I.Nonempty)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hJne : J.Nonempty)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hg : ContDiffOn ℝ 2 g J) :
    SatisfiesDirichletPDE Λ (rect I J) (fun p ↦ f (p 0) * g (p 1)) ↔
      (∃ q₀ ≠ (0 : ℝ), ∃ a₁ a₂ : ℝ, (∀ y ∈ J, g y = q₀) ∧
        (∀ x ∈ I, f x = Λ / (4 * q₀) * x ^ 2 + a₁ * x + a₂)) ∨
      (∃ p₀ ≠ (0 : ℝ), ∃ b₁ b₂ : ℝ, (∀ x ∈ I, f x = p₀) ∧
        (∀ y ∈ J, g y = Λ / (4 * p₀) * y ^ 2 + b₁ * y + b₂)) := by
  constructor
  · intro hpde
    rw [satisfiesDirichletPDE_pt_iff (isOpen_rect hI hJ)] at hpde
    have hpde' : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f) x * g y + f x * deriv (deriv g) y = Λ / 2 :=
      fun x hx y hy ↦ by
        have hxy := hpde.2 x y (by simp [hx, hy])
        rwa [pdXX_homothetical hI hf hx, pdYY_homothetical hJ hg hy] at hxy
    have hpde_sym :
        ∀ y ∈ J, ∀ x ∈ I, deriv (deriv g) y * f x + g y * deriv (deriv f) x = Λ / 2 :=
      fun y hy x hx ↦ by linarith [hpde' x hx y hy]
    by_cases hfz : ∃ x₀ ∈ I, f x₀ = 0
    · obtain ⟨x₀, hx₀, hfx₀⟩ := hfz
      exact Or.inl (homothetical_ne_zero_vanish hΛ hI hIc hJ hJne hf hpde' hx₀ hfx₀)
    · by_cases hgz : ∃ y₀ ∈ J, g y₀ = 0
      · obtain ⟨y₀, hy₀, hgy₀⟩ := hgz
        exact Or.inr (homothetical_ne_zero_vanish hΛ hJ hJc hI hIne hg hpde_sym hy₀ hgy₀)
      · have hfnz : ∀ x ∈ I, f x ≠ 0 := fun x hx hfx ↦ hfz ⟨x, hx, hfx⟩
        have hgnz : ∀ y ∈ J, g y ≠ 0 := fun y hy hgy ↦ hgz ⟨y, hy, hgy⟩
        have hsep : ∀ x ∈ I, ∀ y ∈ J, deriv (deriv f) x / f x + deriv (deriv g) y / g y =
            (Λ / 2) * (f x)⁻¹ * (g y)⁻¹ := fun x hx y hy ↦ by
          have h0 := hpde' x hx y hy; have hfx := hfnz x hx; have hgy := hgnz y hy
          field_simp; linarith
        have hrect_diff : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y₁ ∈ J, ∀ y₂ ∈ J,
            ((f x₁)⁻¹ - (f x₂)⁻¹) * ((g y₁)⁻¹ - (g y₂)⁻¹) = 0 := by
          intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
          have e11 := hsep x₁ hx₁ y₁ hy₁; have e12 := hsep x₁ hx₁ y₂ hy₂
          have e21 := hsep x₂ hx₂ y₁ hy₁; have e22 := hsep x₂ hx₂ y₂ hy₂
          exact (mul_eq_zero.mp (show Λ * (((f x₁)⁻¹ - (f x₂)⁻¹) * ((g y₁)⁻¹ - (g y₂)⁻¹)) = 0 by
            linear_combination -2 * e11 + 2 * e12 + 2 * e21 - 2 * e22)).resolve_left hΛ
        by_cases hvar_f : ∃ x₁ ∈ I, ∃ x₂ ∈ I, (f x₁)⁻¹ - (f x₂)⁻¹ ≠ 0
        · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hvar_f
          have ⟨y₀, hy₀⟩ := hJne; let q₀ : ℝ := g y₀
          have hg_const : ∀ y ∈ J, g y = q₀ := fun y hy ↦ inv_injective (sub_eq_zero.mp
            ((mul_eq_zero.mp (hrect_diff x₁ hx₁ x₂ hx₂ y hy y₀ hy₀)).resolve_left hne))
          obtain ⟨a₁, a₂, ha⟩ := homothetical_solve_const hI hIc hJ hJne hf (hgnz y₀ hy₀) hg_const
            hpde'
          exact Or.inl ⟨q₀, hgnz y₀ hy₀, a₁, a₂, hg_const, ha⟩
        · have ⟨x₀, hx₀⟩ := hIne; let p₀ : ℝ := f x₀
          have hf_const : ∀ x ∈ I, f x = p₀ := fun x hx ↦
            inv_injective (sub_eq_zero.mp (by_contra fun hne ↦ hvar_f ⟨x, hx, x₀, hx₀, hne⟩))
          obtain ⟨b₁, b₂, hb⟩ := homothetical_solve_const hJ hJc hI hIne hg (hfnz x₀ hx₀) hf_const
            hpde_sym
          exact Or.inr ⟨p₀, hfnz x₀ hx₀, b₁, b₂, hf_const, hb⟩
  · rintro (⟨q₀, hq₀, a₁, a₂, hg_eq, hf_eq⟩ | ⟨p₀, hp₀, b₁, b₂, hf_eq, hg_eq⟩)
    · refine satisfiesDirichletPDE_homothetical_product hI hJ hf_eq hg_eq
        (contDiff_quad (Λ / (4 * q₀)) a₁ a₂) contDiff_const fun x _ y _ ↦ ?_
      rw [deriv_deriv_quad (Λ / (4 * q₀)) a₁ a₂ x, show deriv (deriv (fun _ : ℝ ↦ q₀)) y = 0 by
        simp]; field_simp [hq₀]; ring
    · refine satisfiesDirichletPDE_homothetical_product hI hJ hf_eq hg_eq contDiff_const
        (contDiff_quad (Λ / (4 * p₀)) b₁ b₂) fun x _ y _ ↦ ?_
      rw [deriv_deriv_quad (Λ / (4 * p₀)) b₁ b₂ y, show deriv (deriv (fun _ : ℝ ↦ p₀)) x = 0 by
        simp]; field_simp [hp₀]; ring

end HomotheticalSurfaces

/-! ### Part 4: Classification of rotational surfaces -/

section RotationalSurfaces

private lemma continuousAt_rad_zero {x₀ y₀ : ℝ} {R : Set ℝ} (hR : IsOpen R) (hR0 : (0 : ℝ) ∈ R)
    {ρ : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 2 (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) (rotDomain x₀ y₀ R)) :
    ContinuousAt (fun t : ℝ ↦ ρ (t ^ 2)) 0 := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)
  have hline : Continuous (fun t : ℝ ↦ pt (x₀ + t) y₀) := by
    rw [show (fun t : ℝ ↦ pt (x₀ + t) y₀) = fun t ↦ pt x₀ y₀ + t • EuclideanSpace.single 0 (1 : ℝ)
      by ext t i; fin_cases i <;> simp]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hφ_cont : ContinuousAt φ ((fun t : ℝ ↦ pt (x₀ + t) y₀) 0) := by
    simpa using hcd.continuousOn.continuousAt
      ((isOpen_rotDomain x₀ y₀ hR).mem_nhds (by simpa using hR0))
  exact (ContinuousAt.comp (f := fun t : ℝ ↦ pt (x₀ + t) y₀) hφ_cont
    hline.continuousAt).congr (Eventually.of_forall fun t ↦ by simp [φ])

/-- Any rotational profile agreeing on `R ⊆ (0, ∞)` with `c₁ log r + (Λ / 8) r + c₂` defines a
`C^∞` graph on `rotDomain x₀ y₀ R`. -/
theorem contDiffOn_rotational_of_eq {Λ x₀ y₀ c₁ c₂ : ℝ} {R : Set ℝ}
    (hRpos : R ⊆ Set.Ioi 0) {ρ : ℝ → ℝ}
    (hρ : ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2))
      (rotDomain x₀ y₀ R) := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2
  have hq : ContDiff ℝ ∞ q :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
  have hlog : ContDiffOn ℝ ∞ (fun p ↦ Real.log (q p)) (rotDomain x₀ y₀ R) :=
    Real.contDiffOn_log.comp hq.contDiffOn fun p hp ↦
      (hRpos ((mem_rotDomain_iff x₀ y₀ R p).mp hp)).ne'
  exact (((contDiffOn_const.mul hlog).add (contDiffOn_const.mul hq.contDiffOn)).add
    contDiffOn_const).congr fun p hp ↦ hρ (q p) ((mem_rotDomain_iff x₀ y₀ R p).mp hp)

/-- Any rotational profile agreeing on open `R ⊆ (0, ∞)` with `c₁ log r + (Λ / 8) r + c₂`
satisfies `Δ φ = Λ / 2` on `rotDomain x₀ y₀ R`. -/
theorem satisfiesDirichletPDE_rotational_of_eq {Λ x₀ y₀ c₁ c₂ : ℝ} {R : Set ℝ}
    (hR : IsOpen R) (hRpos : R ⊆ Set.Ioi 0) {ρ : ℝ → ℝ}
    (hρ : ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂) :
    SatisfiesDirichletPDE Λ (rotDomain x₀ y₀ R)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) := by
  let σ : ℝ → ℝ := fun r ↦ c₁ * Real.log r + (Λ / 8) * r + c₂
  have hσcd : ContDiffOn ℝ 2 σ R :=
    ((contDiffOn_const.mul (Real.contDiffOn_log.mono fun r hr ↦ (hRpos hr).ne')).add
      (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const
  have hψcd := contDiffOn_rotational_of_eq (Λ := Λ) (x₀ := x₀) (y₀ := y₀) (c₁ := c₁)
    (c₂ := c₂) hRpos (ρ := σ) fun _ _ ↦ rfl
  refine satisfiesDirichletPDE_congr (ψ := fun p ↦ σ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2))
    (isOpen_rotDomain x₀ y₀ hR) (fun p hp ↦ hρ _ hp) ?_
  rw [satisfiesDirichletPDE_pt_iff (isOpen_rotDomain x₀ y₀ hR)]
  refine ⟨hψcd.of_le (by simp), fun x y hxy ↦ ?_⟩
  have hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ∈ R := by simpa using hxy
  rw [pdXX_rotational hR hσcd hr, pdYY_rotational hR hσcd hr]
  let r : ℝ := (x - x₀) ^ 2 + (y - y₀) ^ 2; have hrpos : (0 : ℝ) < r := hRpos hr
  have hσ' : deriv σ =ᶠ[𝓝 r] fun t ↦ c₁ * t⁻¹ + Λ / 8 := by
    filter_upwards [isOpen_Ioi.mem_nhds hrpos] with t ht
    exact (((Real.hasDerivAt_log ht.ne').const_mul c₁).add
      ((hasDerivAt_id t).const_mul (Λ / 8))).add_const c₂ |>.deriv.trans (by ring)
  have hσ''r : deriv (deriv σ) r = -c₁ / r ^ 2 := by
    rw [hσ'.deriv_eq]
    exact (((hasDerivAt_inv hrpos.ne').const_mul c₁).add_const (Λ / 8)).deriv.trans (by ring)
  change 2 * deriv σ r + 4 * (x - x₀) ^ 2 * deriv (deriv σ) r +
      (2 * deriv σ r + 4 * (y - y₀) ^ 2 * deriv (deriv σ) r) = Λ / 2
  rw [hσ'.eq_of_nhds, hσ''r]
  have hsum : (x - x₀) ^ 2 + (y - y₀) ^ 2 = r := rfl
  field_simp [hrpos.ne']; nlinarith [hsum]

/-- **Classification of rotational critical surfaces (general axis)**: for a nonempty open
interval `R ⊆ (0, ∞)`, a radial graph `z = ρ((x - x₀)² + (y - y₀)²)` satisfies `Δ φ = Λ / 2`
iff `ρ(r) = c₁ log r + (Λ / 8) r + c₂` on `R`. -/
theorem prop1_rotational_axis {Λ x₀ y₀ : ℝ} {R : Set ℝ}
    (hR : IsOpen R) (hRc : R.OrdConnected) (hRne : R.Nonempty) (hRpos : R ⊆ Set.Ioi 0)
    {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ 2 ρ R) :
    SatisfiesDirichletPDE Λ (rotDomain x₀ y₀ R)
        (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) ↔
      ∃ c₁ c₂ : ℝ, ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂ := by
  constructor
  · intro hpde
    rw [satisfiesDirichletPDE_pt_iff (isOpen_rotDomain x₀ y₀ hR)] at hpde
    have hode : ∀ r ∈ R, 4 * deriv ρ r + 4 * r * deriv (deriv ρ) r = Λ / 2 := fun r hr ↦ by
      have hrpos : 0 ≤ r := (hRpos hr).le; let x : ℝ := x₀ + √r
      have hrad : (x - x₀) ^ 2 + (y₀ - y₀) ^ 2 = r := by simp [x, Real.sq_sqrt hrpos]
      have hmem : (x - x₀) ^ 2 + (y₀ - y₀) ^ 2 ∈ R := hrad.symm ▸ hr
      have hxy := hpde.2 x y₀ (by simpa [mem_rotDomain_iff] using hmem)
      rw [pdXX_rotational hR hρ hmem, pdYY_rotational hR hρ hmem, hrad] at hxy
      rw [show (x - x₀) ^ 2 = r by simp [x, Real.sq_sqrt hrpos],
        show (y₀ - y₀) ^ 2 = 0 by simp] at hxy
      linarith
    exact exists_log_linear_of_rot_ode hR hRc hRne hRpos hρ hode
  · rintro ⟨c₁, c₂, hρ_eq⟩
    exact satisfiesDirichletPDE_rotational_of_eq hR hRpos hρ_eq

/-- **Classification of rotational critical surfaces about the `z`-axis**: specialization of
`prop1_rotational_axis` to `(x₀, y₀) = (0, 0)`. -/
theorem prop1_rotational {Λ : ℝ} {R : Set ℝ}
    (hR : IsOpen R) (hRc : R.OrdConnected) (hRne : R.Nonempty) (hRpos : R ⊆ Set.Ioi 0)
    {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ 2 ρ R) :
    SatisfiesDirichletPDE Λ (rotDomain 0 0 R) (fun p ↦ ρ (p 0 ^ 2 + p 1 ^ 2)) ↔
      ∃ c₁ c₂ : ℝ, ∀ r ∈ R, ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂ := by
  simpa only [sub_zero] using prop1_rotational_axis (x₀ := 0) (y₀ := 0) hR hRc hRne hRpos hρ

/-- **Elimination of the logarithmic singularity at the axis**: if a radial profile
`ρ(r) = c₁ log r + (Λ / 8) r + c₂` (for `r ∈ R ∩ (0, ∞)`) extends to a `C²` graph on a
neighborhood of the axis point `(x₀, y₀)` (`0 ∈ R`), then `c₁ = 0`. -/
theorem prop1_rotational_origin_smooth {Λ x₀ y₀ c₁ c₂ : ℝ} {R : Set ℝ}
    (hR : IsOpen R) (hR0 : (0 : ℝ) ∈ R) {ρ : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 2 (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) (rotDomain x₀ y₀ R))
    (hlog : ∀ r ∈ R, 0 < r → ρ r = c₁ * Real.log r + (Λ / 8) * r + c₂) : c₁ = 0 := by
  by_contra hc₁
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hR 0 hR0
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_rad_zero hR hR0 hcd) 1 zero_lt_one
  let ε : ℝ := min δ₁ (δ₂ ^ 2); have hε : 0 < ε := lt_min hδ₁ (sq_pos_of_pos hδ₂)
  let M : ℝ := |ρ 0| + 1 + |Λ / 8| * ε + |c₂|
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-Real.log ε) (M / |c₁|))
  let K : ℝ := (N : ℝ) + 1; have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK_M : M / |c₁| < K :=
    (le_max_right (-Real.log ε) (M / |c₁|)).trans_lt (hN.trans (lt_add_one (N : ℝ)))
  let r : ℝ := Real.exp (-K); have hr_pos : 0 < r := Real.exp_pos (-K)
  have hr_lt_ε : r < ε := by
    rw [← Real.exp_log hε]; exact Real.exp_lt_exp.mpr (by
      linarith [(le_max_left (-Real.log ε) (M / |c₁|)).trans_lt (hN.trans (lt_add_one (N : ℝ)))])
  have hr_mem : r ∈ R := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt_ε.trans_le (min_le_left _ _))
  have hρr : ρ r = c₁ * (-K) + (Λ / 8) * r + c₂ := by rw [hlog r hr_mem hr_pos, Real.log_exp]
  have hbound : |ρ r| ≤ |ρ 0| + 1 := by
    have ht_lt : √r < δ₂ := by
      have hsq : √r ^ 2 < δ₂ ^ 2 := by
        rw [Real.sq_sqrt hr_pos.le]; exact hr_lt_ε.trans_le (min_le_right _ _)
      nlinarith [Real.sqrt_nonneg r, hδ₂]
    have hclose := hball₂ (x := √r)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg r)]; exact ht_lt)
    rw [Real.sq_sqrt hr_pos.le, zero_pow two_ne_zero, Real.dist_eq] at hclose
    linarith [abs_sub_abs_le_abs_sub (ρ r) (ρ 0)]
  have hK_bound : |c₁| * K ≤ M := by
    have h1 : |Λ / 8| * |r| ≤ |Λ / 8| * ε := by
      rw [abs_of_pos hr_pos]; exact mul_le_mul_of_nonneg_left hr_lt_ε.le (abs_nonneg _)
    calc |c₁| * K = |c₁ * (-K)| := by rw [abs_mul, abs_neg, abs_of_pos hK_pos]
      _ = |ρ r - ((Λ / 8) * r + c₂)| := by
        rw [show c₁ * (-K) = ρ r - ((Λ / 8) * r + c₂) by linarith]
      _ ≤ |ρ r| + (|Λ / 8| * |r| + |c₂|) := by
        linarith [abs_sub (ρ r) ((Λ / 8) * r + c₂), abs_add_le ((Λ / 8) * r) c₂, abs_mul (Λ / 8) r]
      _ ≤ M := by linarith
  exact absurd ((div_lt_iff₀' (abs_pos.mpr hc₁)).mp hK_M) (not_lt.mpr hK_bound)

/-- If a rotational graph `z = ρ((x - x₀)² + (y - y₀)²)` satisfies `Δ φ = Λ / 2` on an open
disk-type domain `rotDomain x₀ y₀ R` containing `(x₀, y₀)` (`0 ∈ R`), then `ρ` is affine linear on
`R ∩ [0, ∞)` with slope `Λ / 8`. -/
theorem prop1_rotational_origin_pde {Λ x₀ y₀ : ℝ} {R : Set ℝ}
    (hR : IsOpen R) (hRc : R.OrdConnected) (hR0 : (0 : ℝ) ∈ R) {ρ : ℝ → ℝ}
    (hpde : SatisfiesDirichletPDE Λ (rotDomain x₀ y₀ R)
      (fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2))) :
    ∃ c₂ : ℝ, ∀ r ∈ R, 0 ≤ r → ρ r = (Λ / 8) * r + c₂ := by
  let R' : Set ℝ := R ∩ Set.Ioi 0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hR 0 hR0
  have hR'ne : R'.Nonempty := ⟨δ / 2, hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith), half_pos hδ⟩
  have hR'pos : R' ⊆ Set.Ioi 0 := inter_subset_right
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ ρ ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)
  rw [satisfiesDirichletPDE_iff] at hpde
  have hρ' : ContDiffOn ℝ 2 ρ R' := by
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ pt x₀ y₀ + √r • EuclideanSpace.single 0 1
    have hu_cd : ContDiffOn ℝ 2 u R' :=
      contDiffOn_const.add ((contDiffOn_id.sqrt fun r hr ↦ (hR'pos hr).ne').smul contDiffOn_const)
    exact (hpde.1.comp hu_cd fun r hr ↦ by
      simp [rotDomain, u, Real.sq_sqrt (hR'pos hr).le, hr.1]).congr
      fun r hr ↦ by simp [u, Real.sq_sqrt (hR'pos hr).le]
  have hpde' : SatisfiesDirichletPDE Λ (rotDomain x₀ y₀ R') φ := by
    rw [satisfiesDirichletPDE_iff]; exact ⟨hpde.1.mono fun _ hp ↦ hp.1, fun p hp ↦ hpde.2 p hp.1⟩
  obtain ⟨c₁, c₂, hc⟩ := (prop1_rotational_axis (hR.inter isOpen_Ioi)
    (hRc.inter ordConnected_Ioi) hR'ne hR'pos hρ').mp hpde'
  have hc₁ : c₁ = 0 := prop1_rotational_origin_smooth hR hR0 hpde.1 fun r hr hpos ↦ hc r ⟨hr, hpos⟩
  refine ⟨c₂, fun r hr hr0 ↦ ?_⟩
  rcases hr0.lt_or_eq with hpos | rfl
  · simpa [hc₁] using hc r ⟨hr, hpos⟩
  · have htend1 : Tendsto (fun t : ℝ ↦ ρ (t ^ 2)) (𝓝[>] 0) (𝓝 (ρ 0)) := by
      simpa only [zero_pow two_ne_zero] using
        (continuousAt_rad_zero hR hR0 hpde.1).tendsto.mono_left nhdsWithin_le_nhds
    have hlin : Tendsto (fun t : ℝ ↦ (Λ / 8) * t ^ 2 + c₂) (𝓝 0) (𝓝 ((Λ / 8) * 0 ^ 2 + c₂)) :=
      ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).continuousAt.tendsto
    rw [zero_pow two_ne_zero] at hlin
    have htend2 : Tendsto (fun t : ℝ ↦ ρ (t ^ 2)) (𝓝[>] 0) (𝓝 ((Λ / 8) * 0 + c₂)) := by
      refine (hlin.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h, nhdsWithin_le_nhds
        ((continuous_id.pow 2).continuousAt.preimage_mem_nhds
          (hR.mem_nhds (by simpa using hR0)))] with t hp hR'
      rw [hc (t ^ 2) ⟨hR', sq_pos_of_pos hp⟩, hc₁, zero_mul, zero_add]
    simpa using tendsto_nhds_unique htend1 htend2

end RotationalSurfaces

/-! ### Part 5: Remark 1.3 and complex-variable representations -/

section RemarksAndComplex

/-- Setting `m = 0` and `b₁ = 0` in the translation family yields a cylindrical surface of the
homothetical `Λ ≠ 0` form (with constant factor `q₀ = 1`). -/
theorem rem1_cylindrical (Λ a₁ a₂ b₂ : ℝ) :
    ∃ q₀ ≠ (0 : ℝ), ∃ a₁' a₂' : ℝ,
      ∀ p : EuclideanSpace ℝ (Fin 2),
        ((Λ + 2 * 0) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-0 / 2 * p 1 ^ 2 + 0 * p 1 + b₂) =
          (Λ / (4 * q₀) * p 0 ^ 2 + a₁' * p 0 + a₂') * q₀ :=
  ⟨1, one_ne_zero, a₁, a₂ + b₂, fun _ ↦ by ring⟩

/-- Setting `m = -Λ / 4` and `a₁ = b₁ = 0` in the translation family yields the `c₁ = 0`
rotational paraboloid. -/
theorem rem1_rotational_special (Λ a₂ b₂ : ℝ) :
    ∃ c₂ : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      ((Λ + 2 * (-Λ / 4)) / 4 * p 0 ^ 2 + 0 * p 0 + a₂) +
          (-(-Λ / 4) / 2 * p 1 ^ 2 + 0 * p 1 + b₂) =
        0 * Real.log (p 0 ^ 2 + p 1 ^ 2) + (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂ :=
  ⟨a₂ + b₂, fun _ ↦ by simp only [zero_mul]; ring⟩

/-- Every translation surface in the classification family is an entire `C^∞` solution of
`Δ φ = Λ / 2` on `ℝ²`. -/
theorem rem1_entire_sol2 (Λ m a₁ a₂ b₁ b₂ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∧
      SatisfiesDirichletPDE Λ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) := by
  have hrect : rect (Set.univ : Set ℝ) Set.univ = Set.univ := by ext p; simp
  refine ⟨?_, ?_⟩
  · rw [← contDiffOn_univ, ← hrect]
    exact contDiffOn_translation_of_eq (I := Set.univ) (J := Set.univ) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  · rw [← hrect]
    exact satisfiesDirichletPDE_translation_of_eq isOpen_univ isOpen_univ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)

/-- Every trig-hyperbolic homothetical surface is an entire `C^∞` harmonic graph on `ℝ²`. -/
theorem rem1_entire_sol31 (k a₁ a₂ b₁ b₂ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (a₁ * Real.cos (k * p 0) + a₂ * Real.sin (k * p 0)) *
        (b₁ * Real.cosh (k * p 1) + b₂ * Real.sinh (k * p 1))) ∧
      SatisfiesDirichletPDE 0 Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (a₁ * Real.cos (k * p 0) + a₂ * Real.sin (k * p 0)) *
          (b₁ * Real.cosh (k * p 1) + b₂ * Real.sinh (k * p 1))) := by
  refine ⟨((contDiff_trig_lincomb k a₁ a₂).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      ((contDiff_hyp_lincomb k b₁ b₂).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff), ?_⟩
  rw [← show rect (Set.univ : Set ℝ) Set.univ = Set.univ by ext p; simp]
  refine satisfiesDirichletPDE_homothetical_product isOpen_univ isOpen_univ
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (contDiff_trig_lincomb k a₁ a₂)
    (contDiff_hyp_lincomb k b₁ b₂) fun x _ y _ ↦ ?_
  rw [deriv_deriv_trig_lincomb, deriv_deriv_hyp_lincomb]; ring

/-- Every cylindrical quadratic homothetical surface (`q₀ ≠ 0`) is an entire `C^∞` solution of
`Δ φ = Λ / 2` on `ℝ²`. -/
theorem rem1_entire_sol32 (Λ q₀ a₁ a₂ : ℝ) (hq₀ : q₀ ≠ 0) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Λ / (4 * q₀) * p 0 ^ 2 + a₁ * p 0 + a₂) * q₀) ∧
      SatisfiesDirichletPDE Λ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (Λ / (4 * q₀) * p 0 ^ 2 + a₁ * p 0 + a₂) * q₀) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (Λ / (4 * q₀) * p 0 ^ 2 + a₁ * p 0 + a₂) * q₀) =
    fun p : EuclideanSpace ℝ (Fin 2) ↦ ((Λ + 2 * 0) / 4 * p 0 ^ 2 + (a₁ * q₀) * p 0 +
      (a₂ * q₀)) + (-0 / 2 * p 1 ^ 2 + 0 * p 1 + 0) from funext fun p ↦ by field_simp [hq₀]; ring]
  exact rem1_entire_sol2 Λ 0 (a₁ * q₀) (a₂ * q₀) 0 0

/-- Every rotational surface with `c₁ = 0` is an entire `C^∞` solution of `Δ φ = Λ / 2` on
`ℝ²`. -/
theorem rem1_entire_sol4_zero (Λ c₂ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂) ∧
      SatisfiesDirichletPDE Λ Set.univ
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂) =
    fun p : EuclideanSpace ℝ (Fin 2) ↦ ((Λ + 2 * (-Λ / 4)) / 4 * p 0 ^ 2 + 0 * p 0 + c₂) +
      (-(-Λ / 4) / 2 * p 1 ^ 2 + 0 * p 1 + 0) from funext fun p ↦ by ring]
  exact rem1_entire_sol2 Λ (-Λ / 4) 0 c₂ 0 0

/-- The Wulff shape `z = x² + y²` is the `c₁ = 0, c₂ = 0` rotational critical surface with
multiplier `Λ = 8`. -/
theorem rem1_wulff_shape :
    (∀ p : EuclideanSpace ℝ (Fin 2),
      p 0 ^ 2 + p 1 ^ 2 = 0 * Real.log (p 0 ^ 2 + p 1 ^ 2) + ((8 : ℝ) / 8) * (p 0 ^ 2 + p 1 ^ 2) +
        0) ∧
      ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 + p 1 ^ 2) ∧
      SatisfiesDirichletPDE 8 Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 + p 1 ^ 2) := by
  have h8 := rem1_entire_sol4_zero 8 0
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 + p 1 ^ 2) =
    fun p : EuclideanSpace ℝ (Fin 2) ↦ ((8 : ℝ) / 8) * (p 0 ^ 2 + p 1 ^ 2) + 0 from
      funext fun p ↦ by ring]
  exact ⟨fun p ↦ by ring, h8.1, h8.2⟩

/-- Every logarithmic rotational surface is `C^∞` and satisfies `Δ φ = Λ / 2` on
`ℝ² \ {(0, 0)}`. -/
theorem rem1_domain_sol4_ne_zero (Λ c₁ c₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      c₁ * Real.log (p 0 ^ 2 + p 1 ^ 2) + (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂)
      ({pt (0 : ℝ) 0}ᶜ) ∧
      SatisfiesDirichletPDE Λ ({pt (0 : ℝ) 0}ᶜ) (fun p : EuclideanSpace ℝ (Fin 2) ↦
        c₁ * Real.log (p 0 ^ 2 + p 1 ^ 2) + (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂) := by
  have hdom : rotDomain 0 0 (Set.Ioi 0) = ({pt (0 : ℝ) 0}ᶜ) := by
    ext p; simp only [mem_rotDomain_iff, sub_zero, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun hpos hp ↦ by rw [hp, pt_zero, pt_one] at hpos; norm_num at hpos, fun hne ↦ ?_⟩
    by_contra hle
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact hne (by ext i; fin_cases i <;> simp [hp0, hp1])
  rw [← hdom]; refine ⟨?_, ?_⟩
  · simpa only [sub_zero] using contDiffOn_rotational_of_eq (Λ := Λ) (x₀ := 0) (y₀ := 0)
      (c₁ := c₁) (c₂ := c₂) (R := Set.Ioi 0) subset_rfl fun _ _ ↦ rfl
  · simpa only [sub_zero] using satisfiesDirichletPDE_rotational_of_eq (Λ := Λ) (x₀ := 0)
      (y₀ := 0) (c₁ := c₁) (c₂ := c₂) isOpen_Ioi subset_rfl fun _ _ ↦ rfl

/-- Global domains of the families of Proposition 1.2 (Remark 1.3 (4)): entire `C^∞` on `ℝ²`
except the logarithmic rotational family, which is `C^∞` on `ℝ² \ {(0, 0)}`. -/
theorem rem1_entire_domains (Λ m a₁ a₂ b₁ b₂ k q₀ c₁ c₂ : ℝ) (hq₀ : q₀ ≠ 0) :
    (ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∧
      SatisfiesDirichletPDE Λ Set.univ (fun p ↦
        ((Λ + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂))) ∧
    (ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (a₁ * Real.cos (k * p 0) + a₂ * Real.sin (k * p 0)) *
          (b₁ * Real.cosh (k * p 1) + b₂ * Real.sinh (k * p 1))) ∧
      SatisfiesDirichletPDE 0 Set.univ (fun p ↦
        (a₁ * Real.cos (k * p 0) + a₂ * Real.sin (k * p 0)) *
          (b₁ * Real.cosh (k * p 1) + b₂ * Real.sinh (k * p 1)))) ∧
    (ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (Λ / (4 * q₀) * p 0 ^ 2 + a₁ * p 0 + a₂) * q₀)
      ∧ SatisfiesDirichletPDE Λ Set.univ (fun p ↦ (Λ / (4 * q₀) * p 0 ^ 2 + a₁ * p 0 + a₂) * q₀)) ∧
    (ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂) ∧
      SatisfiesDirichletPDE Λ Set.univ (fun p ↦ (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂)) ∧
    (ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        c₁ * Real.log (p 0 ^ 2 + p 1 ^ 2) + (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂)
        ({pt (0 : ℝ) 0}ᶜ) ∧
      SatisfiesDirichletPDE Λ ({pt (0 : ℝ) 0}ᶜ) (fun p ↦
        c₁ * Real.log (p 0 ^ 2 + p 1 ^ 2) + (Λ / 8) * (p 0 ^ 2 + p 1 ^ 2) + c₂)) :=
  ⟨rem1_entire_sol2 Λ m a₁ a₂ b₁ b₂, rem1_entire_sol31 k a₁ a₂ b₁ b₂, rem1_entire_sol32 Λ q₀ a₁ a₂
    hq₀, rem1_entire_sol4_zero Λ c₂, rem1_domain_sol4_ne_zero Λ c₁ c₂⟩

/-- **Complex representation of `Λ = 0` translation surfaces**: for `w = x + i y`,
`Re ((m / 2) w² + α w + β)` agrees with a `Λ = 0` translation surface, and conversely every
`Λ = 0` translation surface has this complex form. -/
theorem complex_translation_repr (m : ℝ) :
    (∀ α β : ℂ, ∃ a₁ a₂ b₁ b₂ : ℝ,
      (∀ p : EuclideanSpace ℝ (Fin 2),
        ((m / 2 : ℂ) * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) ^ 2 +
            α * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) + β).re =
          ((0 + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂)) ∧
      SatisfiesDirichletPDE 0 Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((m / 2 : ℂ) * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) ^ 2 +
          α * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) + β).re)) ∧
    (∀ a₁ a₂ b₁ b₂ : ℝ, ∃ α β : ℂ,
      ∀ p : EuclideanSpace ℝ (Fin 2),
        ((0 + 2 * m) / 4 * p 0 ^ 2 + a₁ * p 0 + a₂) + (-m / 2 * p 1 ^ 2 + b₁ * p 1 + b₂) =
          ((m / 2 : ℂ) * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) ^ 2 +
            α * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) + β).re) := by
  have hre : ∀ (α β : ℂ) (x y : ℝ),
      ((m / 2 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 +
          α * ((x : ℂ) + Complex.I * (y : ℂ)) + β).re =
        ((0 + 2 * m) / 4 * x ^ 2 + α.re * x + β.re) + (-m / 2 * y ^ 2 + (-α.im) * y + 0) :=
    fun α β x y ↦ by
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; norm_num; ring
  constructor
  · intro α β; refine ⟨α.re, β.re, -α.im, 0, fun p ↦ hre α β (p 0) (p 1), ?_⟩
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ ((m / 2 : ℂ) * ((p 0 : ℂ) + Complex.I *
        (p 1 : ℂ)) ^ 2 + α * ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) + β).re) =
      fun p ↦ ((0 + 2 * m) / 4 * p 0 ^ 2 + α.re * p 0 + β.re) +
        (-m / 2 * p 1 ^ 2 + (-α.im) * p 1 + 0) from funext fun p ↦ hre α β (p 0) (p 1)]
    exact (rem1_entire_sol2 0 m α.re β.re (-α.im) 0).2
  · intro a₁ a₂ b₁ b₂; refine ⟨⟨a₁, -b₁⟩, ⟨a₂ + b₂, 0⟩, fun p ↦ ?_⟩
    rw [hre ⟨a₁, -b₁⟩ ⟨a₂ + b₂, 0⟩ (p 0) (p 1)]; simp only; ring

/-- **Complex representation of `Λ = 0` homothetical surfaces**: for `w = x + i y` and `k : ℝ`,
`α cos(kw) + conj(α) cos(k conj(w)) + β sin(kw) + conj(β) sin(k conj(w))` is real-valued, equals
a linear combination of `cos(kx)cosh(ky)`, `sin(kx)sinh(ky)`, `sin(kx)cosh(ky)`, and
`cos(kx)sinh(ky)`, is harmonic on `ℝ²`, and covers every trig-hyperbolic homothetical solution. -/
theorem complex_homothetical_repr :
    (∀ (k : ℝ) (α β : ℂ),
      (∀ p : EuclideanSpace ℝ (Fin 2),
        let w : ℂ := (p 0 : ℂ) + Complex.I * (p 1 : ℂ)
        let Φ := α * Complex.cos (k * w) + star α * Complex.cos (k * star w) +
          β * Complex.sin (k * w) + star β * Complex.sin (k * star w)
        Φ.im = 0 ∧
        Φ.re = (2 * α.re) * (Real.cos (k * p 0) * Real.cosh (k * p 1)) +
          (2 * α.im) * (Real.sin (k * p 0) * Real.sinh (k * p 1)) +
          (2 * β.re) * (Real.sin (k * p 0) * Real.cosh (k * p 1)) +
          (-2 * β.im) * (Real.cos (k * p 0) * Real.sinh (k * p 1))) ∧
      SatisfiesDirichletPDE 0 Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        let w : ℂ := (p 0 : ℂ) + Complex.I * (p 1 : ℂ)
        (α * Complex.cos (k * w) + star α * Complex.cos (k * star w) +
          β * Complex.sin (k * w) + star β * Complex.sin (k * star w)).re)) ∧
    (∀ k a₁ a₂ b₁ b₂ : ℝ, ∃ α β : ℂ, ∀ p : EuclideanSpace ℝ (Fin 2),
      let w : ℂ := (p 0 : ℂ) + Complex.I * (p 1 : ℂ)
      (a₁ * Real.cos (k * p 0) + a₂ * Real.sin (k * p 0)) *
          (b₁ * Real.cosh (k * p 1) + b₂ * Real.sinh (k * p 1)) =
        (α * Complex.cos (k * w) + star α * Complex.cos (k * star w) +
          β * Complex.sin (k * w) + star β * Complex.sin (k * star w)).re) := by
  have hid : ∀ (k : ℝ) (α β : ℂ) (x y : ℝ),
      let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
      let Φ := α * Complex.cos (k * w) + star α * Complex.cos (k * star w) +
        β * Complex.sin (k * w) + star β * Complex.sin (k * star w)
      Φ.im = 0 ∧
      Φ.re = (2 * α.re) * (Real.cos (k * x) * Real.cosh (k * y)) +
        (2 * α.im) * (Real.sin (k * x) * Real.sinh (k * y)) +
        (2 * β.re) * (Real.sin (k * x) * Real.cosh (k * y)) +
        (-2 * β.im) * (Real.cos (k * x) * Real.sinh (k * y)) := fun k α β x y ↦ by
    dsimp only; let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    have hkw : (k : ℂ) * w = ((k * x : ℝ) : ℂ) + ((k * y : ℝ) : ℂ) * Complex.I := by
      simp only [w, Complex.ofReal_mul]; ring
    have hkwc : (k : ℂ) * star w = star ((k : ℂ) * w) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [show α * Complex.cos ((k : ℂ) * w) + star α * Complex.cos ((k : ℂ) * star w) +
        β * Complex.sin ((k : ℂ) * w) + star β * Complex.sin ((k : ℂ) * star w) =
      (α * Complex.cos ((k : ℂ) * w) + β * Complex.sin ((k : ℂ) * w)) +
        star (α * Complex.cos ((k : ℂ) * w) + β * Complex.sin ((k : ℂ) * w)) by
      rw [hkwc]; simp only [Complex.star_def]; rw [Complex.cos_conj, Complex.sin_conj]; simp; ring]
    have hc : Complex.cos ((k : ℂ) * w) = ((Real.cos (k * x) * Real.cosh (k * y) : ℝ) : ℂ) -
        ((Real.sin (k * x) * Real.sinh (k * y) : ℝ) : ℂ) * Complex.I := by
      rw [hkw, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sin, ← Complex.ofReal_sinh, Complex.ofReal_mul, Complex.ofReal_mul]
    have hs : Complex.sin ((k : ℂ) * w) = ((Real.sin (k * x) * Real.cosh (k * y) : ℝ) : ℂ) +
        ((Real.cos (k * x) * Real.sinh (k * y) : ℝ) : ℂ) * Complex.I := by
      rw [hkw, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, Complex.ofReal_mul, Complex.ofReal_mul]
    constructor
    · simp only [Complex.add_im, Complex.star_def, Complex.conj_im]; ring
    · simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.mul_re,
        Complex.mul_im, hc, hs, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  constructor
  · intro k α β; refine ⟨fun p ↦ hid k α β (p 0) (p 1), ?_⟩
    have hfun : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        let w : ℂ := (p 0 : ℂ) + Complex.I * (p 1 : ℂ)
        (α * Complex.cos (k * w) + star α * Complex.cos (k * star w) +
          β * Complex.sin (k * w) + star β * Complex.sin (k * star w)).re) =
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ ((2 * α.re) * Real.cos (k * p 0) +
          (2 * β.re) * Real.sin (k * p 0)) * (1 * Real.cosh (k * p 1) + 0 * Real.sinh (k * p 1))) +
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ ((-2 * β.im) * Real.cos (k * p 0) +
          (2 * α.im) * Real.sin (k * p 0)) *
          (0 * Real.cosh (k * p 1) + 1 * Real.sinh (k * p 1))) := funext fun p ↦ by
      dsimp only; rw [(hid k α β (p 0) (p 1)).2]; simp only [Pi.add_apply]; ring
    rw [hfun, satisfiesDirichletPDE_zero_iff_harmonicOnNhd isOpen_univ]
    exact ((satisfiesDirichletPDE_zero_iff_harmonicOnNhd isOpen_univ).mp
      (rem1_entire_sol31 k (2 * α.re) (2 * β.re) 1 0).2).add
      ((satisfiesDirichletPDE_zero_iff_harmonicOnNhd isOpen_univ).mp
        (rem1_entire_sol31 k (-2 * β.im) (2 * α.im) 0 1).2)
  · intro k a₁ a₂ b₁ b₂
    refine ⟨⟨(a₁ * b₁) / 2, (a₂ * b₂) / 2⟩, ⟨(a₂ * b₁) / 2, -(a₁ * b₂) / 2⟩, fun p ↦ ?_⟩
    dsimp only; rw [(hid k _ _ (p 0) (p 1)).2]; dsimp only; ring

end RemarksAndComplex

end Papers.arxiv_2605_13033
