module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost, and Mustafa Bazghandi,
"Lie symmetry analysis of a (2+1)-dimensional flux-limited Keller--Segel system",
arXiv:2606.25113 (2026-06-23), https://arxiv.org/abs/2606.25113.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_25113.System
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Similarity Reductions, Constant Equilibria, and Small-Gradient Approximation

This module formalizes Section 4 (Cases 1--5 similarity reductions, eqs. (23)--(27) and rotating
waves), Section 5 spatially homogeneous equilibria across all five reductions, and Section 5.2.1
small-gradient cubic approximation of `arXiv:2606.25113` (2026-06-23) for the (2+1)-dimensional
flux-limited Keller--Segel (FLKS) system `\eqref{eq:FLKS}`.

## Main declarations

* Section 4.1 & Section 5.1 (Stationary reduction
  `\langle X_1 \rangle = \langle \partial_t \rangle`, eq. (23)):
  * `Papers.arxiv_2606_25113.isFLKSSolutionOn_stationary_iff`,
  * `Papers.arxiv_2606_25113.constEquilibrium_stationary`.
* Section 4.2 & Section 5.2 (Translation-invariant reduction
  `\langle X_2 \rangle = \langle \partial_x \rangle`, eq. (24)):
  * `Papers.arxiv_2606_25113.isFLKSSolutionOn_xInvariant_iff`,
  * `Papers.arxiv_2606_25113.constEquilibrium_xInvariant`.
* Section 4.3 & Section 5.3 (Radially symmetric reduction
  `\langle X_4 \rangle = \langle y\partial_x - x\partial_y \rangle`, eq. (25)):
  * `Papers.arxiv_2606_25113.isFLKSSolutionOn_radial_iff`,
  * `Papers.arxiv_2606_25113.constEquilibrium_radial`.
* Section 4.4 & Section 5.4 (Two-dimensional travelling-wave reduction
  `\langle X_1 + c X_2 \rangle = \langle \partial_t + c \partial_x \rangle`, eq. (26)):
  * `Papers.arxiv_2606_25113.isFLKSSolutionOn_tw2d_iff`,
  * `Papers.arxiv_2606_25113.constEquilibrium_tw2d`.
* Section 4.5 & Section 5.5 (Rotating-wave reduction `\langle X_1 + \mu X_4 \rangle`):
  * `Papers.arxiv_2606_25113.isFLKSSolutionOn_rotating_iff`,
  * `Papers.arxiv_2606_25113.constEquilibrium_rotating`.
* Section 5.2.1 (Small-gradient cubic approximation):
  * `Papers.arxiv_2606_25113.fluxLimiter1D_cubic_remainder`,
  * `Papers.arxiv_2606_25113.smallGradient_tw_reduction`.

## Source correspondence

* Section 4.1, eq. (23) (lines 471--487) and Section 5.1 (lines 664--669):
  `isFLKSSolutionOn_stationary_iff`, `constEquilibrium_stationary`.
* Section 4.2, eq. (24) (lines 488--504) and Section 5.2 (lines 738--742):
  `isFLKSSolutionOn_xInvariant_iff`, `constEquilibrium_xInvariant`.
* Section 4.3, eq. (25) (lines 505--521) and Section 5.3 (lines 793--797):
  `isFLKSSolutionOn_radial_iff`, `constEquilibrium_radial`.
* Section 4.4, eq. (26) (lines 522--558):
  `isFLKSSolutionOn_tw2d_iff`, `constEquilibrium_tw2d`.
* Section 4.5 (lines 571--618) and Section 5.5 (lines 964--996):
  `isFLKSSolutionOn_rotating_iff`, `constEquilibrium_rotating`.
* Section 5.2.1 (lines 747--764):
  `fluxLimiter1D_cubic_remainder`, `smallGradient_tw_reduction`.

## Formalization Notes

* In Section 4.5 (line 611) and Section 5.5 (eq. `\eqref{eq:rotating}`, line 976), the source writes
  `\frac{1}{r^2}\partial_\phi\!\left(U_\phi - \chi U \frac{V_\phi/r}{Q}\right)` in the
  polar-angle flux divergence `\frac{1}{r}\partial_\theta F_\theta`, double-counting the `1/r`
  factor in `F_\theta = \frac{1}{r}(U_\phi - \chi U V_\phi / Q)`. The exact polar divergence of
  `flksFlux` gives `\frac{1}{r^2}\partial_\phi\!\left(U_\phi - \chi U \frac{V_\phi}{Q}\right)`,
  which is formalized in `isFLKSSolutionOn_rotating_iff` and `constEquilibrium_rotating`.
-/

@[expose] public section

namespace Papers.arxiv_2606_25113

open Filter InnerProductSpace Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Private calculus helpers for coordinate and polar reductions -/

private lemma eq_norm_smul_polarRadial (p : EuclideanSpace ℝ (Fin 2)) :
    p = ‖p‖ • polarRadial (Complex.arg ⟨p 0, p 1⟩) := by
  let z : ℂ := ⟨p 0, p 1⟩
  have hnorm : ‖z‖ = ‖p‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg p), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [z, sq]
  ext i; fin_cases i
  · change p 0 = ‖p‖ * Real.cos z.arg; rw [← hnorm, Complex.norm_mul_cos_arg]
  · change p 1 = ‖p‖ * Real.sin z.arg; rw [← hnorm, Complex.norm_mul_sin_arg]

private lemma norm_sq_polarFrame (a b ψ : ℝ) :
    ‖a • polarRadial ψ + b • polarTangent ψ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, polarRadial_zero_apply, polarRadial_one_apply,
    polarTangent_zero_apply, polarTangent_one_apply, smul_eq_mul]
  have hcs := Real.cos_sq_add_sin_sq ψ
  calc
    (a * Real.cos ψ + b * -Real.sin ψ) ^ 2 + (a * Real.sin ψ + b * Real.cos ψ) ^ 2
      = (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * (a ^ 2 + b ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [hcs, one_mul]

private lemma inner_polarFrame_radial (a b ψ : ℝ) :
    ⟪a • polarRadial ψ + b • polarTangent ψ, polarRadial ψ⟫_ℝ = a := by
  simp [inner_add_left, inner_smul_left]

private lemma inner_polarFrame_tangent (a b ψ : ℝ) :
    ⟪a • polarRadial ψ + b • polarTangent ψ, polarTangent ψ⟫_ℝ = b := by
  simp [inner_add_left, inner_smul_left]

private lemma deriv_flux2D_coord {χ : ℝ} {u₀ u₁ v₁ v₂ : ℝ → ℝ} {s : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ s) (hu₁ : DifferentiableAt ℝ u₁ s)
    (hv₁ : DifferentiableAt ℝ v₁ s) (hv₂ : DifferentiableAt ℝ v₂ s) :
    let Q := Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2)
    deriv (fun ξ ↦ u₁ ξ - χ * u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)) s =
      deriv u₁ s -
        χ * (deriv u₀ s * v₁ s / Q +
          u₀ s * ((1 + v₂ s ^ 2) * deriv v₁ s - v₁ s * v₂ s * deriv v₂ s) / Q ^ 3) := by
  have hpos : 0 < 1 + v₁ s ^ 2 + v₂ s ^ 2 := by positivity
  have hQne : Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_has : HasDerivAt (fun ξ ↦ 1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)
      (2 * v₁ s * deriv v₁ s + 2 * v₂ s * deriv v₂ s) s := by
    simpa [mul_comm, mul_assoc] using
      ((hasDerivAt_const s (1 : ℝ)).fun_add (hv₁.hasDerivAt.pow 2)).fun_add (hv₂.hasDerivAt.pow 2)
  have hQ_has : HasDerivAt (fun ξ ↦ Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2))
      ((2 * v₁ s * deriv v₁ s + 2 * v₂ s * deriv v₂ s) /
        (2 * Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2))) s :=
    hsq_has.sqrt hpos.ne'
  have hnum_has : HasDerivAt (fun ξ ↦ χ * u₀ ξ * v₁ ξ)
      (χ * deriv u₀ s * v₁ s + χ * u₀ s * deriv v₁ s) s := by
    simpa [mul_assoc] using (hu₀.hasDerivAt.const_mul χ).fun_mul hv₁.hasDerivAt
  rw [(hu₁.hasDerivAt.fun_sub (hnum_has.fun_div hQ_has hQne)).deriv]
  have hQsq : Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2) ^ 2 = 1 + v₁ s ^ 2 + v₂ s ^ 2 :=
    Real.sq_sqrt hpos.le
  field_simp [hQne]
  rw [show Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2) ^ 3 =
      Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2) ^ 2 * Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2) by ring,
    hQsq]
  ring

private lemma differentiableAt_flux2D_gen {χ : ℝ} {u₀ u₁ w₁ v₁ v₂ : ℝ → ℝ} {s : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ s) (hu₁ : DifferentiableAt ℝ u₁ s)
    (hw₁ : DifferentiableAt ℝ w₁ s) (hv₁ : DifferentiableAt ℝ v₁ s)
    (hv₂ : DifferentiableAt ℝ v₂ s) :
    DifferentiableAt ℝ
      (fun ξ ↦ u₁ ξ - χ * u₀ ξ * w₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)) s := by
  have hpos : 0 < 1 + v₁ s ^ 2 + v₂ s ^ 2 := by positivity
  exact hu₁.sub (((hu₀.const_mul χ).mul hw₁).div
    ((((differentiableAt_const (1 : ℝ)).add (hv₁.pow 2)).add (hv₂.pow 2)).sqrt hpos.ne')
    (Real.sqrt_pos.mpr hpos).ne')

private lemma differentiableAt_flux2D_coord {χ : ℝ} {u₀ u₁ v₁ v₂ : ℝ → ℝ} {s : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ s) (hu₁ : DifferentiableAt ℝ u₁ s)
    (hv₁ : DifferentiableAt ℝ v₁ s) (hv₂ : DifferentiableAt ℝ v₂ s) :
    DifferentiableAt ℝ
      (fun ξ ↦ u₁ ξ - χ * u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)) s :=
  differentiableAt_flux2D_gen hu₀ hu₁ hv₁ hv₁ hv₂

private lemma deriv_flux2D_term {χ : ℝ} {u₀ v₁ v₂ : ℝ → ℝ} {s : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ s) (hv₁ : DifferentiableAt ℝ v₁ s)
    (hv₂ : DifferentiableAt ℝ v₂ s) :
    let Q := Real.sqrt (1 + v₁ s ^ 2 + v₂ s ^ 2)
    χ * deriv (fun ξ ↦ u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)) s =
      χ * (deriv u₀ s * v₁ s / Q +
        u₀ s * ((1 + v₂ s ^ 2) * deriv v₁ s - v₁ s * v₂ s * deriv v₂ s) / Q ^ 3) := by
  have h := deriv_flux2D_coord (χ := χ) hu₀ (differentiableAt_const (0 : ℝ)) hv₁ hv₂
  dsimp only at h ⊢
  simp only [zero_sub, deriv_const'] at h
  have hneg : deriv (fun ξ ↦ -(χ * u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2))) s =
      -deriv (fun ξ ↦ u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)) s * χ := by
    have h1 : (fun ξ ↦ -(χ * u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2))) =
        fun ξ ↦ (-χ) * (u₀ ξ * v₁ ξ / Real.sqrt (1 + v₁ ξ ^ 2 + v₂ ξ ^ 2)) :=
      funext fun ξ ↦ by ring
    rw [h1, deriv_const_mul_field]; ring
  rw [hneg] at h; linarith

private lemma differentiableAt_flksFlux {χ : ℝ} {u v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ Ω) :
    DifferentiableAt ℝ (flksFlux χ u v t) p := by
  have hus := slice_contDiffAt_space hΩ hu hpt
  have hvs := slice_contDiffAt_space hΩ hv hpt
  exact ((hus.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).sub
    ((((hus.differentiableAt (by norm_num)).const_mul χ).smul
      ((contDiff_fluxLimiter.contDiffAt.differentiableAt (by simp)).comp p
        ((hvs.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero))))

private lemma hasDerivAt_pair_fst (a b : ℝ) : HasDerivAt (fun x : ℝ ↦ (x, b)) (1, 0) a := by
  simpa using ((hasDerivAt_id' a).hasFDerivAt.prodMk (hasDerivAt_const a b).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_pair_snd (a b : ℝ) : HasDerivAt (fun y : ℝ ↦ (a, y)) (0, 1) b := by
  simpa using ((hasDerivAt_const b a).hasFDerivAt.prodMk (hasDerivAt_id' b).hasFDerivAt).hasDerivAt

private lemma contDiffAt_pair_fst (a b : ℝ) : ContDiffAt ℝ 2 (fun x : ℝ ↦ (x, b)) a :=
  ((contDiff_id : ContDiff ℝ 2 id).prodMk
    (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ b))).contDiffAt

private lemma contDiffAt_pair_snd (a b : ℝ) : ContDiffAt ℝ 2 (fun y : ℝ ↦ (a, y)) b :=
  ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ a)).prodMk
    (contDiff_id : ContDiff ℝ 2 id)).contDiffAt

private lemma differentiableAt_partial_fst1 {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ f (ζ, b)) ξ) a := by
  have hcd : ContDiffAt ℝ 2 (fun ξ ↦ f (ξ, b)) a :=
    (hf.contDiffAt (hU.mem_nhds hab)).comp a (contDiffAt_pair_fst a b)
  have h1 : (fun ξ ↦ fderiv ℝ (fun ζ ↦ f (ζ, b)) ξ (1 : ℝ)) =
      fun ξ ↦ deriv (fun ζ ↦ f (ζ, b)) ξ :=
    funext fun ξ ↦ by simp [fderiv_eq_smul_deriv]
  rw [← h1]
  exact (hcd.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt

private lemma differentiableAt_partial_snd1 {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    DifferentiableAt ℝ (fun η ↦ deriv (fun τ ↦ f (a, τ)) η) b := by
  have hcd : ContDiffAt ℝ 2 (fun η ↦ f (a, η)) b :=
    (hf.contDiffAt (hU.mem_nhds hab)).comp b (contDiffAt_pair_snd a b)
  have h1 : (fun η ↦ fderiv ℝ (fun τ ↦ f (a, τ)) η (1 : ℝ)) =
      fun η ↦ deriv (fun τ ↦ f (a, τ)) η :=
    funext fun η ↦ by simp [fderiv_eq_smul_deriv]
  rw [← h1]
  exact (hcd.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt

private lemma partial_fst_eq_fderiv_nhds {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    (fun η ↦ deriv (fun ζ ↦ f (ζ, η)) a) =ᶠ[𝓝 b]
      fun η ↦ fderiv ℝ f (a, η) ((1 : ℝ), (0 : ℝ)) := by
  have h_ev : ∀ᶠ q in 𝓝 (a, b), DifferentiableAt ℝ f q :=
    ((hf.contDiffAt (hU.mem_nhds hab)).eventually (by simp)).mono
      fun _ hq ↦ hq.differentiableAt (by norm_num)
  filter_upwards [(contDiffAt_pair_snd a b).continuousAt.eventually h_ev] with η hη
  exact (hη.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_pair_fst a η)).deriv

private lemma partial_snd_eq_fderiv_nhds {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    (fun ξ ↦ deriv (fun τ ↦ f (ξ, τ)) b) =ᶠ[𝓝 a]
      fun ξ ↦ fderiv ℝ f (ξ, b) ((0 : ℝ), (1 : ℝ)) := by
  have h_ev : ∀ᶠ q in 𝓝 (a, b), DifferentiableAt ℝ f q :=
    ((hf.contDiffAt (hU.mem_nhds hab)).eventually (by simp)).mono
      fun _ hq ↦ hq.differentiableAt (by norm_num)
  filter_upwards [(contDiffAt_pair_fst a b).continuousAt.eventually h_ev] with ξ hξ
  exact (hξ.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_pair_snd ξ b)).deriv

private lemma differentiableAt_partial_fst2 {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ f (ζ, η)) a) b := by
  rw [(partial_fst_eq_fderiv_nhds hU hf hab).differentiableAt_iff]
  have hd := ((hf.contDiffAt (hU.mem_nhds hab)).hasFDerivAt_fderiv_apply
    le_rfl ((1 : ℝ), (0 : ℝ))).differentiableAt
  exact (hd.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_pair_snd a b)).differentiableAt

private lemma differentiableAt_partial_snd2 {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    DifferentiableAt ℝ (fun ξ ↦ deriv (fun τ ↦ f (ξ, τ)) b) a := by
  rw [(partial_snd_eq_fderiv_nhds hU hf hab).differentiableAt_iff]
  have hd := ((hf.contDiffAt (hU.mem_nhds hab)).hasFDerivAt_fderiv_apply
    le_rfl ((0 : ℝ), (1 : ℝ))).differentiableAt
  exact (hd.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_pair_fst a b)).differentiableAt

private lemma mixed_partial_comm2 {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hab : (a, b) ∈ U) :
    deriv (fun η ↦ deriv (fun ξ ↦ f (ξ, η)) a) b =
      deriv (fun ξ ↦ deriv (fun η ↦ f (ξ, η)) b) a := by
  have hcd : ContDiffAt ℝ 2 f (a, b) := hf.contDiffAt (hU.mem_nhds hab)
  rw [(partial_fst_eq_fderiv_nhds hU hf hab).deriv_eq,
    (partial_snd_eq_fderiv_nhds hU hf hab).deriv_eq]
  have hd1 := (hcd.hasFDerivAt_fderiv_apply le_rfl ((1 : ℝ), (0 : ℝ))).differentiableAt
  have hd2 := (hcd.hasFDerivAt_fderiv_apply le_rfl ((0 : ℝ), (1 : ℝ))).differentiableAt
  change deriv ((fun q ↦ fderiv ℝ f q ((1 : ℝ), (0 : ℝ))) ∘ fun η ↦ (a, η)) b =
    deriv ((fun q ↦ fderiv ℝ f q ((0 : ℝ), (1 : ℝ))) ∘ fun ξ ↦ (ξ, b)) a
  rw [(hd1.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_pair_snd a b)).deriv,
    (hd2.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_pair_fst a b)).deriv]
  exact (TauCeti.fderiv_fderiv_apply_comm hcd (by simp) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))).symm

/-! ### Section 4.1 & Section 5.1: Stationary Reduction (`<X₁> = <∂_t>`, eq. (23)) -/

/-- **Stationary similarity reduction (`⟨X₁⟩ = ⟨∂_t⟩`).**
A time-independent pair `(U(x, y), V(x, y))` solves the (2+1)-dimensional FLKS system on
`ℝ² × ℝ` if and only if `(U, V)` is `C²` on `ℝ²` and solves the stationary elliptic system. -/
theorem isFLKSSolutionOn_stationary_iff (χ : ℝ) (U V : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFLKSSolutionOn χ (fun pt ↦ U pt.1) (fun pt ↦ V pt.1) univ ↔
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
        ∀ p : EuclideanSpace ℝ (Fin 2),
          eucDiv (fun q ↦ ∇ U q - (χ * U q) • fluxLimiter (∇ V q)) p = 0 ∧
          Δ V p + U p - V p = 0 := by
  rw [isFLKSSolutionOn_iff]
  have hslice : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  constructor
  · rintro ⟨hu, hv, hpde⟩
    refine ⟨by rw [← contDiffOn_univ]; exact hu.comp hslice.contDiffOn (mapsTo_univ _ _),
      by rw [← contDiffOn_univ]; exact hv.comp hslice.contDiffOn (mapsTo_univ _ _), fun p ↦ ?_⟩
    have hc := hpde p 0 (mem_univ _)
    simp only [deriv_const'] at hc
    exact ⟨hc.1.symm, hc.2.symm⟩
  · rintro ⟨hU, hV, hpde⟩
    refine ⟨(hU.comp contDiff_fst).contDiffOn, (hV.comp contDiff_fst).contDiffOn, fun p t _ ↦ ?_⟩
    simp only [deriv_const']
    exact ⟨(hpde p).1.symm, (hpde p).2.symm⟩

/-- **Stationary homogeneous equilibrium.** Any spatially uniform state `U(x, y) = V(x, y) = U₀`
solves both the stationary elliptic reduction and the full FLKS system. -/
theorem constEquilibrium_stationary (χ U₀ : ℝ) :
    let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ U₀
    IsFLKSSolutionOn χ (fun pt ↦ U pt.1) (fun pt ↦ U pt.1) univ ∧
      ∀ p : EuclideanSpace ℝ (Fin 2),
        eucDiv (fun q ↦ ∇ U q - (χ * U q) • fluxLimiter (∇ U q)) p = 0 ∧
        Δ U p + U p - U p = 0 := by
  have hsol : IsFLKSSolutionOn χ (fun _ ↦ U₀) (fun _ ↦ U₀) univ :=
    constEquilibrium_isFLKSSolutionOn χ U₀ univ
  exact ⟨hsol, ((isFLKSSolutionOn_stationary_iff χ (fun _ ↦ U₀) (fun _ ↦ U₀)).mp hsol).2.2⟩

/-! ### Section 4.2 & Section 5.2: Translation-Invariant Reduction (`<X₂> = <∂_x>`, eq. (24)) -/

/-- **Translation-invariant similarity reduction (`⟨X₂⟩ = ⟨∂_x⟩`).**
An `x`-independent ansatz `(U(y, t), V(y, t))` solves the (2+1)-dimensional FLKS system on
`ℝ² × ℝ` if and only if `(U, V)` is `C²` on `ℝ²` and solves the `(1+1)`-dimensional reduced
system. -/
theorem isFLKSSolutionOn_xInvariant_iff (χ : ℝ) (U V : ℝ × ℝ → ℝ) :
    IsFLKSSolutionOn χ (fun pt ↦ U (pt.1 1, pt.2)) (fun pt ↦ V (pt.1 1, pt.2)) univ ↔
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
        ∀ y t : ℝ,
          deriv (fun s ↦ U (y, s)) t =
            deriv (fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η -
              χ * U (η, t) * deriv (fun ζ ↦ V (ζ, t)) η /
                Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, t)) η ^ 2)) y ∧
          deriv (fun s ↦ V (y, s)) t =
            deriv (fun η ↦ deriv (fun ζ ↦ V (ζ, t)) η) y + U (y, t) - V (y, t) := by
  rw [isFLKSSolutionOn_iff_coords isOpen_univ]
  have hmap : ContDiff ℝ 2 (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (pt.1 1, pt.2)) :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hslice : ContDiff ℝ 2 (fun yt : ℝ × ℝ ↦ (vec2 0 yt.1, yt.2)) := by
    have hs : (fun yt : ℝ × ℝ ↦ (vec2 0 yt.1, yt.2)) = fun yt ↦ (yt.1 • vec2 0 1, yt.2) := by
      funext yt; refine Prod.ext ?_ rfl; ext i; fin_cases i <;> simp
    rw [hs]; exact (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have hdiff_id : ∀ (W : ℝ × ℝ → ℝ) (x y t : ℝ),
      partialT (fun pt ↦ W (pt.1 1, pt.2)) (vec2 x y, t) = deriv (fun s ↦ W (y, s)) t ∧
      partialX (fun pt ↦ W (pt.1 1, pt.2)) (vec2 x y, t) = 0 ∧
      partialY (fun pt ↦ W (pt.1 1, pt.2)) (vec2 x y, t) = deriv (fun η ↦ W (η, t)) y ∧
      partialX (partialX (fun pt ↦ W (pt.1 1, pt.2))) (vec2 x y, t) = 0 ∧
      partialX (partialY (fun pt ↦ W (pt.1 1, pt.2))) (vec2 x y, t) = 0 ∧
      partialY (partialY (fun pt ↦ W (pt.1 1, pt.2))) (vec2 x y, t) =
        deriv (fun η ↦ deriv (fun ζ ↦ W (ζ, t)) η) y := fun W x y t ↦
    ⟨by simp, by simp [partialX_vec2], by simp [partialY_vec2],
      by rw [partialX_vec2]; simp [partialX_vec2], by rw [partialX_vec2]; simp [partialY_vec2],
      by rw [partialY_vec2]; simp [partialY_vec2]⟩
  have hflux_eq : ∀ {U V : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (y t : ℝ),
      deriv (fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η) y -
        χ * ((0 * 0 + deriv (fun η ↦ U (η, t)) y * deriv (fun η ↦ V (η, t)) y) /
          Real.sqrt (1 + 0 ^ 2 + deriv (fun η ↦ V (η, t)) y ^ 2) +
          U (y, t) * ((1 + deriv (fun η ↦ V (η, t)) y ^ 2) * 0 -
            2 * 0 * deriv (fun η ↦ V (η, t)) y * 0 +
            (1 + 0 ^ 2) * deriv (fun η ↦ deriv (fun ζ ↦ V (ζ, t)) η) y) /
          Real.sqrt (1 + 0 ^ 2 + deriv (fun η ↦ V (η, t)) y ^ 2) ^ 3) =
        deriv (fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η -
          χ * U (η, t) * deriv (fun ζ ↦ V (ζ, t)) η /
            Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, t)) η ^ 2)) y := by
    intro U V hU hV y t
    have hd := deriv_flux2D_coord (χ := χ)
      (u₀ := fun η ↦ U (η, t)) (u₁ := fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η)
      (v₁ := fun η ↦ deriv (fun ζ ↦ V (ζ, t)) η) (v₂ := fun _ ↦ (0 : ℝ))
      (((hU.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (mem_univ (y, t)))).comp y
        (contDiffAt_pair_fst y t)).differentiableAt (by norm_num))
      (differentiableAt_partial_fst1 isOpen_univ hU.contDiffOn (mem_univ (y, t)))
      (differentiableAt_partial_fst1 isOpen_univ hV.contDiffOn (mem_univ (y, t)))
      (differentiableAt_const (0 : ℝ))
    dsimp only at hd; simp only [zero_pow two_ne_zero, add_zero] at hd ⊢; rw [hd]; ring
  constructor
  · rintro ⟨hu, hv, hpde⟩
    have hU : ContDiff ℝ 2 U := by
      rw [← contDiffOn_univ]
      exact (hu.comp hslice.contDiffOn (mapsTo_univ _ _)).congr fun yt _ ↦ by simp
    have hV : ContDiff ℝ 2 V := by
      rw [← contDiffOn_univ]
      exact (hv.comp hslice.contDiffOn (mapsTo_univ _ _)).congr fun yt _ ↦ by simp
    refine ⟨hU, hV, fun y t ↦ ?_⟩
    have hc := hpde 0 y t (mem_univ _)
    obtain ⟨hut, hux, huy, huxx, _, huyy⟩ := hdiff_id U 0 y t
    obtain ⟨hvt, hvx, hvy, hvxx, hvxy, hvyy⟩ := hdiff_id V 0 y t
    dsimp only at hc
    rw [hut, hvt, hux, huy, hvx, hvy, huxx, huyy, hvxx, hvxy, hvyy, vec2_one_apply,
      zero_add, zero_add] at hc
    rw [← hflux_eq hU hV y t]; exact hc
  · rintro ⟨hU, hV, hpde⟩
    refine ⟨(hU.comp hmap).contDiffOn, (hV.comp hmap).contDiffOn, fun x y t _ ↦ ?_⟩
    have hc := hpde y t
    obtain ⟨hut, hux, huy, huxx, _, huyy⟩ := hdiff_id U x y t
    obtain ⟨hvt, hvx, hvy, hvxx, hvxy, hvyy⟩ := hdiff_id V x y t
    dsimp only
    rw [hut, hvt, hux, huy, hvx, hvy, huxx, huyy, hvxx, hvxy, hvyy, vec2_one_apply,
      zero_add, zero_add]
    rw [hflux_eq hU hV y t]; exact hc

/-- **Translation-invariant homogeneous equilibrium.** Any uniform state `U(y, t) = V(y, t) = U₀`
solves both the `(1+1)`-dimensional translation-invariant reduction and the full FLKS PDE. -/
theorem constEquilibrium_xInvariant (χ U₀ : ℝ) :
    let U : ℝ × ℝ → ℝ := fun _ ↦ U₀
    IsFLKSSolutionOn χ (fun pt ↦ U (pt.1 1, pt.2)) (fun pt ↦ U (pt.1 1, pt.2)) univ ∧
      ∀ y t : ℝ,
        deriv (fun s ↦ U (y, s)) t =
          deriv (fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η -
            χ * U (η, t) * deriv (fun ζ ↦ U (ζ, t)) η /
              Real.sqrt (1 + deriv (fun ζ ↦ U (ζ, t)) η ^ 2)) y ∧
        deriv (fun s ↦ U (y, s)) t =
          deriv (fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η) y + U (y, t) - U (y, t) := by
  have hsol : IsFLKSSolutionOn χ (fun _ ↦ U₀) (fun _ ↦ U₀) univ :=
    constEquilibrium_isFLKSSolutionOn χ U₀ univ
  exact ⟨hsol, ((isFLKSSolutionOn_xInvariant_iff χ (fun _ ↦ U₀) (fun _ ↦ U₀)).mp hsol).2.2⟩

/-! ### Section 4.3 & Section 5.3: Radially Symmetric Reduction (`<X₄>`, eq. (25)) -/

/-- **Radially symmetric similarity reduction (`⟨X₄⟩ = ⟨y∂_x - x∂_y⟩`).**
A radially symmetric ansatz `(U(‖p‖, t), V(‖p‖, t))` solves the (2+1)-dimensional FLKS system on
the punctured space--time `{pt | 0 < ‖pt.1‖}` if and only if `(U, V)` is `C²` on `(0, ∞) × ℝ`
and solves the polar radial PDE system. -/
theorem isFLKSSolutionOn_radial_iff (χ : ℝ) (U V : ℝ × ℝ → ℝ) :
    IsFLKSSolutionOn χ (fun pt ↦ U (‖pt.1‖, pt.2)) (fun pt ↦ V (‖pt.1‖, pt.2))
      {pt | 0 < ‖pt.1‖} ↔
      ContDiffOn ℝ 2 U (Set.Ioi 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ 2 V (Set.Ioi 0 ×ˢ Set.univ) ∧
        ∀ r > 0, ∀ t : ℝ,
          deriv (fun s ↦ U (r, s)) t =
            r⁻¹ * deriv (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, t)) ρ -
              χ * ρ * U (ρ, t) * deriv (fun ζ ↦ V (ζ, t)) ρ /
                Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, t)) ρ ^ 2)) r ∧
          deriv (fun s ↦ V (r, s)) t =
            deriv (fun ρ ↦ deriv (fun ζ ↦ V (ζ, t)) ρ) r +
              r⁻¹ * deriv (fun ζ ↦ V (ζ, t)) r + U (r, t) - V (r, t) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {pt | 0 < ‖pt.1‖}
  let J : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_fst.norm
  have hJ : IsOpen J := isOpen_Ioi.prod isOpen_univ
  have hmem : ∀ {s : ℝ} {φ t : ℝ}, 0 < s → (s • polarRadial φ, t) ∈ Ω := fun {s φ t} hs ↦ by
    simpa only [Ω, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_polarRadial,
      mul_one] using hs
  have hslice : ContDiff ℝ 2 (fun rt : ℝ × ℝ ↦ (rt.1 • polarRadial 0, rt.2)) :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have hnorm_cd : ContDiffOn ℝ 2 (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (‖pt.1‖, pt.2)) Ω :=
    ContDiffOn.prodMk (fun pt hpt ↦
      ((contDiffAt_id.norm ℝ (norm_pos_iff.mp hpt)).comp pt
        contDiff_fst.contDiffAt).contDiffWithinAt) contDiff_snd.contDiffOn
  have hpolar_pde : ∀ {U V : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 U J → ContDiffOn ℝ 2 V J →
      ContDiffOn ℝ 2 (fun pt ↦ U (‖pt.1‖, pt.2)) Ω →
      ContDiffOn ℝ 2 (fun pt ↦ V (‖pt.1‖, pt.2)) Ω →
      ∀ {r θ t : ℝ}, 0 < r →
        ((deriv (fun s ↦ U (‖r • polarRadial θ‖, s)) t =
          eucDiv (flksFlux χ (fun pt ↦ U (‖pt.1‖, pt.2)) (fun pt ↦ V (‖pt.1‖, pt.2)) t)
            (r • polarRadial θ) ∧
         deriv (fun s ↦ V (‖r • polarRadial θ‖, s)) t =
          (Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ V (‖q‖, t))) (r • polarRadial θ) +
            U (‖r • polarRadial θ‖, t) - V (‖r • polarRadial θ‖, t)) ↔
        (deriv (fun s ↦ U (r, s)) t =
          r⁻¹ * deriv (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, t)) ρ -
            χ * ρ * U (ρ, t) * deriv (fun ζ ↦ V (ζ, t)) ρ /
              Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, t)) ρ ^ 2)) r ∧
         deriv (fun s ↦ V (r, s)) t =
          deriv (fun ρ ↦ deriv (fun ζ ↦ V (ζ, t)) ρ) r +
            r⁻¹ * deriv (fun ζ ↦ V (ζ, t)) r + U (r, t) - V (r, t))) := by
    intro U V hU hV hu hv r θ t hr
    have hgrad : ∀ {W : ℝ × ℝ → ℝ} (hW_cd : ContDiffOn ℝ 2 (fun pt ↦ W (‖pt.1‖, pt.2)) Ω)
        {s : ℝ} {φ : ℝ}, 0 < s →
        ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ W (‖q‖, t)) (s • polarRadial φ) =
          deriv (fun ζ ↦ W (ζ, t)) s • polarRadial φ := by
      intro W hW_cd s φ hs
      rw [gradient_polarFrame hs.ne'
        ((slice_contDiffAt_space hΩ hW_cd (hmem hs)).differentiableAt (by norm_num))]
      have hrad : (fun ρ ↦ W (‖ρ • polarRadial φ‖, t)) =ᶠ[𝓝 s] fun ρ ↦ W (ρ, t) := by
        filter_upwards [Ioi_mem_nhds hs] with ρ hρ; simp [norm_smul, abs_of_pos hρ]
      have htang : (fun ψ ↦ W (‖s • polarRadial ψ‖, t)) = fun _ ↦ W (s, t) :=
        funext fun ψ ↦ by simp [norm_smul, abs_of_pos hs]
      rw [hrad.deriv_eq, htang, deriv_const φ (W (s, t)), mul_zero, zero_smul, add_zero]
    let g : ℝ → ℝ := fun s ↦ deriv (fun ζ ↦ U (ζ, t)) s -
      χ * U (s, t) * deriv (fun ζ ↦ V (ζ, t)) s / Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, t)) s ^ 2)
    have hflux_eval : ∀ {s : ℝ} {φ : ℝ}, 0 < s →
        flksFlux χ (fun pt ↦ U (‖pt.1‖, pt.2)) (fun pt ↦ V (‖pt.1‖, pt.2)) t
          (s • polarRadial φ) = g s • polarRadial φ := by
      intro s φ hs
      rw [flksFlux_def, hgrad hu hs, hgrad hv hs, fluxLimiter_def]
      have hnorm : ‖deriv (fun ζ ↦ V (ζ, t)) s • polarRadial φ‖ ^ 2 =
          deriv (fun ζ ↦ V (ζ, t)) s ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, norm_polarRadial, mul_one, sq_abs]
      rw [hnorm]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_polarRadial, mul_one, g,
        smul_smul, ← sub_smul]
      congr 1; ring
    have hdiv := eucDiv_polarFrame hr.ne'
      (differentiableAt_flksFlux (χ := χ) hΩ hu hv (p := r • polarRadial θ) (t := t) (hmem hr))
    have hrad_ev : (fun s ↦ ⟪flksFlux χ (fun pt ↦ U (‖pt.1‖, pt.2))
        (fun pt ↦ V (‖pt.1‖, pt.2)) t (s • polarRadial θ), polarRadial θ⟫_ℝ) =ᶠ[𝓝 r] g := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [hflux_eval hs, inner_smul_left, real_inner_self_eq_norm_sq, norm_polarRadial, one_pow,
        mul_one, conj_trivial]
    have hrad_val : ⟪flksFlux χ (fun pt ↦ U (‖pt.1‖, pt.2))
        (fun pt ↦ V (‖pt.1‖, pt.2)) t (r • polarRadial θ), polarRadial θ⟫_ℝ = g r :=
      hrad_ev.self_of_nhds
    have htang_ev : (fun φ ↦ ⟪flksFlux χ (fun pt ↦ U (‖pt.1‖, pt.2))
        (fun pt ↦ V (‖pt.1‖, pt.2)) t (r • polarRadial φ), polarTangent φ⟫_ℝ) = fun _ ↦ 0 :=
      funext fun φ ↦ by
        rw [hflux_eval hr, inner_smul_left, inner_polarRadial_polarTangent, mul_zero]
    rw [hrad_ev.deriv_eq, hrad_val, htang_ev, deriv_const', mul_zero, add_zero] at hdiv
    have hmemJ : (r, t) ∈ J := mem_prod.mpr ⟨hr, mem_univ t⟩
    have hg_diff : DifferentiableAt ℝ g r := by
      have h2 := differentiableAt_flux2D_coord (χ := χ)
        (u₀ := fun η ↦ U (η, t)) (u₁ := fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η)
        (v₁ := fun η ↦ deriv (fun ζ ↦ V (ζ, t)) η) (v₂ := fun _ ↦ (0 : ℝ))
        (((hU.contDiffAt (hJ.mem_nhds hmemJ)).comp r
          (contDiffAt_pair_fst r t)).differentiableAt (by norm_num))
        (differentiableAt_partial_fst1 hJ hU hmemJ)
        (differentiableAt_partial_fst1 hJ hV hmemJ)
        (differentiableAt_const (0 : ℝ))
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ by
        simp only [g, zero_pow two_ne_zero, add_zero])
    have hprod : HasDerivAt (fun ρ ↦ ρ * g ρ) (1 * g r + r * deriv g r) r :=
      (hasDerivAt_id r).mul hg_diff.hasDerivAt
    have heq_fun : (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, t)) ρ -
        χ * ρ * U (ρ, t) * deriv (fun ζ ↦ V (ζ, t)) ρ /
          Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, t)) ρ ^ 2)) = fun ρ ↦ ρ * g ρ :=
      funext fun ρ ↦ by simp only [g]; ring
    have hdiv_eq : eucDiv (flksFlux χ (fun pt ↦ U (‖pt.1‖, pt.2))
        (fun pt ↦ V (‖pt.1‖, pt.2)) t) (r • polarRadial θ) =
        r⁻¹ * deriv (fun ρ ↦ ρ * g ρ) r := by
      rw [hdiv, hprod.deriv]; field_simp [hr.ne']; ring
    have hlap := laplacian_polarFrame hr.ne'
      (slice_contDiffAt_space hΩ hv (hmem (φ := θ) (t := t) hr))
    have hlap_rad : (fun ρ ↦ deriv (fun ρ' ↦ V (‖ρ' • polarRadial θ‖, t)) ρ) =ᶠ[𝓝 r]
        fun ρ ↦ deriv (fun ζ ↦ V (ζ, t)) ρ := by
      filter_upwards [Ioi_mem_nhds hr] with ρ hρ
      have hloc : (fun ρ' ↦ V (‖ρ' • polarRadial θ‖, t)) =ᶠ[𝓝 ρ] fun ρ' ↦ V (ρ', t) := by
        filter_upwards [Ioi_mem_nhds hρ] with ρ' hρ'; simp [norm_smul, abs_of_pos hρ']
      exact hloc.deriv_eq
    have hlap_ang : (fun φ ↦ deriv (fun φ' ↦ V (‖r • polarRadial φ'‖, t)) φ) = fun _ ↦ 0 :=
      funext fun φ ↦ by
        have hc : (fun φ' ↦ V (‖r • polarRadial φ'‖, t)) = fun _ ↦ V (r, t) :=
          funext fun φ' ↦ by simp [norm_smul, abs_of_pos hr]
        rw [hc, deriv_const']
    dsimp only at hlap
    have hlap_r0 : deriv (fun ρ' ↦ V (‖ρ' • polarRadial θ‖, t)) r = deriv (fun ζ ↦ V (ζ, t)) r :=
      hlap_rad.self_of_nhds
    rw [hlap_rad.deriv_eq, hlap_r0, hlap_ang, deriv_const', mul_zero, add_zero] at hlap
    have hnr : ‖r • polarRadial θ‖ = r := by simp [norm_smul, abs_of_pos hr]
    rw [hnr, hdiv_eq, hlap, ← heq_fun]
  rw [isFLKSSolutionOn_iff]
  constructor
  · rintro ⟨hu, hv, hpde⟩
    have hU : ContDiffOn ℝ 2 U J :=
      (hu.comp hslice.contDiffOn fun rt hrt ↦ hmem (by simpa [J] using hrt)).congr fun rt hrt ↦ by
        have hr0 : 0 < rt.1 := by simpa [J] using hrt
        simp [norm_smul, abs_of_pos hr0]
    have hV : ContDiffOn ℝ 2 V J :=
      (hv.comp hslice.contDiffOn fun rt hrt ↦ hmem (by simpa [J] using hrt)).congr fun rt hrt ↦ by
        have hr0 : 0 < rt.1 := by simpa [J] using hrt
        simp [norm_smul, abs_of_pos hr0]
    exact ⟨hU, hV, fun r hr t ↦
      (hpolar_pde hU hV hu hv (θ := 0) hr).mp (hpde (r • polarRadial 0) t (hmem hr))⟩
  · rintro ⟨hU, hV, hpde⟩
    have hu : ContDiffOn ℝ 2 (fun pt ↦ U (‖pt.1‖, pt.2)) Ω :=
      hU.comp hnorm_cd fun _ hpt ↦ ⟨hpt, mem_univ _⟩
    have hv : ContDiffOn ℝ 2 (fun pt ↦ V (‖pt.1‖, pt.2)) Ω :=
      hV.comp hnorm_cd fun _ hpt ↦ ⟨hpt, mem_univ _⟩
    refine ⟨hu, hv, fun p t hpt ↦ ?_⟩
    have hc := (hpolar_pde hU hV hu hv (θ := Complex.arg ⟨p 0, p 1⟩) (t := t) hpt).mpr
      (hpde ‖p‖ hpt t)
    rwa [← eq_norm_smul_polarRadial p] at hc

/-- **Radially symmetric homogeneous equilibrium.** Any uniform state `U(r, t) = V(r, t) = U₀`
solves both the radial reduction and the full FLKS system on `{pt | 0 < ‖pt.1‖}`. -/
theorem constEquilibrium_radial (χ U₀ : ℝ) :
    let U : ℝ × ℝ → ℝ := fun _ ↦ U₀
    IsFLKSSolutionOn χ (fun pt ↦ U (‖pt.1‖, pt.2)) (fun pt ↦ U (‖pt.1‖, pt.2))
      {pt | 0 < ‖pt.1‖} ∧
      ∀ r > 0, ∀ t : ℝ,
        deriv (fun s ↦ U (r, s)) t =
          r⁻¹ * deriv (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, t)) ρ -
            χ * ρ * U (ρ, t) * deriv (fun ζ ↦ U (ζ, t)) ρ /
              Real.sqrt (1 + deriv (fun ζ ↦ U (ζ, t)) ρ ^ 2)) r ∧
        deriv (fun s ↦ U (r, s)) t =
          deriv (fun ρ ↦ deriv (fun ζ ↦ U (ζ, t)) ρ) r +
            r⁻¹ * deriv (fun ζ ↦ U (ζ, t)) r + U (r, t) - U (r, t) := by
  have hsol : IsFLKSSolutionOn χ (fun _ ↦ U₀) (fun _ ↦ U₀) {pt | 0 < ‖pt.1‖} :=
    constEquilibrium_isFLKSSolutionOn χ U₀ _
  exact ⟨hsol, ((isFLKSSolutionOn_radial_iff χ (fun _ ↦ U₀) (fun _ ↦ U₀)).mp hsol).2.2⟩

/-! ### Section 4.4 & Section 5.4: Travelling-Wave Reduction (`<X₁ + c X₂>`, eq. (26)) -/

/-- **Two-dimensional travelling-wave similarity reduction (`⟨X₁ + c X₂⟩ = ⟨∂_t + c ∂_x⟩`).**
A two-dimensional travelling-wave ansatz `(U(y, x - ct), V(y, x - ct))` solves the
(2+1)-dimensional FLKS system on `ℝ² × ℝ` if and only if `(U, V)` is `C²` on `ℝ²` and solves
the reduced `(y, ξ)` PDE system. -/
theorem isFLKSSolutionOn_tw2d_iff (χ c : ℝ) (U V : ℝ × ℝ → ℝ) :
    IsFLKSSolutionOn χ (fun pt ↦ U (pt.1 1, pt.1 0 - c * pt.2))
      (fun pt ↦ V (pt.1 1, pt.1 0 - c * pt.2)) univ ↔
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
        ∀ y ξ : ℝ,
          -c * deriv (fun ζ ↦ U (y, ζ)) ξ =
            deriv (fun ζ ↦ deriv (fun ζ' ↦ U (y, ζ')) ζ) ξ +
              deriv (fun η ↦ deriv (fun η' ↦ U (η', ξ)) η) y -
              χ * (deriv (fun ζ ↦ U (y, ζ) * deriv (fun ζ' ↦ V (y, ζ')) ζ /
                  Real.sqrt (1 + deriv (fun ζ' ↦ V (y, ζ')) ζ ^ 2 +
                    deriv (fun η' ↦ V (η', ζ)) y ^ 2)) ξ +
                deriv (fun η ↦ U (η, ξ) * deriv (fun η' ↦ V (η', ξ)) η /
                  Real.sqrt (1 + deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2 +
                    deriv (fun η' ↦ V (η', ξ)) η ^ 2)) y) ∧
          -c * deriv (fun ζ ↦ V (y, ζ)) ξ =
            deriv (fun ζ ↦ deriv (fun ζ' ↦ V (y, ζ')) ζ) ξ +
              deriv (fun η ↦ deriv (fun η' ↦ V (η', ξ)) η) y + U (y, ξ) - V (y, ξ) := by
  rw [isFLKSSolutionOn_iff_coords isOpen_univ]
  have hmap : ContDiff ℝ 2 (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (pt.1 1, pt.1 0 - c * pt.2)) :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst).prodMk
      (((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub
        (contDiff_const.mul contDiff_snd))
  have hslice : ContDiff ℝ 2 (fun yξ : ℝ × ℝ ↦ (vec2 yξ.2 yξ.1, (0 : ℝ))) := by
    have hs : (fun yξ : ℝ × ℝ ↦ (vec2 yξ.2 yξ.1, (0 : ℝ))) =
        fun yξ ↦ (yξ.2 • vec2 1 0 + yξ.1 • vec2 0 1, (0 : ℝ)) := by
      funext yξ; refine Prod.ext ?_ rfl; ext i; fin_cases i <;> simp
    rw [hs]
    exact ((contDiff_snd.smul contDiff_const).add
      (contDiff_fst.smul contDiff_const)).prodMk contDiff_const
  have hpartials : ∀ {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ 2 W) (x y t : ℝ),
      let ξ := x - c * t
      partialT (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2)) (vec2 x y, t) =
        -c * deriv (fun ζ ↦ W (y, ζ)) ξ ∧
      partialX (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2)) (vec2 x y, t) =
        deriv (fun ζ ↦ W (y, ζ)) ξ ∧
      partialY (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2)) (vec2 x y, t) =
        deriv (fun η ↦ W (η, ξ)) y ∧
      partialX (partialX (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2))) (vec2 x y, t) =
        deriv (fun ζ ↦ deriv (fun ζ' ↦ W (y, ζ')) ζ) ξ ∧
      partialY (partialY (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2))) (vec2 x y, t) =
        deriv (fun η ↦ deriv (fun η' ↦ W (η', ξ)) η) y ∧
      partialX (partialY (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2))) (vec2 x y, t) =
        deriv (fun ζ ↦ deriv (fun η' ↦ W (η', ζ)) y) ξ := by
    intro W hW x y t
    have hWt : DifferentiableAt ℝ (fun ζ ↦ W (y, ζ)) (x - c * t) :=
      ((hW.differentiable (by norm_num) (y, x - c * t)).comp (x - c * t)
        (hasDerivAt_pair_snd y (x - c * t)).differentiableAt)
    have harg : HasDerivAt (fun s ↦ x - c * s) (-c) t :=
      ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
    have ht : partialT (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2)) (vec2 x y, t) =
        -c * deriv (fun ζ ↦ W (y, ζ)) (x - c * t) := by
      rw [partialT_vec2]; simp only [vec2_zero_apply, vec2_one_apply]
      exact ((hWt.hasDerivAt.comp t harg).deriv).trans (mul_comm _ _)
    have hx : ∀ s, partialX (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2)) (vec2 s y, t) =
        deriv (fun ζ ↦ W (y, ζ)) (s - c * t) := fun s ↦ by
      rw [partialX_vec2]; simp only [vec2_zero_apply, vec2_one_apply]
      simpa [sub_eq_add_neg] using deriv_comp_add_const (fun ζ ↦ W (y, ζ)) (-c * t) s
    have hy : ∀ s, partialY (fun pt ↦ W (pt.1 1, pt.1 0 - c * pt.2)) (vec2 s y, t) =
        deriv (fun η ↦ W (η, s - c * t)) y := fun s ↦ by
      rw [partialY_vec2]; simp only [vec2_zero_apply, vec2_one_apply]
    refine ⟨ht, hx x, hy x, ?_, ?_, ?_⟩
    · rw [partialX_vec2]; simp only [hx]
      simpa [sub_eq_add_neg] using
        deriv_comp_add_const (fun ζ ↦ deriv (fun ζ' ↦ W (y, ζ')) ζ) (-c * t) x
    · rw [partialY_vec2]; simp only [partialY_vec2, vec2_zero_apply, vec2_one_apply]
    · rw [partialX_vec2]; simp only [hy]
      simpa [sub_eq_add_neg] using
        deriv_comp_add_const (fun ζ ↦ deriv (fun η' ↦ W (η', ζ)) y) (-c * t) x
  have hflux_id : ∀ {U V : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (y ξ : ℝ),
      let ux := deriv (fun ζ ↦ U (y, ζ)) ξ
      let uy := deriv (fun η ↦ U (η, ξ)) y
      let vx := deriv (fun ζ ↦ V (y, ζ)) ξ
      let vy := deriv (fun η ↦ V (η, ξ)) y
      let vxx := deriv (fun ζ ↦ deriv (fun ζ' ↦ V (y, ζ')) ζ) ξ
      let vxy := deriv (fun ζ ↦ deriv (fun η' ↦ V (η', ζ)) y) ξ
      let vyy := deriv (fun η ↦ deriv (fun η' ↦ V (η', ξ)) η) y
      let Q := Real.sqrt (1 + vx ^ 2 + vy ^ 2)
      χ * ((ux * vx + uy * vy) / Q +
        U (y, ξ) * ((1 + vy ^ 2) * vxx - 2 * vx * vy * vxy + (1 + vx ^ 2) * vyy) / Q ^ 3) =
        χ * (deriv (fun ζ ↦ U (y, ζ) * deriv (fun ζ' ↦ V (y, ζ')) ζ /
            Real.sqrt (1 + deriv (fun ζ' ↦ V (y, ζ')) ζ ^ 2 +
              deriv (fun η' ↦ V (η', ζ)) y ^ 2)) ξ +
          deriv (fun η ↦ U (η, ξ) * deriv (fun η' ↦ V (η', ξ)) η /
            Real.sqrt (1 + deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2 +
              deriv (fun η' ↦ V (η', ξ)) η ^ 2)) y) := by
    intro U V hU hV y ξ
    have h1 := deriv_flux2D_term (χ := χ)
      (u₀ := fun ζ ↦ U (y, ζ)) (v₁ := fun ζ ↦ deriv (fun ζ' ↦ V (y, ζ')) ζ)
      (v₂ := fun ζ ↦ deriv (fun η' ↦ V (η', ζ)) y)
      ((hU.differentiable (by norm_num) (y, ξ)).comp ξ (hasDerivAt_pair_snd y ξ).differentiableAt)
      (differentiableAt_partial_snd1 isOpen_univ hV.contDiffOn (mem_univ (y, ξ)))
      (differentiableAt_partial_fst2 isOpen_univ hV.contDiffOn (mem_univ (y, ξ)))
    have h2 := deriv_flux2D_term (χ := χ)
      (u₀ := fun η ↦ U (η, ξ)) (v₁ := fun η ↦ deriv (fun η' ↦ V (η', ξ)) η)
      (v₂ := fun η ↦ deriv (fun ζ' ↦ V (η, ζ')) ξ)
      ((hU.differentiable (by norm_num) (y, ξ)).comp y (hasDerivAt_pair_fst y ξ).differentiableAt)
      (differentiableAt_partial_fst1 isOpen_univ hV.contDiffOn (mem_univ (y, ξ)))
      (differentiableAt_partial_snd2 isOpen_univ hV.contDiffOn (mem_univ (y, ξ)))
    have h1' : χ * deriv (fun ζ ↦ U (y, ζ) * deriv (fun ζ' ↦ V (y, ζ')) ζ /
        Real.sqrt (1 + deriv (fun ζ' ↦ V (y, ζ')) ζ ^ 2 +
          deriv (fun η' ↦ V (η', ζ)) y ^ 2)) ξ = _ := h1
    have h2' : χ * deriv (fun η ↦ U (η, ξ) * deriv (fun η' ↦ V (η', ξ)) η /
        Real.sqrt (1 + deriv (fun η' ↦ V (η', ξ)) η ^ 2 +
          deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2)) y = _ := h2
    have hsymm : deriv (fun η ↦ deriv (fun ζ' ↦ V (η, ζ')) ξ) y =
        deriv (fun ζ ↦ deriv (fun η' ↦ V (η', ζ)) y) ξ :=
      (mixed_partial_comm2 isOpen_univ hV.contDiffOn (mem_univ (y, ξ))).symm
    have hswap : (fun η ↦ U (η, ξ) * deriv (fun η' ↦ V (η', ξ)) η /
        Real.sqrt (1 + deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2 + deriv (fun η' ↦ V (η', ξ)) η ^ 2)) =
        fun η ↦ U (η, ξ) * deriv (fun η' ↦ V (η', ξ)) η /
          Real.sqrt (1 + deriv (fun η' ↦ V (η', ξ)) η ^ 2 + deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2) :=
      funext fun η ↦ by
        rw [show 1 + deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2 + deriv (fun η' ↦ V (η', ξ)) η ^ 2 =
          1 + deriv (fun η' ↦ V (η', ξ)) η ^ 2 + deriv (fun ζ' ↦ V (η, ζ')) ξ ^ 2 by ring]
    dsimp only at h1' h2' ⊢
    rw [hswap]; conv_rhs => rw [mul_add χ]
    rw [h1', h2', hsymm,
      show 1 + deriv (fun η' ↦ V (η', ξ)) y ^ 2 + deriv (fun ζ' ↦ V (y, ζ')) ξ ^ 2 =
        1 + deriv (fun ζ' ↦ V (y, ζ')) ξ ^ 2 + deriv (fun η' ↦ V (η', ξ)) y ^ 2 by ring]
    ring
  constructor
  · rintro ⟨hu, hv, hpde⟩
    have hU : ContDiff ℝ 2 U := by
      rw [← contDiffOn_univ]
      exact (hu.comp hslice.contDiffOn (mapsTo_univ _ _)).congr fun yξ _ ↦ by simp
    have hV : ContDiff ℝ 2 V := by
      rw [← contDiffOn_univ]
      exact (hv.comp hslice.contDiffOn (mapsTo_univ _ _)).congr fun yξ _ ↦ by simp
    refine ⟨hU, hV, fun y ξ ↦ ?_⟩
    have hc := hpde ξ y 0 (mem_univ _)
    obtain ⟨hut, hux, huy, huxx, huyy, _⟩ := hpartials hU ξ y 0
    obtain ⟨hvt, hvx, hvy, hvxx, hvyy, hvxy⟩ := hpartials hV ξ y 0
    dsimp only at hc
    rw [hut, hvt, hux, huy, hvx, hvy, huxx, huyy, hvxx, hvxy, hvyy, vec2_zero_apply,
      vec2_one_apply, mul_zero, sub_zero] at hc
    have hfl := hflux_id hU hV y ξ; dsimp only at hfl
    exact ⟨by linarith [hc.1, hfl], hc.2⟩
  · rintro ⟨hU, hV, hpde⟩
    refine ⟨(hU.comp hmap).contDiffOn, (hV.comp hmap).contDiffOn, fun x y t _ ↦ ?_⟩
    have hc := hpde y (x - c * t)
    obtain ⟨hut, hux, huy, huxx, huyy, _⟩ := hpartials hU x y t
    obtain ⟨hvt, hvx, hvy, hvxx, hvyy, hvxy⟩ := hpartials hV x y t
    dsimp only
    rw [hut, hvt, hux, huy, hvx, hvy, huxx, huyy, hvxx, hvxy, hvyy, vec2_zero_apply, vec2_one_apply]
    have hfl := hflux_id hU hV y (x - c * t); dsimp only at hfl
    exact ⟨by linarith [hc.1, hfl], hc.2⟩

/-- **Two-dimensional travelling-wave homogeneous equilibrium.** Any uniform state
`U(y, ξ) = V(y, ξ) = U₀` solves both the 2D travelling-wave reduction and the full FLKS PDE. -/
theorem constEquilibrium_tw2d (χ c U₀ : ℝ) :
    let U : ℝ × ℝ → ℝ := fun _ ↦ U₀
    IsFLKSSolutionOn χ (fun pt ↦ U (pt.1 1, pt.1 0 - c * pt.2))
      (fun pt ↦ U (pt.1 1, pt.1 0 - c * pt.2)) univ ∧
      ∀ y ξ : ℝ,
        -c * deriv (fun ζ ↦ U (y, ζ)) ξ =
          deriv (fun ζ ↦ deriv (fun ζ' ↦ U (y, ζ')) ζ) ξ +
            deriv (fun η ↦ deriv (fun η' ↦ U (η', ξ)) η) y -
            χ * (deriv (fun ζ ↦ U (y, ζ) * deriv (fun ζ' ↦ U (y, ζ')) ζ /
                Real.sqrt (1 + deriv (fun ζ' ↦ U (y, ζ')) ζ ^ 2 +
                  deriv (fun η' ↦ U (η', ζ)) y ^ 2)) ξ +
              deriv (fun η ↦ U (η, ξ) * deriv (fun η' ↦ U (η', ξ)) η /
                Real.sqrt (1 + deriv (fun ζ' ↦ U (η, ζ')) ξ ^ 2 +
                  deriv (fun η' ↦ U (η', ξ)) η ^ 2)) y) ∧
        -c * deriv (fun ζ ↦ U (y, ζ)) ξ =
          deriv (fun ζ ↦ deriv (fun ζ' ↦ U (y, ζ')) ζ) ξ +
            deriv (fun η ↦ deriv (fun η' ↦ U (η', ξ)) η) y + U (y, ξ) - U (y, ξ) := by
  have hsol : IsFLKSSolutionOn χ (fun _ ↦ U₀) (fun _ ↦ U₀) univ :=
    constEquilibrium_isFLKSSolutionOn χ U₀ univ
  exact ⟨hsol, ((isFLKSSolutionOn_tw2d_iff χ c (fun _ ↦ U₀) (fun _ ↦ U₀)).mp hsol).2.2⟩

/-! ### Section 4.5 & Section 5.5: Rotating-Wave Reduction (`<X₁ + μ X₄>`) -/

/-- **Rotating-wave similarity reduction (`⟨X₁ + μ X₄⟩`).**
A `C²` rotating-wave ansatz `u(r e_r(θ), t) = U(r, θ - μ t)`, `v(r e_r(θ), t) = V(r, θ - μ t)`
on `{pt | 0 < ‖pt.1‖}` solves the (2+1)-dimensional FLKS system if and only if `(U, V)` solves
the polar rotating-wave system on `(0, ∞) × ℝ`. -/
theorem isFLKSSolutionOn_rotating_iff (χ μ : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {U V : ℝ × ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u {pt | 0 < ‖pt.1‖})
    (hv_cd : ContDiffOn ℝ 2 v {pt | 0 < ‖pt.1‖})
    (hU_cd : ContDiffOn ℝ 2 U (Set.Ioi 0 ×ˢ Set.univ))
    (hV_cd : ContDiffOn ℝ 2 V (Set.Ioi 0 ×ˢ Set.univ))
    (hu_rot : ∀ r > 0, ∀ θ t : ℝ, u (r • polarRadial θ, t) = U (r, θ - μ * t))
    (hv_rot : ∀ r > 0, ∀ θ t : ℝ, v (r • polarRadial θ, t) = V (r, θ - μ * t)) :
    IsFLKSSolutionOn χ u v {pt | 0 < ‖pt.1‖} ↔
      ∀ r > 0, ∀ φ : ℝ,
        let Uφ := deriv (fun ψ ↦ U (r, ψ)) φ;
        let Vr := deriv (fun ρ ↦ V (ρ, φ)) r;
        let Vφ := deriv (fun ψ ↦ V (r, ψ)) φ;
        -μ * Uφ =
          r⁻¹ * deriv (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, φ)) ρ -
              χ * ρ * U (ρ, φ) * deriv (fun ζ ↦ V (ζ, φ)) ρ /
                Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, φ)) ρ ^ 2 +
                  ρ⁻¹ ^ 2 * deriv (fun ψ ↦ V (ρ, ψ)) φ ^ 2)) r +
            (r ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ U (r, τ)) ψ -
              χ * U (r, ψ) * deriv (fun τ ↦ V (r, τ)) ψ /
                Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, ψ)) r ^ 2 +
                  r⁻¹ ^ 2 * deriv (fun τ ↦ V (r, τ)) ψ ^ 2)) φ ∧
        -μ * Vφ =
          deriv (fun ρ ↦ deriv (fun ζ ↦ V (ζ, φ)) ρ) r + r⁻¹ * Vr +
            (r ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ V (r, τ)) ψ) φ +
            U (r, φ) - V (r, φ) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {pt | 0 < ‖pt.1‖}
  let J : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_fst.norm
  have hJ : IsOpen J := isOpen_Ioi.prod isOpen_univ
  have hmem : ∀ {s : ℝ} {ψ t : ℝ}, 0 < s → (s • polarRadial ψ, t) ∈ Ω := fun {s ψ t} hs ↦ by
    simpa only [Ω, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_polarRadial,
      mul_one] using hs
  have hdt_rot : ∀ {w : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {W : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 2 W J → (∀ r > 0, ∀ θ t : ℝ, w (r • polarRadial θ, t) = W (r, θ - μ * t)) →
      ∀ {r θ t : ℝ}, 0 < r →
        deriv (fun s ↦ w (r • polarRadial θ, s)) t = -μ * deriv (fun ψ ↦ W (r, ψ)) (θ - μ * t) := by
    intro w W hW hw r θ t hr
    rw [show (fun s ↦ w (r • polarRadial θ, s)) = fun s ↦ W (r, θ - μ * s) from
      funext fun s ↦ hw r hr θ s]
    have hmem1 : (r, θ - μ * t) ∈ J := mem_prod.mpr ⟨hr, mem_univ _⟩
    have hWφ := (hW.contDiffAt (hJ.mem_nhds hmem1)).comp (θ - μ * t)
      (contDiffAt_pair_snd r (θ - μ * t))
    have harg : HasDerivAt (fun s ↦ θ - μ * s) (-μ) t :=
      ((hasDerivAt_const t θ).fun_sub ((hasDerivAt_id t).const_mul μ)).congr_deriv (by ring)
    exact (((hWφ.differentiableAt (by norm_num)).hasDerivAt.comp t harg).deriv).trans
      (mul_comm _ _)
  have hgrad_rot : ∀ {w : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {W : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 2 w Ω → ContDiffOn ℝ 2 W J →
      (∀ r > 0, ∀ θ t : ℝ, w (r • polarRadial θ, t) = W (r, θ - μ * t)) →
      ∀ {s ψ t : ℝ}, 0 < s →
        ∇ (fun q ↦ w (q, t)) (s • polarRadial ψ) =
          deriv (fun ρ ↦ W (ρ, ψ - μ * t)) s • polarRadial ψ +
            (s⁻¹ * deriv (fun τ ↦ W (s, τ)) (ψ - μ * t)) • polarTangent ψ := by
    intro w W hw_cd hW_cd hw s ψ t hs
    rw [gradient_polarFrame hs.ne'
      ((slice_contDiffAt_space hΩ hw_cd (hmem hs)).differentiableAt (by norm_num))]
    have hrad : (fun ρ ↦ w (ρ • polarRadial ψ, t)) =ᶠ[𝓝 s] fun ρ ↦ W (ρ, ψ - μ * t) := by
      filter_upwards [Ioi_mem_nhds hs] with ρ hρ; exact hw ρ hρ ψ t
    have htang_eq : (fun τ ↦ w (s • polarRadial τ, t)) = fun τ ↦ W (s, τ - μ * t) :=
      funext fun τ ↦ hw s hs τ t
    have htang_d : deriv (fun τ ↦ W (s, τ - μ * t)) ψ = deriv (fun τ ↦ W (s, τ)) (ψ - μ * t) := by
      simpa [sub_eq_add_neg] using deriv_comp_add_const (fun τ ↦ W (s, τ)) (-μ * t) ψ
    rw [hrad.deriv_eq, htang_eq, htang_d]
  have hpde_point : ∀ {r θ t : ℝ}, 0 < r →
      ((deriv (fun s ↦ u (r • polarRadial θ, s)) t =
        eucDiv (flksFlux χ u v t) (r • polarRadial θ) ∧
       deriv (fun s ↦ v (r • polarRadial θ, s)) t =
        (Δ (fun q ↦ v (q, t))) (r • polarRadial θ) +
          u (r • polarRadial θ, t) - v (r • polarRadial θ, t)) ↔
      (let φ := θ - μ * t;
       let Ur := deriv (fun ρ ↦ U (ρ, φ)) r;
       let Uφ := deriv (fun ψ ↦ U (r, ψ)) φ;
       let Vr := deriv (fun ρ ↦ V (ρ, φ)) r;
       let Vφ := deriv (fun ψ ↦ V (r, ψ)) φ;
       -μ * Uφ =
         r⁻¹ * deriv (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, φ)) ρ -
             χ * ρ * U (ρ, φ) * deriv (fun ζ ↦ V (ζ, φ)) ρ /
               Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, φ)) ρ ^ 2 +
                 ρ⁻¹ ^ 2 * deriv (fun ψ ↦ V (ρ, ψ)) φ ^ 2)) r +
           (r ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ U (r, τ)) ψ -
             χ * U (r, ψ) * deriv (fun τ ↦ V (r, τ)) ψ /
               Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, ψ)) r ^ 2 +
                 r⁻¹ ^ 2 * deriv (fun τ ↦ V (r, τ)) ψ ^ 2)) φ ∧
       -μ * Vφ =
         deriv (fun ρ ↦ deriv (fun ζ ↦ V (ζ, φ)) ρ) r + r⁻¹ * Vr +
           (r ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ V (r, τ)) ψ) φ +
           U (r, φ) - V (r, φ))) := by
    intro r θ t hr
    let φ := θ - μ * t
    have hmemJ : (r, φ) ∈ J := mem_prod.mpr ⟨hr, mem_univ φ⟩
    let Fr : ℝ → ℝ → ℝ := fun s α ↦
      deriv (fun ζ ↦ U (ζ, α)) s -
        χ * U (s, α) * deriv (fun ζ ↦ V (ζ, α)) s /
          Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, α)) s ^ 2 +
            s⁻¹ ^ 2 * deriv (fun τ ↦ V (s, τ)) α ^ 2)
    let Gθ : ℝ → ℝ → ℝ := fun s α ↦
      deriv (fun τ ↦ U (s, τ)) α -
        χ * U (s, α) * deriv (fun τ ↦ V (s, τ)) α /
          Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, α)) s ^ 2 +
            s⁻¹ ^ 2 * deriv (fun τ ↦ V (s, τ)) α ^ 2)
    have hflux_frame : ∀ {s : ℝ} {ψ : ℝ}, 0 < s →
        flksFlux χ u v t (s • polarRadial ψ) =
          Fr s (ψ - μ * t) • polarRadial ψ + (s⁻¹ * Gθ s (ψ - μ * t)) • polarTangent ψ := by
      intro s ψ hs
      rw [flksFlux_def, hgrad_rot hu_cd hU_cd hu_rot hs, hgrad_rot hv_cd hV_cd hv_rot hs,
        hu_rot s hs ψ t, fluxLimiter_def, norm_sq_polarFrame]
      ext i; fin_cases i <;>
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fr, Gθ] <;>
        ring
    have hdiv := eucDiv_polarFrame hr.ne'
      (differentiableAt_flksFlux (χ := χ) hΩ hu_cd hv_cd
        (p := r • polarRadial θ) (t := t) (hmem hr))
    have hrad_ev : (fun s ↦ ⟪flksFlux χ u v t (s • polarRadial θ), polarRadial θ⟫_ℝ) =ᶠ[𝓝 r]
        fun s ↦ Fr s φ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [hflux_frame hs, inner_polarFrame_radial]
    have hrad_val : ⟪flksFlux χ u v t (r • polarRadial θ), polarRadial θ⟫_ℝ = Fr r φ :=
      hrad_ev.self_of_nhds
    have htang_eq : (fun ψ ↦ ⟪flksFlux χ u v t (r • polarRadial ψ), polarTangent ψ⟫_ℝ) =
        fun ψ ↦ r⁻¹ * Gθ r (ψ - μ * t) := funext fun ψ ↦ by
      rw [hflux_frame hr, inner_polarFrame_tangent]
    have hFr_diff : DifferentiableAt ℝ (fun s ↦ Fr s φ) r := by
      have h2 := differentiableAt_flux2D_coord (χ := χ)
        (u₀ := fun s ↦ U (s, φ)) (u₁ := fun s ↦ deriv (fun ζ ↦ U (ζ, φ)) s)
        (v₁ := fun s ↦ deriv (fun ζ ↦ V (ζ, φ)) s)
        (v₂ := fun s ↦ s⁻¹ * deriv (fun τ ↦ V (s, τ)) φ)
        (((hU_cd.contDiffAt (hJ.mem_nhds hmemJ)).comp r
          (contDiffAt_pair_fst r φ)).differentiableAt (by norm_num))
        (differentiableAt_partial_fst1 hJ hU_cd hmemJ)
        (differentiableAt_partial_fst1 hJ hV_cd hmemJ)
        ((differentiableAt_id.inv hr.ne').mul (differentiableAt_partial_snd2 hJ hV_cd hmemJ))
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Fr]; ring_nf)
    have hGθ_diff : DifferentiableAt ℝ (fun α ↦ Gθ r α) φ :=
      (differentiableAt_flux2D_gen (χ := χ)
        (((hU_cd.contDiffAt (hJ.mem_nhds hmemJ)).comp φ
          (contDiffAt_pair_snd r φ)).differentiableAt (by norm_num))
        (differentiableAt_partial_snd1 hJ hU_cd hmemJ)
        (differentiableAt_partial_snd1 hJ hV_cd hmemJ)
        (differentiableAt_partial_fst2 hJ hV_cd hmemJ)
        ((differentiableAt_partial_snd1 hJ hV_cd hmemJ).const_mul r⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun α ↦ by simp only [Gθ, Function.comp_apply]; congr 3; ring)
    have htang_d : deriv (fun ψ ↦ r⁻¹ * Gθ r (ψ - μ * t)) θ =
        r⁻¹ * deriv (fun α ↦ Gθ r α) φ := by
      have hc1 : deriv (fun ψ ↦ Gθ r (ψ - μ * t)) θ = deriv (fun α ↦ Gθ r α) φ := by
        simpa [sub_eq_add_neg, φ] using deriv_comp_add_const (fun α ↦ Gθ r α) (-μ * t) θ
      exact (((hGθ_diff.comp θ
        (differentiableAt_id.sub_const (μ * t))).hasDerivAt.const_mul r⁻¹).deriv).trans
        (congrArg (r⁻¹ * ·) hc1)
    have hprod : HasDerivAt (fun ρ ↦ ρ * Fr ρ φ) (1 * Fr r φ + r * deriv (fun s ↦ Fr s φ) r) r :=
      (hasDerivAt_id r).mul hFr_diff.hasDerivAt
    have hdiv_eq : eucDiv (flksFlux χ u v t) (r • polarRadial θ) =
        r⁻¹ * deriv (fun ρ ↦ ρ * Fr ρ φ) r + (r ^ 2)⁻¹ * deriv (fun α ↦ Gθ r α) φ := by
      rw [hdiv, hrad_ev.deriv_eq, hrad_val, htang_eq, htang_d, hprod.deriv]
      field_simp [hr.ne']; ring
    have hlap := laplacian_polarFrame (θ := θ) hr.ne'
      (slice_contDiffAt_space hΩ hv_cd (hmem (ψ := θ) (t := t) hr))
    have hlap_r_ev : (fun ρ ↦ deriv (fun ρ' ↦ v (ρ' • polarRadial θ, t)) ρ) =ᶠ[𝓝 r]
        fun ρ ↦ deriv (fun ζ ↦ V (ζ, φ)) ρ := by
      filter_upwards [Ioi_mem_nhds hr] with ρ hρ
      have hloc : (fun ρ' ↦ v (ρ' • polarRadial θ, t)) =ᶠ[𝓝 ρ] fun ρ' ↦ V (ρ', φ) := by
        filter_upwards [Ioi_mem_nhds hρ] with ρ' hρ'; exact hv_rot ρ' hρ' θ t
      exact hloc.deriv_eq
    have hlap_φ_eq : (fun ψ ↦ deriv (fun ψ' ↦ v (r • polarRadial ψ', t)) ψ) =
        fun ψ ↦ deriv (fun τ ↦ V (r, τ)) (ψ - μ * t) := funext fun ψ ↦ by
      rw [show (fun ψ' ↦ v (r • polarRadial ψ', t)) = fun ψ' ↦ V (r, ψ' - μ * t) from
        funext fun ψ' ↦ hv_rot r hr ψ' t]
      simpa [sub_eq_add_neg] using deriv_comp_add_const (fun τ ↦ V (r, τ)) (-μ * t) ψ
    have hlap_φ2 : deriv (fun ψ ↦ deriv (fun τ ↦ V (r, τ)) (ψ - μ * t)) θ =
        deriv (fun ψ ↦ deriv (fun τ ↦ V (r, τ)) ψ) φ := by
      simpa [sub_eq_add_neg, φ] using
        deriv_comp_add_const (fun ψ ↦ deriv (fun τ ↦ V (r, τ)) ψ) (-μ * t) θ
    have hlap_r0 : deriv (fun ρ ↦ v (ρ • polarRadial θ, t)) r = deriv (fun ζ ↦ V (ζ, φ)) r :=
      hlap_r_ev.self_of_nhds
    rw [hlap_r_ev.deriv_eq, hlap_r0, hlap_φ_eq, hlap_φ2] at hlap
    have hrad_ring : (fun ρ ↦ ρ * Fr ρ φ) = fun ρ ↦
        ρ * deriv (fun ζ ↦ U (ζ, φ)) ρ -
          χ * ρ * U (ρ, φ) * deriv (fun ζ ↦ V (ζ, φ)) ρ /
            Real.sqrt (1 + deriv (fun ζ ↦ V (ζ, φ)) ρ ^ 2 +
              ρ⁻¹ ^ 2 * deriv (fun ψ ↦ V (ρ, ψ)) φ ^ 2) :=
      funext fun ρ ↦ by simp only [Fr]; ring
    rw [hdt_rot hU_cd hu_rot hr, hdt_rot hV_cd hv_rot hr, hu_rot r hr θ t, hv_rot r hr θ t,
      hdiv_eq, hrad_ring, hlap]
  rw [isFLKSSolutionOn_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hu_cd, hv_cd, fun p t hpt ↦ ?_⟩⟩
  · intro r hr φ
    simpa only [mul_zero, sub_zero] using
      (hpde_point (θ := φ) (t := 0) hr).mp (h.2.2 (r • polarRadial φ) 0 (hmem hr))
  · have hc := (hpde_point (θ := Complex.arg ⟨p 0, p 1⟩) (t := t) hpt).mpr
      (h ‖p‖ hpt (Complex.arg ⟨p 0, p 1⟩ - μ * t))
    rwa [← eq_norm_smul_polarRadial p] at hc

/-- **Rotating-wave homogeneous equilibrium.** Any uniform state `U(r, φ) = V(r, φ) = U₀` solves
both the rotating-wave reduction and the full FLKS system on `{pt | 0 < ‖pt.1‖}`. -/
theorem constEquilibrium_rotating (χ μ U₀ : ℝ) :
    let U : ℝ × ℝ → ℝ := fun _ ↦ U₀
    IsFLKSSolutionOn χ (fun _ ↦ U₀) (fun _ ↦ U₀) {pt | 0 < ‖pt.1‖} ∧
      ∀ r > 0, ∀ φ : ℝ,
        -μ * deriv (fun ψ ↦ U (r, ψ)) φ =
          r⁻¹ * deriv (fun ρ ↦ ρ * deriv (fun ζ ↦ U (ζ, φ)) ρ -
              χ * ρ * U (ρ, φ) * deriv (fun ζ ↦ U (ζ, φ)) ρ /
                Real.sqrt (1 + deriv (fun ζ ↦ U (ζ, φ)) ρ ^ 2 +
                  ρ⁻¹ ^ 2 * deriv (fun ψ ↦ U (ρ, ψ)) φ ^ 2)) r +
            (r ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ U (r, τ)) ψ -
              χ * U (r, ψ) * deriv (fun τ ↦ U (r, τ)) ψ /
                Real.sqrt (1 + deriv (fun ζ ↦ U (ζ, ψ)) r ^ 2 +
                  r⁻¹ ^ 2 * deriv (fun τ ↦ U (r, τ)) ψ ^ 2)) φ ∧
        -μ * deriv (fun ψ ↦ U (r, ψ)) φ =
          deriv (fun ρ ↦ deriv (fun ζ ↦ U (ζ, φ)) ρ) r +
            r⁻¹ * deriv (fun ρ ↦ U (ρ, φ)) r +
            (r ^ 2)⁻¹ * deriv (fun ψ ↦ deriv (fun τ ↦ U (r, τ)) ψ) φ +
            U (r, φ) - U (r, φ) := by
  have hsol : IsFLKSSolutionOn χ (fun _ ↦ U₀) (fun _ ↦ U₀) {pt | 0 < ‖pt.1‖} :=
    constEquilibrium_isFLKSSolutionOn χ U₀ _
  exact ⟨hsol, (isFLKSSolutionOn_rotating_iff χ μ contDiffOn_const contDiffOn_const
    contDiffOn_const contDiffOn_const (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).mp hsol⟩

/-! ### Section 5.2.1: Small-Gradient Cubic Approximation -/

/-- **Fifth-order remainder bound for the cubic flux-limiter expansion.**
For every gradient slope `w` with `|w| ≤ 1`,
`|w / √(1 + w²) - (w - (1/2) w³)| ≤ (1/2) |w|⁵`. -/
theorem fluxLimiter1D_cubic_remainder {w : ℝ} (hw : |w| ≤ 1) :
    |w / Real.sqrt (1 + w ^ 2) - (w - (1 / 2 : ℝ) * w ^ 3)| ≤ (1 / 2 : ℝ) * |w| ^ 5 := by
  let S : ℝ := Real.sqrt (1 + w ^ 2)
  have hS_ge : 1 ≤ S := Real.one_le_sqrt.mpr (by nlinarith)
  have hS_pos : 0 < S := by linarith
  have hS_sq : S ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hw_sq : w ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw]
  have hw4 : 0 ≤ w ^ 4 := by positivity
  let B : ℝ := 1 - (1 / 2 : ℝ) * w ^ 2
  have hB_ge : (1 / 2 : ℝ) ≤ B := by dsimp [B]; linarith
  have hden_ge : (3 / 2 : ℝ) ≤ 1 + S * B := by
    have : 1 * (1 / 2 : ℝ) ≤ S * B := mul_le_mul hS_ge hB_ge (by norm_num) (by linarith)
    linarith
  have hnum_eq : 1 - (S * B) ^ 2 = (1 / 4 : ℝ) * w ^ 4 * (3 - w ^ 2) := by
    calc
      1 - (S * B) ^ 2 = 1 - S ^ 2 * B ^ 2 := by ring
      _ = 1 - (1 + w ^ 2) * (1 - (1 / 2 : ℝ) * w ^ 2) ^ 2 := by rw [hS_sq]
      _ = (1 / 4 : ℝ) * w ^ 4 * (3 - w ^ 2) := by ring
  have hdiff_prod : (1 - S * B) * (1 + S * B) = 1 - (S * B) ^ 2 := by ring
  have hdiff_nonneg : 0 ≤ 1 - S * B := by
    have hprod_nonneg : 0 ≤ (1 - S * B) * (1 + S * B) := by
      rw [hdiff_prod, hnum_eq]; nlinarith
    nlinarith
  have hdiff_le : 1 - S * B ≤ (1 / 2 : ℝ) * w ^ 4 := by
    have h1 : (1 - S * B) * (3 / 2 : ℝ) ≤ (1 - S * B) * (1 + S * B) :=
      mul_le_mul_of_nonneg_left hden_ge hdiff_nonneg
    have h2 : (1 / 4 : ℝ) * w ^ 4 * (3 - w ^ 2) ≤ (3 / 4 : ℝ) * w ^ 4 := by nlinarith
    rw [hdiff_prod, hnum_eq] at h1; linarith
  have hid : w / S - (w - (1 / 2 : ℝ) * w ^ 3) = (w / S) * (1 - S * B) := by
    have hSne : S ≠ 0 := hS_pos.ne'
    dsimp [B]; field_simp [hSne]
  rw [show w / Real.sqrt (1 + w ^ 2) - (w - (1 / 2 : ℝ) * w ^ 3) =
      w / S - (w - (1 / 2 : ℝ) * w ^ 3) from rfl, hid, abs_mul, abs_div,
    abs_of_pos hS_pos, abs_of_nonneg hdiff_nonneg]
  have habs4 : w ^ 4 = |w| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  calc
    |w| / S * (1 - S * B) ≤ |w| * ((1 / 2 : ℝ) * w ^ 4) :=
      mul_le_mul (div_le_self (abs_nonneg w) hS_ge) hdiff_le hdiff_nonneg (abs_nonneg w)
    _ = (1 / 2 : ℝ) * |w| ^ 5 := by rw [habs4]; ring

/-- **Travelling-wave ODE reduction of the cubic small-gradient PDE.**
A travelling-wave profile `U(y, t) = U₀(y - c t)`, `V(y, t) = V₀(y - c t)` solves the truncated
cubic small-gradient system on `ℝ²` if and only if `(U₀, V₀)` is `C²` on `ℝ` and solves the
coupled travelling-wave ODE pair. -/
theorem smallGradient_tw_reduction (χ c : ℝ) (U₀ V₀ : ℝ → ℝ) :
    (ContDiff ℝ 2 (fun yt : ℝ × ℝ ↦ U₀ (yt.1 - c * yt.2)) ∧
      ContDiff ℝ 2 (fun yt : ℝ × ℝ ↦ V₀ (yt.1 - c * yt.2)) ∧
      ∀ y t : ℝ,
        let U : ℝ × ℝ → ℝ := fun yt ↦ U₀ (yt.1 - c * yt.2)
        let V : ℝ × ℝ → ℝ := fun yt ↦ V₀ (yt.1 - c * yt.2)
        deriv (fun s ↦ U (y, s)) t =
          deriv (fun η ↦ deriv (fun ζ ↦ U (ζ, t)) η -
            χ * U (η, t) * (deriv (fun ζ ↦ V (ζ, t)) η -
              (1 / 2 : ℝ) * deriv (fun ζ ↦ V (ζ, t)) η ^ 3)) y ∧
        deriv (fun s ↦ V (y, s)) t =
          deriv (fun η ↦ deriv (fun ζ ↦ V (ζ, t)) η) y + U (y, t) - V (y, t)) ↔
      ContDiff ℝ 2 U₀ ∧ ContDiff ℝ 2 V₀ ∧
        ∀ η : ℝ,
          -c * deriv U₀ η =
            deriv (fun s ↦ deriv U₀ s -
              χ * U₀ s * (deriv V₀ s - (1 / 2 : ℝ) * deriv V₀ s ^ 3)) η ∧
          -c * deriv V₀ η =
            deriv (deriv V₀) η + U₀ η - V₀ η := by
  have hproj : ContDiff ℝ 2 (fun yt : ℝ × ℝ ↦ yt.1 - c * yt.2) :=
    contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  have hslice : ContDiff ℝ 2 (fun η : ℝ ↦ (η, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  have hshift : ∀ {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W) (y t : ℝ),
      deriv (fun s ↦ W (y - c * s)) t = -c * deriv W (y - c * t) ∧
      (∀ η : ℝ, deriv (fun ζ ↦ W (ζ - c * t)) η = deriv W (η - c * t)) ∧
      deriv (fun η ↦ deriv (fun ζ ↦ W (ζ - c * t)) η) y = deriv (deriv W) (y - c * t) := by
    intro W hW y t
    have harg : HasDerivAt (fun s ↦ y - c * s) (-c) t :=
      ((hasDerivAt_const t y).fun_sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
    have hy : ∀ η : ℝ, deriv (fun ζ ↦ W (ζ - c * t)) η = deriv W (η - c * t) := fun η ↦ by
      simpa [sub_eq_add_neg] using deriv_comp_add_const W (-c * t) η
    refine ⟨(((hW.differentiable (by norm_num) (y - c * t)).hasDerivAt.comp t harg).deriv).trans
      (mul_comm _ _), hy, ?_⟩
    simp only [hy]; simpa [sub_eq_add_neg] using deriv_comp_add_const (deriv W) (-c * t) y
  constructor
  · rintro ⟨hU, hV, hpde⟩
    have hU₀ : ContDiff ℝ 2 U₀ := by
      rw [← contDiffOn_univ]; exact (hU.comp hslice).contDiffOn.congr fun η _ ↦ by simp
    have hV₀ : ContDiff ℝ 2 V₀ := by
      rw [← contDiffOn_univ]; exact (hV.comp hslice).contDiffOn.congr fun η _ ↦ by simp
    refine ⟨hU₀, hV₀, fun η ↦ ?_⟩
    have hc := hpde η 0
    obtain ⟨hut, huy, _⟩ := hshift hU₀ η 0
    obtain ⟨hvt, hvy, _⟩ := hshift hV₀ η 0
    dsimp only at hc; rw [hut, hvt] at hc
    simpa only [huy, hvy, mul_zero, sub_zero] using hc
  · rintro ⟨hU₀, hV₀, hode⟩
    refine ⟨hU₀.comp hproj, hV₀.comp hproj, fun y t ↦ ?_⟩
    have hc := hode (y - c * t)
    obtain ⟨hut, huy, _⟩ := hshift hU₀ y t
    obtain ⟨hvt, hvy, hvyy⟩ := hshift hV₀ y t
    dsimp only; rw [hut, hvt]; simp only [huy]
    have hfun : (fun η ↦ deriv U₀ (η - c * t) -
        χ * U₀ (η - c * t) * (deriv (fun ζ ↦ V₀ (ζ - c * t)) η -
          (1 / 2 : ℝ) * deriv (fun ζ ↦ V₀ (ζ - c * t)) η ^ 3)) =
        fun η ↦ (fun s ↦ deriv U₀ s -
          χ * U₀ s * (deriv V₀ s - (1 / 2 : ℝ) * deriv V₀ s ^ 3)) (η - c * t) :=
      funext fun η ↦ by simp only [hvy]
    rw [hfun]
    refine ⟨?_, ?_⟩
    · have h1 := deriv_comp_add_const
        (fun s ↦ deriv U₀ s - χ * U₀ s * (deriv V₀ s - (1 / 2 : ℝ) * deriv V₀ s ^ 3)) (-c * t) y
      have hfun2 : (fun η ↦ (fun s ↦ deriv U₀ s -
          χ * U₀ s * (deriv V₀ s - (1 / 2 : ℝ) * deriv V₀ s ^ 3)) (η - c * t)) =
          fun x ↦ (fun s ↦ deriv U₀ s -
            χ * U₀ s * (deriv V₀ s - (1 / 2 : ℝ) * deriv V₀ s ^ 3)) (x + -c * t) :=
        funext fun x ↦ by ring_nf
      rw [hfun2]
      rw [show y - c * t = y + -c * t by ring] at hc ⊢
      exact hc.1.trans h1.symm
    · simpa [hvyy] using hc.2

end Papers.arxiv_2606_25113
