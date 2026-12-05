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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_25113.System
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Stationary Zero-Flux Radial Representations for the FLKS System

This module formalizes Section 5.1.1 (Theorem 1, ) of `arXiv:2606.25113`
(2026-06-23) for stationary radially symmetric solutions of the (2+1)-dimensional flux-limited
Keller--Segel (FLKS) system `\eqref{eq:FLKS}`, establishing the exponential integral
representation under zero-flux boundary conditions at the origin, automatic zero-flux regularity
for global `C²` solutions, its converse, and qualitative positivity/boundedness properties.

## Main declarations

* `Papers.arxiv_2606_25113.radialStationary_zeroFlux_rep`,
  `Papers.arxiv_2606_25113.radialStationary_zeroFlux_rep_Ioo`: exponential integral
  representation on `(0, ∞)` and `(0, R)`.
* `Papers.arxiv_2606_25113.isFLKSSolutionOn_radialStationary_rep`,
  `Papers.arxiv_2606_25113.tendsto_zeroFlux_of_contDiffOn_Ici`,
  `Papers.arxiv_2606_25113.isFLKSSolutionOn_radialStationary_univ_rep`: derivation directly
  from the 2D FLKS PDE `\eqref{eq:FLKS}`.
* `Papers.arxiv_2606_25113.radialStationary_integral_converse`: converse regularity and
  zero-flux verification for any `C²` profile `V` on `(0, ∞)`.
* `Papers.arxiv_2606_25113.radialStationary_pos_and_bounds`: positivity preservation and
  exponential flux-limited bounds `U r₀ * exp (-|χ| |r - r₀|) ≤ U r ≤ U r₀ * exp (|χ| |r - r₀|)`.

## Source correspondence

* Section 5.1.1, Theorem 1 (, lines 676--717):
  `radialStationary_zeroFlux_rep`, `radialStationary_zeroFlux_rep_Ioo`,
  `isFLKSSolutionOn_radialStationary_rep`, `tendsto_zeroFlux_of_contDiffOn_Ici`,
  `isFLKSSolutionOn_radialStationary_univ_rep`, `radialStationary_integral_converse`,
  `radialStationary_pos_and_bounds`.

## Formalization Notes

* Section 5.1.1, Theorem 1 (, lines 705 and 711): the integral representation
  $$U(r) = U(r_0) \exp\left(\chi \int_{r_0}^r \frac{V_r(s)}{\sqrt{1 + V_r(s)^2}}\,ds\right)$$
  on line 705 holds (`radialStationary_zeroFlux_rep`), whereas the claimed equivalent closed form
  $U(r) = K \exp(\chi\,\mathrm{arsinh}(V_r(r)))$ on line 711 fails in general because
  $\frac{d}{dr}\mathrm{arsinh}(V_r(r)) = V_{rr}(r) / \sqrt{1 + V_r(r)^2}$ has $V_{rr}$ rather than
  $V_r$ in the numerator (disproved in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_25113

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

private lemma hasDerivAt_flux1D_rad {χ : ℝ} {U V : ℝ → ℝ} {ξ : ℝ}
    (hU : DifferentiableAt ℝ U ξ) (hdU : DifferentiableAt ℝ (deriv U) ξ)
    (hdV : DifferentiableAt ℝ (deriv V) ξ) :
    let Q := Real.sqrt (1 + deriv V ξ ^ 2)
    HasDerivAt (fun s ↦ deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2))
      (deriv (deriv U) ξ - χ * (deriv U ξ * deriv V ξ / Q +
        U ξ * deriv (deriv V) ξ / Q ^ 3)) ξ := by
  have hpos : 0 < 1 + deriv V ξ ^ 2 := by positivity
  have hQne : Real.sqrt (1 + deriv V ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_has : HasDerivAt (fun s ↦ 1 + deriv V s ^ 2)
      (2 * deriv V ξ * deriv (deriv V) ξ) ξ := by
    have h1 := (hasDerivAt_const ξ (1 : ℝ)).fun_add (hdV.hasDerivAt.pow 2)
    simpa [mul_comm, mul_assoc] using h1
  have hQ_has : HasDerivAt (fun s ↦ Real.sqrt (1 + deriv V s ^ 2))
      ((2 * deriv V ξ * deriv (deriv V) ξ) / (2 * Real.sqrt (1 + deriv V ξ ^ 2))) ξ :=
    hsq_has.sqrt hpos.ne'
  have hnum_has : HasDerivAt (fun s ↦ χ * U s * deriv V s)
      (χ * deriv U ξ * deriv V ξ + χ * U ξ * deriv (deriv V) ξ) ξ := by
    simpa [mul_assoc] using (hU.hasDerivAt.const_mul χ).fun_mul hdV.hasDerivAt
  have hfull := hdU.hasDerivAt.fun_sub (hnum_has.fun_div hQ_has hQne)
  refine hfull.congr_deriv ?_
  have hQsq : Real.sqrt (1 + deriv V ξ ^ 2) ^ 2 = 1 + deriv V ξ ^ 2 :=
    Real.sq_sqrt hpos.le
  field_simp [hQne]
  rw [show Real.sqrt (1 + deriv V ξ ^ 2) ^ 3 =
      Real.sqrt (1 + deriv V ξ ^ 2) ^ 2 * Real.sqrt (1 + deriv V ξ ^ 2) by ring, hQsq]
  ring

private lemma differentiableAt_of_contDiffOn_open_rad {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 2 f J) {r : ℝ} (hr : r ∈ J) :
    DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r :=
  ⟨(hf.contDiffAt (hJ.mem_nhds hr)).differentiableAt (by norm_num),
    ((hf.deriv_of_isOpen hJ le_rfl).contDiffAt (hJ.mem_nhds hr)).differentiableAt one_ne_zero⟩

private lemma hasDerivAt_radialFlux {χ : ℝ} {U V : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hU : ContDiffOn ℝ 2 U J) (hV : ContDiffOn ℝ 2 V J) {r : ℝ} (hr : r ∈ J) :
    DifferentiableAt ℝ
      (fun ρ ↦ ρ * deriv U ρ - χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) r := by
  obtain ⟨hUr, hdUr⟩ := differentiableAt_of_contDiffOn_open_rad hJ hU hr
  obtain ⟨_, hdVr⟩ := differentiableAt_of_contDiffOn_open_rad hJ hV hr
  have hflux := (hasDerivAt_flux1D_rad (χ := χ) hUr hdUr hdVr).differentiableAt
  have hmul : DifferentiableAt ℝ (fun ρ ↦ ρ * (deriv U ρ -
      χ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2))) r :=
    differentiableAt_id.mul hflux
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ by ring)

private lemma contDiffOn_unitFlux_rad {V : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ContDiffOn ℝ 2 V J) :
    ContDiffOn ℝ 1 (fun s ↦ deriv V s / Real.sqrt (1 + deriv V s ^ 2)) J := by
  have hdV : ContDiffOn ℝ 1 (deriv V) J := hV.deriv_of_isOpen hJ le_rfl
  have hpos : ∀ s ∈ J, 1 + deriv V s ^ 2 ≠ 0 := fun s _ ↦ by positivity
  have hsqrt : ContDiffOn ℝ 1 (fun s ↦ Real.sqrt (1 + deriv V s ^ 2)) J :=
    (contDiffOn_const.add (hdV.pow 2)).sqrt hpos
  exact hdV.div hsqrt fun s hs ↦ Real.sqrt_ne_zero'.mpr (by positivity)

private lemma radialStationary_zeroFlux_rep_of_open {χ : ℝ} {U V : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : J.OrdConnected) (hJconv : Convex ℝ J) (hJpos : J ⊆ Set.Ioi 0)
    (hJgt : J ∈ 𝓝[>] (0 : ℝ)) (hU : ContDiffOn ℝ 2 U J) (hV : ContDiffOn ℝ 2 V J)
    (hode : ∀ r ∈ J, deriv (fun ρ ↦ ρ * deriv U ρ -
      χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) r = 0)
    (hflux : Tendsto
      (fun r ↦ r * (deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)))
      (𝓝[>] 0) (𝓝 0))
    {r₀ r : ℝ} (hr₀ : r₀ ∈ J) (hr : r ∈ J) :
    U r = U r₀ * Real.exp (χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) := by
  let F : ℝ → ℝ := fun ρ ↦
    ρ * deriv U ρ - χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)
  have hF_eq : ∀ ρ, F ρ = ρ * (deriv U ρ - χ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) :=
    fun ρ ↦ by simp only [F]; ring
  have hF_diff : DifferentiableOn ℝ F J := fun ρ hρ ↦
    (hasDerivAt_radialFlux hJo hU hV hρ).differentiableWithinAt
  have hF_const : ∀ ρ ∈ J, F ρ = F r₀ := fun ρ hρ ↦
    hJo.is_const_of_deriv_eq_zero hJconv.isPreconnected hF_diff hode hρ hr₀
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 (F r₀)) :=
    tendsto_const_nhds.congr' (mem_of_superset hJgt fun ρ hρ ↦ (hF_const ρ hρ).symm)
  have hflux' : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    hflux.congr (fun ρ ↦ (hF_eq ρ).symm)
  have hFr₀ : F r₀ = 0 := tendsto_nhds_unique hF_tend hflux'
  let g : ℝ → ℝ := fun s ↦ χ * (deriv V s / Real.sqrt (1 + deriv V s ^ 2))
  have hg_cont : ContinuousOn g J :=
    continuousOn_const.mul (contDiffOn_unitFlux_rad hJo hV).continuousOn
  have hU_has : ∀ s ∈ J, HasDerivWithinAt U (g s • U s) J s := by
    intro s hs
    obtain ⟨hUs, _⟩ := differentiableAt_of_contDiffOn_open_rad hJo hU hs
    have hFs : F s = 0 := (hF_const s hs).trans hFr₀
    have hs_pos : 0 < s := hJpos hs
    have hderiv_eq : deriv U s = g s * U s := by
      rw [hF_eq] at hFs
      rcases mul_eq_zero.mp hFs with hs0 | hzero
      · exact absurd hs0 hs_pos.ne'
      · have hq : deriv U s = χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2) :=
          sub_eq_zero.mp hzero
        rw [hq]
        simp only [g]
        ring
    rw [smul_eq_mul, ← hderiv_eq]
    exact hUs.hasDerivAt.hasDerivWithinAt
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg_cont hU_has hr₀ hr
  rw [smul_eq_mul, mul_comm] at hsol
  simpa only [g, intervalIntegral.integral_const_mul] using hsol

/-- **Radial stationary representation on `(0, ∞)`.** Every `C²` stationary radial profile
`(U, V)` on `(0, ∞)` satisfying the radial zero-flux ODE and the origin zero-flux limit admits
the exponential integral representation `U r = U r₀ * exp (χ * ∫_{r₀}^r V'/√(1 + V'²))`. -/
theorem radialStationary_zeroFlux_rep {χ : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioi 0)) (hV : ContDiffOn ℝ 2 V (Ioi 0))
    (hode : ∀ r > 0, deriv (fun ρ ↦ ρ * deriv U ρ -
      χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) r = 0)
    (hflux : Tendsto
      (fun r ↦ r * (deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)))
      (𝓝[>] 0) (𝓝 0))
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    U r = U r₀ * Real.exp (χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) :=
  radialStationary_zeroFlux_rep_of_open isOpen_Ioi ordConnected_Ioi (convex_Ioi 0)
    (Subset.refl _) self_mem_nhdsWithin hU hV hode hflux hr₀ hr

/-- Local-interval variant of `radialStationary_zeroFlux_rep` on `(0, R)` for `0 < R`. -/
theorem radialStationary_zeroFlux_rep_Ioo {χ R : ℝ} (hR : 0 < R) {U V : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 R)) (hV : ContDiffOn ℝ 2 V (Ioo 0 R))
    (hode : ∀ r ∈ Ioo 0 R, deriv (fun ρ ↦ ρ * deriv U ρ -
      χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) r = 0)
    (hflux : Tendsto
      (fun r ↦ r * (deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)))
      (𝓝[>] 0) (𝓝 0))
    {r₀ r : ℝ} (hr₀ : r₀ ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R) :
    U r = U r₀ * Real.exp (χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) :=
  radialStationary_zeroFlux_rep_of_open isOpen_Ioo ordConnected_Ioo (convex_Ioo 0 R)
    Ioo_subset_Ioi_self (Ioo_mem_nhdsGT hR) hU hV hode hflux hr₀ hr

private lemma contDiffOn_radial_Ioi {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {F : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hf : ContDiffOn ℝ 2 f Ω)
    (hsub : MapsTo (fun ρ : ℝ ↦ (ρ • polarRadial 0, (0 : ℝ))) (Ioi 0) Ω)
    (heq : ∀ ρ > 0, f (ρ • polarRadial 0, 0) = F ρ) :
    ContDiffOn ℝ 2 F (Ioi 0) := by
  have hγ : ContDiff ℝ 2 (fun ρ : ℝ ↦ (ρ • polarRadial 0, (0 : ℝ))) :=
    (contDiff_id.smul contDiff_const).prodMk contDiff_const
  exact (hf.comp hγ.contDiffOn hsub).congr fun ρ hρ ↦ (heq ρ hρ).symm

private lemma gradient_radial_polarFrame {F : ℝ → ℝ} {ρ φ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ F ‖q‖) (ρ • polarRadial φ)) :
    ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ F ‖q‖) (ρ • polarRadial φ) =
      deriv F ρ • polarRadial φ := by
  rw [gradient_polarFrame hρ.ne' hF]
  have hrad : (fun ρ' ↦ F ‖ρ' • polarRadial φ‖) =ᶠ[𝓝 ρ] F := by
    filter_upwards [Ioi_mem_nhds hρ] with ρ' hρ'
    simp [norm_smul, abs_of_pos hρ']
  have htang : (fun φ' ↦ F ‖ρ • polarRadial φ'‖) = fun _ ↦ F ρ := by
    funext φ'
    simp [norm_smul, abs_of_pos hρ]
  rw [hrad.deriv_eq, htang, deriv_const φ (F ρ), mul_zero, zero_smul, add_zero]

/-- **Radial stationary representation from the full 2D FLKS PDE.** A radial `C²` stationary
solution `(U ‖p‖, V ‖p‖)` on `{pt | 0 < ‖pt.1‖}` satisfying the origin zero-flux limit admits
the exact exponential integral representation on `(0, ∞)`. -/
theorem isFLKSSolutionOn_radialStationary_rep {χ : ℝ} {U V : ℝ → ℝ}
    (hsol : IsFLKSSolutionOn χ (fun pt ↦ U ‖pt.1‖) (fun pt ↦ V ‖pt.1‖) {pt | 0 < ‖pt.1‖})
    (hflux : Tendsto
      (fun r ↦ r * (deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)))
      (𝓝[>] 0) (𝓝 0))
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    U r = U r₀ * Real.exp (χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {pt | 0 < ‖pt.1‖}
  let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun pt ↦ U ‖pt.1‖
  let v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun pt ↦ V ‖pt.1‖
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_fst.norm
  rw [isFLKSSolutionOn_iff] at hsol
  have hmaps : MapsTo (fun ρ : ℝ ↦ (ρ • polarRadial 0, (0 : ℝ))) (Ioi 0) Ω := by
    intro ρ hρ
    simp only [Ω, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      norm_polarRadial, mul_one]
    exact hρ
  have hU : ContDiffOn ℝ 2 U (Ioi 0) :=
    contDiffOn_radial_Ioi hsol.1 hmaps fun ρ hρ ↦ by
      simp [norm_smul, abs_of_pos hρ]
  have hV : ContDiffOn ℝ 2 V (Ioi 0) :=
    contDiffOn_radial_Ioi hsol.2.1 hmaps fun ρ hρ ↦ by
      simp [norm_smul, abs_of_pos hρ]
  have hode : ∀ ρ > 0, deriv (fun s ↦ s * deriv U s -
      χ * s * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) ρ = 0 := by
    intro ρ hρ
    have hmem : ∀ {s : ℝ} {φ : ℝ}, 0 < s → (s • polarRadial φ, (0 : ℝ)) ∈ Ω := by
      intro s φ hs
      simp only [Ω, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
        norm_polarRadial, mul_one]
      exact hs
    have hu_at : ∀ {s : ℝ} {φ : ℝ}, 0 < s →
        ContDiffAt ℝ 2 (fun q ↦ u (q, 0)) (s • polarRadial φ) := by
      intro s φ hs
      change ContDiffAt ℝ 2 (u ∘ fun q : EuclideanSpace ℝ (Fin 2) ↦ (q, (0 : ℝ)))
        (s • polarRadial φ)
      exact (hsol.1.contDiffAt (hΩ.mem_nhds (hmem hs))).comp (s • polarRadial φ)
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hv_at : ∀ {s : ℝ} {φ : ℝ}, 0 < s →
        ContDiffAt ℝ 2 (fun q ↦ v (q, 0)) (s • polarRadial φ) := by
      intro s φ hs
      change ContDiffAt ℝ 2 (v ∘ fun q : EuclideanSpace ℝ (Fin 2) ↦ (q, (0 : ℝ)))
        (s • polarRadial φ)
      exact (hsol.2.1.contDiffAt (hΩ.mem_nhds (hmem hs))).comp (s • polarRadial φ)
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hflux_eval : ∀ {s : ℝ} {φ : ℝ}, 0 < s →
        flksFlux χ u v 0 (s • polarRadial φ) =
          (deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) •
            polarRadial φ := by
      intro s φ hs
      have hgu := gradient_radial_polarFrame (φ := φ) hs
        ((hu_at (φ := φ) hs).differentiableAt (by norm_num))
      have hgv := gradient_radial_polarFrame (φ := φ) hs
        ((hv_at (φ := φ) hs).differentiableAt (by norm_num))
      rw [flksFlux_def, hgu, hgv, fluxLimiter_def]
      have hnorm : ‖deriv V s • polarRadial φ‖ ^ 2 = deriv V s ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, norm_polarRadial, mul_one, sq_abs]
      have huval : u (s • polarRadial φ, 0) = U s := by
        simp [u, norm_smul, abs_of_pos hs]
      rw [hnorm, huval, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    have hF_diff : DifferentiableAt ℝ (flksFlux χ u v 0) (ρ • polarRadial 0) := by
      have h1 : DifferentiableAt ℝ (∇ (fun q ↦ u (q, 0))) (ρ • polarRadial 0) :=
        ((hu_at hρ).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have h2 : DifferentiableAt ℝ (fun q ↦ (χ * u (q, 0)) •
          fluxLimiter (∇ (fun q' ↦ v (q', 0)) q)) (ρ • polarRadial 0) :=
        (((hu_at hρ).differentiableAt (by norm_num)).const_mul χ).smul
          ((contDiff_fluxLimiter.contDiffAt.differentiableAt (by simp)).comp
            (ρ • polarRadial 0)
            (((hv_at hρ).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero))
      exact h1.sub h2
    have hdiv := eucDiv_polarFrame hρ.ne' hF_diff
    have hpde := (hsol.2.2 (ρ • polarRadial 0) 0 (hmem hρ)).1
    have hdt : deriv (fun s ↦ u (ρ • polarRadial 0, s)) 0 = 0 := by
      simp [u]
    rw [hdt] at hpde
    rw [← hpde] at hdiv
    let g : ℝ → ℝ := fun s ↦ deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)
    have hrad_ev : (fun s ↦ ⟪flksFlux χ u v 0 (s • polarRadial 0), polarRadial 0⟫_ℝ) =ᶠ[𝓝 ρ]
        g := by
      filter_upwards [Ioi_mem_nhds hρ] with s hs
      rw [hflux_eval hs, inner_smul_left, real_inner_self_eq_norm_sq, norm_polarRadial, one_pow,
        mul_one, conj_trivial]
    have htang_ev :
        (fun φ ↦ ⟪flksFlux χ u v 0 (ρ • polarRadial φ), polarTangent φ⟫_ℝ) = fun _ ↦ 0 := by
      funext φ
      rw [hflux_eval hρ, inner_smul_left, inner_polarRadial_polarTangent, mul_zero]
    have hrad_val : ⟪flksFlux χ u v 0 (ρ • polarRadial 0), polarRadial 0⟫_ℝ = g ρ :=
      hrad_ev.self_of_nhds
    rw [hrad_ev.deriv_eq, hrad_val, htang_ev, deriv_const', mul_zero, add_zero] at hdiv
    obtain ⟨hUρ, hdUρ⟩ := differentiableAt_of_contDiffOn_open_rad isOpen_Ioi hU hρ
    obtain ⟨_, hdVρ⟩ := differentiableAt_of_contDiffOn_open_rad isOpen_Ioi hV hρ
    have hg_diff : DifferentiableAt ℝ g ρ :=
      (hasDerivAt_flux1D_rad (χ := χ) hUρ hdUρ hdVρ).differentiableAt
    have hprod : HasDerivAt (fun s ↦ s * g s) (1 * g ρ + ρ * deriv g ρ) ρ :=
      (hasDerivAt_id ρ).mul hg_diff.hasDerivAt
    have heq_fun : (fun s ↦ s * deriv U s -
        χ * s * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) = fun s ↦ s * g s := by
      funext s; simp only [g]; ring
    rw [heq_fun, hprod.deriv]
    calc
      1 * g ρ + ρ * deriv g ρ = ρ * (deriv g ρ + ρ⁻¹ * g ρ) := by
        field_simp [hρ.ne']; ring
      _ = ρ * 0 := by rw [← hdiv]
      _ = 0 := mul_zero ρ
  exact radialStationary_zeroFlux_rep hU hV hode hflux hr₀ hr

/-- Any `C²` pair `(U, V)` on `[0, ∞)` automatically satisfies the zero-flux limit as `r → 0⁺`. -/
theorem tendsto_zeroFlux_of_contDiffOn_Ici (χ : ℝ) {U V : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ici 0)) (hV : ContDiffOn ℝ 2 V (Ici 0)) :
    Tendsto (fun r ↦ r * (deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  have hdU_cont : ContinuousOn (derivWithin U (Ici 0)) (Ici 0) :=
    hU.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hdV_cont : ContinuousOn (derivWithin V (Ici 0)) (Ici 0) :=
    hV.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Ici 0] 0 := nhdsWithin_mono 0 Ioi_subset_Ici_self
  have hU_tend : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
    (hU.continuousOn 0 self_mem_Ici).mono_left hle
  have hdU_tend : Tendsto (deriv U) (𝓝[>] 0) (𝓝 (derivWithin U (Ici 0) 0)) := by
    refine ((hdU_cont 0 self_mem_Ici).mono_left hle).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact derivWithin_of_mem_nhds (Ici_mem_nhds hr)
  have hdV_tend : Tendsto (deriv V) (𝓝[>] 0) (𝓝 (derivWithin V (Ici 0) 0)) := by
    refine ((hdV_cont 0 self_mem_Ici).mono_left hle).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact derivWithin_of_mem_nhds (Ici_mem_nhds hr)
  have hid_tend : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsqrt_tend : Tendsto (fun r ↦ Real.sqrt (1 + deriv V r ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (1 + derivWithin V (Ici 0) 0 ^ 2))) :=
    ((tendsto_const_nhds.add (hdV_tend.pow 2)).sqrt)
  have hsqrt_ne : Real.sqrt (1 + derivWithin V (Ici 0) 0 ^ 2) ≠ 0 := by positivity
  have hflux_tend : Tendsto
      (fun r ↦ deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)) (𝓝[>] 0)
      (𝓝 (derivWithin U (Ici 0) 0 -
        χ * U 0 * derivWithin V (Ici 0) 0 / Real.sqrt (1 + derivWithin V (Ici 0) 0 ^ 2))) :=
    hdU_tend.sub (((tendsto_const_nhds.mul hU_tend).mul hdV_tend).div hsqrt_tend hsqrt_ne)
  simpa using hid_tend.mul hflux_tend

/-- A stationary radial `C²` solution `(U ‖p‖, V ‖p‖)` defined on all of `ℝ²` automatically
satisfies the zero-flux limit at the origin and hence the exponential integral representation. -/
theorem isFLKSSolutionOn_radialStationary_univ_rep {χ : ℝ} {U V : ℝ → ℝ}
    (hsol : IsFLKSSolutionOn χ (fun pt ↦ U ‖pt.1‖) (fun pt ↦ V ‖pt.1‖) univ)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    U r = U r₀ * Real.exp (χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) := by
  have hcd := (isFLKSSolutionOn_iff _ _ _ _).mp hsol
  have hγ : ContDiff ℝ 2 (fun ρ : ℝ ↦ (ρ • polarRadial 0, (0 : ℝ))) :=
    (contDiff_id.smul contDiff_const).prodMk contDiff_const
  have hU_Ici : ContDiffOn ℝ 2 U (Ici 0) :=
    (hcd.1.comp hγ.contDiffOn (mapsTo_univ _ _)).congr fun ρ (hρ : 0 ≤ ρ) ↦ by
      simp [norm_smul, abs_of_nonneg hρ]
  have hV_Ici : ContDiffOn ℝ 2 V (Ici 0) :=
    (hcd.2.1.comp hγ.contDiffOn (mapsTo_univ _ _)).congr fun ρ (hρ : 0 ≤ ρ) ↦ by
      simp [norm_smul, abs_of_nonneg hρ]
  exact isFLKSSolutionOn_radialStationary_rep (hsol.mono (subset_univ _))
    (tendsto_zeroFlux_of_contDiffOn_Ici χ hU_Ici hV_Ici) hr₀ hr

/-- **Converse of the radial stationary representation.** For any `C²` radial profile `V` on
`(0, ∞)` and constant `U₀`, the exponential integral formula produces a `C²` profile on `(0, ∞)`
satisfying the stationary radial flux ODE and the origin zero-flux condition. -/
theorem radialStationary_integral_converse (χ U₀ : ℝ) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (Ioi 0)) :
    let U : ℝ → ℝ := fun r ↦
      U₀ * Real.exp (χ * ∫ s in (1 : ℝ)..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2))
    ContDiffOn ℝ 2 U (Ioi 0) ∧
    (∀ r > 0, deriv (fun ρ ↦ ρ * deriv U ρ -
      χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) r = 0) ∧
    Tendsto
      (fun r ↦ r * (deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  let q : ℝ → ℝ := fun s ↦ deriv V s / Real.sqrt (1 + deriv V s ^ 2)
  let I : ℝ → ℝ := fun r ↦ ∫ s in (1 : ℝ)..r, q s
  let U : ℝ → ℝ := fun r ↦ U₀ * Real.exp (χ * I r)
  have hq_cd : ContDiffOn ℝ 1 q (Ioi 0) := contDiffOn_unitFlux_rad isOpen_Ioi hV
  have hq_cont : ContinuousOn q (Ioi 0) := hq_cd.continuousOn
  have hI_has : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt I (q r) r := by
    intro r hr
    have hsub : uIcc (1 : ℝ) r ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset zero_lt_one hr
    exact intervalIntegral.integral_hasDerivAt_right (hq_cont.mono hsub).intervalIntegrable
      (hq_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hq_cont.continuousAt (Ioi_mem_nhds hr))
  have hI_cd : ContDiffOn ℝ 2 I (Ioi 0) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr ↦ (hI_has r hr).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    exact hq_cd.congr fun r hr ↦ (hI_has r hr).deriv
  have hU_cd : ContDiffOn ℝ 2 U (Ioi 0) :=
    contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hI_cd))
  have hU_deriv : ∀ r > 0, deriv U r = χ * U r * q r := by
    intro r hr
    have hexp := ((hI_has r hr).const_mul χ).exp
    have hUd : HasDerivAt U (U₀ * Real.exp (χ * I r) * (χ * q r)) r :=
      (hexp.const_mul U₀).congr_deriv (by ring)
    rw [hUd.deriv]
    simp only [U]
    ring
  have hzero : ∀ r > 0,
      deriv U r - χ * U r * deriv V r / Real.sqrt (1 + deriv V r ^ 2) = 0 := by
    intro r hr
    rw [hU_deriv r hr]
    simp only [q]
    ring
  refine ⟨hU_cd, fun r hr ↦ ?_, ?_⟩
  · have hev : (fun ρ ↦ ρ * deriv U ρ -
        χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hr] with ρ hρ
      rw [show ρ * deriv U ρ - χ * ρ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2) =
        ρ * (deriv U ρ - χ * U ρ * deriv V ρ / Real.sqrt (1 + deriv V ρ ^ 2)) by ring,
        hzero ρ hρ, mul_zero]
    rw [hev.deriv_eq, deriv_const']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hzero r hr, mul_zero]

/-- **Positivity and flux-limited exponential bounds.** Whenever `U` satisfies the exponential
integral representation with `U r₀ > 0`, `U r` stays strictly positive and satisfies
`U r₀ * exp (-|χ| |r - r₀|) ≤ U r ≤ U r₀ * exp (|χ| |r - r₀|)`. -/
theorem radialStationary_pos_and_bounds {χ : ℝ} {U V : ℝ → ℝ} {r₀ r : ℝ}
    (hrep : U r = U r₀ * Real.exp (χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)))
    (hU₀ : 0 < U r₀) :
    0 < U r ∧
    U r₀ * Real.exp (-|χ| * |r - r₀|) ≤ U r ∧
    U r ≤ U r₀ * Real.exp (|χ| * |r - r₀|) := by
  refine ⟨hrep ▸ mul_pos hU₀ (Real.exp_pos _), ?_⟩
  have hbound : ∀ s ∈ uIoc r₀ r, ‖deriv V s / Real.sqrt (1 + deriv V s ^ 2)‖ ≤ 1 := by
    intro s _
    have hpos : 0 < Real.sqrt (1 + deriv V s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)
  have hint : |∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)| ≤ |r - r₀| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hprod : |χ * ∫ s in r₀..r, deriv V s / Real.sqrt (1 + deriv V s ^ 2)| ≤ |χ| * |r - r₀| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hint (abs_nonneg χ)
  have habs := abs_le.mp hprod
  refine ⟨?_, ?_⟩
  · rw [hrep, neg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs.1) hU₀.le
  · rw [hrep]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs.2) hU₀.le

end Papers.arxiv_2606_25113
