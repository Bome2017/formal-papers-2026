module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.Biharmonic
public import Papers.arxiv_2608_00960.EnthalpyInverse
public import Papers.arxiv_2608_00960.StaggeredGrid

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Low-Mach Velocity-Divergence Constraint, Momentum, and Porous Drag

Multidimensional velocity-divergence constraint of the improved low-Mach enthalpy formulation on
`EuclideanSpace ℝ (Fin d)` (`TauCeti.PDE.{partialDeriv, spatialGrad, spatialDiv}`), enthalpy and
momentum transport identities, casewise solid/mushy/liquid divergence reductions with an explicit
unequal-density ($\rho^{\mathrm{S}} \ne \rho^{\mathrm{L}}$) non-vacuity witness, 1D similarity
equivalence, Carman–Kozeny drag bounds, and continuous/discrete quasi-1D shear-stress vanishing
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.materialDeriv`, `materialDeriv_def`, `materialDeriv_comp`,
  `lowMach_div_eq_materialDeriv_rho`, `lowMach_div_eq_materialDeriv_phi`,
  `noncons_enthalpy_eq_diffusion`
- `Papers.arxiv_2608_00960.lowMach_div_casewise_solid`, `lowMach_div_casewise_liquid`,
  `lowMach_div_casewise_mushy`, `lowMach_div_casewise`,
  `lowMach_div_casewise_mushy_ne_density_witness`, `lowMach_div_1d_similarity_eq`,
  `lowMach_div_1d_similarity_iff`
- `Papers.arxiv_2608_00960.momentum_noncons_component`, `carmanKozenyDrag_solid_eps`,
  `carmanKozenyDrag_pos_of_pos`, `carmanKozenyDrag_le_solid`,
  `carmanKozenyDrag_liquidFraction_bounds`, `viscousStressTensor_quasi1D_shear_eq_zero`,
  `viscousStress_zero_mu`, `discreteViscousY_quasi1D_eq_zero`, `discreteViscous_quasi1D_zero_mu`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`):
- `\label{eqn_mass_iLM}`, `\label{eqn_VM_eta}`: low-Mach velocity-divergence constraint,
  casewise reductions, unequal-density witness, and 1D similarity equivalence. Interior-regularity
  note: `\label{eqn_divu_casewise}` writes half-open branches matching the cell-centered lookup,
  whereas classical pointwise chain-rule evaluation in `lowMach_div_casewise_mushy` holds on the
  open mushy interior $h(t, x) \in (h^{\mathrm{sol}}, h^{\mathrm{liq}})$ where $\varphi(h)$ is
  $C^1$ (away from $\{h^{\mathrm{sol}}, h^{\mathrm{liq}}\}$ where $\varphi'(h)$ jumps).
- `\label{eqn_momentum}`, `\label{eq_viscy_fd}`: momentum transport, Carman–Kozeny drag, and
  continuous/discrete quasi-1D shear-stress vanishing.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set PaperLib.Analysis.PDE
open scoped Topology

/-! ### 1. Multidimensional Low-Mach Velocity-Divergence Constraint -/

section LowMachConstraint

/-- Material derivative $\frac{\mathrm{D}f}{\mathrm{D}t}(t, x) =
\partial_t f(t, x) + \mathbf{u}(t, x) \cdot \nabla f(t, x)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def materialDeriv (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun τ ↦ f τ x) t + inner ℝ (u t x) (spatialGrad (f t) x)

/-- Unfolding identity for `materialDeriv`. -/
lemma materialDeriv_def (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    materialDeriv d f u t x =
      deriv (fun τ ↦ f τ x) t + inner ℝ (u t x) (spatialGrad (f t) x) := by rfl

/-- Chain rule for the material derivative under scalar composition $g \circ f$. -/
theorem materialDeriv_comp (d : ℕ) {g : ℝ → ℝ} {g' : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : HasDerivAt g g' (f t x))
    (hft : DifferentiableAt ℝ (fun τ ↦ f τ x) t) (hfx : DifferentiableAt ℝ (f t) x) :
    materialDeriv d (fun τ y ↦ g (f τ y)) u t x = g' * materialDeriv d f u t x := by
  have hdt : HasDerivAt (fun τ ↦ g (f τ x)) (g' * deriv (fun τ ↦ f τ x) t) t :=
    hg.comp t hft.hasDerivAt
  have hdx : HasFDerivAt (fun y ↦ g (f t y)) (g' • fderiv ℝ (f t) x) x :=
    hg.comp_hasFDerivAt x hfx.hasFDerivAt
  have hgrad : spatialGrad (fun y ↦ g (f t y)) x = g' • spatialGrad (f t) x := by
    ext i; simp only [PiLp.smul_apply, spatialGrad_apply, partialDeriv_apply, hdx.fderiv,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [materialDeriv_def, materialDeriv_def, hdt.deriv, hgrad, inner_smul_right]; ring

/-- Velocity-divergence identity $\nabla \cdot \mathbf{u} =
-\frac{1}{\rho}\frac{\mathrm{D}\rho}{\mathrm{D}t}$ from mass conservation and $\rho(t, x) \ne 0$.
-/
theorem lowMach_div_eq_materialDeriv_rho (d : ℕ) {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ_ne : ρ t x ≠ 0) (hρx : DifferentiableAt ℝ (ρ t) x)
    (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ ρ τ x) t + spatialDiv (fun y ↦ ρ t y • u t y) x = 0) :
    spatialDiv (u t) x = -(1 / ρ t x) * materialDeriv d ρ u t x := by
  rw [spatialDiv_smul hρx hux] at hmass
  have hmat : ρ t x * spatialDiv (u t) x = -materialDeriv d ρ u t x := by
    rw [materialDeriv_def, real_inner_comm]; linarith
  field_simp [hρ_ne]; linarith

/-- General low-Mach velocity-divergence constraint
$\nabla \cdot \mathbf{u} = \frac{\rho^{\mathrm{S}} - \rho^{\mathrm{L}}}{\rho(\varphi)}
\frac{\mathrm{D}\varphi}{\mathrm{D}t}$. -/
theorem lowMach_div_eq_materialDeriv_phi (p : ThermophysicalParams) (d : ℕ)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ_ne : p.densityOfFraction (φ t x) ≠ 0)
    (hφt : DifferentiableAt ℝ (fun τ ↦ φ τ x) t) (hφx : DifferentiableAt ℝ (φ t) x)
    (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ p.densityOfFraction (φ τ x)) t +
      spatialDiv (fun y ↦ p.densityOfFraction (φ t y) • u t y) x = 0) :
    spatialDiv (u t) x =
      ((p.ρS - p.ρL) / p.densityOfFraction (φ t x)) * materialDeriv d φ u t x := by
  have hρ_deriv := p.hasDerivAt_densityOfFraction (φ t x)
  have hρx : DifferentiableAt ℝ (fun y ↦ p.densityOfFraction (φ t y)) x :=
    (hρ_deriv.comp_hasFDerivAt x hφx.hasFDerivAt).differentiableAt
  rw [lowMach_div_eq_materialDeriv_rho d (ρ := fun τ y ↦ p.densityOfFraction (φ τ y))
      hρ_ne hρx hux hmass, materialDeriv_comp d hρ_deriv hφt hφx]
  field_simp [hρ_ne]; ring

/-- Non-conservative enthalpy transport $\rho \frac{\mathrm{D}h}{\mathrm{D}t} =
Q_{\mathrm{diff}}$ from mass and conservative enthalpy balances. -/
theorem noncons_enthalpy_eq_diffusion (d : ℕ) {ρ h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {heatDiff : ℝ}
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t) (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t)
    (hρx : DifferentiableAt ℝ (ρ t) x) (hhx : DifferentiableAt ℝ (h t) x)
    (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ ρ τ x) t + spatialDiv (fun y ↦ ρ t y • u t y) x = 0)
    (henth : deriv (fun τ ↦ ρ τ x * h τ x) t +
      spatialDiv (fun y ↦ (ρ t y * h t y) • u t y) x = heatDiff) :
    ρ t x * materialDeriv d h u t x = heatDiff := by
  have hdt : deriv (fun τ ↦ ρ τ x * h τ x) t =
      deriv (fun τ ↦ ρ τ x) t * h t x + ρ t x * deriv (fun τ ↦ h τ x) t :=
    (hρt.hasDerivAt.mul hht.hasDerivAt).deriv
  have hρu : DifferentiableAt ℝ (fun y ↦ ρ t y • u t y) x := hρx.smul hux
  have hdiv_eq : spatialDiv (fun y ↦ (ρ t y * h t y) • u t y) x =
      inner ℝ (spatialGrad (h t) x) (ρ t x • u t x) +
        h t x * spatialDiv (fun y ↦ ρ t y • u t y) x := by
    rw [show (fun y ↦ (ρ t y * h t y) • u t y) = fun y ↦ h t y • (ρ t y • u t y) by
      ext y; rw [mul_comm, mul_smul], spatialDiv_smul hhx hρu]
  rw [hdt, hdiv_eq, inner_smul_right, real_inner_comm] at henth
  have hzero : (deriv (fun τ ↦ ρ τ x) t + spatialDiv (fun y ↦ ρ t y • u t y) x) * h t x = 0 := by
    rw [hmass, zero_mul]
  rw [materialDeriv_def]; linarith

private lemma lowMach_const_phi_div {p : ThermophysicalParams} {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hmass : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x))) t +
      spatialDiv (fun y ↦
        p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) • u t y) x = 0)
    (hux : DifferentiableAt ℝ (u t) x)
    (hφ_t : (fun τ ↦ p.liquidFractionOfEnthalpy (h τ x)) =ᶠ[𝓝 t] fun _ ↦ c)
    (hφ_x : (fun y ↦ p.liquidFractionOfEnthalpy (h t y)) =ᶠ[𝓝 x] fun _ ↦ c) :
    spatialDiv (u t) x = 0 := by
  have hφt := (hasDerivAt_const t c).congr_of_eventuallyEq hφ_t
  have hφx : HasFDerivAt (fun y ↦ p.liquidFractionOfEnthalpy (h t y))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const c x).congr_of_eventuallyEq hφ_x
  have hρ_pos : 0 < p.densityOfFraction (p.liquidFractionOfEnthalpy (h t x)) := by
    rw [hφ_t.eq_of_nhds]; exact p.densityOfFraction_pos hc0 hc1
  have hdiv := lowMach_div_eq_materialDeriv_phi p d
    (φ := fun τ y ↦ p.liquidFractionOfEnthalpy (h τ y)) hρ_pos.ne' hφt.differentiableAt
    hφx.differentiableAt hux hmass
  have hgrad0 : spatialGrad (fun y ↦ p.liquidFractionOfEnthalpy (h t y)) x = 0 := by
    ext i; simp [spatialGrad_apply, partialDeriv_apply, hφx.fderiv]
  rw [hdiv, materialDeriv_def, hφt.deriv, hgrad0, inner_zero_right, add_zero, mul_zero]

section Casewise

variable (p : ThermophysicalParams) (d : ℕ) {h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
  {x : EuclideanSpace ℝ (Fin d)}

/-- Casewise low-Mach velocity-divergence constraint in the open solid region
($h(t, x) < h^{\mathrm{sol}}$). -/
theorem lowMach_div_casewise_solid (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t)
    (hhx : DifferentiableAt ℝ (h t) x) (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x))) t +
      spatialDiv (fun y ↦
        p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) • u t y) x = 0)
    (hsol : h t x < p.hsol) : spatialDiv (u t) x = 0 :=
  lowMach_const_phi_div 0 le_rfl zero_le_one hmass hux
    ((hht.continuousAt.eventually (gt_mem_nhds hsol)).mono fun _ ↦
      p.liquidFractionOfEnthalpy_of_lt)
    ((hhx.continuousAt.eventually (gt_mem_nhds hsol)).mono fun _ ↦
      p.liquidFractionOfEnthalpy_of_lt)

/-- Casewise low-Mach velocity-divergence constraint in the open liquid region
($h(t, x) > h^{\mathrm{liq}}$). -/
theorem lowMach_div_casewise_liquid (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t)
    (hhx : DifferentiableAt ℝ (h t) x) (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x))) t +
      spatialDiv (fun y ↦
        p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) • u t y) x = 0)
    (hliq : p.hliq < h t x) : spatialDiv (u t) x = 0 :=
  lowMach_const_phi_div 1 zero_le_one le_rfl hmass hux
    ((hht.continuousAt.eventually (lt_mem_nhds hliq)).mono fun _ hτ ↦
      p.liquidFractionOfEnthalpy_of_ge hτ.le)
    ((hhx.continuousAt.eventually (lt_mem_nhds hliq)).mono fun _ hy ↦
      p.liquidFractionOfEnthalpy_of_ge hy.le)

/-- Casewise low-Mach velocity-divergence constraint at interior mushy states
$h(t, x) \in (h^{\mathrm{sol}}, h^{\mathrm{liq}})$, where $\varphi(h)$ is $C^1$ (away from the
solidus and liquidus phase boundaries $h \in \{h^{\mathrm{sol}}, h^{\mathrm{liq}}\}$ at which
$\varphi'(h)$ exhibits one-sided jumps). -/
theorem lowMach_div_casewise_mushy {heatDiff : ℝ}
    (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t) (hhx : DifferentiableAt ℝ (h t) x)
    (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x))) t +
      spatialDiv (fun y ↦
        p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) • u t y) x = 0)
    (henth : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x)) * h τ x) t +
      spatialDiv (fun y ↦ (p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) * h t y) •
        u t y) x = heatDiff)
    (hmush : h t x ∈ Ioo p.hsol p.hliq) :
    spatialDiv (u t) x =
      ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * heatDiff := by
  let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y ↦ p.liquidFractionOfEnthalpy (h τ y)
  let ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y ↦ p.densityOfFraction (φ τ y)
  have hφ_mem := p.liquidFractionOfEnthalpy_mem_Icc (h t x)
  have hρ_ne : ρ t x ≠ 0 := (p.densityOfFraction_pos hφ_mem.1 hφ_mem.2).ne'
  have hdφ := p.hasDerivAt_liquidFractionOfEnthalpy hmush
  have hφt : DifferentiableAt ℝ (fun τ ↦ φ τ x) t :=
    (hdφ.comp t hht.hasDerivAt : HasDerivAt (fun τ ↦ φ τ x) _ t).differentiableAt
  have hφx : DifferentiableAt ℝ (φ t) x :=
    (hdφ.comp_hasFDerivAt x hhx.hasFDerivAt).differentiableAt
  have hρ_deriv := p.hasDerivAt_densityOfFraction (φ t x)
  have hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t :=
    (hρ_deriv.comp t hφt.hasDerivAt : HasDerivAt (fun τ ↦ ρ τ x) _ t).differentiableAt
  have hρx : DifferentiableAt ℝ (ρ t) x :=
    (hρ_deriv.comp_hasFDerivAt x hφx.hasFDerivAt).differentiableAt
  have hdiv := lowMach_div_eq_materialDeriv_phi p d hρ_ne hφt hφx hux hmass
  have hmat_φ : materialDeriv d φ u t x =
      (ρ t x ^ 2 / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * materialDeriv d h u t x :=
    materialDeriv_comp d hdφ hht hhx
  have hmat_h := noncons_enthalpy_eq_diffusion d hρt hht hρx hhx hux hmass henth
  have hρL := p.hρL.ne'; have hρS := p.hρS.ne'
  have hA := p.effectiveHeatCap_ne_zero; have hΔ := p.ΔT_ne_zero
  calc spatialDiv (u t) x
      = ((p.ρS - p.ρL) / ρ t x) * ((ρ t x ^ 2 / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) *
          materialDeriv d h u t x) := by rw [hdiv, hmat_φ]
    _ = ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) *
          (ρ t x * materialDeriv d h u t x) := by field_simp [hρ_ne, hρL, hρS, hA, hΔ]
    _ = ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * heatDiff := by rw [hmat_h]

/-- Combined casewise low-Mach velocity-divergence constraint across open solid, mushy, and liquid
regions, together with $h^{\mathrm{liq}} - h^{\mathrm{sol}} = A\,\Delta T$. -/
theorem lowMach_div_casewise {heatDiff : ℝ}
    (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t) (hhx : DifferentiableAt ℝ (h t) x)
    (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x))) t +
      spatialDiv (fun y ↦
        p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) • u t y) x = 0)
    (henth : deriv (fun τ ↦ p.densityOfFraction (p.liquidFractionOfEnthalpy (h τ x)) * h τ x) t +
      spatialDiv (fun y ↦ (p.densityOfFraction (p.liquidFractionOfEnthalpy (h t y)) * h t y) •
        u t y) x = heatDiff) :
    p.hliq - p.hsol = p.effectiveHeatCap * p.ΔT ∧
      (h t x < p.hsol → spatialDiv (u t) x = 0) ∧
      (h t x ∈ Ioo p.hsol p.hliq →
        spatialDiv (u t) x =
          ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * heatDiff) ∧
      (p.hliq < h t x → spatialDiv (u t) x = 0) :=
  ⟨p.hliq_sub_hsol, lowMach_div_casewise_solid p d hht hhx hux hmass,
    lowMach_div_casewise_mushy p d hht hhx hux hmass henth,
    lowMach_div_casewise_liquid p d hht hhx hux hmass⟩

end Casewise

/-- Concrete unequal-density ($\rho^{\mathrm{S}} \ne \rho^{\mathrm{L}}$) non-vacuity witness on
the low-density-ratio aluminum benchmark (`aluminumLowRatio`) in two spatial dimensions: smooth
temperature, enthalpy, liquid-fraction, and velocity fields at an interior mushy state jointly
satisfy the hypotheses of `lowMach_div_eq_materialDeriv_phi` and `lowMach_div_casewise_mushy`
with strictly positive Fourier heat diffusion $\nabla \cdot (\kappa^{\mathrm{M}} \nabla T) > 0$
and nonzero velocity divergence $\nabla \cdot \mathbf{u} < 0$. -/
theorem lowMach_div_casewise_mushy_ne_density_witness :
    let p := (aluminumLowRatio 10 (by norm_num) (by norm_num)).toThermophysicalParams
    ∃ (T h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (heatDiff : ℝ),
      let φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ y ↦ p.liquidFractionOfEnthalpy (h τ y)
      p.ρS ≠ p.ρL ∧ (∀ τ y, h τ y = p.enthalpyImproved (T τ y)) ∧ h 0 0 ∈ Ioo p.hsol p.hliq ∧
      DifferentiableAt ℝ (fun τ ↦ h τ 0) 0 ∧ DifferentiableAt ℝ (h 0) 0 ∧
      DifferentiableAt ℝ (fun τ ↦ φ τ 0) 0 ∧ DifferentiableAt ℝ (φ 0) 0 ∧
      DifferentiableAt ℝ (u 0) 0 ∧
      deriv (fun τ ↦ p.densityOfFraction (φ τ 0)) 0 +
        spatialDiv (fun y ↦ p.densityOfFraction (φ 0 y) • u 0 y) 0 = 0 ∧
      heatDiff = spatialDiv (fun y ↦ p.κM • spatialGrad (T 0) y) 0 ∧
      deriv (fun τ ↦ p.densityOfFraction (φ τ 0) * h τ 0) 0 +
        spatialDiv (fun y ↦ (p.densityOfFraction (φ 0 y) * h 0 y) • u 0 y) 0 = heatDiff ∧
      0 < heatDiff ∧
      spatialDiv (u 0) 0 =
        ((p.ρS - p.ρL) / p.densityOfFraction (φ 0 0)) * materialDeriv 2 φ u 0 0 ∧
      spatialDiv (u 0) 0 =
        ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * heatDiff ∧
      spatialDiv (u 0) 0 < 0 := by
  intro p
  have hρ_lt : p.ρS < p.ρL := by
    change (aluminumLowRatio 10 _ _).ρS < (aluminumLowRatio 10 _ _).ρL
    rw [aluminumLowRatio_def, aluminumBase_ρS, aluminumBase_ρL]; norm_num
  let Tm : ℝ := 933.6
  have hTm : Tm ∈ Ioo p.Tsol p.Tliq := by
    change Tm ∈ Ioo (aluminumLowRatio 10 _ _).Tsol (aluminumLowRatio 10 _ _).Tliq
    rw [aluminumLowRatio_def, aluminumBase_Tsol, aluminumBase_Tliq]; constructor <;> norm_num [Tm]
  have hΓ_pos : 0 < p.Γ Tm := p.Γ_pos hTm.1.le hTm.2.le
  let a : ℝ := p.κM / p.Γ Tm
  let c : ℝ := ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) * p.κM
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun τ y ↦ Tm + a * τ + (1 / 2 : ℝ) * (proj0 y * proj0 y)
  let h : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ y ↦ p.enthalpyImproved (T τ y)
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ y ↦ (c / 2) • y
  refine ⟨T, h, u, p.κM, ?_⟩; intro φ
  have hT00 : T 0 0 = Tm := by simp [T]
  have hmush : h 0 0 ∈ Ioo p.hsol p.hliq := by
    simp only [h, hT00]
    exact ⟨p.enthalpyImproved_Tsol ▸ p.strictMono_enthalpyImproved hTm.1,
      p.enthalpyImproved_Tliq ▸ p.strictMono_enthalpyImproved hTm.2⟩
  have hTt : HasDerivAt (fun τ ↦ T τ 0) a 0 := by
    rw [show (fun τ ↦ T τ 0) = fun τ ↦ Tm + a * τ by ext τ; simp [T]]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add Tm
  have hTy_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2), HasFDerivAt (T 0) ((proj0 y) • proj0) y :=
    fun y ↦ by
      have hp : HasFDerivAt proj0 proj0 y := proj0.hasFDerivAt
      have hsq : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * (proj0 z * proj0 z)) ((proj0 y) • proj0) y :=
        (((hp.mul hp : HasFDerivAt (fun z ↦ proj0 z * proj0 z) _ y).const_mul
          (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [smul_eq_mul]; ring))
      exact (hsq.const_add (Tm + a * 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_h : HasDerivAt p.enthalpyImproved (p.enthalpyDeriv Tm) (T 0 0) :=
    hT00.symm ▸ p.hasDerivAt_enthalpyImproved_of_mem hTm
  have hht_deriv : HasDerivAt (fun τ ↦ h τ 0) (p.enthalpyDeriv Tm * a) 0 := hd_h.comp (0 : ℝ) hTt
  have hhx : DifferentiableAt ℝ (h 0) 0 :=
    (hd_h.comp_hasFDerivAt 0 (hTy_fderiv 0)).differentiableAt
  have hdφ := p.hasDerivAt_liquidFractionOfEnthalpy hmush
  have hφt : DifferentiableAt ℝ (fun τ ↦ φ τ 0) 0 := (hdφ.comp (0 : ℝ) hht_deriv).differentiableAt
  have hφx : DifferentiableAt ℝ (φ 0) 0 :=
    (hdφ.comp_hasFDerivAt 0 hhx.hasFDerivAt).differentiableAt
  have hux : DifferentiableAt ℝ (u 0) 0 := differentiableAt_id.const_smul (c / 2)
  have hdiv_u : spatialDiv (u 0) 0 = c := by
    rw [spatialDiv_apply, Fin.sum_univ_two]
    have hi (i : Fin 2) : partialDeriv i (fun y ↦ (u 0 y) i) 0 = c / 2 := by
      change partialDeriv i (fun y ↦ ((c / 2) • EuclideanSpace.proj (𝕜 := ℝ) i) y) 0 = c / 2
      rw [partialDeriv_clm]; simp [EuclideanSpace.single]
    rw [hi 0, hi 1]; ring
  have hρ_ev : (fun τ ↦ p.densityOfFraction (φ τ 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun τ ↦ p.mushyDensity (T τ 0) := by
    filter_upwards [hTt.continuousAt.eventually (hT00.symm ▸ Ioo_mem_nhds hTm.1 hTm.2)] with τ hτ
    simp only [φ, h, p.liquidFractionOfEnthalpy_enthalpyImproved]
    exact (p.mushyDensity_eq_densityOfFraction hτ.1.le hτ.2.le).symm
  have hρt_deriv : HasDerivAt (fun τ ↦ p.densityOfFraction (φ τ 0)) (p.ρT * a) 0 :=
    (((hT00.symm ▸ p.hasDerivAt_mushyDensity Tm).comp (0 : ℝ) hTt :
      HasDerivAt (fun τ ↦ p.mushyDensity (T τ 0)) (p.ρT * a) 0)).congr_of_eventuallyEq hρ_ev
  have hρ00 : p.densityOfFraction (φ 0 0) = p.mushyDensity Tm := by rw [hρ_ev.eq_of_nhds, hT00]
  have hρx : DifferentiableAt ℝ (fun y ↦ p.densityOfFraction (φ 0 y)) 0 :=
    ((p.hasDerivAt_densityOfFraction (φ 0 0)).comp_hasFDerivAt 0 hφx.hasFDerivAt).differentiableAt
  have hu00 : u 0 0 = 0 := by simp [u]
  have hmass : deriv (fun τ ↦ p.densityOfFraction (φ τ 0)) 0 +
      spatialDiv (fun y ↦ p.densityOfFraction (φ 0 y) • u 0 y) 0 = 0 := by
    rw [hρt_deriv.deriv, spatialDiv_smul hρx hux, hu00, inner_zero_right, zero_add, hdiv_u, hρ00]
    have hρm := (p.mushyDensity_pos hTm.1.le hTm.2.le).ne'
    have hρL0 := p.hρL.ne'; have hρS0 := p.hρS.ne'
    have hA0 := p.effectiveHeatCap_ne_zero; have hΔ0 := p.ΔT_ne_zero
    simp only [a, c, p.Γ_def, p.ρT_def]; field_simp [hρm, hρL0, hρS0, hA0, hΔ0]; ring
  have hheat_eq : p.κM = spatialDiv (fun y ↦ p.κM • spatialGrad (T 0) y) 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_two, show (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (p.κM • spatialGrad (T 0) y) 0) = fun y ↦ (p.κM • proj0) y from funext fun y ↦ by
        simp [spatialGrad_apply, partialDeriv_apply, (hTy_fderiv y).fderiv, proj0,
          EuclideanSpace.single],
      show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p.κM • spatialGrad (T 0) y) 1) = fun _ ↦ 0 from
        funext fun y ↦ by simp [spatialGrad_apply, partialDeriv_apply, (hTy_fderiv y).fderiv,
          proj0, EuclideanSpace.single],
      partialDeriv_clm, partialDeriv_const]
    simp [proj0, EuclideanSpace.single]
  have henth : deriv (fun τ ↦ p.densityOfFraction (φ τ 0) * h τ 0) 0 +
      spatialDiv (fun y ↦ (p.densityOfFraction (φ 0 y) * h 0 y) • u 0 y) 0 = p.κM := by
    rw [← noncons_enthalpy_eq_diffusion 2 (ρ := fun τ y ↦ p.densityOfFraction (φ τ y))
      hρt_deriv.differentiableAt hht_deriv.differentiableAt hρx hhx hux hmass rfl,
      materialDeriv_def, hu00, inner_zero_left, add_zero, hht_deriv.deriv, hρ00, ← mul_assoc,
      p.mushyDensity_mul_enthalpyDeriv_eq_Γ hTm.1.le hTm.2, mul_div_cancel₀ _ hΓ_pos.ne']
  have hρ00_ne : p.densityOfFraction (φ 0 0) ≠ 0 :=
    hρ00 ▸ (p.mushyDensity_pos hTm.1.le hTm.2.le).ne'
  have hc_neg : spatialDiv (u 0) 0 < 0 := by
    rw [hdiv_u]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hρ_lt)
      (mul_pos (mul_pos (mul_pos p.hρL p.hρS) p.effectiveHeatCap_pos) p.ΔT_pos)) p.hκM
  exact ⟨hρ_lt.ne, fun _ _ ↦ rfl, hmush, hht_deriv.differentiableAt, hhx, hφt, hφx, hux,
    hmass, hheat_eq, henth, p.hκM,
    lowMach_div_eq_materialDeriv_phi p 2 hρ00_ne hφt hφx hux hmass,
    lowMach_div_casewise_mushy p 2 hht_deriv.differentiableAt hhx hux hmass henth hmush, hc_neg⟩

/-- One-dimensional similarity evaluation of $\nabla \cdot \mathbf{u}$ and
$\nabla \cdot (\kappa^{\mathrm{M}} \nabla T)$ on `EuclideanSpace ℝ (Fin 1)` for $t > 0$ and
$\eta = x / (2 \sqrt{t})$. -/
theorem lowMach_div_1d_similarity_eq (p : ThermophysicalParams) {t x : ℝ} (ht : 0 < t)
    {V ΘM : ℝ → ℝ} (hV : DifferentiableAt ℝ V (x / (2 * √t)))
    (hΘM₁ : ∀ᶠ z in 𝓝 (x / (2 * √t)), DifferentiableAt ℝ ΘM z)
    (hΘM₂ : DifferentiableAt ℝ (deriv ΘM) (x / (2 * √t))) :
    let x_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ x
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ WithLp.toLp 2 fun _ ↦ V (y 0 / (2 * √t)) / √t
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ΘM (y 0 / (2 * √t))
    spatialDiv u x_vec = deriv V (x / (2 * √t)) / (2 * t) ∧
      spatialDiv (fun y ↦ p.κM • spatialGrad T y) x_vec =
        p.κM * deriv (deriv ΘM) (x / (2 * √t)) / (4 * t) := by
  intro x_vec u T
  have hsq : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'; have htsq : √t ^ 2 = t := Real.sq_sqrt ht.le
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hcoord_cont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / (2 * √t) :=
    coord0.continuous.div_const _
  have hη : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 / (2 * √t))
        ((1 / (2 * √t)) • coord0) y := fun y ↦
    (coord0.hasFDerivAt.const_mul (1 / (2 * √t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by change z 0 / (2 * √t) = 1 / (2 * √t) * z 0; ring)
  have hsingle : coord0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    simp [coord0, EuclideanSpace.single]
  have hx0 : x_vec 0 / (2 * √t) = x / (2 * √t) := rfl
  refine ⟨?_, ?_⟩
  · have hv1 : HasDerivAt (fun s ↦ V s / √t) (deriv V (x / (2 * √t)) / √t) (x_vec 0 / (2 * √t)) :=
      hx0 ▸ hV.hasDerivAt.div_const √t
    have hu0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ u y 0)
        ((deriv V (x / (2 * √t)) / (2 * t)) • coord0) x_vec := by
      refine (hv1.comp_hasFDerivAt x_vec (hη x_vec)).congr_fderiv ?_
      rw [smul_smul]; congr 1; field_simp [hsq]; rw [htsq]; ring
    rw [spatialDiv_apply, Fin.sum_univ_one, partialDeriv_apply, hu0.fderiv]; simp [hsingle]
  · have hnb : ∀ᶠ y in 𝓝 x_vec, DifferentiableAt ℝ ΘM (y 0 / (2 * √t)) :=
      hcoord_cont.continuousAt.eventually (by simpa [hx0] using hΘM₁)
    have hflux_ev : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (p.κM • spatialGrad T y) 0) =ᶠ[𝓝 x_vec]
        fun y ↦ p.κM * deriv ΘM (y 0 / (2 * √t)) / (2 * √t) := by
      filter_upwards [hnb] with y hy
      have hTf : HasFDerivAt T ((deriv ΘM (y 0 / (2 * √t))) • ((1 / (2 * √t)) • coord0)) y :=
        hy.hasDerivAt.comp_hasFDerivAt y (hη y)
      simp only [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply, partialDeriv_apply, hTf.fderiv,
        FunLike.coe_smul, Pi.smul_apply, hsingle]; ring
    have hΘ2' : HasDerivAt (fun s ↦ p.κM * deriv ΘM s / (2 * √t))
        (p.κM * deriv (deriv ΘM) (x / (2 * √t)) / (2 * √t)) (x_vec 0 / (2 * √t)) :=
      hx0 ▸ (hΘM₂.hasDerivAt.const_mul p.κM).div_const (2 * √t)
    have hcomp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
        p.κM * deriv ΘM (y 0 / (2 * √t)) / (2 * √t))
        ((p.κM * deriv (deriv ΘM) (x / (2 * √t)) / (4 * t)) • coord0) x_vec := by
      refine (hΘ2'.comp_hasFDerivAt x_vec (hη x_vec)).congr_fderiv ?_
      rw [smul_smul]; congr 1; field_simp [hsq]; rw [htsq]; ring
    rw [spatialDiv_apply, Fin.sum_univ_one, partialDeriv_congr_nhds 0 hflux_ev,
      partialDeriv_apply, hcomp2.fderiv]; simp [hsingle]

/-- Exact equivalence between the mushy low-Mach constraint in 1D similarity coordinates and the
similarity ODE $V_\eta = -\frac{\rho_T \kappa^{\mathrm{M}}}{2 \rho^{\mathrm{L}} \rho^{\mathrm{S}}
A}\,\Theta^{\mathrm{M}}_{\eta\eta}$. -/
theorem lowMach_div_1d_similarity_iff (p : ThermophysicalParams) {t x : ℝ} (ht : 0 < t)
    {V ΘM : ℝ → ℝ} (hV : DifferentiableAt ℝ V (x / (2 * √t)))
    (hΘM₁ : ∀ᶠ z in 𝓝 (x / (2 * √t)), DifferentiableAt ℝ ΘM z)
    (hΘM₂ : DifferentiableAt ℝ (deriv ΘM) (x / (2 * √t))) :
    let x_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ x
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ WithLp.toLp 2 fun _ ↦ V (y 0 / (2 * √t)) / √t
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ΘM (y 0 / (2 * √t))
    (spatialDiv u x_vec =
      ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) *
        spatialDiv (fun y ↦ p.κM • spatialGrad T y) x_vec) ↔
      deriv V (x / (2 * √t)) =
        -(p.ρT * p.κM) / (2 * p.ρL * p.ρS * p.effectiveHeatCap) *
          deriv (deriv ΘM) (x / (2 * √t)) := by
  intro x_vec u T
  obtain ⟨hu_eq, hT_eq⟩ := lowMach_div_1d_similarity_eq p ht hV hΘM₁ hΘM₂
  rw [hu_eq, hT_eq, p.ρT_def]
  have ht_ne := ht.ne'; have hΔ_ne := p.ΔT_ne_zero; have hρL_ne := p.hρL.ne'
  have hρS_ne := p.hρS.ne'; have hA_ne := p.effectiveHeatCap_ne_zero
  constructor <;> intro h
  · have hmul := congrArg (· * (2 * t)) h
    have hlhs : deriv V (x / (2 * √t)) / (2 * t) * (2 * t) = deriv V (x / (2 * √t)) := by
      field_simp [ht_ne]
    have hrhs : ((p.ρS - p.ρL) / (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) *
        (p.κM * deriv (deriv ΘM) (x / (2 * √t)) / (4 * t)) * (2 * t) =
        -((p.ρL - p.ρS) / p.ΔT * p.κM) / (2 * p.ρL * p.ρS * p.effectiveHeatCap) *
          deriv (deriv ΘM) (x / (2 * √t)) := by
      field_simp [ht_ne, hΔ_ne, hρL_ne, hρS_ne, hA_ne]; ring
    linarith
  · rw [h]; field_simp [ht_ne, hΔ_ne, hρL_ne, hρS_ne, hA_ne]; ring

end LowMachConstraint

/-! ### 2. Momentum Equation, Carman–Kozeny Drag, and Quasi-1D Shear Stress -/

section MomentumAndDrag

/-- Componentwise conservative-to-nonconservative momentum identity: from mass conservation,
$\partial_t (\rho u_j) + \nabla \cdot (\rho u_j \mathbf{u}) =
\rho \frac{\mathrm{D}u_j}{\mathrm{D}t}$. -/
theorem momentum_noncons_component (d : ℕ) (j : Fin d)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t)
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ x j) t) (hρx : DifferentiableAt ℝ (ρ t) x)
    (hux : DifferentiableAt ℝ (u t) x)
    (hmass : deriv (fun τ ↦ ρ τ x) t + spatialDiv (fun y ↦ ρ t y • u t y) x = 0) :
    deriv (fun τ ↦ ρ τ x * u τ x j) t +
        spatialDiv (fun y ↦ (ρ t y * u t y j) • u t y) x =
      ρ t x * materialDeriv d (fun τ y ↦ u τ y j) u t x :=
  (noncons_enthalpy_eq_diffusion d (h := fun τ y ↦ u τ y j) hρt hut hρx
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hux) hux hmass rfl).symm

/-- Solid-limit Carman–Kozeny drag at $\varepsilon = 10^{-3}$:
$B_d(\rho/\Delta t, 10^{-3}, 1) = 1000 (\rho / \Delta t)$. -/
theorem carmanKozenyDrag_solid_eps (ρ Δt : ℝ) :
    carmanKozenyDrag (ρ / Δt) (1 / 1000) 1 = 1000 * (ρ / Δt) := by
  rw [carmanKozenyDrag_one]; ring

/-- Strict positivity of `carmanKozenyDrag` for $C_d > 0$, $\varepsilon > 0$, and
$\varphi^{\mathrm{S}} \in (0, 1]$. -/
theorem carmanKozenyDrag_pos_of_pos {Cd ε φS : ℝ}
    (hCd : 0 < Cd) (hε : 0 < ε) (hφ0 : 0 < φS) (hφ1 : φS ≤ 1) :
    0 < carmanKozenyDrag Cd ε φS := by
  rw [carmanKozenyDrag_def]
  exact div_pos (mul_pos hCd (sq_pos_of_pos hφ0))
    (by linarith [pow_nonneg (sub_nonneg.mpr hφ1) 3])

/-- Solid-limit upper bound $B_d(C_d, \varepsilon, \varphi^{\mathrm{S}}) \le C_d / \varepsilon$
for $C_d \ge 0$, $\varepsilon > 0$, and $\varphi^{\mathrm{S}} \in [0, 1]$. -/
theorem carmanKozenyDrag_le_solid {Cd ε φS : ℝ}
    (hCd : 0 ≤ Cd) (hε : 0 < ε) (hφ0 : 0 ≤ φS) (hφ1 : φS ≤ 1) :
    carmanKozenyDrag Cd ε φS ≤ Cd / ε := by
  rw [carmanKozenyDrag_def]
  have hden_pos : 0 < (1 - φS) ^ 3 + ε := by linarith [pow_nonneg (sub_nonneg.mpr hφ1) 3]
  have hden : ε ≤ (1 - φS) ^ 3 + ε := by linarith [pow_nonneg (sub_nonneg.mpr hφ1) 3]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hCd (by nlinarith))
    hden_pos.le).trans (div_le_div_of_nonneg_left hCd hε hden)

/-- Boundedness of `carmanKozenyDrag` in terms of liquid fraction $\varphi \in [0, 1]$ at
$\varepsilon = 10^{-3}$ and $C_d = \rho / \Delta t$. -/
theorem carmanKozenyDrag_liquidFraction_bounds {ρ Δt φ : ℝ}
    (hρ : 0 ≤ ρ) (hΔt : 0 < Δt) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    0 ≤ carmanKozenyDrag (ρ / Δt) (1 / 1000) (1 - φ) ∧
      carmanKozenyDrag (ρ / Δt) (1 / 1000) (1 - φ) ≤ 1000 * (ρ / Δt) := by
  have hCd := div_nonneg hρ hΔt.le; have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  refine ⟨carmanKozenyDrag_nonneg hCd hε (by linarith [hφ.1]), ?_⟩
  simpa only [div_div_eq_mul_div, div_one, mul_comm (ρ / Δt) (1000 : ℝ)] using
    carmanKozenyDrag_le_solid hCd hε (sub_nonneg.mpr hφ.2) (by linarith [hφ.1])

/-- Quasi-1D vanishing of the off-diagonal shear components of `viscousStressTensor` when
$u_1 \equiv 0$ and $u_0(x, y) = u_1(x)$ depends only on the first coordinate. -/
theorem viscousStressTensor_quasi1D_shear_eq_zero (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₁ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    viscousStressTensor μ (fun z ↦ WithLp.toLp 2 ![u₁ (z 0), 0]) q 0 1 = 0 ∧
      viscousStressTensor μ (fun z ↦ WithLp.toLp 2 ![u₁ (z 0), 0]) q 1 0 = 0 := by
  have hpy : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ (y 0)) q = 0 := by
    by_cases hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ (y 0)) q
    · let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      have hL : HasFDerivAt (fun s : ℝ ↦ q + L s) L 0 := L.hasFDerivAt.const_add q
      have hq0 : q + L 0 = q := by simp [L]
      have hdf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ (y 0))
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ (y 0)) q) (q + L 0) := by
        rw [hq0]; exact hdiff.hasFDerivAt
      have hconst : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ (y 0)) ∘ fun s ↦ q + L s) =
          fun _ ↦ u₁ (q 0) := by ext s; simp [L, EuclideanSpace.single]
      have hzero := (hdf.comp (0 : ℝ) hL).unique (hconst ▸ hasFDerivAt_const (u₁ (q 0)) 0)
      simpa [partialDeriv_apply, L] using DFunLike.congr_fun hzero 1
    · rw [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hdiff]; simp
  rw [viscousStressTensor_apply_01, viscousStressTensor_apply_10]
  change μ q * (partialDeriv 1 (fun y ↦ u₁ (y 0)) q + partialDeriv 0 (fun _ ↦ (0 : ℝ)) q) = 0 ∧
    μ q * (partialDeriv 0 (fun _ ↦ (0 : ℝ)) q + partialDeriv 1 (fun y ↦ u₁ (y 0)) q) = 0
  rw [hpy, partialDeriv_const]; constructor <;> ring

/-- Global zero-viscosity vanishing of `viscousStressTensor` when $\mu \equiv 0$. -/
theorem viscousStress_zero_mu (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) :
    viscousStressTensor (fun _ ↦ 0) u q = 0 :=
  viscousStressTensor_eq_zero_of_mu_zero rfl

/-- Discrete quasi-1D vanishing of `discreteViscousY` when $v \equiv 0$ and $u_{i,j} = u_1(i)$. -/
theorem discreteViscousY_quasi1D_eq_zero (g : StaggeredGrid2D)
    (μc μn : ZMod g.Nx × ZMod g.Ny → ℝ) (u₁ : ZMod g.Nx → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousY g μc μn (fun d ↦ u₁ d.1) (fun _ ↦ 0) c = 0 := by
  rw [discreteViscousY_def]; ring

/-- Discrete zero-viscosity vanishing of `discreteViscousX` and `discreteViscousY` when
$\mu_c \equiv 0$ and $\mu_n \equiv 0$. -/
theorem discreteViscous_quasi1D_zero_mu (g : StaggeredGrid2D)
    (u v : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousX g (fun _ ↦ 0) (fun _ ↦ 0) u v c = 0 ∧
      discreteViscousY g (fun _ ↦ 0) (fun _ ↦ 0) u v c = 0 := by
  rw [discreteViscousX_def, discreteViscousY_def]; constructor <;> ring

end MomentumAndDrag

end Papers.arxiv_2608_00960
