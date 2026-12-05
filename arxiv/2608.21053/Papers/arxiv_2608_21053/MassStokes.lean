module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.HeatKernel
public import Papers.arxiv_2608_21053.HopfIdentities

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Topology.Algebra.Module.Alternating.Curry
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Vertical Fiber Energy and Stokes Reductions for `arXiv:2608.21053`

Vertical action `hopfFiberAction`, vertical Wirtinger derivative `hopfVertDel`, smooth fiber
Dirichlet energy `hopfFiberEnergy`, and the Stokes reductions of `∫_X (ω₀ + dd^c V)^3 - ∫_X ω₀^3`
on `HopfThreefold` for Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded mass
property"* (`arXiv:2608.21053`).

## Main declarations

- `hopfFiberAction`, `hopfEllipticAction`, `hopfVertDel`, `hopfFiberEnergy`,
  `continuous_hopfVertDel_orbit`, `contMDiff_hopfFiberEnergy`, `hopfFiberEnergySmooth`: vertical
  actions, `V_w`, and fiber Dirichlet energy.
- `integralTopForm_ddCForm_cube`, `integralTopForm_ddCForm_wedge_eq`,
  `integralTopForm_ω₀_sq_wedge_ddCForm`, `integralTopForm_ω₀_wedge_ddCForm_sq`,
  `integralTopForm_perturbedForm_ω₀_sub_eq`: Stokes reductions on `HopfThreefold`.

## Source correspondence & errata

- Compiled source `main.tex` §2.4 (`\cref{lem:mass}`).
  Errata: None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Projectivization Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ContDiff LinearAlgebra.Projectivization Manifold Matrix Topology
open scoped TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

private lemma one_lt_exp_one_ms : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos

private lemma contMDiffAt_to_punctured_ms {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedSpace 𝕜 (Fin 3 → ℂ)]
    {f : M → PuncturedNormed (Fin 3 → ℂ)} {x : M} (hc : ContinuousAt f x)
    (hf : ContMDiffAt I 𝓘(𝕜, Fin 3 → ℂ) ∞ (fun y ↦ (f y).1) x) :
    ContMDiffAt I 𝓘(𝕜, Fin 3 → ℂ) ∞ f x := by
  rw [contMDiffAt_iff_target, show ⇑(extChartAt 𝓘(𝕜, Fin 3 → ℂ) (f x)) = Subtype.val from
    funext fun y ↦ by simp [extChartAt, PuncturedNormed.chartAt_apply]]
  exact ⟨hc, hf⟩

/-! ### 1. Vertical Action, `hopfVertDel`, `hopfFiberEnergy`, and Smoothness -/

/-- Holomorphic `ℂ`-action on `HopfThreefold`: `hopfFiberAction ζ [z] = [exp(ζ) • z]`. -/
def hopfFiberAction (ζ : ℂ) (p : HopfThreefold) : HopfThreefold :=
  Quotient.liftOn p
    (fun v ↦ hopfProjMap ⟨Complex.exp ζ • v.1, smul_ne_zero (Complex.exp_ne_zero ζ) v.2⟩)
    fun v₁ v₂ ⟨⟨_, ⟨m, rfl⟩⟩, hv⟩ ↦ (hopfProj_eq_iff one_lt_exp_one_ms).mpr ⟨m.toAdd, by
      have hsm : (Real.exp 1 ^ m.toAdd : ℝ) • v₂.1 = v₁.1 :=
        funext fun j ↦ congrFun (congrArg Subtype.val hv) j
      change Complex.exp ζ • v₁.1 = (Real.exp 1 ^ m.toAdd : ℝ) • (Complex.exp ζ • v₂.1)
      rw [← hsm, smul_comm]⟩

/-- Action of `hopfFiberAction` on a punctured vector `v`. -/
@[simp, grind =]
theorem hopfFiberAction_hopfProjMap (ζ : ℂ) (v : PuncturedNormed (Fin 3 → ℂ)) :
    hopfFiberAction ζ (hopfProjMap v) = hopfProjMap
      ⟨Complex.exp ζ • v.1, smul_ne_zero (Complex.exp_ne_zero ζ) v.2⟩ := by
  rw [hopfFiberAction]; rfl

/-- `hopfFiberAction 0` is the identity on `HopfThreefold`. -/
@[simp]
theorem hopfFiberAction_zero (p : HopfThreefold) : hopfFiberAction 0 p = p := by
  obtain ⟨v, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms p
  rw [hopfFiberAction_hopfProjMap]; congr 1; ext j; simp

/-- Additivity of the vertical `ℂ`-action `hopfFiberAction`. -/
theorem hopfFiberAction_add (ζ₁ ζ₂ : ℂ) (p : HopfThreefold) :
    hopfFiberAction (ζ₁ + ζ₂) p = hopfFiberAction ζ₁ (hopfFiberAction ζ₂ p) := by
  obtain ⟨v, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms p
  simp only [hopfFiberAction_hopfProjMap]; congr 1; ext j; simp [Complex.exp_add, mul_assoc]

/-- Elements of `ellipticLattice` act trivially under `hopfFiberAction`. -/
theorem hopfFiberAction_ellipticLattice (l : ellipticLattice) (p : HopfThreefold) :
    hopfFiberAction (l : ℂ) p = p := by
  obtain ⟨v, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms p
  obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff l.1).mp l.2
  refine (hopfFiberAction_hopfProjMap _ _).trans ((hopfProj_eq_iff one_lt_exp_one_ms).mpr ⟨m, ?_⟩)
  change Complex.exp (l : ℂ) • v.1 = (Real.exp 1 ^ m : ℝ) • v.1
  rw [show Complex.exp (l : ℂ) = ((Real.exp 1 ^ m : ℝ) : ℂ) by
    rw [hmn, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← mul_one (m : ℂ),
      Complex.exp_int_mul, Complex.ofReal_zpow, Complex.ofReal_exp, Complex.ofReal_one]]
  ext j; simp [Complex.real_smul]

/-- Action of `hopfFiberAction` in the affine trivialization `hopfTrivMap`. -/
@[grind =]
theorem hopfFiberAction_hopfTrivMap (ζ : ℂ) (ξ : Fin 2 → ℂ) (w : ℂ) :
    hopfFiberAction ζ (hopfTrivMap (ξ, ellipticProj w)) =
      hopfTrivMap (ξ, ellipticProj (ζ + w)) := by
  rw [hopfTrivMap_apply, hopfTrivMap_apply, hopfFiberAction_hopfProjMap]
  congr 1; ext k; dsimp; simp [Complex.exp_add, mul_assoc]

/-- `hopfFiberAction` preserves fibers of `hopfProjPlane`. -/
@[simp, grind =]
theorem hopfProjPlane_hopfFiberAction (ζ : ℂ) (p : HopfThreefold) :
    hopfProjPlane (hopfFiberAction ζ p) = hopfProjPlane p := by
  obtain ⟨v, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms p
  rw [hopfFiberAction_hopfProjMap, hopfProjPlane_hopfProjMap, hopfProjPlane_hopfProjMap,
    Projectivization.mk_eq_mk_iff']; exact ⟨Complex.exp ζ, rfl⟩

/-- `hopfProjPlane : HopfThreefold → ℙ²` is surjective. -/
theorem hopfProjPlane_surjective : Function.Surjective hopfProjPlane := fun y ↦ by
  induction y using Projectivization.ind with | h v hv => exact ⟨hopfProjMap ⟨v, hv⟩, by simp⟩

/-- Any two points in the same fiber of `hopfProjPlane` are related by `hopfFiberAction`. -/
theorem exists_hopfFiberAction_eq {p q : HopfThreefold} (h : hopfProjPlane p = hopfProjPlane q) :
    ∃ ζ : ℂ, hopfFiberAction ζ p = q := by
  obtain ⟨v, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms p
  obtain ⟨w, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms q
  rw [hopfProjPlane_hopfProjMap, hopfProjPlane_hopfProjMap, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h; have hc0 : c ≠ 0 := fun h0 ↦ v.2 (by rw [← hc, h0, zero_smul])
  refine ⟨Complex.log c⁻¹, ?_⟩; rw [hopfFiberAction_hopfProjMap]; congr 1; apply Subtype.ext
  change Complex.exp (Complex.log c⁻¹) • v.1 = w.1
  rw [Complex.exp_log (inv_ne_zero hc0), ← hc, inv_smul_smul₀ hc0]

/-- Joint holomorphic smoothness of `hopfFiberAction`. -/
theorem contMDiff_hopfFiberAction :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ) ∞
      (Function.uncurry hopfFiberAction) := by
  let q : ℂ × PuncturedNormed (Fin 3 → ℂ) → ℂ × HopfThreefold :=
    Prod.map (Diffeomorph.refl 𝓘(ℂ, ℂ) ℂ ∞) hopfProjMap
  rw [← ((Diffeomorph.refl 𝓘(ℂ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
    isLocalDiffeomorph_hopfProjMap).contMDiff_comp_iff
      ((Diffeomorph.refl 𝓘(ℂ, ℂ) ℂ ∞).surjective.prodMap
        (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_ms)) le_rfl]
  intro ⟨ζ₀, v₀⟩
  rw [show Function.uncurry hopfFiberAction ∘ q = fun p : ℂ × PuncturedNormed (Fin 3 → ℂ) ↦
      hopfProjMap ⟨Complex.exp p.1 • p.2.1, smul_ne_zero (Complex.exp_ne_zero p.1) p.2.2⟩ from
    funext fun ⟨ζ, v⟩ ↦ hopfFiberAction_hopfProjMap ζ v]
  exact isLocalDiffeomorph_hopfProjMap.contMDiff.contMDiffAt.comp (ζ₀, v₀)
    (contMDiffAt_to_punctured_ms (((Complex.continuous_exp.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _).continuousAt)
      ((Complex.contDiff_exp.contMDiff.contMDiffAt.comp (ζ₀, v₀) contMDiffAt_fst).smul
        ((contMDiff_puncturedVal ℂ v₀).comp (ζ₀, v₀) contMDiffAt_snd)))

/-- Joint real smoothness of `hopfFiberAction`. -/
theorem contMDiff_hopfFiberAction_real :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (Function.uncurry hopfFiberAction) := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    contMDiff_hopfFiberAction.restrictScalars ℝ

/-- Quotient action of `EllipticFiber` on `HopfThreefold`. -/
def hopfEllipticAction (w : EllipticFiber) (p : HopfThreefold) : HopfThreefold :=
  Quotient.liftOn w (fun ζ ↦ hopfFiberAction ζ p) fun ζ₁ ζ₂ ⟨l, hl⟩ ↦ by
    have hl' : (l : ℂ) + ζ₂ = ζ₁ := hl
    rw [← hl', hopfFiberAction_add, hopfFiberAction_ellipticLattice]

/-- Action of `hopfEllipticAction` at `ellipticProj ζ`. -/
@[simp, grind =]
theorem hopfEllipticAction_ellipticProj (ζ : ℂ) (p : HopfThreefold) :
    hopfEllipticAction (ellipticProj ζ) p = hopfFiberAction ζ p := by
  rw [hopfEllipticAction]; rfl

/-- `hopfEllipticAction` preserves fibers of `hopfProjPlane`. -/
@[simp, grind =]
theorem hopfProjPlane_hopfEllipticAction (w : EllipticFiber) (p : HopfThreefold) :
    hopfProjPlane (hopfEllipticAction w p) = hopfProjPlane p := by
  induction w using Quotient.inductionOn with | h ζ => simp

/-- Action of `hopfEllipticAction` in the affine trivialization `hopfTrivMap`. -/
@[grind =]
theorem hopfEllipticAction_hopfTrivMap (ζ : ℂ) (ξ : Fin 2 → ℂ) (w : ℂ) :
    hopfEllipticAction (ellipticProj ζ) (hopfTrivMap (ξ, ellipticProj w)) =
      hopfTrivMap (ξ, ellipticProj (ζ + w)) := by
  rw [hopfEllipticAction_ellipticProj, hopfFiberAction_hopfTrivMap]

/-- Global vertical Wirtinger derivative `V_w(p) = ∂_ζ|_{ζ=0} V(e^ζ · p)` along elliptic
fibers. -/
def hopfVertDel (V : HopfThreefold → ℝ) (p : HopfThreefold) : ℂ :=
  (2⁻¹ : ℂ) * ((fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) 0 1 : ℝ) -
    Complex.I * (fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) 0 Complex.I : ℝ))

/-- Definitional formula for `hopfVertDel`. -/
theorem hopfVertDel_def (V : HopfThreefold → ℝ) (p : HopfThreefold) :
    hopfVertDel V p = (2⁻¹ : ℂ) *
      ((fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) 0 1 : ℝ) -
        Complex.I * (fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) 0 Complex.I : ℝ)) := by
  rw [hopfVertDel]

/-- Evaluating `hopfVertDel V` along an orbit `ζ ↦ hopfFiberAction ζ p`. -/
theorem hopfVertDel_hopfFiberAction (V : HopfThreefold → ℝ) (p : HopfThreefold) (ζ₀ : ℂ) :
    hopfVertDel V (hopfFiberAction ζ₀ p) = (2⁻¹ : ℂ) *
      ((fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) ζ₀ 1 : ℝ) -
        Complex.I * (fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) ζ₀ Complex.I : ℝ)) := by
  rw [hopfVertDel_def, show (fun ζ : ℂ ↦ V (hopfFiberAction ζ (hopfFiberAction ζ₀ p))) =
      fun ζ : ℂ ↦ V (hopfFiberAction (ζ + ζ₀) p) from
    funext fun ζ ↦ congrArg V (hopfFiberAction_add ζ ζ₀ p).symm,
    fderiv_comp_add_right (f := fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) ζ₀ (x := 0), zero_add]

/-- Compatibility of `hopfVertDel` with `fiberDel` under `hopfTrivMap`. -/
theorem hopfVertDel_hopfTrivMap (V : HopfThreefold → ℝ) (ξ : Fin 2 → ℂ) (w : EllipticFiber) :
    hopfVertDel V (hopfTrivMap (ξ, w)) = fiberDel (fun u ↦ V (hopfTrivMap (ξ, u))) w := by
  induction w using Quotient.inductionOn with | h z =>
  rw [hopfVertDel_def, fiberDel_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
    show (fun ζ : ℂ ↦ V (hopfFiberAction ζ (hopfTrivMap (ξ, ellipticProj z)))) =
      fun ζ : ℂ ↦ V (hopfTrivMap (ξ, ellipticProj (ζ + z))) from
    funext fun ζ ↦ by rw [hopfFiberAction_hopfTrivMap],
    fderiv_comp_add_right (f := fun u : ℂ ↦ V (hopfTrivMap (ξ, ellipticProj u))) z (x := 0),
    zero_add]

/-- Global fiber Dirichlet energy `∫_{π⁻¹(y)} |V_w|² dA_E` on `ℙ ℂ (Fin 3 → ℂ)`. -/
def hopfFiberEnergy (V : HopfThreefold → ℝ) (y : ℙ ℂ (Fin 3 → ℂ)) : ℝ :=
  fiberIntegral fun w ↦
    ‖hopfVertDel V (hopfEllipticAction w (hopfProjPlane_surjective y).choose)‖ ^ 2

/-- Definitional formula for `hopfFiberEnergy`. -/
theorem hopfFiberEnergy_def (V : HopfThreefold → ℝ) (y : ℙ ℂ (Fin 3 → ℂ)) :
    hopfFiberEnergy V y = fiberIntegral fun w ↦ ‖hopfVertDel V
      (hopfEllipticAction w (hopfProjPlane_surjective y).choose)‖ ^ 2 := by
  rw [hopfFiberEnergy]

private lemma ellipticFiberDiffeomorphUnitTorus_symm_coe_ms (x y : ℝ) :
    ellipticFiberDiffeomorphUnitTorus.symm ((x : UnitAddCircle), (y : UnitAddCircle)) =
      ellipticProj ((x : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
  apply ellipticFiberDiffeomorphUnitTorus.injective
  change ellipticFiberDiffeomorphUnitTorus _ = ellipticFiberDiffeomorphUnitTorus _
  rw [ellipticFiberDiffeomorphUnitTorus.apply_symm_apply,
    ellipticFiberDiffeomorphUnitTorus_ellipticProj]
  simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- Independence of `hopfFiberEnergy V y` from the chosen fiber basepoint `p ∈ π⁻¹(y)`. -/
theorem hopfFiberEnergy_eq (V : HopfThreefold → ℝ) {y : ℙ ℂ (Fin 3 → ℂ)} {p : HopfThreefold}
    (hp : hopfProjPlane p = y) :
    hopfFiberEnergy V y = fiberIntegral fun w ↦ ‖hopfVertDel V (hopfEllipticAction w p)‖ ^ 2 := by
  let p₀ := (hopfProjPlane_surjective y).choose
  obtain ⟨ζ₀, hζ₀⟩ :=
    exists_hopfFiberAction_eq ((hopfProjPlane_surjective y).choose_spec.trans hp.symm)
  let c : UnitAddCircle × UnitAddCircle :=
    ((ζ₀.re : UnitAddCircle), ((ζ₀.im / (2 * Real.pi)) : UnitAddCircle))
  rw [hopfFiberEnergy_def, fiberIntegral_eq_integral_unitTorus,
    fiberIntegral_eq_integral_unitTorus]
  refine (integral_add_left_eq_self (μ := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
    (fun q ↦ ‖hopfVertDel V (hopfEllipticAction (ellipticFiberDiffeomorphUnitTorus.symm q) p₀)‖
      ^ 2) c).symm.trans (integral_congr_ae (ae_of_all _ fun ⟨q1, q2⟩ ↦ ?_))
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q1
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective q2
  have hqc : c + ((x : UnitAddCircle), (y' : UnitAddCircle)) =
      (((ζ₀.re + x : ℝ) : UnitAddCircle),
        ((ζ₀.im / (2 * Real.pi) + y' : ℝ) : UnitAddCircle)) := by ext1 <;> simp [c]
  have hz : ((ζ₀.re + x : ℝ) : ℂ) +
      ((2 * Real.pi * (ζ₀.im / (2 * Real.pi) + y') : ℝ) : ℂ) * Complex.I =
      ((x : ℂ) + ((2 * Real.pi * y' : ℝ) : ℂ) * Complex.I) + ζ₀ := by
    apply Complex.ext <;> simp [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne'] <;> ring
  dsimp only
  rw [hqc, ellipticFiberDiffeomorphUnitTorus_symm_coe_ms,
    ellipticFiberDiffeomorphUnitTorus_symm_coe_ms, hopfEllipticAction_ellipticProj,
    hopfEllipticAction_ellipticProj, hz,
    hopfFiberAction_add ((x : ℂ) + ((2 * Real.pi * y' : ℝ) : ℂ) * Complex.I) ζ₀ p₀, hζ₀]

/-- Nonnegativity of `hopfFiberEnergy V y`. -/
theorem hopfFiberEnergy_nonneg (V : HopfThreefold → ℝ) (y : ℙ ℂ (Fin 3 → ℂ)) :
    0 ≤ hopfFiberEnergy V y := by
  rw [hopfFiberEnergy_def, fiberIntegral_def]
  exact setIntegral_nonneg (measurableSet_Ico.prod measurableSet_Ico) fun _ _ ↦ sq_nonneg _

/-- Affine-chart formula for `hopfFiberEnergy`:
`hopfFiberEnergy V ((affineChart 0).symm ξ) = ∫_E |∂_w (V ∘ hopfTrivMap (ξ, ·))|² dA_E`. -/
@[grind =]
theorem hopfFiberEnergy_affineChart_symm (V : HopfThreefold → ℝ) (ξ : Fin 2 → ℂ) :
    hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) =
      fiberIntegral fun w ↦ ‖fiberDel (fun u ↦ V (hopfTrivMap (ξ, u))) w‖ ^ 2 := by
  rw [hopfFiberEnergy_eq V (hopfProjPlane_hopfTrivMap ξ (ellipticProj 0))]
  congr 1; ext w; induction w using Quotient.inductionOn with | h z =>
  rw [hopfEllipticAction_hopfTrivMap, add_zero, hopfVertDel_hopfTrivMap]

private lemma contDiff_hopfVertDel_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    {s : E → HopfThreefold} (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ s) :
    ContDiff ℝ ∞ fun p : E × ℂ ↦ ‖hopfVertDel V (hopfFiberAction p.2 (s p.1))‖ ^ 2 := by
  let H : E × ℂ → ℝ := fun p ↦ V (hopfFiberAction p.2 (s p.1))
  have hH_cd : ContDiff ℝ ∞ H := (V.contMDiff.comp (contMDiff_hopfFiberAction_real.comp
    ((contDiff_snd (𝕜 := ℝ) (E := E) (F := ℂ)).contMDiff.prodMk
      (hs.comp (contDiff_fst (𝕜 := ℝ) (E := E) (F := ℂ)).contMDiff)))).contDiff
  have hfd_eq (p : E × ℂ) (v : ℂ) :
      fderiv ℝ (fun w : ℂ ↦ V (hopfFiberAction w (s p.1))) p.2 v = fderiv ℝ H p (0, v) := by
    have hlin : HasFDerivAt (fun w : ℂ ↦ (p.1, w)) (ContinuousLinearMap.inr ℝ E ℂ) p.2 :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).congr_fderiv (by ext w <;> simp)
    rw [show (fun w : ℂ ↦ V (hopfFiberAction w (s p.1))) = H ∘ fun w : ℂ ↦ (p.1, w) from rfl,
      fderiv_comp p.2 ((hH_cd.differentiable (by simp)) p) hlin.differentiableAt, hlin.fderiv]; rfl
  rw [show (fun p : E × ℂ ↦ ‖hopfVertDel V (hopfFiberAction p.2 (s p.1))‖ ^ 2) = fun p ↦
      ‖(2⁻¹ : ℂ) * ((fderiv ℝ H p (0, (1 : ℂ)) : ℂ) -
        Complex.I * (fderiv ℝ H p (0, Complex.I) : ℂ))‖ ^ 2 from
    funext fun p ↦ by rw [hopfVertDel_hopfFiberAction, hfd_eq, hfd_eq]]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ H) := hH_cd.fderiv_right (by simp)
  have hnsq : ContDiff ℝ ∞ fun z : ℂ ↦ ‖z‖ ^ 2 := by
    rw [show (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ z.re ^ 2 + z.im ^ 2 from funext fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact hnsq.comp ((contDiff_const (c := (2⁻¹ : ℂ))).mul
    ((Complex.ofRealCLM.contDiff.comp (hdf.clm_apply (contDiff_const (c := (0, (1 : ℂ)))))).sub
      ((contDiff_const (c := Complex.I)).mul
        (Complex.ofRealCLM.contDiff.comp (hdf.clm_apply (contDiff_const (c := (0, Complex.I))))))))

/-- Continuity of `ζ ↦ ‖hopfVertDel V (hopfFiberAction ζ p)‖ ^ 2` along vertical orbits. -/
theorem continuous_hopfVertDel_orbit
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) (p : HopfThreefold) :
    Continuous fun ζ : ℂ ↦ ‖hopfVertDel V (hopfFiberAction ζ p)‖ ^ 2 := by
  let H : ℂ → ℝ := fun ζ ↦ V (hopfFiberAction ζ p)
  have hH : ContDiff ℝ ∞ H := (V.contMDiff.comp
    (contMDiff_hopfFiberAction_real.comp (contMDiff_id.prodMk contMDiff_const))).contDiff
  have hfd : Continuous (fderiv ℝ H) := (hH.fderiv_right (m := 0) (by simp)).continuous
  rw [show (fun ζ : ℂ ↦ ‖hopfVertDel V (hopfFiberAction ζ p)‖ ^ 2) = fun ζ ↦
      ‖(2⁻¹ : ℂ) * ((fderiv ℝ H ζ 1 : ℂ) - Complex.I * (fderiv ℝ H ζ Complex.I : ℂ))‖ ^ 2 from
    funext fun ζ ↦ by rw [hopfVertDel_hopfFiberAction]]
  exact (continuous_const.mul
    ((Complex.continuous_ofReal.comp (hfd.clm_apply continuous_const)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hfd.clm_apply continuous_const))))).norm.pow 2

/-- Smoothness of `hopfFiberEnergy V` on `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem contMDiff_hopfFiberEnergy
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ (hopfFiberEnergy V) := by
  intro y₀; obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen y₀
  let s : (Fin 2 → ℂ) → HopfThreefold := fun ξ ↦
    hopfProjMap ⟨Fin.insertNth (α := fun _ ↦ ℂ) i 1 ξ, Fin.insertNth_one_ne_zero i ξ⟩
  have hs_cd : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ s := fun ξ ↦ by
    have hins : ContDiff ℝ ∞ (fun ξ : Fin 2 → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 ξ) := by
      rw [contDiff_pi]; intro k; refine i.succAboveCases ?_ ?_ k
      · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 2 → ℂ ↦ (1 : ℂ)))
      · intro j; simpa using
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) j : ContDiff ℝ ∞ (fun ξ : Fin 2 → ℂ ↦ ξ j))
    exact (contMDiff_hopfProjMap_real _).comp ξ (contMDiffAt_to_punctured_ms
      (Continuous.continuousAt (hins.continuous.subtype_mk _)) hins.contMDiff.contMDiffAt)
  let D : (Fin 2 → ℂ) → ℝ × ℝ → ℝ := fun ξ as ↦ ‖hopfVertDel V
    (hopfFiberAction ((as.1 : ℂ) + ((2 * Real.pi * as.2 : ℝ) : ℂ) * Complex.I) (s ξ))‖ ^ 2
  have hD_cd : ContDiff ℝ ∞ D.uncurry := by
    let coord : (Fin 2 → ℂ) × (ℝ × ℝ) → (Fin 2 → ℂ) × ℂ := fun q ↦
      (q.1, (q.2.1 : ℂ) + ((2 * Real.pi * q.2.2 : ℝ) : ℂ) * Complex.I)
    have hcoord : ContDiff ℝ ∞ coord :=
      contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).add
        ((Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := 2 * Real.pi)).mul
          (contDiff_snd.comp contDiff_snd))).mul (contDiff_const (c := Complex.I))))
    have hD_eq : D.uncurry = (fun p : (Fin 2 → ℂ) × ℂ ↦
        ‖hopfVertDel V (hopfFiberAction p.2 (s p.1))‖ ^ 2) ∘ coord := rfl
    rw [hD_eq]; exact (contDiff_hopfVertDel_orbit V hs_cd).comp hcoord
  let s₀ : Set (ℝ × ℝ) := Set.Ico 0 1 ×ˢ Set.Ico 0 1
  let k : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hk : IsCompact k := isCompact_Icc.prod isCompact_Icc
  have hs₀ : s₀ ⊆ k := Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
  have hparam := hD_cd.parametric_integral (μ := (volume : Measure (ℝ × ℝ)))
    hk hs₀ ((measure_mono hs₀).trans_lt (hk.measure_lt_top (μ := volume))).ne
  have hE_eq (ξ : Fin 2 → ℂ) :
      (∫ as in s₀, D ξ as) = hopfFiberEnergy V ((affineChart (K := ℂ) i).symm ξ) := by
    rw [hopfFiberEnergy_eq V (p := s ξ) (by simp [s, affineChart_symm_apply]), fiberIntegral_def]
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun as _ ↦ by
      rw [hopfEllipticAction_ellipticProj]
  have hchart : ContMDiffOn 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (affineChart (K := ℂ) i) (Projectivization.affineOpen (K := ℂ) i) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiffOn_affineChart (𝕜 := ℂ) i ∞).restrictScalars ℝ
  refine ((hparam.contMDiff.comp_contMDiffOn hchart).congr fun y hy ↦ ?_).contMDiffAt
    ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  dsimp only [Function.comp_apply]
  rw [hE_eq, (affineChart (K := ℂ) i).left_inv (by simpa using hy)]

/-- Smooth bundle wrapper `hopfFiberEnergySmooth V` for the fiber Dirichlet energy on `ℙ²`. -/
def hopfFiberEnergySmooth (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    C^∞⟮𝓘(ℝ, Fin 2 → ℂ), ℙ ℂ (Fin 3 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨hopfFiberEnergy V, contMDiff_hopfFiberEnergy V⟩

/-- Definitional formula for `hopfFiberEnergySmooth`. -/
theorem hopfFiberEnergySmooth_def (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    hopfFiberEnergySmooth V = ⟨hopfFiberEnergy V, contMDiff_hopfFiberEnergy V⟩ := by
  rw [hopfFiberEnergySmooth]

/-- Pointwise evaluation of `hopfFiberEnergySmooth V`. -/
@[simp, grind =]
theorem hopfFiberEnergySmooth_apply (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    (y : ℙ ℂ (Fin 3 → ℂ)) : hopfFiberEnergySmooth V y = hopfFiberEnergy V y := by
  rw [hopfFiberEnergySmooth]; rfl

/-! ### 2. Stokes Reductions on `HopfThreefold` -/

private lemma mapCoeff_ofReal_wedge_ms {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge φ ψ) =
      SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (SmoothForm.mapCoeff Complex.ofRealCLM φ) (SmoothForm.mapCoeff Complex.ofRealCLM ψ) := by
  rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith_mapCoeff,
    SmoothForm.mapCoeff_wedgeWith_eq_postcomp, show (ContinuousLinearMap.postcomp ℝ
      Complex.ofRealCLM).comp (ContinuousLinearMap.mul ℝ ℝ) = ((ContinuousLinearMap.mul ℂ
        ℂ).bilinearRestrictScalars ℝ).bilinearComp Complex.ofRealCLM Complex.ofRealCLM from by
    ext; simp]

private lemma mapCoeff_ofReal_injective_ms {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ} :
    Function.Injective (SmoothForm.mapCoeff (I := I) (M := M) (k := k) Complex.ofRealCLM) :=
  fun _ _ h ↦ by
    ext x v; have hpt := congrArg (fun η : SmoothForm I M ℂ k ↦ η.1 x v) h
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply] at hpt
    exact Complex.ofReal_injective hpt

private lemma smoothForm_cast_eq_self_ms {E H M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (h : k = k) (η : SmoothForm I M F k) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h η = η := by
  ext x v; rw [SmoothForm.cast_apply]; rfl

private lemma twoForm_wedge_comm (σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    SmoothForm.wedge σ₁ σ₂ = SmoothForm.wedge σ₂ σ₁ := by
  ext x v; have hc := SmoothForm.wedge_comm σ₁ σ₂ x v
  rwa [show v ∘ Fin.cast (Nat.add_comm 2 2) = v from funext fun i ↦ by fin_cases i <;> rfl,
    show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul] at hc

private lemma fourForm_twoForm_wedge_comm (η : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 4)
    (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    SmoothForm.wedge η σ = SmoothForm.wedge σ η := by
  ext x v; have hc := SmoothForm.wedge_comm η σ x v
  rwa [show v ∘ Fin.cast (Nat.add_comm 2 4) = v from funext fun i ↦ by fin_cases i <;> rfl,
    show (-1 : ℝ) ^ (4 * 2) = 1 by norm_num, one_smul] at hc

private lemma ddCForm_wedge_of_isClosed_of_isRealOneOne_ms {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁_cl : σ₁.IsClosed)
    (hσ₁_type : σ₁.IsRealOneOne E) :
    ddCForm 4 (SmoothForm.wedge σ₁ σ₂) = SmoothForm.wedge σ₁ (ddCForm 2 σ₂) := by
  apply mapCoeff_ofReal_injective_ms
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_left_comm]
  set σ₁C := SmoothForm.mapCoeff Complex.ofRealCLM σ₁
  set σ₂C := SmoothForm.mapCoeff Complex.ofRealCLM σ₂
  have hσ₁_t : σ₁C.IsOfType J 1 1 := SmoothTwoForm.isRealOneOne_iff_isOfType_one_one.mp hσ₁_type
  have hσ₁_d : mextDerivₗ 𝓘(ℝ, E) 2 σ₁C = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff, (σ₁.isClosed_iff_mextDerivₗ_eq_zero).mp hσ₁_cl, map_zero]
  have hdb := J.delBar_wedgeWith hμ₁ hμ₂ σ₁C σ₂C
  have hdl := J.del_wedgeWith hμ₁ hμ₂ σ₁C (J.delBar σ₂C)
  rw [hσ₁_t.delBar_eq, hσ₁_d, map_zero, LinearMap.map_zero₂, LinearEquiv.map_zero, zero_add,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, smoothForm_cast_eq_self_ms] at hdb
  rw [hσ₁_t.del_eq, hσ₁_d, map_zero, LinearMap.map_zero₂, LinearEquiv.map_zero, zero_add,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, smoothForm_cast_eq_self_ms] at hdl
  rw [mapCoeff_ofReal_ddCForm, mapCoeff_ofReal_wedge_ms σ₁ σ₂]
  change Complex.I • J.del (J.delBar (SmoothForm.wedgeWith μ σ₁C σ₂C)) =
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge σ₁ (ddCForm 2 σ₂))
  rw [hdb, hdl, ← SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right,
    ← mapCoeff_ofReal_ddCForm 2 σ₂, ← mapCoeff_ofReal_wedge_ms σ₁ (ddCForm 2 σ₂)]

private lemma integralTopForm_add_smooth
    (o : Manifold.Orientation 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold (Fin 6))
    (φ ψ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6) :
    integralTopForm o (φ + ψ).1 = integralTopForm o φ.1 + integralTopForm o ψ.1 :=
  integralTopForm_add_of_compactSpace o (φ.isSmoothForm.of_le bot_le) (ψ.isSmoothForm.of_le bot_le)

private lemma integralTopForm_mextDeriv_eq_zero_hopf
    (η : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 5) :
    integralTopForm hopfOrientation (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 5 η).1 = 0 := by
  rw [mextDerivₗ_apply]; exact integralTopForm_mextDeriv_eq_zero hopfOrientation
    (η.isSmoothForm.of_le (WithTop.coe_le_coe.mpr le_top)) (isClosed_tsupport _).isCompact

private lemma mextDerivₗ_wedge_one_four {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (a : SmoothForm 𝓘(ℝ, E) M ℝ 1) (b : SmoothForm 𝓘(ℝ, E) M ℝ 4) :
    (mextDerivₗ 𝓘(ℝ, E) 5 (SmoothForm.wedge a b) : SmoothForm 𝓘(ℝ, E) M ℝ 6) =
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 1 a) b -
        SmoothForm.wedge a (mextDerivₗ 𝓘(ℝ, E) 4 b) := by
  apply Subtype.ext; ext x v
  have hv := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ 6 ↦ η.1 x v)
    (SmoothForm.mextDerivₗ_wedge a b)
  rw [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, pow_one,
    neg_one_smul, SmoothForm.cast_apply, SmoothForm.cast_apply] at hv
  rw [hv, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, sub_eq_add_neg]
  congr 1

/-- First Stokes identity in `\cref{lem:mass}`: `∫_X (dd^c V)^3 = 0`. -/
theorem integralTopForm_ddCForm_cube
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm hopfOrientation ((realIDelDelBar (Fin 3 → ℂ) V).wedgePow 3).1 = 0 := by
  have hp := SmoothForm.IsClosed.integralTopForm_perturbedForm_wedgePow_eq (by omega : 1 ≤ 3)
    hopfOrientation (SmoothForm.isClosed_zero :
      (0 : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold).IsClosed) V
  have h0pow : (0 : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold).wedgePow 3 = 0 := by
    rw [SmoothForm.wedgePow_succ, map_zero]
  rwa [SmoothTwoForm.perturbedForm_def, zero_add, h0pow, ZeroMemClass.coe_zero,
    integralTopForm_zero] at hp

private lemma mapCoeff_ofReal_realHalfDCForm_split {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {k : ℕ} (η : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDCForm k η) =
      (-((2 : ℂ)⁻¹ * Complex.I)) • (SmoothAlmostComplexStructure.ofComplexManifold E M).del
          (SmoothForm.mapCoeff Complex.ofRealCLM η) +
        ((2 : ℂ)⁻¹ * Complex.I) • (SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM η) := by
  rw [mapCoeff_ofReal_realHalfDCForm, SmoothAlmostComplexStructure.dC_apply]; ext x w
  simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Submodule.coe_add, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, Complex.real_smul,
    smul_eq_mul]; push_cast; ring

private lemma dcV_wedge_dΘ_add_dV_wedge_dcΘ_eq_zero {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (hdim : Module.finrank ℂ E = 3)
    (V : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {Θ : SmoothForm 𝓘(ℝ, E) M ℝ 4}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 2 2) :
    SmoothForm.wedge (realHalfDC E V) (mextDerivₗ 𝓘(ℝ, E) 4 Θ) +
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction V))
        (realHalfDCForm 4 Θ) = 0 := by
  apply mapCoeff_ofReal_injective_ms
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
  let fC := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction V)
  let θC := SmoothForm.mapCoeff Complex.ofRealCLM Θ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_left_comm]
  have hdV : SmoothForm.mapCoeff Complex.ofRealCLM
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction V)) = J.del fC + J.delBar fC := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, ← J.del_add_delBar_eq_mextDerivₗ]
  have hdΘ : SmoothForm.mapCoeff Complex.ofRealCLM (mextDerivₗ 𝓘(ℝ, E) 4 Θ) =
      J.del θC + J.delBar θC := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff,
      SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold]
  have hdcV : SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDC E V) =
      (-((2 : ℂ)⁻¹ * Complex.I)) • J.del fC + ((2 : ℂ)⁻¹ * Complex.I) • J.delBar fC := by
    rw [show realHalfDC E V = realHalfDCForm 0 (SmoothForm.ofFunction V) by
      rw [realHalfDCForm_def, realHalfDC_def]]; exact mapCoeff_ofReal_realHalfDCForm_split _
  have h42 : SmoothForm.wedgeWith μ (J.del fC) (J.del θC) = 0 :=
    ((SmoothForm.isOfType_zero_zero fC J).del.wedgeWith hμ₁ hμ₂
      hΘ_type.del).eq_zero_of_finrank_lt_left (by omega)
  have h24 : SmoothForm.wedgeWith μ (J.delBar fC) (J.delBar θC) = 0 :=
    ((SmoothForm.isOfType_zero_zero fC J).delBar.wedgeWith hμ₁ hμ₂
      hΘ_type.delBar).eq_zero_of_finrank_lt_right (by omega)
  rw [map_add, map_zero, mapCoeff_ofReal_wedge_ms, mapCoeff_ofReal_wedge_ms, hdV, hdΘ, hdcV,
    mapCoeff_ofReal_realHalfDCForm_split Θ]
  dsimp only [J, θC, fC, μ] at h42 h24 ⊢
  simp only [map_add, LinearMap.add_apply,
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_left (ContinuousLinearMap.mul ℂ ℂ),
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right (ContinuousLinearMap.mul ℂ ℂ),
    h42, h24, smul_zero, add_zero, zero_add]
  apply Subtype.ext; ext x w
  simp only [Submodule.coe_add, SmoothForm.smul_toRoughForm, ZeroMemClass.coe_zero, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero, smul_eq_mul]
  norm_num; ring

/-- General `(2, 2)`-form `dd^c` integration-by-parts identity on `HopfThreefold`, without
assuming `Θ.IsClosed`: `∫_X dd^c V ∧ Θ = ∫_X V • dd^c Θ`. -/
theorem integralTopForm_ddCForm_wedge_eq
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 4}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold) 2 2) :
    integralTopForm hopfOrientation (SmoothForm.wedge (realIDelDelBar (Fin 3 → ℂ) V) Θ).1 =
      integralTopForm hopfOrientation (SmoothForm.funSMulₗ V (ddCForm 4 Θ)).1 := by
  let dcV := realHalfDC (Fin 3 → ℂ) V; let dcΘ := realHalfDCForm 4 Θ
  let α₅ := SmoothForm.wedge dcV Θ - SmoothForm.funSMulₗ V dcΘ
  let A : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6 :=
    SmoothForm.wedge (realIDelDelBar (Fin 3 → ℂ) V) Θ
  let B : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6 := SmoothForm.funSMulₗ V (ddCForm 4 Θ)
  have hm_dcΘ : (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 5 (SmoothForm.funSMulₗ V dcΘ) :
      SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6) =
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V)) dcΘ + B := by
    dsimp only [B]; rw [ddCForm_def]; apply Subtype.ext; ext x v
    have hsm := mextDeriv_fun_smul (V.contMDiff.mdifferentiableAt (by simp))
      (dcΘ.mdifferentiableAt x) v
    rw [show v ∘ Fin.cast (by omega) = v from funext fun i ↦ by fin_cases i <;> rfl] at hsm
    simpa only [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, Submodule.coe_add, SmoothForm.coe_wedge,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.coe_ofFunction,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] using hsm
  have hdiff : A - B = mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 5 α₅ := by
    dsimp only [α₅]
    rw [map_sub, mextDerivₗ_wedge_one_four dcV Θ, ← realIDelDelBar_def, hm_dcΘ,
      eq_neg_of_add_eq_zero_right (dcV_wedge_dΘ_add_dV_wedge_dcΘ_eq_zero (by simp) V hΘ_type)]
    abel
  change integralTopForm hopfOrientation A.1 = integralTopForm hopfOrientation B.1
  rw [show A.1 = (B + (A - B)).1 from by rw [Submodule.coe_add, Submodule.coe_sub, add_sub_cancel],
    integralTopForm_add_smooth hopfOrientation B (A - B), hdiff,
    integralTopForm_mextDeriv_eq_zero_hopf α₅, add_zero]

private lemma wedgeProd_two (a b : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    SmoothTwoForm.wedgeProd ![a, b] = SmoothForm.wedge a b := by
  rw [SmoothTwoForm.wedgeProd_succ,
    show Fin.init ![a, b] = fun _ : Fin 1 ↦ a from funext fun i ↦ by fin_cases i; rfl,
    SmoothTwoForm.wedgeProd_const, SmoothForm.wedgePow_one_twoForm]; rfl

private lemma wedgeProd_three (a b c : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    SmoothTwoForm.wedgeProd ![a, b, c] = SmoothForm.wedge (SmoothForm.wedge a b) c := by
  rw [SmoothTwoForm.wedgeProd_succ,
    show Fin.init ![a, b, c] = ![a, b] from funext fun i ↦ by fin_cases i <;> rfl,
    wedgeProd_two]; rfl

/-- Second Stokes identity in `\cref{lem:mass}`: `∫_X ω₀^2 ∧ dd^c V = 0`. -/
theorem integralTopForm_ω₀_sq_wedge_ddCForm
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm hopfOrientation
        (SmoothForm.wedge (ω₀.wedgePow 2) (realIDelDelBar (Fin 3 → ℂ) V)).1 = 0 := by
  have htype : (SmoothForm.mapCoeff Complex.ofRealCLM (ω₀.wedgePow 2)).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold) 2 2 := by
    rw [← SmoothTwoForm.wedgeProd_const ω₀ 2]
    exact SmoothTwoForm.wedgeProd_isOfType (k := 2) (τ := fun _ : Fin 2 ↦ ω₀) fun _ ↦
      SmoothTwoForm.isRealOneOne_iff.mp ω₀_isRealOneOne
  rw [fourForm_twoForm_wedge_comm, integralTopForm_ddCForm_wedge_eq V htype, ddCForm_ω₀_sq,
    map_zero, ZeroMemClass.coe_zero, integralTopForm_zero]

private lemma wedge_zero_right_one_five
    (a : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 1) :
    SmoothForm.wedge a (0 : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 5) = 0 :=
  (SmoothForm.wedge a).map_zero

private lemma integralTopForm_wedge_du_dcV_add_funSMul_ddV
    (u v : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    (Θ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 4)
    (hΘ : mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 4 Θ = 0) :
    integralTopForm hopfOrientation
        (SmoothForm.wedge (SmoothForm.wedge
          (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction u)) (realHalfDC (Fin 3 → ℂ) v))
          Θ).1 +
      integralTopForm hopfOrientation
        (SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar (Fin 3 → ℂ) v)) Θ).1 = 0 := by
  have hm := mextDerivₗ_wedge_one_four (SmoothForm.funSMulₗ u (realHalfDC (Fin 3 → ℂ) v)) Θ
  rw [hΘ, wedge_zero_right_one_five, sub_zero, TauCeti.funSMul_realHalfDC_mextDeriv u v,
    map_add, LinearMap.add_apply] at hm
  rw [← integralTopForm_add_smooth, ← hm]
  exact integralTopForm_mextDeriv_eq_zero_hopf _

private lemma ddCForm_wedge_ω₀ (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold)
    (hσ_cl : σ.IsClosed) (hσ_type : σ.IsRealOneOne (Fin 3 → ℂ)) :
    ddCForm 4 (SmoothForm.wedge ω₀ σ) = -(SmoothForm.wedge σ (SmoothForm.wedge α α)) := by
  rw [twoForm_wedge_comm ω₀ σ,
    ddCForm_wedge_of_isClosed_of_isRealOneOne_ms hσ_cl hσ_type,
    show ddCForm 2 ω₀ = -(SmoothForm.wedge α α) from by
      rw [ω₀_def, ddCForm_add, ddCForm_of_isClosed α_isClosed, ddCForm_β, zero_add],
    map_neg]

private lemma funSMulₗ_wedge_two_four
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    (σ₁ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 2)
    (σ₂ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 4) :
    SmoothForm.funSMulₗ V (SmoothForm.wedge σ₁ σ₂) =
      SmoothForm.wedge (SmoothForm.funSMulₗ V σ₁) σ₂ := by
  apply Subtype.ext; ext x v
  simp only [SmoothForm.coe_funSMulₗ, SmoothForm.coe_wedge, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', ContinuousAlternatingMap.pairedWedge_smul_left]

private lemma integralTopForm_neg_smooth
    (o : Manifold.Orientation 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold (Fin 6))
    (φ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6) :
    integralTopForm o (-φ).1 = -integralTopForm o φ.1 := by
  rw [show (-φ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6) = (-1 : ℝ) • φ from
      (neg_one_smul ℝ φ).symm,
    SmoothForm.smul_toRoughForm, integralTopForm_smul, neg_one_mul]

private lemma integralTopForm_ω₀_wedge_ddCForm_sq_aux
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    (ddV : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold)
    (hddV_cl : ddV.IsClosed)
    (hddV_inv : ddV.Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold))
    (h_ibp : ∀ {Θ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 4},
      (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold) 2 2 →
      integralTopForm hopfOrientation (SmoothForm.wedge ddV Θ).1 =
        integralTopForm hopfOrientation (SmoothForm.funSMulₗ V (ddCForm 4 Θ)).1) :
    integralTopForm hopfOrientation
        (SmoothForm.wedge (SmoothForm.wedge ω₀ ddV) ddV).1 =
      -(integralTopForm hopfOrientation
        (SmoothForm.wedge (SmoothForm.funSMulₗ V ddV) (SmoothForm.wedge α α)).1) := by
  have hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge ω₀ ddV)).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold) 2 2 := by
    rw [← wedgeProd_two ω₀ ddV]
    exact SmoothTwoForm.wedgeProd_isOfType (k := 2) (τ := ![ω₀, ddV]) fun i ↦ by
      fin_cases i <;> [exact SmoothTwoForm.isRealOneOne_iff.mp ω₀_isRealOneOne; exact hddV_inv]
  have hdd_Θ : ddCForm 4 (SmoothForm.wedge ω₀ ddV) =
      -(SmoothForm.wedge ddV (SmoothForm.wedge α α)) :=
    ddCForm_wedge_ω₀ ddV hddV_cl (SmoothTwoForm.isRealOneOne_iff.mpr hddV_inv)
  have hsmul_eq : (SmoothForm.funSMulₗ V (ddCForm 4 (SmoothForm.wedge ω₀ ddV)) :
      SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6) =
      -(SmoothForm.wedge (SmoothForm.funSMulₗ V ddV) (SmoothForm.wedge α α)) := by
    rw [hdd_Θ, map_neg, funSMulₗ_wedge_two_four]
  rw [fourForm_twoForm_wedge_comm (SmoothForm.wedge ω₀ ddV) ddV,
    h_ibp hΘ_type, hsmul_eq, integralTopForm_neg_smooth]

/-- Third Stokes identity in `\cref{lem:mass}`:
`∫_X ω₀ ∧ (dd^c V)^2 = ∫_X (dV ∧ realHalfDC V) ∧ (α ∧ α)`. -/
theorem integralTopForm_ω₀_wedge_ddCForm_sq
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm hopfOrientation
        (SmoothForm.wedge (SmoothForm.wedge ω₀ (realIDelDelBar (Fin 3 → ℂ) V))
          (realIDelDelBar (Fin 3 → ℂ) V)).1 =
      integralTopForm hopfOrientation
        (SmoothForm.wedge
          (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V))
            (realHalfDC (Fin 3 → ℂ) V))
          (SmoothForm.wedge α α)).1 := by
  have h1 := integralTopForm_ω₀_wedge_ddCForm_sq_aux V (realIDelDelBar (Fin 3 → ℂ) V)
    (isClosed_realIDelDelBar V) (invariant_realIDelDelBar V)
    (fun hΘ ↦ integralTopForm_ddCForm_wedge_eq V hΘ)
  have hα2_cl : mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 4 (SmoothForm.wedge α α) = 0 := by
    rw [← SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.isClosed_def, ← mem_closedForms]
    have h := (mem_closedForms 𝓘(ℝ, Fin 3 → ℂ) α).mpr (α.isClosed_def.mp α_isClosed)
    exact SmoothForm.wedge_mem_closedForms h h
  have hsum0 := integralTopForm_wedge_du_dcV_add_funSMul_ddV V V (SmoothForm.wedge α α) hα2_cl
  exact h1.trans (eq_neg_of_add_eq_zero_left hsum0).symm

private lemma add_three_smul_alg {M : Type*} [AddCommGroup M] [Module ℝ M] (a b c d : M) :
    ((a + b) + (b + c)) + ((b + c) + (c + d)) = a + (3 : ℝ) • b + (3 : ℝ) • c + d := by
  module

private lemma wedgeProd_three_const (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    SmoothTwoForm.wedgeProd ![σ, σ, σ] = σ.wedgePow 3 := by
  rw [show ![σ, σ, σ] = fun _ : Fin 3 ↦ σ from funext fun i ↦ by fin_cases i <;> rfl,
    SmoothTwoForm.wedgeProd_const]

private lemma wedgeProd_three_add (a b : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    (a + b).wedgePow 3 =
      a.wedgePow 3 + (3 : ℝ) • SmoothTwoForm.wedgeProd ![a, a, b] +
        (3 : ℝ) • SmoothTwoForm.wedgeProd ![a, b, b] + b.wedgePow 3 := by
  have hupd (i : Fin 3) (f g h : Fin 3 → SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold)
      (hf : f = Function.update g i (a + b)) (hg : g = Function.update g i a)
      (hh : h = Function.update g i b) :
      SmoothTwoForm.wedgeProd f = SmoothTwoForm.wedgeProd g + SmoothTwoForm.wedgeProd h := by
    rw [hf, hh, SmoothTwoForm.wedgeProd_update_add, ← hg]
  have h0 (y z) := hupd 0 ![a + b, y, z] ![a, y, z] ![b, y, z]
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
  have h1 (x z) := hupd 1 ![x, a + b, z] ![x, a, z] ![x, b, z]
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
  have h2 (x y) := hupd 2 ![x, y, a + b] ![x, y, a] ![x, y, b]
    (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
  have hp (f g : Fin 3 → SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) (σ : Equiv.Perm (Fin 3))
      (h : f = g ∘ σ) : SmoothTwoForm.wedgeProd f = SmoothTwoForm.wedgeProd g := by
    rw [h, SmoothTwoForm.wedgeProd_comp_perm]
  rw [← wedgeProd_three_const (a + b), h0, h1, h1, h2, h2, h2, h2,
    hp ![b, a, a] ![a, a, b] (Equiv.swap 0 2) (funext fun i ↦ by fin_cases i <;> rfl),
    hp ![a, b, a] ![a, a, b] (Equiv.swap 1 2) (funext fun i ↦ by fin_cases i <;> rfl),
    hp ![b, a, b] ![a, b, b] (Equiv.swap 0 1) (funext fun i ↦ by fin_cases i <;> rfl),
    hp ![b, b, a] ![a, b, b] (Equiv.swap 0 2) (funext fun i ↦ by fin_cases i <;> rfl),
    wedgeProd_three_const a, wedgeProd_three_const b]
  exact add_three_smul_alg _ _ _ _

/-- Stokes reduction of the Monge–Ampère difference in `\cref{lem:mass}`:
`∫_X (ω₀ + dd^c V)^3 - ∫_X ω₀^3 = 3 ∫_X (dV ∧ realHalfDC V) ∧ (α ∧ α)`. -/
theorem integralTopForm_perturbedForm_ω₀_sub_eq
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm hopfOrientation ((ω₀.perturbedForm V).wedgePow 3).1 -
        integralTopForm hopfOrientation (ω₀.wedgePow 3).1 =
      3 * integralTopForm hopfOrientation
        (SmoothForm.wedge
          (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V))
            (realHalfDC (Fin 3 → ℂ) V))
          (SmoothForm.wedge α α)).1 := by
  have hpow : (ω₀.perturbedForm V).wedgePow 3 =
      ω₀.wedgePow 3 + (3 : ℝ) • SmoothTwoForm.wedgeProd ![ω₀, ω₀, realIDelDelBar (Fin 3 → ℂ) V] +
        (3 : ℝ) • SmoothTwoForm.wedgeProd
          ![ω₀, realIDelDelBar (Fin 3 → ℂ) V, realIDelDelBar (Fin 3 → ℂ) V] +
        (realIDelDelBar (Fin 3 → ℂ) V).wedgePow 3 := by
    rw [SmoothTwoForm.perturbedForm_def, wedgeProd_three_add]
  have h1 : integralTopForm hopfOrientation
      (SmoothTwoForm.wedgeProd ![ω₀, ω₀, realIDelDelBar (Fin 3 → ℂ) V]).1 = 0 := by
    rw [wedgeProd_three, show SmoothForm.wedge ω₀ ω₀ = ω₀.wedgePow 2 from by
      rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm]]
    exact integralTopForm_ω₀_sq_wedge_ddCForm V
  have h2 : integralTopForm hopfOrientation
      (SmoothTwoForm.wedgeProd
        ![ω₀, realIDelDelBar (Fin 3 → ℂ) V, realIDelDelBar (Fin 3 → ℂ) V]).1 =
      integralTopForm hopfOrientation
        (SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V))
          (realHalfDC (Fin 3 → ℂ) V)) (SmoothForm.wedge α α)).1 := by
    rw [wedgeProd_three]; exact integralTopForm_ω₀_wedge_ddCForm_sq V
  rw [hpow, integralTopForm_add_smooth, integralTopForm_add_smooth, integralTopForm_add_smooth]
  simp only [SmoothForm.smul_toRoughForm, integralTopForm_smul]
  rw [h1, h2, integralTopForm_ddCForm_cube V]; ring

end Papers.arxiv_2608_21053

end
