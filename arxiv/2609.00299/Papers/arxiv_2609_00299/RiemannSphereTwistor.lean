module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import PaperLib.Topology.QuaternionicProjectiveSpace.TwistorFibration.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Riemann Sphere Twistor Real Structure, Twisted $\mathbb{C}^\times$-Equivariance, and Odd Frobenius

This module transports the Penrose–Calabi quaternionic twistor involution at $n = 0$ from
$\mathbb{CP}^1$ (`TauCeti.ComplexProjectiveSpace 1`) to the Alexandroff Riemann sphere
`OnePoint ℂ = ℂ ∪ {∞}` along the standard inhomogeneous identification $z \mapsto [z : 1]$,
$\infty \mapsto [1 : 0]$, establishes its explicit coordinate formula $z \mapsto -1 / \bar{z}$
($0 \leftrightarrow \infty$), factors it into the commuting Weyl signed inversion $z \mapsto -1 / z$
and complex conjugation $z \mapsto \bar{z}$, proves real-analyticity (`ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω`)
and genuine anti-holomorphicity ($\mathbb{C}$-antilinearity of the real differential `mfderiv`,
failure of complex `MDifferentiableAt`, and holomorphicity after composing with conjugation), proves
Simpson's twisted $\mathbb{C}^\times$-equivariance $\sigma(\lambda \cdot z) = \bar{\lambda}^{-1}
\cdot \sigma(z)$, and constructs the continuous branched multiplicative monoid action of the odd
positive integers $\mathbb{N}_{\mathrm{odd}}^\times$ commuting strictly with the twistor real
structure.

## Main declarations

- `Papers.arxiv_2609_00299.onePointComplexHomeomorphCP1`: canonical homeomorphism
  `OnePoint ℂ ≃ₜ TauCeti.ComplexProjectiveSpace 1` sending $(z : \mathbb{C}) \mapsto [z : 1]$ and
  $\infty \mapsto [1 : 0]$.
- `Papers.arxiv_2609_00299.twistorRealInvolution` and
  `Papers.arxiv_2609_00299.twistorRealInvolutionHomeomorph`: the fixed-point-free quaternionic
  real structure $\sigma : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ obtained by conjugating
  `TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0` along `onePointComplexHomeomorphCP1`,
  together with `Papers.arxiv_2609_00299.twistorRealInvolution_zero`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_infty`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_coe`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_involutive`, and
  `Papers.arxiv_2609_00299.twistorRealInvolution_ne_self`.
- `Papers.arxiv_2609_00299.weylComplexInvolution`,
  `Papers.arxiv_2609_00299.weylComplexInvolutionHomeomorph`,
  `Papers.arxiv_2609_00299.contMDiff_weylComplexInvolution`,
  `Papers.arxiv_2609_00299.mdifferentiable_weylComplexInvolution`,
  `Papers.arxiv_2609_00299.weylComplexInvolutionDiffeomorph`,
  `Papers.arxiv_2609_00299.conjComplexOnePoint`,
  `Papers.arxiv_2609_00299.conjComplexOnePointHomeomorph`,
  `Papers.arxiv_2609_00299.contMDiff_conjComplexOnePoint`,
  `Papers.arxiv_2609_00299.conjComplexOnePointDiffeomorph`,
  `Papers.arxiv_2609_00299.mfderiv_conjComplexOnePoint_smul`,
  `Papers.arxiv_2609_00299.contMDiff_twistorRealInvolution`,
  `Papers.arxiv_2609_00299.twistorRealInvolutionDiffeomorph`,
  `Papers.arxiv_2609_00299.contMDiff_conj_comp_twistorRealInvolution`,
  `Papers.arxiv_2609_00299.mdifferentiable_conj_comp_twistorRealInvolution`,
  `Papers.arxiv_2609_00299.mfderiv_twistorRealInvolution_smul`, and
  `Papers.arxiv_2609_00299.not_mdifferentiableAt_twistorRealInvolution`: the complex-analytic
  (holomorphic) signed Weyl inversion $z \mapsto -z^{-1}$ ($0 \leftrightarrow \infty$) and
  real-analytic anti-holomorphic complex conjugation $z \mapsto \bar{z}$ ($\infty \mapsto \infty$),
  commuting and factoring `twistorRealInvolution` and certifying its real-analyticity and
  anti-holomorphicity.
- `Papers.arxiv_2609_00299.complexUnitsMulActionOnePoint` and
  `Papers.arxiv_2609_00299.twistorRealInvolution_units_smul`: the scaling action of
  $\mathbb{C}^\times$ on `OnePoint ℂ` and Simpson's twisted equivariance $\sigma(\lambda \cdot z) =
  (\bar{\lambda})^{-1} \cdot \sigma(z)$.
- `Papers.arxiv_2609_00299.oddNatPosSubmonoid`, `Papers.arxiv_2609_00299.OddNatPos`,
  `Papers.arxiv_2609_00299.odd_mod_four_eq_one_or_three`,
  `Papers.arxiv_2609_00299.oddFrobTwistorMap`,
  `Papers.arxiv_2609_00299.oddFrobTwistorMap_zero_of_mod_four_eq_one`,
  `Papers.arxiv_2609_00299.instMulActionOddNatPosOnePoint`,
  `Papers.arxiv_2609_00299.continuous_oddFrobTwistorMap`, and
  `Papers.arxiv_2609_00299.oddFrobTwistorMap_twistorRealInvolution`: the multiplicative submonoid
  of odd positive integers and its continuous branched Frobenius action ($z^n$ for $n \equiv 1 \pmod
  4$, $-1 / z^n$ for $n \equiv 3 \pmod 4$) strictly commuting with `twistorRealInvolution`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`):
- Theorem 1.2 (`CC.tex:396-404`) and Theorem 5.1 (`CC.tex:989-1033`):
  `Papers.arxiv_2609_00299.onePointComplexHomeomorphCP1`,
  `Papers.arxiv_2609_00299.onePointComplexHomeomorphCP1_coe`,
  `Papers.arxiv_2609_00299.onePointComplexHomeomorphCP1_infty`,
  `Papers.arxiv_2609_00299.projectivizationPiHomeomorph_onePointComplexHomeomorphCP1`,
  `Papers.arxiv_2609_00299.onePointComplexHomeomorphCP1_symm_mk`,
  `Papers.arxiv_2609_00299.twistorRealInvolution`,
  `Papers.arxiv_2609_00299.twistorRealInvolutionHomeomorph`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_zero`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_infty`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_coe`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_involutive`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_ne_self`,
  `Papers.arxiv_2609_00299.weylComplexInvolution`,
  `Papers.arxiv_2609_00299.contMDiff_weylComplexInvolution`,
  `Papers.arxiv_2609_00299.mdifferentiable_weylComplexInvolution`,
  `Papers.arxiv_2609_00299.weylComplexInvolutionDiffeomorph`,
  `Papers.arxiv_2609_00299.conjComplexOnePoint`,
  `Papers.arxiv_2609_00299.contMDiff_conjComplexOnePoint`,
  `Papers.arxiv_2609_00299.conjComplexOnePointDiffeomorph`,
  `Papers.arxiv_2609_00299.mfderiv_conjComplexOnePoint_smul`,
  `Papers.arxiv_2609_00299.weylComplexInvolution_conjComplexOnePoint`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_eq_weyl_comp_conj`,
  `Papers.arxiv_2609_00299.contMDiff_twistorRealInvolution`,
  `Papers.arxiv_2609_00299.twistorRealInvolutionDiffeomorph`,
  `Papers.arxiv_2609_00299.contMDiff_conj_comp_twistorRealInvolution`,
  `Papers.arxiv_2609_00299.mdifferentiable_conj_comp_twistorRealInvolution`,
  `Papers.arxiv_2609_00299.mfderiv_twistorRealInvolution_smul`,
  `Papers.arxiv_2609_00299.not_mdifferentiableAt_twistorRealInvolution`.
- Section 6 (Simpson's twisted $\mathbb{C}^\times$-equivariance):
  `Papers.arxiv_2609_00299.complexUnitsMulActionOnePoint`,
  `Papers.arxiv_2609_00299.twistorRealInvolution_units_smul`.
- Section 7.2 (Proposition 7.5, `CC.tex:1151-1195`):
  `Papers.arxiv_2609_00299.oddNatPosSubmonoid`,
  `Papers.arxiv_2609_00299.OddNatPos`,
  `Papers.arxiv_2609_00299.odd_mod_four_eq_one_or_three`,
  `Papers.arxiv_2609_00299.oddFrobTwistorMap`,
  `Papers.arxiv_2609_00299.oddFrobTwistorMap_zero_of_mod_four_eq_one`,
  `Papers.arxiv_2609_00299.oddFrobTwistor_one`,
  `Papers.arxiv_2609_00299.oddFrobTwistor_mul`,
  `Papers.arxiv_2609_00299.instMulActionOddNatPosOnePoint`,
  `Papers.arxiv_2609_00299.continuous_oddFrobTwistorMap`,
  `Papers.arxiv_2609_00299.oddFrobTwistorMap_twistorRealInvolution`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open Filter Metric MulOpposite Set Topology
open scoped LinearAlgebra.Projectivization Manifold OnePoint Quaternion RightActions

/-! ### 1. Canonical homeomorphism between `OnePoint ℂ` and `ComplexProjectiveSpace 1` -/

/-- The canonical homeomorphism between the Riemann sphere `OnePoint ℂ` and the unit-sphere circle
quotient `TauCeti.ComplexProjectiveSpace 1`, sending $(z : \mathbb{C})$ to $[z : 1]$ and $\infty$ to
$[1 : 0]$ via `OnePoint.diffeomorphProjectivization` and `projectivizationPiHomeomorph`. -/
def onePointComplexHomeomorphCP1 : OnePoint ℂ ≃ₜ TauCeti.ComplexProjectiveSpace 1 :=
  (@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0).toHomeomorph.trans
    (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1).symm

/-- Unfolding identity for `onePointComplexHomeomorphCP1`. -/
theorem onePointComplexHomeomorphCP1_def :
    onePointComplexHomeomorphCP1 =
      (@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0).toHomeomorph.trans
        (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1).symm := by
  rfl

/-- Composing `onePointComplexHomeomorphCP1` with `projectivizationPiHomeomorph 1` recovers
`OnePoint.equivProjectivization ℂ`. -/
@[simp, grind =]
theorem projectivizationPiHomeomorph_onePointComplexHomeomorphCP1 (x : OnePoint ℂ) :
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1
        (onePointComplexHomeomorphCP1 x) =
      @OnePoint.equivProjectivization ℂ _ (Classical.decEq ℂ) x := by
  change TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1
    ((TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1).symm
      ((@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0) x)) = _
  rw [Homeomorph.apply_symm_apply, OnePoint.coe_diffeomorphProjectivization]

/-- Evaluating `onePointComplexHomeomorphCP1` on a finite complex coordinate $z \in \mathbb{C}$
yields the projective class $[z : 1]$. -/
@[simp, grind =]
theorem onePointComplexHomeomorphCP1_coe (z : ℂ) :
    onePointComplexHomeomorphCP1 (z : OnePoint ℂ) =
      TauCeti.ComplexProjectiveSpace.ofNeZero (WithLp.toLp 2 ![z, 1]) (by simp) := by
  change (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1).symm
    ((@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0) (z : OnePoint ℂ)) = _
  rw [OnePoint.coe_diffeomorphProjectivization, OnePoint.equivProjectivization_apply_coe,
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_symm_mk]

/-- Evaluating `onePointComplexHomeomorphCP1` at $\infty$ yields the projective class $[1 : 0]$. -/
@[simp, grind =]
theorem onePointComplexHomeomorphCP1_infty :
    onePointComplexHomeomorphCP1 (∞ : OnePoint ℂ) =
      TauCeti.ComplexProjectiveSpace.ofNeZero (WithLp.toLp 2 ![1, 0]) (by simp) := by
  change (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1).symm
    ((@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0) (∞ : OnePoint ℂ)) = _
  rw [OnePoint.coe_diffeomorphProjectivization, OnePoint.equivProjectivization_apply_infinity,
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_symm_mk]

/-- Evaluating `onePointComplexHomeomorphCP1.symm` on a unit-sphere representative
$[v_0 : v_1]_{S^1} \in \mathbb{CP}^1$ yields $\infty$ when $v_1 = 0$ and $v_0 / v_1$ otherwise. -/
@[simp, grind =]
theorem onePointComplexHomeomorphCP1_symm_mk
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    onePointComplexHomeomorphCP1.symm (TauCeti.ComplexProjectiveSpace.mk 1 v) =
      if v.1 1 = 0 then (∞ : OnePoint ℂ) else ((v.1 0 / v.1 1 : ℂ) : OnePoint ℂ) := by
  classical
  change (@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0).symm
    (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1
      (TauCeti.ComplexProjectiveSpace.mk 1 v)) = _
  rw [OnePoint.coe_diffeomorphProjectivization_symm,
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_mk]
  have hdec : Classical.decEq ℂ = (inferInstance : DecidableEq ℂ) := Subsingleton.elim _ _
  rw [hdec, OnePoint.equivProjectivization_symm_apply_mk]
  change (if v.1 1 = 0 then (∞ : OnePoint ℂ) else (((v.1 1)⁻¹ * v.1 0 : ℂ) : OnePoint ℂ)) = _
  rw [inv_mul_eq_div]

/-- Evaluating `onePointComplexHomeomorphCP1.symm` on an unnormalized nonzero vector
$v \in \mathbb{C}^2 \setminus \{0\}$ yields $\infty$ when $v_1 = 0$ and $v_0 / v_1$ otherwise. -/
@[simp, grind =]
theorem onePointComplexHomeomorphCP1_symm_ofNeZero
    {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    onePointComplexHomeomorphCP1.symm (TauCeti.ComplexProjectiveSpace.ofNeZero v hv) =
      if v 1 = 0 then (∞ : OnePoint ℂ) else ((v 0 / v 1 : ℂ) : OnePoint ℂ) := by
  classical
  change (@OnePoint.diffeomorphProjectivization ℂ _ (Classical.decEq ℂ) _ 0).symm
    (TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1
      (TauCeti.ComplexProjectiveSpace.ofNeZero v hv)) = _
  rw [OnePoint.coe_diffeomorphProjectivization_symm,
    TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph_ofNeZero]
  have hdec : Classical.decEq ℂ = (inferInstance : DecidableEq ℂ) := Subsingleton.elim _ _
  rw [hdec, OnePoint.equivProjectivization_symm_apply_mk]
  change (if v 1 = 0 then (∞ : OnePoint ℂ) else (((v 1)⁻¹ * v 0 : ℂ) : OnePoint ℂ)) = _
  rw [inv_mul_eq_div]

/-! ### 2. Twistor real structure on the Riemann sphere -/

/-- Right multiplication by the imaginary quaternion unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$
transforms $w_0 + \mathbf{j} w_1 \in \mathbb{H}$ into $-\bar{w}_1 + \mathbf{j} \bar{w}_0$. -/
theorem quat_pair_mul_j (w₀ w₁ : ℂ) :
    ((w₀ : ℍ) + ⟨0, 0, 1, 0⟩ * (w₁ : ℍ)) * ⟨0, 0, 1, 0⟩ =
      ((-star w₁ : ℂ) : ℍ) + ⟨0, 0, 1, 0⟩ * ((star w₀ : ℂ) : ℍ) := by
  ext <;> simp

private lemma vec_neg_star_swap_ne_zero {w₀ w₁ : ℂ} (hw : (WithLp.toLp 2 ![w₀, w₁]) ≠ 0) :
    (WithLp.toLp 2 ![-star w₁, star w₀] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
  intro h
  apply hw
  have h0 : -star w₁ = 0 := by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  have h1 : star w₀ = 0 := by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
  have hw0 : w₀ = 0 := star_eq_zero.1 h1
  have hw1 : w₁ = 0 := star_eq_zero.1 (neg_eq_zero.1 h0)
  ext i
  fin_cases i <;> simp [hw0, hw1]

private lemma twistorInvolution_zero_ofNeZero_pair {w₀ w₁ : ℂ}
    (hw : (WithLp.toLp 2 ![w₀, w₁] : EuclideanSpace ℂ (Fin 2)) ≠ 0) :
    TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0
        (TauCeti.ComplexProjectiveSpace.ofNeZero (WithLp.toLp 2 ![w₀, w₁]) hw) =
      TauCeti.ComplexProjectiveSpace.ofNeZero (WithLp.toLp 2 ![-star w₁, star w₀])
        (vec_neg_star_swap_ne_zero hw) := by
  set v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![w₀, w₁]
  set v' : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-star w₁, star w₀]
  have hv' : v' ≠ 0 := vec_neg_star_swap_ne_zero hw
  rw [TauCeti.ComplexProjectiveSpace.ofNeZero_def,
    TauCeti.QuaternionicProjectiveSpace.twistorInvolution_mk]
  set u : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩
  set u₂ := (TauCeti.complexEvenToQuaternionPiLp 0).unitSphereIsometryEquiv.symm
    (((TauCeti.complexEvenToQuaternionPiLp 0).unitSphereIsometryEquiv u) <•
      TauCeti.QuaternionicProjectiveSpace.unitQuatJ)
  have hu₂_val : (u₂ : EuclideanSpace ℂ (Fin 2)) = (‖v‖⁻¹ : ℂ) • v' := by
    apply (TauCeti.complexEvenToQuaternionPiLp 0).injective
    refine PiLp.ext fun k ↦ ?_
    rw [Fin.fin_one_eq_zero k]
    have hL : TauCeti.complexEvenToQuaternionPiLp 0 u₂.1 0 =
        ((u.1 0 : ℍ) + ⟨0, 0, 1, 0⟩ * (u.1 1 : ℍ)) * ⟨0, 0, 1, 0⟩ := by
      have hsub := LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply
        (TauCeti.complexEvenToQuaternionPiLp 0) u₂
      have hsymm : (TauCeti.complexEvenToQuaternionPiLp 0).unitSphereIsometryEquiv u₂ =
          ((TauCeti.complexEvenToQuaternionPiLp 0).unitSphereIsometryEquiv u) <•
            TauCeti.QuaternionicProjectiveSpace.unitQuatJ :=
        IsometryEquiv.apply_symm_apply _ _
      have hk := congrArg (fun y : PiLp 2 (fun _ : Fin 1 ↦ ℍ) ↦ y 0)
        (hsub.symm.trans (congrArg Subtype.val hsymm))
      have hidx0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
      have hidx1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
      simpa only [TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op,
        TauCeti.QuaternionicProjectiveSpace.coe_unitQuatJ,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        TauCeti.complexEvenToQuaternionPiLp_apply, hidx0, hidx1] using hk
    rw [hL, quat_pair_mul_j]
    have hu0 : u.1 0 = (‖v‖⁻¹ : ℝ) * w₀ := by
      simp [u, v, NormedSpace.normalize, Complex.real_smul]
    have hu1 : u.1 1 = (‖v‖⁻¹ : ℝ) * w₁ := by
      simp [u, v, NormedSpace.normalize, Complex.real_smul]
    rw [hu0, hu1, TauCeti.complexEvenToQuaternionPiLp_apply]
    simp only [v', PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ext <;> simp
  have hc : (‖v‖⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
  rw [← TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere u₂]
  exact (TauCeti.ComplexProjectiveSpace.ofNeZero_eq_ofNeZero_iff
    (ne_zero_of_mem_unit_sphere u₂) hv').2 ⟨(‖v‖⁻¹ : ℂ), hc, hu₂_val.symm⟩

/-- The twistor real structure $\sigma : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ on
`OnePoint ℂ`, defined by conjugating `TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0`
along `onePointComplexHomeomorphCP1`. -/
def twistorRealInvolution : OnePoint ℂ → OnePoint ℂ :=
  fun z ↦ onePointComplexHomeomorphCP1.symm
    (TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0 (onePointComplexHomeomorphCP1 z))

/-- Unfolding identity for `twistorRealInvolution`. -/
theorem twistorRealInvolution_def (z : OnePoint ℂ) :
    twistorRealInvolution z =
      onePointComplexHomeomorphCP1.symm
        (TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0
          (onePointComplexHomeomorphCP1 z)) := by
  rfl

/-- The twistor real structure bundled as a self-homeomorphism of `OnePoint ℂ`. -/
def twistorRealInvolutionHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  onePointComplexHomeomorphCP1.trans
    ((TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph 0).trans
      onePointComplexHomeomorphCP1.symm)

@[simp, grind =]
theorem twistorRealInvolutionHomeomorph_apply (z : OnePoint ℂ) :
    twistorRealInvolutionHomeomorph z = twistorRealInvolution z := by
  change onePointComplexHomeomorphCP1.symm
    (TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph 0
      (onePointComplexHomeomorphCP1 z)) = _
  rw [TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph_apply,
    twistorRealInvolution_def]

/-- Unfolding identity for `twistorRealInvolutionHomeomorph`. -/
theorem twistorRealInvolutionHomeomorph_def :
    (twistorRealInvolutionHomeomorph : OnePoint ℂ → OnePoint ℂ) = twistorRealInvolution :=
  funext twistorRealInvolutionHomeomorph_apply

@[simp, grind =]
theorem twistorRealInvolutionHomeomorph_symm :
    twistorRealInvolutionHomeomorph.symm = twistorRealInvolutionHomeomorph := by
  ext z
  change onePointComplexHomeomorphCP1.symm
    ((TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph 0).symm
      (onePointComplexHomeomorphCP1 z)) = _
  rw [TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph_symm,
    TauCeti.QuaternionicProjectiveSpace.twistorInvolutionHomeomorph_apply,
    twistorRealInvolutionHomeomorph_apply, twistorRealInvolution_def]

/-- The twistor real structure `twistorRealInvolution` is continuous on `OnePoint ℂ`. -/
@[fun_prop]
theorem continuous_twistorRealInvolution : Continuous twistorRealInvolution := by
  rw [← twistorRealInvolutionHomeomorph_def]
  exact twistorRealInvolutionHomeomorph.continuous

/-- The twistor real structure sends $0 \in \widehat{\mathbb{C}}$ to $\infty$. -/
@[simp, grind =]
theorem twistorRealInvolution_zero :
    twistorRealInvolution ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [twistorRealInvolution_def, onePointComplexHomeomorphCP1_coe,
    twistorInvolution_zero_ofNeZero_pair, onePointComplexHomeomorphCP1_symm_ofNeZero]
  simp

/-- The twistor real structure sends $\infty \in \widehat{\mathbb{C}}$ to $0$. -/
@[simp, grind =]
theorem twistorRealInvolution_infty :
    twistorRealInvolution (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [twistorRealInvolution_def, onePointComplexHomeomorphCP1_infty,
    twistorInvolution_zero_ofNeZero_pair, onePointComplexHomeomorphCP1_symm_ofNeZero]
  simp

/-- On nonzero finite coordinates $z \in \mathbb{C}^\times$, the twistor real structure acts by
$z \mapsto -1 / \bar{z}$. -/
@[simp, grind =]
theorem twistorRealInvolution_coe {z : ℂ} (hz : z ≠ 0) :
    twistorRealInvolution (z : OnePoint ℂ) = ((-1 / star z : ℂ) : OnePoint ℂ) := by
  rw [twistorRealInvolution_def, onePointComplexHomeomorphCP1_coe,
    twistorInvolution_zero_ofNeZero_pair, onePointComplexHomeomorphCP1_symm_ofNeZero]
  simp [hz]

/-- Applying `twistorRealInvolution` twice is the identity on `OnePoint ℂ`. -/
@[simp, grind =]
theorem twistorRealInvolution_twistorRealInvolution (z : OnePoint ℂ) :
    twistorRealInvolution (twistorRealInvolution z) = z := by
  rw [twistorRealInvolution_def, twistorRealInvolution_def, Homeomorph.apply_symm_apply,
    TauCeti.QuaternionicProjectiveSpace.twistorInvolution_twistorInvolution,
    Homeomorph.symm_apply_apply]

/-- The twistor real structure `twistorRealInvolution` is an involution on `OnePoint ℂ`. -/
theorem twistorRealInvolution_involutive : Function.Involutive twistorRealInvolution :=
  twistorRealInvolution_twistorRealInvolution

/-- The twistor real structure `twistorRealInvolution` has no fixed points on `OnePoint ℂ`. -/
theorem twistorRealInvolution_ne_self (z : OnePoint ℂ) :
    twistorRealInvolution z ≠ z := by
  intro h
  rw [twistorRealInvolution_def] at h
  have hcp : TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0
      (onePointComplexHomeomorphCP1 z) = onePointComplexHomeomorphCP1 z :=
    onePointComplexHomeomorphCP1.symm.injective
      (h.trans (onePointComplexHomeomorphCP1.symm_apply_apply z).symm)
  exact TauCeti.QuaternionicProjectiveSpace.twistorInvolution_ne_self 0
    (onePointComplexHomeomorphCP1 z) hcp

/-! ### 3. Weyl signed inversion and complex conjugation factorization -/

/-- The geometric Weyl signed inversion $\alpha : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$
exchanging $0$ and $\infty$ and sending every nonzero $z \in \mathbb{C}^\times$ to $-z^{-1}$. -/
def weylComplexInvolution (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z : ℂ ↦
    if z = 0 then (∞ : OnePoint ℂ) else ((-z⁻¹ : ℂ) : OnePoint ℂ)

/-- Unfolding identity for `weylComplexInvolution`. -/
theorem weylComplexInvolution_def (x : OnePoint ℂ) :
    weylComplexInvolution x =
      x.elim ((0 : ℂ) : OnePoint ℂ) (fun z : ℂ ↦
        if z = 0 then (∞ : OnePoint ℂ) else ((-z⁻¹ : ℂ) : OnePoint ℂ)) := by
  rfl

@[simp, grind =]
theorem weylComplexInvolution_infty :
    weylComplexInvolution ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rfl

@[simp, grind =]
theorem weylComplexInvolution_zero :
    weylComplexInvolution ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [weylComplexInvolution_def]

@[simp, grind =]
theorem weylComplexInvolution_coe {z : ℂ} (hz : z ≠ 0) :
    weylComplexInvolution (z : OnePoint ℂ) = ((-z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [weylComplexInvolution_def, hz]

/-- Applying `weylComplexInvolution` twice is the identity on `OnePoint ℂ`. -/
@[simp, grind =]
theorem weylComplexInvolution_weylComplexInvolution (x : OnePoint ℂ) :
    weylComplexInvolution (weylComplexInvolution x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hnz : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz)
      simp [hz, hnz]

/-- `weylComplexInvolution` is an involution on `OnePoint ℂ`. -/
theorem weylComplexInvolution_involutive : Function.Involutive weylComplexInvolution :=
  weylComplexInvolution_weylComplexInvolution

/-- `weylComplexInvolution` is continuous on `OnePoint ℂ`. -/
@[fun_prop]
theorem continuous_weylComplexInvolution : Continuous weylComplexInvolution := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x ∞ with rfl | hx
  · have hopen : IsOpen ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := isOpen_compl_singleton
    have hmem : (∞ : OnePoint ℂ) ∈ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
      OnePoint.infty_ne_coe 0
    have hinv_on : ContinuousOn (OnePoint.invChart : OnePoint ℂ → ℂ)
        ({((0 : ℂ) : OnePoint ℂ)}ᶜ) := by
      rw [← OnePoint.invChart_source]
      exact OnePoint.invChart.continuousOn
    have hcont : ContinuousOn (fun y : OnePoint ℂ ↦ ((-OnePoint.invChart y : ℂ) : OnePoint ℂ))
        ({((0 : ℂ) : OnePoint ℂ)}ᶜ) :=
      OnePoint.continuous_coe.comp_continuousOn (continuous_neg.comp_continuousOn hinv_on)
    refine (hcont.continuousAt (hopen.mem_nhds hmem)).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with y hy
    induction y using OnePoint.rec with
    | infty => simp
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hy (congrArg _ h)
      simp [hz]
  · have hopen : IsOpen ({(∞ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
      OnePoint.isClosed_infty.isOpen_compl
    have hcont_symm : Continuous (OnePoint.invChart.symm : ℂ → OnePoint ℂ) :=
      OnePoint.contMDiff_invChart_symm.continuous
    have haff_on : ContinuousOn (OnePoint.affineChart : OnePoint ℂ → ℂ)
        ({(∞ : OnePoint ℂ)}ᶜ) := by
      rw [← OnePoint.affineChart_source]
      exact OnePoint.affineChart.continuousOn
    have hcont : ContinuousOn
        (fun y : OnePoint ℂ ↦ OnePoint.invChart.symm (-OnePoint.affineChart y))
        ({(∞ : OnePoint ℂ)}ᶜ) :=
      hcont_symm.comp_continuousOn (continuous_neg.comp_continuousOn haff_on)
    refine (hcont.continuousAt (hopen.mem_nhds hx)).congr ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe z =>
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have hnz : -z ≠ 0 := neg_ne_zero.2 hz
        have hinv : (-z)⁻¹ = -z⁻¹ := by field_simp
        simp [hz, hnz, hinv]

/-- The Weyl signed inversion bundled as a self-homeomorphism of `OnePoint ℂ`. -/
def weylComplexInvolutionHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := weylComplexInvolution
  invFun := weylComplexInvolution
  left_inv := weylComplexInvolution_weylComplexInvolution
  right_inv := weylComplexInvolution_weylComplexInvolution
  continuous_toFun := continuous_weylComplexInvolution
  continuous_invFun := continuous_weylComplexInvolution

@[simp, grind =]
theorem weylComplexInvolutionHomeomorph_apply (x : OnePoint ℂ) :
    weylComplexInvolutionHomeomorph x = weylComplexInvolution x := by
  rfl

@[simp, grind =]
theorem weylComplexInvolutionHomeomorph_symm :
    weylComplexInvolutionHomeomorph.symm = weylComplexInvolutionHomeomorph := by
  rfl

section
open scoped ContDiff

/-- The geometric Weyl signed inversion `weylComplexInvolution` is complex-analytic (`C^ω`) on the
Riemann sphere `OnePoint ℂ`. -/
theorem contMDiff_weylComplexInvolution :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω weylComplexInvolution := by
  have hneg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ ↦ -z) := contDiff_neg.contMDiff
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine ((OnePoint.contMDiff_coe.comp_contMDiffOn
      (hneg.comp_contMDiffOn (contMDiffOn_chart (x := (∞ : OnePoint ℂ))))).congr
      fun y hy ↦ ?_).contMDiffAt ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _))
    rw [OnePoint.chartAt_infty, OnePoint.invChart_source, mem_compl_singleton_iff] at hy
    induction y using OnePoint.rec with
    | infty => simp
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hy (congrArg _ h)
      simp [hz]
  | coe z =>
    refine ((OnePoint.contMDiff_invChart_symm.comp_contMDiffOn
      (hneg.comp_contMDiffOn (contMDiffOn_chart (x := (z : OnePoint ℂ))))).congr
      fun y hy ↦ ?_).contMDiffAt ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _))
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_source, mem_compl_singleton_iff] at hy
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe w =>
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hnw : -w ≠ 0 := neg_ne_zero.2 hw
        have hinv : (-w)⁻¹ = -w⁻¹ := by field_simp
        simp [hw, hnw, hinv]

/-- The geometric Weyl signed inversion `weylComplexInvolution` is holomorphic (`MDifferentiable`)
on the Riemann sphere `OnePoint ℂ`. -/
theorem mdifferentiable_weylComplexInvolution :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) weylComplexInvolution :=
  contMDiff_weylComplexInvolution.mdifferentiable (by simp)

/-- The geometric Weyl signed inversion bundled as a complex `C^n` diffeomorphism (in particular, a
biholomorphic automorphism at `n = ω`) of the Riemann sphere `OnePoint ℂ`. -/
def weylComplexInvolutionDiffeomorph (n : ℕ∞ω) :
    OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ where
  toEquiv := weylComplexInvolutionHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_weylComplexInvolution.of_le le_top
  contMDiff_invFun := contMDiff_weylComplexInvolution.of_le le_top

@[simp, grind =]
theorem weylComplexInvolutionDiffeomorph_apply (n : ℕ∞ω) (x : OnePoint ℂ) :
    weylComplexInvolutionDiffeomorph n x = weylComplexInvolution x := by
  rfl

@[simp, grind =]
theorem weylComplexInvolutionDiffeomorph_symm (n : ℕ∞ω) :
    (weylComplexInvolutionDiffeomorph n).symm = weylComplexInvolutionDiffeomorph n := by
  ext x
  rfl

@[simp]
theorem weylComplexInvolutionDiffeomorph_toHomeomorph (n : ℕ∞ω) :
    (weylComplexInvolutionDiffeomorph n).toHomeomorph = weylComplexInvolutionHomeomorph := by
  ext x
  rfl

end

/-- Complex conjugation extended to `OnePoint ℂ` by fixing $\infty$ and sending $(z : \mathbb{C})$
to $\bar{z}$. -/
def conjComplexOnePoint : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map (star : ℂ → ℂ)

/-- Unfolding identity for `conjComplexOnePoint`. -/
theorem conjComplexOnePoint_def :
    conjComplexOnePoint = OnePoint.map (star : ℂ → ℂ) := by
  rfl

@[simp, grind =]
theorem conjComplexOnePoint_infty :
    conjComplexOnePoint ∞ = ∞ := by
  rfl

@[simp, grind =]
theorem conjComplexOnePoint_coe (z : ℂ) :
    conjComplexOnePoint (z : OnePoint ℂ) = ((star z : ℂ) : OnePoint ℂ) := by
  rfl

/-- Applying `conjComplexOnePoint` twice is the identity on `OnePoint ℂ`. -/
@[simp, grind =]
theorem conjComplexOnePoint_conjComplexOnePoint (x : OnePoint ℂ) :
    conjComplexOnePoint (conjComplexOnePoint x) = x := by
  induction x using OnePoint.rec <;> simp

/-- `conjComplexOnePoint` is an involution on `OnePoint ℂ`. -/
theorem conjComplexOnePoint_involutive : Function.Involutive conjComplexOnePoint :=
  conjComplexOnePoint_conjComplexOnePoint

/-- Complex conjugation bundled as a self-homeomorphism of `OnePoint ℂ` via
`Homeomorph.onePointCongr`. -/
def conjComplexOnePointHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjCLE.toHomeomorph.onePointCongr

@[simp, grind =]
theorem conjComplexOnePointHomeomorph_apply (x : OnePoint ℂ) :
    conjComplexOnePointHomeomorph x = conjComplexOnePoint x := by
  rfl

@[simp, grind =]
theorem conjComplexOnePointHomeomorph_symm :
    conjComplexOnePointHomeomorph.symm = conjComplexOnePointHomeomorph := by
  ext x
  induction x using OnePoint.rec <;> rfl

/-- Complex conjugation `conjComplexOnePoint` is continuous on `OnePoint ℂ`. -/
@[fun_prop]
theorem continuous_conjComplexOnePoint : Continuous conjComplexOnePoint :=
  conjComplexOnePointHomeomorph.continuous

section
open scoped ContDiff

/-- Complex conjugation `conjComplexOnePoint` is real-analytic (`C^ω`) on `OnePoint ℂ`. -/
theorem contMDiff_conjComplexOnePoint :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω conjComplexOnePoint := by
  have : IsManifold 𝓘(ℝ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ))
  have hconj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (star : ℂ → ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contMDiff
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω ((↑) : ℂ → OnePoint ℂ) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      OnePoint.contMDiff_coe.restrictScalars ℝ
  have hinv_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      OnePoint.contMDiff_invChart_symm.restrictScalars ℝ
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine ((hinv_symm.comp_contMDiffOn
      (hconj.comp_contMDiffOn (contMDiffOn_chart (x := (∞ : OnePoint ℂ))))).congr
      fun y hy ↦ ?_).contMDiffAt ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _))
    rw [OnePoint.chartAt_infty, OnePoint.invChart_source, mem_compl_singleton_iff] at hy
    induction y using OnePoint.rec with
    | infty => simp
    | coe w =>
      have hw : w ≠ 0 := fun h ↦ hy (congrArg _ h)
      simp [hw]
  | coe z =>
    refine ((hcoe.comp_contMDiffOn
      (hconj.comp_contMDiffOn (contMDiffOn_chart (x := (z : OnePoint ℂ))))).congr
      fun y hy ↦ ?_).contMDiffAt ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _))
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_source, mem_compl_singleton_iff] at hy
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe w => simp

/-- Complex conjugation bundled as a real `C^n` diffeomorphism (in particular, real-analytic at
`n = ω`) of the Riemann sphere `OnePoint ℂ`. -/
def conjComplexOnePointDiffeomorph (n : ℕ∞ω) :
    OnePoint ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ where
  toEquiv := conjComplexOnePointHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_conjComplexOnePoint.of_le le_top
  contMDiff_invFun := contMDiff_conjComplexOnePoint.of_le le_top

@[simp, grind =]
theorem conjComplexOnePointDiffeomorph_apply (n : ℕ∞ω) (x : OnePoint ℂ) :
    conjComplexOnePointDiffeomorph n x = conjComplexOnePoint x := by
  rfl

@[simp, grind =]
theorem conjComplexOnePointDiffeomorph_symm (n : ℕ∞ω) :
    (conjComplexOnePointDiffeomorph n).symm = conjComplexOnePointDiffeomorph n := by
  ext x
  induction x using OnePoint.rec <;> rfl

@[simp]
theorem conjComplexOnePointDiffeomorph_toHomeomorph (n : ℕ∞ω) :
    (conjComplexOnePointDiffeomorph n).toHomeomorph = conjComplexOnePointHomeomorph := by
  ext x
  rfl

end

private lemma writtenInExtChartAt_conjComplexOnePoint (x : OnePoint ℂ) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x conjComplexOnePoint =
      (Complex.conjCLE : ℂ → ℂ) := by
  ext w
  induction x using OnePoint.rec with
  | infty =>
    rcases eq_or_ne w 0 with rfl | hw
    · simp [writtenInExtChartAt]
    · simp [writtenInExtChartAt, hw]
  | coe z =>
    simp [writtenInExtChartAt]

/-- At every point `x : OnePoint ℂ`, the real manifold differential of `conjComplexOnePoint` acts
in model coordinates (`tangentSpaceCastModel 𝓘(ℝ, ℂ)`) as complex conjugation. -/
theorem mfderiv_conjComplexOnePoint_apply (x : OnePoint ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x v) =
      star (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x :=
    (contMDiff_conjComplexOnePoint x).mdifferentiableAt (by simp)
  rw [hdiff.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
    writtenInExtChartAt_conjComplexOnePoint]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [show fderiv ℝ (Complex.conjCLE : ℂ → ℂ) (extChartAt 𝓘(ℝ, ℂ) x x) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) from (Complex.conjCLE : ℂ →L[ℝ] ℂ).fderiv]
  rfl

/-- At every point `x : OnePoint ℂ`, the real manifold differential of `conjComplexOnePoint` is
$\mathbb{C}$-antilinear in model coordinates (`tangentSpaceCastModel 𝓘(ℝ, ℂ)`). -/
theorem mfderiv_conjComplexOnePoint_smul (x : OnePoint ℂ) (c v : ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (c • v))) =
      star c • tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v)) := by
  simp only [mfderiv_conjComplexOnePoint_apply, ContinuousLinearEquiv.apply_symm_apply,
    smul_eq_mul, star_mul']

/-- `conjComplexOnePoint` is nowhere complex-differentiable on `OnePoint ℂ`. -/
theorem not_mdifferentiableAt_conjComplexOnePoint (x : OnePoint ℂ) :
    ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) conjComplexOnePoint x := by
  intro h
  let L : ℂ →L[ℂ] ℂ :=
    (tangentSpaceCastModel 𝓘(ℂ) (conjComplexOnePoint x) : _ →L[ℂ] ℂ) ∘L
      mfderiv 𝓘(ℂ) 𝓘(ℂ) conjComplexOnePoint x ∘L
      ((tangentSpaceCastModel 𝓘(ℂ) x).symm : ℂ →L[ℂ] _)
  have hres : ∀ w : ℂ,
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm w)) = L w := fun w ↦ by
    simpa [L] using DFunLike.congr_fun (h.mfderiv_restrictScalars ℝ) w
  have h1 : star (1 : ℂ) = L 1 := by
    rw [← hres 1, mfderiv_conjComplexOnePoint_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hI : star (Complex.I : ℂ) = L Complex.I := by
    rw [← hres Complex.I, mfderiv_conjComplexOnePoint_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hcontra : (star Complex.I : ℂ) = Complex.I * star (1 : ℂ) := by
    calc (star Complex.I : ℂ) = L Complex.I := hI
      _ = L (Complex.I • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = Complex.I • L 1 := L.map_smul Complex.I 1
      _ = Complex.I * star (1 : ℂ) := by rw [smul_eq_mul, ← h1]
  have : (-Complex.I : ℂ) = Complex.I := by simpa using hcontra
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination -this
  simp [Complex.I_ne_zero] at this

/-- The geometric Weyl signed inversion and complex conjugation commute on `OnePoint ℂ`. -/
theorem weylComplexInvolution_conjComplexOnePoint (x : OnePoint ℂ) :
    weylComplexInvolution (conjComplexOnePoint x) =
      conjComplexOnePoint (weylComplexInvolution x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [hz]

/-- Function-level commutation of `weylComplexInvolution` and `conjComplexOnePoint`. -/
theorem weylComplexInvolution_comp_conjComplexOnePoint :
    weylComplexInvolution ∘ conjComplexOnePoint = conjComplexOnePoint ∘ weylComplexInvolution :=
  funext weylComplexInvolution_conjComplexOnePoint

/-- Pointwise factorization of `twistorRealInvolution` as `weylComplexInvolution` applied after
`conjComplexOnePoint`. -/
theorem twistorRealInvolution_eq_weyl_conj (x : OnePoint ℂ) :
    twistorRealInvolution x = weylComplexInvolution (conjComplexOnePoint x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [hz, neg_div, one_div]

/-- The twistor real structure equals the composition of `weylComplexInvolution` and
`conjComplexOnePoint` (in either order). -/
theorem twistorRealInvolution_eq_weyl_comp_conj :
    twistorRealInvolution = weylComplexInvolution ∘ conjComplexOnePoint :=
  funext twistorRealInvolution_eq_weyl_conj

/-- The twistor real structure also equals `conjComplexOnePoint ∘ weylComplexInvolution`. -/
theorem twistorRealInvolution_eq_conj_comp_weyl :
    twistorRealInvolution = conjComplexOnePoint ∘ weylComplexInvolution :=
  twistorRealInvolution_eq_weyl_comp_conj.trans weylComplexInvolution_comp_conjComplexOnePoint

section
open scoped ContDiff

/-- The twistor real structure `twistorRealInvolution` is real-analytic (`C^ω`) on `OnePoint ℂ`. -/
theorem contMDiff_twistorRealInvolution :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω twistorRealInvolution := by
  have hweyl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω weylComplexInvolution := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      contMDiff_weylComplexInvolution.restrictScalars ℝ
  rw [twistorRealInvolution_eq_weyl_comp_conj]
  exact hweyl.comp contMDiff_conjComplexOnePoint

/-- The twistor real structure bundled as a real `C^n` diffeomorphism (in particular, real-analytic
at `n = ω`) of the Riemann sphere `OnePoint ℂ`. -/
def twistorRealInvolutionDiffeomorph (n : ℕ∞ω) :
    OnePoint ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ where
  toEquiv :=
    { toFun := twistorRealInvolution
      invFun := twistorRealInvolution
      left_inv := twistorRealInvolution_twistorRealInvolution
      right_inv := twistorRealInvolution_twistorRealInvolution }
  contMDiff_toFun := contMDiff_twistorRealInvolution.of_le le_top
  contMDiff_invFun := contMDiff_twistorRealInvolution.of_le le_top

@[simp, grind =]
theorem twistorRealInvolutionDiffeomorph_apply (n : ℕ∞ω) (x : OnePoint ℂ) :
    twistorRealInvolutionDiffeomorph n x = twistorRealInvolution x := by
  rfl

@[simp, grind =]
theorem twistorRealInvolutionDiffeomorph_symm (n : ℕ∞ω) :
    (twistorRealInvolutionDiffeomorph n).symm = twistorRealInvolutionDiffeomorph n := by
  ext x
  rfl

@[simp]
theorem twistorRealInvolutionDiffeomorph_toHomeomorph (n : ℕ∞ω) :
    (twistorRealInvolutionDiffeomorph n).toHomeomorph = twistorRealInvolutionHomeomorph := by
  ext x
  exact (twistorRealInvolutionHomeomorph_apply x).symm

/-- Composing `twistorRealInvolution` with `conjComplexOnePoint` recovers the holomorphic
`weylComplexInvolution`. -/
theorem conj_comp_twistorRealInvolution_eq :
    conjComplexOnePoint ∘ twistorRealInvolution = weylComplexInvolution := by
  ext x
  simp [twistorRealInvolution_eq_conj_comp_weyl]

/-- Composing `twistorRealInvolution` with complex conjugation yields a complex-analytic (`C^ω`)
map on `OnePoint ℂ`, certifying anti-holomorphicity of `twistorRealInvolution`. -/
theorem contMDiff_conj_comp_twistorRealInvolution :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (conjComplexOnePoint ∘ twistorRealInvolution) := by
  rw [conj_comp_twistorRealInvolution_eq]
  exact contMDiff_weylComplexInvolution

/-- Composing `twistorRealInvolution` with complex conjugation yields a holomorphic
(`MDifferentiable`) map on `OnePoint ℂ`. -/
theorem mdifferentiable_conj_comp_twistorRealInvolution :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conjComplexOnePoint ∘ twistorRealInvolution) := by
  rw [conj_comp_twistorRealInvolution_eq]
  exact mdifferentiable_weylComplexInvolution

end

/-- At every point `x : OnePoint ℂ`, the real manifold differential of `twistorRealInvolution` is
$\mathbb{C}$-antilinear in model coordinates, certifying anti-holomorphicity on the entire
Riemann sphere. -/
theorem mfderiv_twistorRealInvolution_smul (x : OnePoint ℂ) (c v : ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (twistorRealInvolution x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) twistorRealInvolution x
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (c • v))) =
      star c • tangentSpaceCastModel 𝓘(ℝ, ℂ) (twistorRealInvolution x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) twistorRealInvolution x
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v)) := by
  have hconj : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x :=
    (contMDiff_conjComplexOnePoint x).mdifferentiableAt (by simp)
  have hweyl_ℂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) weylComplexInvolution (conjComplexOnePoint x) :=
    mdifferentiable_weylComplexInvolution _
  have hweyl_ℝ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) weylComplexInvolution
      (conjComplexOnePoint x) :=
    hweyl_ℂ.restrictScalars ℝ
  let L : ℂ →L[ℂ] ℂ :=
    (tangentSpaceCastModel 𝓘(ℂ) (weylComplexInvolution (conjComplexOnePoint x)) : _ →L[ℂ] ℂ) ∘L
      mfderiv 𝓘(ℂ) 𝓘(ℂ) weylComplexInvolution (conjComplexOnePoint x) ∘L
      ((tangentSpaceCastModel 𝓘(ℂ) (conjComplexOnePoint x)).symm : ℂ →L[ℂ] _)
  have hweyl_res : ∀ u : ℂ,
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (weylComplexInvolution (conjComplexOnePoint x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) weylComplexInvolution (conjComplexOnePoint x)
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)).symm u)) = L u := fun u ↦ by
    simpa [L] using DFunLike.congr_fun (hweyl_ℂ.mfderiv_restrictScalars ℝ) u
  have hcomp (w : ℂ) :
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (twistorRealInvolution x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) twistorRealInvolution x
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm w)) =
        L (tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm w))) := by
    rw [twistorRealInvolution_eq_weyl_comp_conj, mfderiv_comp_apply x hweyl_ℝ hconj]
    have hsymm :
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm w) =
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)).symm
            (tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjComplexOnePoint x
                ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm w))) :=
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) (conjComplexOnePoint x)).symm_apply_apply _).symm
    conv_lhs => rw [hsymm]
    exact hweyl_res _
  rw [hcomp (c • v), hcomp v, mfderiv_conjComplexOnePoint_smul, L.map_smul]

/-- The twistor real structure `twistorRealInvolution` is nowhere complex-differentiable on
`OnePoint ℂ`. -/
theorem not_mdifferentiableAt_twistorRealInvolution (x : OnePoint ℂ) :
    ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) twistorRealInvolution x := by
  intro h
  have hdiff : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) twistorRealInvolution :=
    contMDiff_twistorRealInvolution.mdifferentiable (by simp)
  have hcomp_id : twistorRealInvolution ∘ twistorRealInvolution = id :=
    funext twistorRealInvolution_twistorRealInvolution
  let L : ℂ →L[ℂ] ℂ :=
    (tangentSpaceCastModel 𝓘(ℂ) (twistorRealInvolution x) : _ →L[ℂ] ℂ) ∘L
      mfderiv 𝓘(ℂ) 𝓘(ℂ) twistorRealInvolution x ∘L
      ((tangentSpaceCastModel 𝓘(ℂ) x).symm : ℂ →L[ℂ] _)
  have hres : ∀ w : ℂ,
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (twistorRealInvolution x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) twistorRealInvolution x
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm w)) = L w := fun w ↦ by
    simpa [L] using DFunLike.congr_fun (h.mfderiv_restrictScalars ℝ) w
  have hI_lin : L Complex.I = Complex.I * L 1 := by
    calc L Complex.I = L (Complex.I • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = Complex.I • L 1 := L.map_smul Complex.I 1
      _ = Complex.I * L 1 := smul_eq_mul _ _
  have hI_anti : L Complex.I = star Complex.I * L 1 := by
    have ha := mfderiv_twistorRealInvolution_smul x Complex.I (1 : ℂ)
    rw [smul_eq_mul, mul_one, hres Complex.I, hres 1, smul_eq_mul] at ha
    exact ha
  have hL1_zero : L 1 = 0 := by
    have h2I : (2 : ℂ) * Complex.I * L 1 = 0 := by
      have heq : Complex.I * L 1 = -Complex.I * L 1 := by
        simpa [Complex.star_def, Complex.conj_I] using hI_lin.symm.trans hI_anti
      linear_combination heq
    rcases mul_eq_zero.mp h2I with hcoeff | hL1
    · exact absurd hcoeff (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact hL1
  have hv_zero :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) twistorRealInvolution x
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (1 : ℂ)) = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℂ) (twistorRealInvolution x)).injective
    rw [map_zero, hres 1, hL1_zero]
  have hmf := mfderiv_comp_apply x (hdiff (twistorRealInvolution x)) (hdiff x)
    ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (1 : ℂ))
  rw [hv_zero, map_zero, hcomp_id, mfderiv_id] at hmf
  change (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (1 : ℂ) = 0 at hmf
  have h10 := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℂ) x) hmf
  rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h10
  exact one_ne_zero h10

/-! ### 4. Multiplicative $\mathbb{C}^\times$-action and Simpson's twisted equivariance -/

/-- Multiplicative scaling of `OnePoint ℂ` by nonzero complex numbers
$\lambda \in \mathbb{C}^\times$, fixing $\infty$ and multiplying finite coordinates by $\lambda$. -/
scoped instance instSMulComplexUnitsOnePoint : SMul ℂˣ (OnePoint ℂ) where
  smul c := OnePoint.map fun z : ℂ ↦ (c : ℂ) * z

@[scoped simp, scoped grind =]
theorem units_smul_infty (c : ℂˣ) : c • (∞ : OnePoint ℂ) = ∞ := by
  rfl

@[scoped simp, scoped grind =]
theorem units_smul_coe (c : ℂˣ) (z : ℂ) :
    c • (z : OnePoint ℂ) = (((c : ℂ) * z : ℂ) : OnePoint ℂ) := by
  rfl

/-- Multiplicative group action of $\mathbb{C}^\times$ on the Riemann sphere `OnePoint ℂ` scaling
finite coordinates and fixing $\infty$. -/
scoped instance complexUnitsMulActionOnePoint : MulAction ℂˣ (OnePoint ℂ) where
  one_smul x := by
    induction x using OnePoint.rec <;> simp
  mul_smul c₁ c₂ x := by
    induction x using OnePoint.rec <;> simp [mul_assoc]

/-- Simpson's twisted $\mathbb{C}^\times$-equivariance of the twistor real structure: for every
$\lambda \in \mathbb{C}^\times$ and every $z \in \widehat{\mathbb{C}}$,
$\sigma(\lambda \cdot z) = (\bar{\lambda})^{-1} \cdot \sigma(z)$. -/
theorem twistorRealInvolution_units_smul (c : ℂˣ) (x : OnePoint ℂ) :
    twistorRealInvolution (c • x) = (star c)⁻¹ • twistorRealInvolution x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero c.ne_zero hz
      have hsc : star (c : ℂ) ≠ 0 := star_ne_zero.2 c.ne_zero
      have hsz : star z ≠ 0 := star_ne_zero.2 hz
      rw [units_smul_coe, twistorRealInvolution_coe hcz, twistorRealInvolution_coe hz,
        units_smul_coe]
      apply congrArg OnePoint.some
      have hinv : (((star c)⁻¹ : ℂˣ) : ℂ) = (star (c : ℂ))⁻¹ := by
        rw [Units.val_inv_eq_inv_val, Units.coe_star]
      rw [hinv, star_mul']
      field_simp

/-! ### 5. Odd positive integer Frobenius dynamics on the twistor line -/

/-- The multiplicative submonoid $\mathbb{N}_{\mathrm{odd}}^\times \subseteq \mathbb{N}$ consisting
of all odd natural numbers. -/
def oddNatPosSubmonoid : Submonoid ℕ where
  carrier := {n : ℕ | Odd n}
  one_mem' := odd_one
  mul_mem' ha hb := ha.mul hb

/-- Unfolding identity for the carrier of `oddNatPosSubmonoid`. -/
theorem oddNatPosSubmonoid_def :
    (oddNatPosSubmonoid : Set ℕ) = {n : ℕ | Odd n} := by
  rfl

@[simp, grind =]
theorem mem_oddNatPosSubmonoid_iff {n : ℕ} :
    n ∈ oddNatPosSubmonoid ↔ Odd n :=
  Iff.rfl

/-- Carrier type $\mathbb{N}_{\mathrm{odd}}^\times$ of odd positive natural numbers, inheriting its
`CommMonoid` structure from `oddNatPosSubmonoid`. -/
abbrev OddNatPos : Type := oddNatPosSubmonoid

/-- Every element of `OddNatPos` is strictly positive. -/
theorem OddNatPos.pos (n : OddNatPos) : 0 < n.1 :=
  n.2.pos

/-- Every element of `OddNatPos` is nonzero. -/
theorem OddNatPos.ne_zero (n : OddNatPos) : n.1 ≠ 0 :=
  n.pos.ne'

/-- Every odd natural number leaves remainder $1$ or $3$ modulo $4$. -/
theorem odd_mod_four_eq_one_or_three {n : ℕ} (hn : Odd n) :
    n % 4 = 1 ∨ n % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hn
  omega

private lemma pow_onePoint_mul (k l : ℕ) (x : OnePoint ℂ) :
    OnePoint.map (fun z : ℂ ↦ z ^ (k * l)) x =
      OnePoint.map (fun z : ℂ ↦ z ^ k) (OnePoint.map (fun z : ℂ ↦ z ^ l) x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [pow_mul']

private lemma pow_onePoint_weyl_comm {k : ℕ} (hk : Odd k) (x : OnePoint ℂ) :
    OnePoint.map (fun z : ℂ ↦ z ^ k) (weylComplexInvolution x) =
      weylComplexInvolution (OnePoint.map (fun z : ℂ ↦ z ^ k) x) := by
  have hk0 : k ≠ 0 := hk.pos.ne'
  induction x using OnePoint.rec with
  | infty => simp [zero_pow hk0]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [zero_pow hk0]
    · have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
      simp [hz, hzk, hk.neg_pow, inv_pow]

private lemma pow_onePoint_conj_comm (k : ℕ) (x : OnePoint ℂ) :
    OnePoint.map (fun z : ℂ ↦ z ^ k) (conjComplexOnePoint x) =
      conjComplexOnePoint (OnePoint.map (fun z : ℂ ↦ z ^ k) x) := by
  induction x using OnePoint.rec <;> simp

private lemma continuous_pow_onePoint {k : ℕ} (hk : k ≠ 0) :
    Continuous (OnePoint.map fun z : ℂ ↦ z ^ k) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, OnePoint.continuous_coe.comp (continuous_pow k)⟩
  change Tendsto (fun z : ℂ ↦ ((z ^ k : ℂ) : OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 ∞)
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  have hnorm : (fun z : ℂ ↦ ‖z ^ k‖) = fun z : ℂ ↦ ‖z‖ ^ k := funext fun z ↦ norm_pow z k
  rw [hnorm]
  exact (tendsto_pow_atTop hk).comp tendsto_norm_cobounded_atTop

/-- The branched odd Frobenius map $\mathrm{Fr}_n : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$
for $n \in \mathbb{N}_{\mathrm{odd}}^\times$, acting as $z \mapsto z^n$ when $n \equiv 1 \pmod 4$
and as $z \mapsto -1 / z^n$ ($0 \leftrightarrow \infty$) when $n \equiv 3 \pmod 4$. -/
def oddFrobTwistorMap (n : OddNatPos) (x : OnePoint ℂ) : OnePoint ℂ :=
  if n.1 % 4 = 1 then
    OnePoint.map (fun z : ℂ ↦ z ^ n.1) x
  else
    weylComplexInvolution (OnePoint.map (fun z : ℂ ↦ z ^ n.1) x)

/-- Unfolding identity for `oddFrobTwistorMap`. -/
theorem oddFrobTwistorMap_def (n : OddNatPos) (x : OnePoint ℂ) :
    oddFrobTwistorMap n x =
      if n.1 % 4 = 1 then
        OnePoint.map (fun z : ℂ ↦ z ^ n.1) x
      else
        weylComplexInvolution (OnePoint.map (fun z : ℂ ↦ z ^ n.1) x) := by
  rfl

/-- For $n \equiv 1 \pmod 4$, `oddFrobTwistorMap n` fixes $\infty$. -/
@[simp, grind =]
theorem oddFrobTwistorMap_infty_of_mod_four_eq_one {n : OddNatPos} (hn : n.1 % 4 = 1) :
    oddFrobTwistorMap n ∞ = ∞ := by
  simp [oddFrobTwistorMap_def, hn]

/-- For $n \equiv 1 \pmod 4$, `oddFrobTwistorMap n` sends $(z : \mathbb{C})$ to $z^n$. -/
@[simp, grind =]
theorem oddFrobTwistorMap_coe_of_mod_four_eq_one {n : OddNatPos} (hn : n.1 % 4 = 1) (z : ℂ) :
    oddFrobTwistorMap n (z : OnePoint ℂ) = ((z ^ n.1 : ℂ) : OnePoint ℂ) := by
  simp [oddFrobTwistorMap_def, hn]

/-- For $n \equiv 1 \pmod 4$, `oddFrobTwistorMap n` fixes $0$. -/
@[grind =]
theorem oddFrobTwistorMap_zero_of_mod_four_eq_one {n : OddNatPos} (hn : n.1 % 4 = 1) :
    oddFrobTwistorMap n ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [oddFrobTwistorMap_def, hn, zero_pow n.ne_zero]

/-- For $n \equiv 3 \pmod 4$, `oddFrobTwistorMap n` sends $\infty$ to $0$. -/
@[simp, grind =]
theorem oddFrobTwistorMap_infty_of_mod_four_eq_three {n : OddNatPos} (hn : n.1 % 4 = 3) :
    oddFrobTwistorMap n ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  simp [oddFrobTwistorMap_def, hn]

/-- For $n \equiv 3 \pmod 4$, `oddFrobTwistorMap n` sends $0$ to $\infty$. -/
@[simp, grind =]
theorem oddFrobTwistorMap_zero_of_mod_four_eq_three {n : OddNatPos} (hn : n.1 % 4 = 3) :
    oddFrobTwistorMap n ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [oddFrobTwistorMap_def, hn, zero_pow n.ne_zero]

/-- For $n \equiv 3 \pmod 4$ and $z \neq 0$, `oddFrobTwistorMap n` sends $z$ to $-1 / z^n$. -/
@[simp, grind =]
theorem oddFrobTwistorMap_coe_of_mod_four_eq_three {n : OddNatPos} (hn : n.1 % 4 = 3) {z : ℂ}
    (hz : z ≠ 0) :
    oddFrobTwistorMap n (z : OnePoint ℂ) = ((-1 / z ^ n.1 : ℂ) : OnePoint ℂ) := by
  have hzn : z ^ n.1 ≠ 0 := pow_ne_zero n.1 hz
  simp [oddFrobTwistorMap_def, hn, hzn, neg_div, one_div]

/-- At $1 \in \mathbb{N}_{\mathrm{odd}}^\times$, `oddFrobTwistorMap 1` is the identity on
`OnePoint ℂ`. -/
@[simp, grind =]
theorem oddFrobTwistor_one (x : OnePoint ℂ) :
    oddFrobTwistorMap 1 x = x := by
  have h1 : (1 : OddNatPos).1 = 1 := rfl
  rw [oddFrobTwistorMap_def, h1]
  induction x using OnePoint.rec <;> simp

/-- `oddFrobTwistorMap` respects multiplication in $\mathbb{N}_{\mathrm{odd}}^\times$:
$\mathrm{Fr}_{m n}(x) = \mathrm{Fr}_m(\mathrm{Fr}_n(x))$. -/
theorem oddFrobTwistor_mul (m n : OddNatPos) (x : OnePoint ℂ) :
    oddFrobTwistorMap (m * n) x = oddFrobTwistorMap m (oddFrobTwistorMap n x) := by
  have hmul_val : (m * n).1 = m.1 * n.1 := rfl
  rcases odd_mod_four_eq_one_or_three m.2 with hm | hm <;>
    rcases odd_mod_four_eq_one_or_three n.2 with hn | hn
  · have hmn : m.1 * n.1 % 4 = 1 := by rw [Nat.mul_mod, hm, hn]
    simp only [oddFrobTwistorMap_def, hmul_val, hm, hn, hmn, ↓reduceIte]
    exact pow_onePoint_mul m.1 n.1 x
  · have hmn : m.1 * n.1 % 4 = 3 := by rw [Nat.mul_mod, hm, hn]
    have hne : (3 : ℕ) ≠ 1 := by decide
    simp only [oddFrobTwistorMap_def, hmul_val, hm, hn, hmn, hne, ↓reduceIte]
    rw [pow_onePoint_mul, pow_onePoint_weyl_comm m.2]
  · have hmn : m.1 * n.1 % 4 = 3 := by rw [Nat.mul_mod, hm, hn]
    have hne : (3 : ℕ) ≠ 1 := by decide
    simp only [oddFrobTwistorMap_def, hmul_val, hm, hn, hmn, hne, ↓reduceIte]
    rw [pow_onePoint_mul]
  · have hmn : m.1 * n.1 % 4 = 1 := by rw [Nat.mul_mod, hm, hn]
    have hne : (3 : ℕ) ≠ 1 := by decide
    simp only [oddFrobTwistorMap_def, hmul_val, hm, hn, hmn, hne, ↓reduceIte]
    rw [pow_onePoint_weyl_comm m.2, weylComplexInvolution_weylComplexInvolution, pow_onePoint_mul]

/-- Scalar multiplication instance of `OddNatPos` on `OnePoint ℂ` via `oddFrobTwistorMap`. -/
instance instSMulOddNatPosOnePoint : SMul OddNatPos (OnePoint ℂ) where
  smul := oddFrobTwistorMap

@[simp, grind =]
theorem oddNatPos_smul_def (n : OddNatPos) (x : OnePoint ℂ) :
    n • x = oddFrobTwistorMap n x := by
  rfl

/-- Multiplicative monoid action of `OddNatPos` on `OnePoint ℂ` via `oddFrobTwistorMap`. -/
instance instMulActionOddNatPosOnePoint : MulAction OddNatPos (OnePoint ℂ) where
  one_smul := oddFrobTwistor_one
  mul_smul := oddFrobTwistor_mul

/-- For every $n \in \mathbb{N}_{\mathrm{odd}}^\times$, the branched Frobenius map
`oddFrobTwistorMap n` is continuous on `OnePoint ℂ`. -/
@[fun_prop]
theorem continuous_oddFrobTwistorMap (n : OddNatPos) : Continuous (oddFrobTwistorMap n) := by
  unfold oddFrobTwistorMap
  split_ifs
  · exact continuous_pow_onePoint n.ne_zero
  · exact continuous_weylComplexInvolution.comp (continuous_pow_onePoint n.ne_zero)

/-- Strict commutation of the branched odd Frobenius action with the quaternionic real structure:
$\mathrm{Fr}_n(\sigma(x)) = \sigma(\mathrm{Fr}_n(x))$ for every $n \in
\mathbb{N}_{\mathrm{odd}}^\times$ and $x \in \widehat{\mathbb{C}}$. -/
theorem oddFrobTwistorMap_twistorRealInvolution (n : OddNatPos) (x : OnePoint ℂ) :
    oddFrobTwistorMap n (twistorRealInvolution x) =
      twistorRealInvolution (oddFrobTwistorMap n x) := by
  have hpow : OnePoint.map (fun z : ℂ ↦ z ^ n.1) (twistorRealInvolution x) =
      twistorRealInvolution (OnePoint.map (fun z : ℂ ↦ z ^ n.1) x) := by
    rw [twistorRealInvolution_eq_weyl_conj, pow_onePoint_weyl_comm n.2,
      pow_onePoint_conj_comm n.1, ← twistorRealInvolution_eq_weyl_conj]
  rw [oddFrobTwistorMap_def, oddFrobTwistorMap_def]
  split_ifs
  · exact hpow
  · rw [hpow, twistorRealInvolution_eq_conj_comp_weyl]
    simp only [Function.comp_apply, weylComplexInvolution_conjComplexOnePoint]

end Papers.arxiv_2609_00299

end
