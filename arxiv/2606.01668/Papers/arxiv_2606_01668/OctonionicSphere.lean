module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Bickford, "$\varrho$: The Self-Referential Fixed Point of the Complex Exponential",
arXiv:2606.01668v1 (2026-06-01), https://arxiv.org/abs/2606.01668v1.
Original paper copyright (c) 2026 Michael Bickford, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Octonion.Automorphism
public import PaperLib.Analysis.Octonion.Exponential
public import PaperLib.Analysis.Octonion.SphericalGeometry
public import PaperLib.Analysis.Octonion.TwistAngle
public import Papers.arxiv_2606_01668.DynamicsAndLattice
public import Papers.arxiv_2606_01668.FixedPoint

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.Ring.Associator

/-!
# The Octonionic Fixed-Point Sphere, Spherical Trigonometry, and Concentric Shells

Formalization of Sections 11 and 12 (together with the Section 13 real self-reference constant
$\Omega$) of Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex
Exponential* (`arXiv:2606.01668`, https://arxiv.org/abs/2606.01668).

## Main declarations

- **Section 11 — The octonionic fixed-point sphere**:
  `Papers.arxiv_2606_01668.varrhoSpherePt`, `Papers.arxiv_2606_01668.varrhoSpherePt_def`,
  `Papers.arxiv_2606_01668.varrhoSpherePt_eq_sliceEmbed`,
  `Papers.arxiv_2606_01668.re_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.sub_re_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.exp_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.varrhoFixedSphere`,
  `Papers.arxiv_2606_01668.varrhoFixedSphere_def`,
  `Papers.arxiv_2606_01668.mem_varrhoFixedSphere_iff`,
  `Papers.arxiv_2606_01668.mem_varrhoFixedSphere_iff_imaginaryUnitSphere`,
  `Papers.arxiv_2606_01668.exp_fixedPt_and_norm_imag_mem_Ioo_iff`,
  `Papers.arxiv_2606_01668.exp_add_fixedPt_iff_mem_imaginaryUnitSphere`.
- **Section 11 — Modulus invariance and associator scaling (`Corollary 5` & `Corollary 6`)**:
  `Papers.arxiv_2606_01668.norm_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.norm_eq_norm_varrho_of_mem_varrhoFixedSphere`,
  `Papers.arxiv_2606_01668.algAut_map_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.algAut_mem_varrhoFixedSphere_iff`,
  `Papers.arxiv_2606_01668.norm_algAut_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.associator_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.norm_associator_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.norm_associatorImag_of_pairwise_orthogonal`,
  `Papers.arxiv_2606_01668.norm_associator_varrhoSpherePt_le_two_mul`,
  `Papers.arxiv_2606_01668.norm_associator_varrhoSpherePt_eq_two_mul_iff`,
  `Papers.arxiv_2606_01668.norm_associator_varrhoSpherePt_eq_two_mul_iff_scalarThreeForm`.
- **Section 12 — Spherical trigonometry on $S^6$**:
  `Papers.arxiv_2606_01668.sphereDir`, `Papers.arxiv_2606_01668.sphereDir_def`,
  `Papers.arxiv_2606_01668.sphereDir_varrhoSpherePt`,
  `Papers.arxiv_2606_01668.norm_sphereDir_eq_one`,
  `Papers.arxiv_2606_01668.varrhoSpherePt_sphereDir`,
  `Papers.arxiv_2606_01668.associator_alternating_and_vanishing_quat`,
  `Papers.arxiv_2606_01668.associator_varrhoSpherePt_eq_zero_of_mem_quatSubalgebraImag`,
  `Papers.arxiv_2606_01668.orderGate_varrhoSphere`,
  `Papers.arxiv_2606_01668.orderGate_std_basis_evaluation`,
  `Papers.arxiv_2606_01668.assocNorm_escaping_volume`,
  `Papers.arxiv_2606_01668.octPythagorean_varrhoSphere`,
  `Papers.arxiv_2606_01668.octPythagorean_homogeneous`,
  `Papers.arxiv_2606_01668.twistAngle_sphere_summary`,
  `Papers.arxiv_2606_01668.twistAngle_extremes_and_completeness`,
  `Papers.arxiv_2606_01668.recovery_from_projections_of_orthonormal`,
  `Papers.arxiv_2606_01668.recovery_from_projections`.
- **Section 12 — Concentric fixed-point shells (`cor:shells`)**:
  `Papers.arxiv_2606_01668.varrhoBranchShell`,
  `Papers.arxiv_2606_01668.varrhoBranchShell_def`,
  `Papers.arxiv_2606_01668.mem_varrhoBranchShell_iff`,
  `Papers.arxiv_2606_01668.varrhoBranchShell_zero`,
  `Papers.arxiv_2606_01668.pairwise_disjoint_varrhoBranchShell`,
  `Papers.arxiv_2606_01668.exp_fixedPt_set_eq_iUnion_varrhoBranchShell`,
  `Papers.arxiv_2606_01668.tendsto_varrhoBranch_im_div_two_pi_mul`,
  `Papers.arxiv_2606_01668.tendsto_varrhoBranch_im_sub_two_pi_mul`,
  `Papers.arxiv_2606_01668.tendsto_varrhoBranch_im_succ_sub`,
  `Papers.arxiv_2606_01668.tendsto_norm_exp_spectrumSol_succ_sub`.
- **Section 13 — Real self-reference constant $\Omega = W(1)$**:
  `Papers.arxiv_2606_01668.existsUnique_omega_real`.

## Source correspondence

- Section 11 (`thm:octonion`, Corollary 5, Corollary 6, lines 354–391):
  `varrhoSpherePt`, `varrhoFixedSphere`, `exp_fixedPt_and_norm_imag_mem_Ioo_iff`,
  `exp_add_fixedPt_iff_mem_imaginaryUnitSphere`, `norm_eq_norm_varrho_of_mem_varrhoFixedSphere`,
  `algAut_mem_varrhoFixedSphere_iff`, `associator_varrhoSpherePt`, `norm_associator_varrhoSpherePt`,
  `norm_associator_varrhoSpherePt_eq_two_mul_iff`.
- Section 12 (`lem:alt`, `lem:gate`, `lem:escaping`, `thm:octpythag`, `cor:twist`, `cor:shells`,
  and exact-polynomial Remark, lines 393–463): `associator_alternating_and_vanishing_quat`,
  `orderGate_varrhoSphere`, `orderGate_std_basis_evaluation`, `assocNorm_escaping_volume`,
  `octPythagorean_varrhoSphere`, `octPythagorean_homogeneous`, `twistAngle_sphere_summary`,
  `twistAngle_extremes_and_completeness`, `recovery_from_projections_of_orthonormal`,
  `recovery_from_projections`, `varrhoBranchShell`, `pairwise_disjoint_varrhoBranchShell`,
  `exp_fixedPt_set_eq_iUnion_varrhoBranchShell`, `tendsto_varrhoBranch_im_div_two_pi_mul`,
  `tendsto_varrhoBranch_im_succ_sub`, `tendsto_norm_exp_spectrumSol_succ_sub`.
- Section 13 (Omega constant item, line 474): `existsUnique_omega_real`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01668

open TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal
open Octonion.SphericalGeometry Octonion.TwistAngle Filter Set
open scoped InnerProductSpace Topology

/-! ### Section 11: The Octonionic Fixed-Point Sphere -/

/-- The point $\varrho_U = \Re(\varrho) \cdot 1 + \Im(\varrho)\, U$ on the octonionic fixed-point
sphere corresponding to an imaginary direction $U \in \mathrm{Im}\,\mathbb{O}$. -/
noncomputable def varrhoSpherePt (U : imaginary ℝ) : DivisionOctonionReal :=
  varrho.re • (1 : DivisionOctonionReal) + varrho.im • U.1

/-- Definitional unfolding of `Papers.arxiv_2606_01668.varrhoSpherePt`. -/
theorem varrhoSpherePt_def (U : imaginary ℝ) :
    varrhoSpherePt U = varrho.re • (1 : DivisionOctonionReal) + varrho.im • U.1 :=
  rfl

/-- Slice embedding representation `varrhoSpherePt U = sliceEmbed U.1 varrho`. -/
theorem varrhoSpherePt_eq_sliceEmbed (U : imaginary ℝ) :
    varrhoSpherePt U = sliceEmbed U.1 varrho := by
  rw [varrhoSpherePt_def, sliceEmbed_def]

/-- Real part of `varrhoSpherePt U`. -/
@[simp]
theorem re_varrhoSpherePt (U : imaginary ℝ) : (varrhoSpherePt U).fst.re = varrho.re := by
  have hreU : U.1.fst.re = 0 := mem_imaginary_iff_re.mp U.2
  rw [varrhoSpherePt_def]
  simp [hreU]

/-- Purely imaginary part of `varrhoSpherePt U`. -/
theorem sub_re_varrhoSpherePt (U : imaginary ℝ) :
    varrhoSpherePt U - (varrhoSpherePt U).fst.re • (1 : DivisionOctonionReal) =
      varrho.im • U.1 := by
  rw [re_varrhoSpherePt, varrhoSpherePt_def, add_sub_cancel_left]

/-- Every unit direction `‖U‖ = 1` yields a fixed point `exp (varrhoSpherePt U) = varrhoSpherePt U`.
-/
theorem exp_varrhoSpherePt {U : imaginary ℝ} (hU : ‖U‖ = 1) :
    exp (varrhoSpherePt U) = varrhoSpherePt U := by
  have hU_sph : U.1 ∈ imaginaryUnitSphere :=
    mem_imaginaryUnitSphere_iff.mpr ⟨U.2, (Submodule.norm_coe U).trans hU⟩
  rw [varrhoSpherePt_eq_sliceEmbed, exp_sliceEmbed hU_sph, exp_varrho]

/-- The principal octonionic fixed-point sphere
$\{\Re(\varrho) \cdot 1 + \Im(\varrho)\, U \mid U \in S^6\}$. -/
def varrhoFixedSphere : Set DivisionOctonionReal :=
  {X | ∃ U : imaginary ℝ, ‖U‖ = 1 ∧ X = varrhoSpherePt U}

/-- Definitional unfolding of `Papers.arxiv_2606_01668.varrhoFixedSphere`. -/
theorem varrhoFixedSphere_def :
    varrhoFixedSphere = {X | ∃ U : imaginary ℝ, ‖U‖ = 1 ∧ X = varrhoSpherePt U} :=
  rfl

/-- Membership characterization for `varrhoFixedSphere`. -/
@[grind =]
theorem mem_varrhoFixedSphere_iff {X : DivisionOctonionReal} :
    X ∈ varrhoFixedSphere ↔ ∃ U : imaginary ℝ, ‖U‖ = 1 ∧ X = varrhoSpherePt U :=
  Iff.rfl

/-- Equivalent membership characterization in terms of `DivisionOctonionReal.imaginaryUnitSphere`.
-/
theorem mem_varrhoFixedSphere_iff_imaginaryUnitSphere {X : DivisionOctonionReal} :
    X ∈ varrhoFixedSphere ↔
      ∃ U ∈ imaginaryUnitSphere,
        X = varrho.re • (1 : DivisionOctonionReal) + varrho.im • U := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U.1, mem_imaginaryUnitSphere_iff.mpr ⟨U.2, (Submodule.norm_coe U).trans hU⟩,
      varrhoSpherePt_def U⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨⟨U, hU.1⟩, ?_, (varrhoSpherePt_def ⟨U, hU.1⟩).symm⟩
    exact (Submodule.norm_coe (⟨U, hU.1⟩ : imaginary ℝ)).symm.trans hU.2

/-- **`thm:octonion` (general form)**: an octonion `X` is a fixed point of `exp` with imaginary
radius `‖X - Re(X) • 1‖ ∈ (0, π)` if and only if `X ∈ varrhoFixedSphere`. -/
theorem exp_fixedPt_and_norm_imag_mem_Ioo_iff (X : DivisionOctonionReal) :
    (exp X = X ∧ ‖X - X.fst.re • (1 : DivisionOctonionReal)‖ ∈ Ioo 0 Real.pi) ↔
      X ∈ varrhoFixedSphere := by
  let s : ℝ := X.fst.re
  let v : DivisionOctonionReal := X - s • (1 : DivisionOctonionReal)
  have hv : v ∈ imaginary ℝ := sub_re_smul_one_mem_imaginary X
  have hX_eq : s • (1 : DivisionOctonionReal) + v = X := add_sub_cancel _ _
  constructor
  · rintro ⟨hexp, hlo, hhi⟩
    have hfixed :
        exp (s • (1 : DivisionOctonionReal) + v) = s • (1 : DivisionOctonionReal) + v := by
      simpa only [hX_eq] using hexp
    obtain ⟨hv0, hz_exp⟩ := (exp_fixedPt_iff s hv).mp hfixed
    have hz : (⟨s, ‖v‖⟩ : ℂ) = varrho :=
      varrho_eq_of_exp_eq hz_exp hlo hhi
    have hs_eq : s = varrho.re := congrArg Complex.re hz
    have hv_norm : ‖v‖ = varrho.im := congrArg Complex.im hz
    let U : imaginary ℝ := ‖v‖⁻¹ • ⟨v, hv⟩
    have hU_norm : ‖U‖ = 1 := by
      have hv_sub_norm : ‖(⟨v, hv⟩ : imaginary ℝ)‖ = ‖v‖ :=
        (Submodule.norm_coe (⟨v, hv⟩ : imaginary ℝ)).symm
      dsimp only [U]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlo.le), hv_sub_norm,
        inv_mul_cancel₀ hlo.ne']
    refine ⟨U, hU_norm, ?_⟩
    have hv_eq : varrho.im • U.1 = v := by
      rw [← hv_norm]
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hlo.ne', one_smul]
    calc
      X = s • (1 : DivisionOctonionReal) + v := hX_eq.symm
      _ = varrho.re • (1 : DivisionOctonionReal) + varrho.im • U.1 := by
        rw [hs_eq, hv_eq]
      _ = varrhoSpherePt U := (varrhoSpherePt_def U).symm
  · rintro ⟨U, hU, rfl⟩
    have hU_sph : U.1 ∈ imaginaryUnitSphere :=
      mem_imaginaryUnitSphere_iff.mpr ⟨U.2, (Submodule.norm_coe U).trans hU⟩
    refine ⟨exp_varrhoSpherePt hU, ?_⟩
    rw [sub_re_varrhoSpherePt, norm_smul, Real.norm_of_nonneg varrho_im_pos.le,
      norm_eq_one_of_mem_imaginaryUnitSphere hU_sph, mul_one]
    exact ⟨varrho_im_pos, varrho_im_lt_pi⟩

/-- **`thm:octonion` ($s + v$ form)**: for `s : ℝ` and `v ∈ imaginary ℝ` with `0 < ‖v‖ < π`,
`exp (s • 1 + v) = s • 1 + v` iff `s • 1 + v = Re(ϱ) • 1 + Im(ϱ) • U` for some
`U ∈ imaginaryUnitSphere`. -/
theorem exp_add_fixedPt_iff_mem_imaginaryUnitSphere (s : ℝ) {v : DivisionOctonionReal}
    (hv : v ∈ imaginary ℝ) (hlo : 0 < ‖v‖) (hhi : ‖v‖ < Real.pi) :
    exp (s • (1 : DivisionOctonionReal) + v) = s • (1 : DivisionOctonionReal) + v ↔
      ∃ U ∈ imaginaryUnitSphere,
        s • (1 : DivisionOctonionReal) + v =
          varrho.re • (1 : DivisionOctonionReal) + varrho.im • U := by
  have hre : (s • (1 : DivisionOctonionReal) + v).fst.re = s := by
    simp [mem_imaginary_iff_re.mp hv]
  have hsub : (s • (1 : DivisionOctonionReal) + v) -
      (s • (1 : DivisionOctonionReal) + v).fst.re • (1 : DivisionOctonionReal) = v := by
    rw [hre, add_sub_cancel_left]
  rw [← mem_varrhoFixedSphere_iff_imaginaryUnitSphere,
    ← exp_fixedPt_and_norm_imag_mem_Ioo_iff (s • (1 : DivisionOctonionReal) + v), hsub]
  exact ⟨fun h ↦ ⟨h, hlo, hhi⟩, fun h ↦ h.1⟩

/-- **Corollary 5 (Section 11)**: every sphere point `varrhoSpherePt U` (`‖U‖ = 1`) has norm
`‖varrho‖`. -/
theorem norm_varrhoSpherePt {U : imaginary ℝ} (hU : ‖U‖ = 1) :
    ‖varrhoSpherePt U‖ = ‖varrho‖ := by
  have hU_sph : U.1 ∈ imaginaryUnitSphere :=
    mem_imaginaryUnitSphere_iff.mpr ⟨U.2, (Submodule.norm_coe U).trans hU⟩
  rw [varrhoSpherePt_eq_sliceEmbed, norm_sliceEmbed hU_sph]

/-- Every point of `varrhoFixedSphere` has modulus `‖varrho‖`. -/
theorem norm_eq_norm_varrho_of_mem_varrhoFixedSphere {X : DivisionOctonionReal}
    (hX : X ∈ varrhoFixedSphere) : ‖X‖ = ‖varrho‖ := by
  rcases hX with ⟨U, hU, rfl⟩
  exact norm_varrhoSpherePt hU

/-- Every $G_2$ automorphism `f : AlgAut` acts on `varrhoSpherePt` through `f.restrictImag`. -/
theorem algAut_map_varrhoSpherePt (f : AlgAut) (U : imaginary ℝ) :
    f (varrhoSpherePt U) = varrhoSpherePt (f.restrictImag U) := by
  rw [varrhoSpherePt_def, varrhoSpherePt_def, f.map_add, f.map_smul, f.map_smul, f.map_one,
    f.coe_restrictImag_apply]

/-- Every $G_2$ automorphism `f : AlgAut` preserves `varrhoFixedSphere`. -/
theorem algAut_mem_varrhoFixedSphere_iff (f : AlgAut) (X : DivisionOctonionReal) :
    f X ∈ varrhoFixedSphere ↔ X ∈ varrhoFixedSphere := by
  constructor
  · rintro ⟨U, hU, hX⟩
    refine ⟨f.restrictImag.symm U, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]; exact hU
    · apply f.injective
      rw [algAut_map_varrhoSpherePt, LinearIsometryEquiv.apply_symm_apply, hX]
  · rintro ⟨U, hU, rfl⟩
    rw [algAut_map_varrhoSpherePt]
    exact ⟨f.restrictImag U, (f.restrictImag.norm_map U).trans hU, rfl⟩

/-- The modulus `‖varrho‖` on `varrhoFixedSphere` is invariant under every $G_2$
automorphism. -/
theorem norm_algAut_varrhoSpherePt (f : AlgAut) {U : imaginary ℝ} (hU : ‖U‖ = 1) :
    ‖f (varrhoSpherePt U)‖ = ‖varrho‖ := by
  rw [f.norm_map, norm_varrhoSpherePt hU]

/-- **Corollary 6 (Section 11)**: the associator of three points on the fixed-point sphere scales
cubically in `varrho.im`: `[ϱ_U, ϱ_V, ϱ_W] = Im(ϱ)^3 • [U, V, W]`. -/
theorem associator_varrhoSpherePt (U V W : imaginary ℝ) :
    associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W) =
      (varrho.im ^ 3) • associator U.1 V.1 W.1 := by
  rw [varrhoSpherePt_def, varrhoSpherePt_def, varrhoSpherePt_def]
  simp only [associator_add_left, associator_add_middle, associator_add_right,
    associator_smul_left, associator_smul_middle, associator_smul_right,
    associator_one_left, associator_one_middle, associator_one_right,
    smul_zero, zero_add, smul_smul]
  congr 1
  ring

/-- Norm scaling of the associator on `varrhoFixedSphere`:
`‖[ϱ_U, ϱ_V, ϱ_W]‖ = Im(ϱ)^3 * ‖[U, V, W]‖`. -/
theorem norm_associator_varrhoSpherePt (U V W : imaginary ℝ) :
    ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ =
      varrho.im ^ 3 * ‖associatorImag U V W‖ := by
  rw [associator_varrhoSpherePt, norm_smul, Real.norm_of_nonneg (pow_nonneg
    varrho_im_pos.le 3), ← coe_associatorImag U V W, Submodule.norm_coe]

/-- Exact associator norm formula for any pairwise orthogonal unit triple `(U, V, W)`:
`‖[U, V, W]‖ = 2 * √(1 - ⟪U × V, W⟫^2)`. -/
theorem norm_associatorImag_of_pairwise_orthogonal {U V W : imaginary ℝ}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hUV : ⟪U, V⟫_ℝ = 0) (hUW : ⟪U, W⟫_ℝ = 0) (hVW : ⟪V, W⟫_ℝ = 0) :
    ‖associatorImag U V W‖ = 2 * Real.sqrt (1 - scalarThreeForm U V W ^ 2) := by
  have hpyth := octPythagorean_unit hU hV hW
  rw [hUV, hUW, hVW] at hpyth
  have hsq : assocNorm U V W ^ 2 = 4 * (1 - scalarThreeForm U V W ^ 2) := by linarith
  have hnonneg : 0 ≤ 1 - scalarThreeForm U V W ^ 2 := by
    have : 0 ≤ assocNorm U V W ^ 2 := sq_nonneg _
    linarith
  have hsq2 : assocNorm U V W ^ 2 = (2 * Real.sqrt (1 - scalarThreeForm U V W ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]; linarith
  have heq := (sq_eq_sq₀ (assocNorm_nonneg U V W) (by positivity)).mp hsq2
  rwa [assocNorm_def] at heq

/-- Upper bound `‖[ϱ_U, ϱ_V, ϱ_W]‖ ≤ 2 * Im(ϱ)^3` for all unit `U, V, W`. -/
theorem norm_associator_varrhoSpherePt_le_two_mul {U V W : imaginary ℝ}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) :
    ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ ≤
      2 * varrho.im ^ 3 := by
  rw [norm_associator_varrhoSpherePt, ← assocNorm_def]
  have hpyth := octPythagorean_unit hU hV hW
  have hy_abs : |⟪U, W⟫_ℝ| ≤ 1 := by
    simpa [hU, hW] using abs_real_inner_le_norm U W
  have hz_abs : |⟪U, V⟫_ℝ| ≤ 1 := by
    simpa [hU, hV] using abs_real_inner_le_norm U V
  have hy_sq : ⟪U, W⟫_ℝ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy_abs]
  have hz_sq : ⟪U, V⟫_ℝ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hz_abs]
  have hgram_le : gramDet₃ U V W ≤ 1 := by
    rw [gramDet₃_eq_of_unit hU hV hW]
    have hfac : (1 - ⟪U, V⟫_ℝ ^ 2) * (1 - ⟪U, W⟫_ℝ ^ 2) ≤ 1 := by
      have h1 : 0 ≤ 1 - ⟪U, V⟫_ℝ ^ 2 := by linarith
      have h2 : 0 ≤ 1 - ⟪U, W⟫_ℝ ^ 2 := by linarith
      nlinarith
    have hsq : 0 ≤ (⟪V, W⟫_ℝ - ⟪U, W⟫_ℝ * ⟪U, V⟫_ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have h4 : 0 ≤ scalarThreeForm U V W ^ 2 := sq_nonneg _
  have hassoc_sq : assocNorm U V W ^ 2 ≤ 4 := by
    rw [gramDet₃_eq_of_unit hU hV hW] at hgram_le
    linarith
  have hassoc_le2 : assocNorm U V W ≤ 2 :=
    (sq_le_sq₀ (assocNorm_nonneg U V W) (by norm_num)).mp (by linarith)
  calc
    varrho.im ^ 3 * assocNorm U V W ≤ varrho.im ^ 3 * 2 :=
      mul_le_mul_of_nonneg_left hassoc_le2 (pow_nonneg varrho_im_pos.le 3)
    _ = 2 * varrho.im ^ 3 := mul_comm _ _

/-- **Repaired Corollary 6 (Section 11, `L386, L390`)**: for pairwise orthogonal unit imaginary
octonions `U, V, W`, the maximal associator norm `‖[ϱ_U, ϱ_V, ϱ_W]‖ = 2 * Im(ϱ)^3` holds if
and only if `(U, V, W)` is a Cayley triple (`W ∈ (quatSubalgebraImag U V)ᗮ`), i.e., the
codimension-$1$ condition `scalarThreeForm U V W = 0` inside `{U, V}ᗮ ∩ S^6`. -/
theorem norm_associator_varrhoSpherePt_eq_two_mul_iff {U V W : imaginary ℝ}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hUV : ⟪U, V⟫_ℝ = 0) (hUW : ⟪U, W⟫_ℝ = 0) (hVW : ⟪V, W⟫_ℝ = 0) :
    ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ =
        2 * varrho.im ^ 3 ↔
      W ∈ (quatSubalgebraImag U V)ᗮ := by
  have him_ne : varrho.im ^ 3 ≠ 0 := pow_ne_zero 3 varrho_im_pos.ne'
  rw [norm_associator_varrhoSpherePt, mul_comm 2 (varrho.im ^ 3),
    mul_right_inj' him_ne, norm_associatorImag_of_pairwise_orthogonal hU hV hW hUV hUW hVW]
  rw [mem_orthogonal_quatSubalgebraImag_iff, real_inner_comm U W, real_inner_comm V W,
    real_inner_comm (imaginaryCross U V) W, ← scalarThreeForm_def]
  simp only [hUW, hVW, true_and]
  constructor
  · intro h
    have hsqrt : Real.sqrt (1 - scalarThreeForm U V W ^ 2) = 1 := by linarith
    have hsq := congrArg (· ^ 2) hsqrt
    have hnonneg : 0 ≤ 1 - scalarThreeForm U V W ^ 2 := by
      have : scalarThreeForm U V W ^ 2 ≤ 1 := by
        have hp := octPythagorean_unit hU hV hW
        rw [hUV, hUW, hVW] at hp
        have : 0 ≤ (1 / 4 : ℝ) * assocNorm U V W ^ 2 := by positivity
        linarith
      linarith
    rw [Real.sq_sqrt hnonneg, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  · intro hI4
    rw [hI4]
    norm_num

/-- Equivalent characterization of maximal associator magnitude in terms of `scalarThreeForm`. -/
theorem norm_associator_varrhoSpherePt_eq_two_mul_iff_scalarThreeForm {U V W : imaginary ℝ}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hUV : ⟪U, V⟫_ℝ = 0) (hUW : ⟪U, W⟫_ℝ = 0) (hVW : ⟪V, W⟫_ℝ = 0) :
    ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ =
        2 * varrho.im ^ 3 ↔
      scalarThreeForm U V W = 0 := by
  rw [norm_associator_varrhoSpherePt_eq_two_mul_iff hU hV hW hUV hUW hVW,
    mem_orthogonal_quatSubalgebraImag_iff, real_inner_comm U W, real_inner_comm V W,
    real_inner_comm (imaginaryCross U V) W, ← scalarThreeForm_def]
  simp [hUW, hVW]

/-! ### Section 12: Spherical Trigonometry on the Fixed-Point Sphere -/

/-- Normalized imaginary direction `Im(ϱ)⁻¹ • (X - Re(X) • 1)` recovering `U ∈ S^6` from
`X = varrhoSpherePt U`. -/
noncomputable def sphereDir (X : DivisionOctonionReal) : imaginary ℝ :=
  ⟨varrho.im⁻¹ • (X - X.fst.re • (1 : DivisionOctonionReal)),
    Submodule.smul_mem _ _ (sub_re_smul_one_mem_imaginary X)⟩

/-- Definitional unfolding of `Papers.arxiv_2606_01668.sphereDir`. -/
theorem sphereDir_def (X : DivisionOctonionReal) :
    sphereDir X = ⟨varrho.im⁻¹ • (X - X.fst.re • (1 : DivisionOctonionReal)),
      Submodule.smul_mem _ _ (sub_re_smul_one_mem_imaginary X)⟩ :=
  rfl

/-- `sphereDir` is a left inverse to `varrhoSpherePt`. -/
@[simp]
theorem sphereDir_varrhoSpherePt (U : imaginary ℝ) :
    sphereDir (varrhoSpherePt U) = U := by
  ext1
  change varrho.im⁻¹ •
      (varrhoSpherePt U - (varrhoSpherePt U).fst.re • (1 : DivisionOctonionReal)) = U.1
  rw [sub_re_varrhoSpherePt, smul_smul, inv_mul_cancel₀ varrho_im_pos.ne', one_smul]

/-- For every `X ∈ varrhoFixedSphere`, `sphereDir X` lies on the unit $6$-sphere `S^6`. -/
theorem norm_sphereDir_eq_one {X : DivisionOctonionReal} (hX : X ∈ varrhoFixedSphere) :
    ‖sphereDir X‖ = 1 := by
  rcases hX with ⟨U, hU, rfl⟩
  simpa [sphereDir_varrhoSpherePt] using hU

/-- Every `X ∈ varrhoFixedSphere` is reconstructed as `varrhoSpherePt (sphereDir X)`. -/
theorem varrhoSpherePt_sphereDir {X : DivisionOctonionReal} (hX : X ∈ varrhoFixedSphere) :
    varrhoSpherePt (sphereDir X) = X := by
  rcases hX with ⟨U, _, rfl⟩
  rw [sphereDir_varrhoSpherePt]

/-- **`lem:alt` (`L401-407`)**: the associator on `imaginary ℝ` is alternating (changes sign under
transpositions, vanishes when two arguments coincide, and vanishes whenever the three arguments lie
in a common quaternion subalgebra). -/
theorem associator_alternating_and_vanishing_quat (a b c : imaginary ℝ) :
    associatorImag b a c = -associatorImag a b c ∧
      associatorImag a c b = -associatorImag a b c ∧
      associatorImag c b a = -associatorImag a b c ∧
      associatorImag a a c = 0 ∧
      associatorImag a b b = 0 ∧
      associatorImag a b a = 0 ∧
      (c ∈ quatSubalgebraImag a b → associatorImag a b c = 0) :=
  ⟨associatorImag_swap_left a b c, associatorImag_swap_right a b c,
    associatorImag_swap_outer a b c, associatorImag_self_left a c,
    associatorImag_self_right a b, associatorImag_self_outer a b,
    associatorImag_eq_zero_of_mem_quatSubalgebraImag⟩

/-- On the fixed-point sphere, `[ϱ_U, ϱ_V, ϱ_W] = 0` whenever `W ∈ quatSubalgebraImag U V`. -/
theorem associator_varrhoSpherePt_eq_zero_of_mem_quatSubalgebraImag {U V W : imaginary ℝ}
    (hW : W ∈ quatSubalgebraImag U V) :
    associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W) = 0 := by
  rw [associator_varrhoSpherePt, ← coe_associatorImag,
    associatorImag_eq_zero_of_mem_quatSubalgebraImag hW, Submodule.coe_zero, smul_zero]

/-- **`lem:gate` (`L409-415`)**: order-gate operator summary for `orderGateOp a b`. -/
theorem orderGate_varrhoSphere (a b : imaginary ℝ) :
    (∀ x ∈ quatSubalgebraImag a b, orderGateOp a b x = 0) ∧
      (orderGateOp a b).comp (orderGateOp a b) =
        -(4 * ‖imaginaryCross a b‖ ^ 2) • (quatSubalgebraImag a b)ᗮ.starProjection ∧
      (∀ x ∈ (quatSubalgebraImag a b)ᗮ,
        ‖associatorImag a b x‖ = 2 * ‖imaginaryCross a b‖ * ‖x‖) :=
  ⟨fun _ hx ↦ orderGateOp_eq_zero_of_mem_quatSubalgebraImag hx,
    orderGateOp_comp_orderGateOp a b,
    fun _ hx ↦ norm_associatorImag_of_mem_orthogonal hx⟩

/-- Explicit Cayley-table verification (`L420` / Remark `L462`): evaluation of `orderGateOp` on the
standard quaternion units `(i, j)` acting on the four complementary imaginary units `ℓ, iℓ, jℓ, kℓ`
of `CayleyDickson ℍ[ℝ]`. -/
theorem orderGate_std_basis_evaluation :
    let e₁ : imaginary ℝ := stdImI
    let e₂ : imaginary ℝ := stdImJ
    let e₃ : imaginary ℝ := stdDoublingUnit
    let e₅ : imaginary ℝ := ⟨⟨0, ⟨0, 1, 0, 0⟩⟩, mem_imaginary_iff_re.mpr rfl⟩
    let e₆ : imaginary ℝ := ⟨⟨0, ⟨0, 0, 1, 0⟩⟩, mem_imaginary_iff_re.mpr rfl⟩
    let e₇ : imaginary ℝ := ⟨⟨0, ⟨0, 0, 0, 1⟩⟩, mem_imaginary_iff_re.mpr rfl⟩
    orderGateOp e₁ e₂ e₃ = (2 : ℝ) • e₇ ∧
      orderGateOp e₁ e₂ e₇ = (-2 : ℝ) • e₃ ∧
      orderGateOp e₁ e₂ e₅ = (-2 : ℝ) • e₆ ∧
      orderGateOp e₁ e₂ e₆ = (2 : ℝ) • e₅ := by
  intro e₁ e₂ e₃ e₅ e₆ e₇
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext1
      rw [orderGateOp_apply, coe_associatorImag, associator_apply]
      ext <;> simp [e₁, e₂, e₃, e₅, e₆, e₇, coe_stdImI, coe_stdImJ, coe_stdDoublingUnit]
      norm_num

/-- **`lem:escaping` (`L425-431`)**: associator magnitude as escaping volume and quaternion
membership criterion. -/
theorem assocNorm_escaping_volume (a b c : imaginary ℝ) :
    assocNorm a b c =
        2 * ‖imaginaryCross a b‖ * Metric.infDist c (quatSubalgebraImag a b : Set (imaginary ℝ)) ∧
      (imaginaryCross a b ≠ 0 → (associatorImag a b c = 0 ↔ c ∈ quatSubalgebraImag a b)) :=
  ⟨by rw [assocNorm_def]; exact norm_associatorImag_eq_two_mul_norm_cross_mul_infDist a b c,
    fun hab ↦ associatorImag_eq_zero_iff_mem_quatSubalgebraImag hab⟩

/-- **`thm:octpythag` (`L433-451`)**: the octonionic Pythagorean identity on spherical triples
`(sphereDir X, sphereDir Y, sphereDir Z)` for points `X, Y, Z ∈ varrhoFixedSphere`. -/
theorem octPythagorean_varrhoSphere {X Y Z : DivisionOctonionReal}
    (hX : X ∈ varrhoFixedSphere) (hY : Y ∈ varrhoFixedSphere) (hZ : Z ∈ varrhoFixedSphere) :
    let a := sphereDir X
    let b := sphereDir Y
    let c := sphereDir Z
    scalarThreeForm a b c ^ 2 + (1 / 4 : ℝ) * assocNorm a b c ^ 2 = gramDet₃ a b c ∧
      gramDet₃ a b c =
        1 - ⟪b, c⟫_ℝ ^ 2 - ⟪a, c⟫_ℝ ^ 2 - ⟪a, b⟫_ℝ ^ 2 + 2 * ⟪b, c⟫_ℝ * ⟪a, c⟫_ℝ * ⟪a, b⟫_ℝ :=
  ⟨octPythagorean_general (sphereDir X) (sphereDir Y) (sphereDir Z),
    gramDet₃_eq_of_unit (norm_sphereDir_eq_one hX) (norm_sphereDir_eq_one hY)
      (norm_sphereDir_eq_one hZ)⟩

/-- Homogeneous form `4 * I₄^2 + I₅^2 = 4 * Gram` (`L462`) valid for all imaginary octonion
triples. -/
theorem octPythagorean_homogeneous (a b c : imaginary ℝ) :
    4 * scalarThreeForm a b c ^ 2 + assocNorm a b c ^ 2 = 4 * gramDet₃ a b c := by
  linarith [octPythagorean_general a b c]

/-- **`cor:twist` (part 1, `L453-455`)**: trigonometric recovery of `I₄` and `I₅` via the unique
twist angle `twistAngle a b c ∈ [0, π]`. -/
theorem twistAngle_sphere_summary (a b c : imaginary ℝ) :
    twistAngle a b c ∈ Icc 0 Real.pi ∧
      scalarThreeForm a b c = Real.sqrt (gramDet₃ a b c) * Real.cos (twistAngle a b c) ∧
      assocNorm a b c = 2 * Real.sqrt (gramDet₃ a b c) * Real.sin (twistAngle a b c) :=
  ⟨twistAngle_mem_Icc a b c, scalarThreeForm_eq_sqrt_gramDet₃_mul_cos_twistAngle a b c,
    assocNorm_eq_two_mul_sqrt_gramDet₃_mul_sin_twistAngle a b c⟩

/-- **`cor:twist` (part 2, `L454-455`)**: extreme characterizations (`ψ ∈ {0, π}` associative and
`ψ = π / 2` maximally non-associative), Jacobian rank `4` away from associative unit triples, and
$G_2$-orbit completeness. -/
theorem twistAngle_extremes_and_completeness {a b c a' b' c' : imaginary ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ha' : ‖a'‖ = 1) (hb' : ‖b'‖ = 1) (hc' : ‖c'‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = ⟪b', c'⟫_ℝ) (hac : ⟪a, c⟫_ℝ = ⟪a', c'⟫_ℝ) (hab : ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ)
    (hpsi : twistAngle a b c = twistAngle a' b' c') :
    (∃ f : AlgAut, f.restrictImag a = a' ∧ f.restrictImag b = b' ∧ f.restrictImag c = c') ∧
      (0 < gramDet₃ a b c →
        (assocNorm a b c = 0 ↔ twistAngle a b c = 0 ∨ twistAngle a b c = Real.pi) ∧
        (twistAngle a b c = Real.pi / 2 ↔
          scalarThreeForm a b c = 0 ∧ assocNorm a b c = 2 * Real.sqrt (gramDet₃ a b c))) ∧
      (associatorImag a b c ≠ 0 →
        Module.finrank ℝ (LinearMap.range
          ((octInvariantFDeriv a b c).toLinearMap.domRestrict (tripleTangentSpace a b c))) = 4) :=
  ⟨exists_map_triple_of_invariants_eq ha hb hc ha' hb' hc' hbc hac hab hpsi,
    fun hg ↦ ⟨assocNorm_eq_zero_iff_twistAngle_eq_zero_or_pi hg, twistAngle_eq_pi_div_two_iff hg⟩,
    fun hassoc ↦ finrank_range_octInvariantFDerivOnTangent_eq_four ha hb hc hassoc⟩

/-- **`cor:twist` recovery (`L454`, orthonormal pair case)**: any `c : imaginary ℝ` decomposes as
its projections onto `a`, `b`, `a × b` (with coefficient `I₄`) plus an escaping vector `c_perp` in
`(quatSubalgebraImag a b)ᗮ` of norm `(1 / 2) * I₅`. -/
theorem recovery_from_projections_of_orthonormal {a b : imaginary ℝ} (c : imaginary ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ∃ c_perp ∈ (quatSubalgebraImag a b)ᗮ,
      c = ⟪a, c⟫_ℝ • a + ⟪b, c⟫_ℝ • b + scalarThreeForm a b c • imaginaryCross a b + c_perp ∧
        ‖c_perp‖ = (1 / 2 : ℝ) * assocNorm a b c := by
  let e₃ := imaginaryCross a b
  let K := quatSubalgebraImag a b
  let p : imaginary ℝ := ⟪a, c⟫_ℝ • a + ⟪b, c⟫_ℝ • b + scalarThreeForm a b c • e₃
  let c_perp : imaginary ℝ := c - p
  have he₃ : ‖e₃‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_imaginaryCross_sq, ha, hb, hab]; norm_num
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have hae : ⟪a, e₃⟫_ℝ = 0 := inner_self_imaginaryCross_left a b
  have hbe : ⟪b, e₃⟫_ℝ = 0 := inner_self_imaginaryCross_right a b
  have hea : ⟪e₃, a⟫_ℝ = 0 := inner_imaginaryCross_self_left a b
  have heb : ⟪e₃, b⟫_ℝ = 0 := inner_imaginaryCross_self_right a b
  have hcperp_mem : c_perp ∈ Kᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [c_perp, p, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, ha, one_pow, mul_one, hba, hea, mul_zero, add_zero]
      rw [real_inner_comm, sub_self]
    · simp only [c_perp, p, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hb, one_pow, mul_one, hab, heb, mul_zero, zero_add, add_zero]
      rw [real_inner_comm, sub_self]
    · simp only [c_perp, p, inner_sub_left, inner_add_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, he₃, one_pow, mul_one, hae, hbe, mul_zero, mul_zero,
        zero_add, zero_add, scalarThreeForm_def, real_inner_comm, sub_self]
  have hnorm_eq : ‖associatorImag a b c_perp‖ = 2 * ‖c_perp‖ := by
    have h := norm_associatorImag_of_mem_orthogonal hcperp_mem
    change ‖associatorImag a b c_perp‖ = 2 * ‖e₃‖ * ‖c_perp‖ at h
    rw [he₃, mul_one] at h
    exact h
  have hp_mem : p ∈ K :=
    add_mem (add_mem (Submodule.smul_mem _ _ (left_mem_quatSubalgebraImag a b))
      (Submodule.smul_mem _ _ (right_mem_quatSubalgebraImag a b)))
      (Submodule.smul_mem _ _ (imaginaryCross_mem_quatSubalgebraImag a b))
  have hassoc_eq : associatorImag a b c = associatorImag a b c_perp := by
    have hvan : associatorImag a b p = 0 := associatorImag_eq_zero_of_mem_quatSubalgebraImag hp_mem
    have hsplit : c = p + c_perp := (add_sub_cancel p c).symm
    conv_lhs => rw [hsplit, associatorImag_add_right, hvan, zero_add]
  refine ⟨c_perp, hcperp_mem, (add_sub_cancel p c).symm, ?_⟩
  rw [assocNorm_def, hassoc_eq, hnorm_eq]
  ring

/-- **`cor:twist` recovery (general pair)**: every `c : imaginary ℝ` decomposes into its
quaternion-subalgebra projection `c_par ∈ quatSubalgebraImag a b` and an escaping vector
`c_perp ∈ (quatSubalgebraImag a b)ᗮ` with `‖a × b‖ * ‖c_perp‖ = (1 / 2) * I₅`. -/
theorem recovery_from_projections (a b c : imaginary ℝ) :
    ∃ c_par ∈ quatSubalgebraImag a b, ∃ c_perp ∈ (quatSubalgebraImag a b)ᗮ,
      c = c_par + c_perp ∧ ‖imaginaryCross a b‖ * ‖c_perp‖ = (1 / 2 : ℝ) * assocNorm a b c := by
  let K := quatSubalgebraImag a b
  refine ⟨K.starProjection c, K.starProjection_apply_mem c, Kᗮ.starProjection c,
    Kᗮ.starProjection_apply_mem c, (K.starProjection_add_starProjection_orthogonal c).symm, ?_⟩
  have hvan : associatorImag a b (K.starProjection c) = 0 :=
    associatorImag_eq_zero_of_mem_quatSubalgebraImag (K.starProjection_apply_mem c)
  have hassoc : associatorImag a b c = associatorImag a b (Kᗮ.starProjection c) := by
    conv_lhs =>
      rw [← K.starProjection_add_starProjection_orthogonal c, associatorImag_add_right,
        hvan, zero_add]
  rw [assocNorm_def, hassoc, norm_associatorImag_of_mem_orthogonal (Kᗮ.starProjection_apply_mem c)]
  ring

/-! ### Section 12: Concentric Fixed-Point Shells (`cor:shells`) -/

/-- The `n`-th concentric octonionic fixed-point shell
$\Re(\varrho_n) \cdot 1 + \Im(\varrho_n)\, S^6$. -/
def varrhoBranchShell (n : ℕ) : Set DivisionOctonionReal :=
  {X | ∃ U : imaginary ℝ, ‖U‖ = 1 ∧
    X = (varrhoBranch n).re • (1 : DivisionOctonionReal) +
      (varrhoBranch n).im • U.1}

/-- Definitional unfolding of `Papers.arxiv_2606_01668.varrhoBranchShell`. -/
theorem varrhoBranchShell_def (n : ℕ) :
    varrhoBranchShell n =
      {X | ∃ U : imaginary ℝ, ‖U‖ = 1 ∧
        X = (varrhoBranch n).re • (1 : DivisionOctonionReal) +
          (varrhoBranch n).im • U.1} :=
  rfl

/-- Membership characterization for `varrhoBranchShell`. -/
@[grind =]
theorem mem_varrhoBranchShell_iff {n : ℕ} {X : DivisionOctonionReal} :
    X ∈ varrhoBranchShell n ↔
      ∃ U : imaginary ℝ, ‖U‖ = 1 ∧
        X = (varrhoBranch n).re • (1 : DivisionOctonionReal) +
          (varrhoBranch n).im • U.1 :=
  Iff.rfl

/-- The innermost fixed-point shell `varrhoBranchShell 0` equals `varrhoFixedSphere`. -/
@[simp]
theorem varrhoBranchShell_zero : varrhoBranchShell 0 = varrhoFixedSphere := by
  ext X
  simp only [mem_varrhoBranchShell_iff, mem_varrhoFixedSphere_iff, varrhoSpherePt_def,
    varrho_def]

/-- **Concentric shell disjointness (`cor:shells`)**: the fixed-point shells `varrhoBranchShell n`
are pairwise disjoint. -/
theorem pairwise_disjoint_varrhoBranchShell :
    Pairwise fun m n ↦ Disjoint (varrhoBranchShell m) (varrhoBranchShell n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  rintro X ⟨U, hU, rfl⟩ ⟨V, hV, hX⟩
  have hm_pos : 0 ≤ (varrhoBranch m).im := by
    have : 0 ≤ 2 * (m : ℝ) * Real.pi := by positivity
    linarith [varrhoBranch_im_gt m]
  have hn_pos : 0 ≤ (varrhoBranch n).im := by
    have : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
    linarith [varrhoBranch_im_gt n]
  have him_m : ‖((varrhoBranch m).re • (1 : DivisionOctonionReal) +
      (varrhoBranch m).im • U.1) -
      ((varrhoBranch m).re • (1 : DivisionOctonionReal) +
      (varrhoBranch m).im • U.1).fst.re • (1 : DivisionOctonionReal)‖ =
      (varrhoBranch m).im := by
    have hre_m : ((varrhoBranch m).re • (1 : DivisionOctonionReal) +
        (varrhoBranch m).im • U.1).fst.re = (varrhoBranch m).re := by
      simp [mem_imaginary_iff_re.mp U.2]
    rw [hre_m, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hm_pos, Submodule.norm_coe, hU,
      mul_one]
  have him_n : ‖((varrhoBranch n).re • (1 : DivisionOctonionReal) +
      (varrhoBranch n).im • V.1) -
      ((varrhoBranch n).re • (1 : DivisionOctonionReal) +
      (varrhoBranch n).im • V.1).fst.re • (1 : DivisionOctonionReal)‖ =
      (varrhoBranch n).im := by
    have hre_n : ((varrhoBranch n).re • (1 : DivisionOctonionReal) +
        (varrhoBranch n).im • V.1).fst.re = (varrhoBranch n).re := by
      simp [mem_imaginary_iff_re.mp V.2]
    rw [hre_n, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hn_pos, Submodule.norm_coe, hV,
      mul_one]
  have him_eq : (varrhoBranch m).im = (varrhoBranch n).im := by
    rw [← him_m, ← him_n, hX]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hm_lt : (varrhoBranch m).im < (varrhoBranch n).im := by
      have hm1 : ((m : ℝ) + 1) ≤ n := by exact_mod_cast hlt
      calc
        (varrhoBranch m).im < (2 * (m : ℝ) + 1) * Real.pi :=
          varrhoBranch_im_lt_odd_pi m
        _ ≤ 2 * (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
        _ < (varrhoBranch n).im := varrhoBranch_im_gt n
    linarith
  · have hn_lt : (varrhoBranch n).im < (varrhoBranch m).im := by
      have hn1 : ((n : ℝ) + 1) ≤ m := by exact_mod_cast hgt
      calc
        (varrhoBranch n).im < (2 * (n : ℝ) + 1) * Real.pi :=
          varrhoBranch_im_lt_odd_pi n
        _ ≤ 2 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
        _ < (varrhoBranch m).im := varrhoBranch_im_gt m
    linarith

/-- **Complete classification of octonionic exponential fixed points (`cor:shells`)**:
the fixed-point locus `{X | exp X = X}` is the disjoint union of the concentric spheres
`⋃ n : ℕ, varrhoBranchShell n`. -/
theorem exp_fixedPt_set_eq_iUnion_varrhoBranchShell :
    {X : DivisionOctonionReal | exp X = X} = ⋃ n : ℕ, varrhoBranchShell n := by
  ext X
  simp only [mem_ofPred_eq, mem_iUnion, mem_varrhoBranchShell_iff]
  constructor
  · intro hexp
    let s : ℝ := X.fst.re
    let v : DivisionOctonionReal := X - s • (1 : DivisionOctonionReal)
    have hv : v ∈ imaginary ℝ := sub_re_smul_one_mem_imaginary X
    have hX : s • (1 : DivisionOctonionReal) + v = X := add_sub_cancel _ _
    have hexp' : exp (s • (1 : DivisionOctonionReal) + v) = s • (1 : DivisionOctonionReal) + v := by
      simpa only [hX] using hexp
    obtain ⟨hv0, hz_exp⟩ := (exp_fixedPt_iff s hv).mp hexp'
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨n, hpos | hneg⟩ := exp_eq_self_iff_exists_varrhoBranch.mp hz_exp
    · have hs_eq : s = (varrhoBranch n).re := congrArg Complex.re hpos
      have hv_norm : ‖v‖ = (varrhoBranch n).im := congrArg Complex.im hpos
      let U : imaginary ℝ := ‖v‖⁻¹ • ⟨v, hv⟩
      have hU_norm : ‖U‖ = 1 := by
        have hv_sub_norm : ‖(⟨v, hv⟩ : imaginary ℝ)‖ = ‖v‖ :=
          (Submodule.norm_coe (⟨v, hv⟩ : imaginary ℝ)).symm
        dsimp only [U]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), hv_sub_norm,
          inv_mul_cancel₀ hv_pos.ne']
      refine ⟨n, U, hU_norm, ?_⟩
      have hv_eq : (varrhoBranch n).im • U.1 = v := by
        rw [← hv_norm]
        change ‖v‖ • (‖v‖⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [← hX, hs_eq, hv_eq]
    · exfalso
      have him : (⟨s, ‖v‖⟩ : ℂ).im = -(varrhoBranch n).im := by
        have h1 := congrArg Complex.im hneg
        simpa using h1
      have hpos_im : 0 < (varrhoBranch n).im := by
        have hn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
        linarith [varrhoBranch_im_gt n]
      change ‖v‖ = -(varrhoBranch n).im at him
      linarith
  · rintro ⟨n, U, hU, rfl⟩
    have hU_sph : U.1 ∈ imaginaryUnitSphere :=
      mem_imaginaryUnitSphere_iff.mpr ⟨U.2, (Submodule.norm_coe U).trans hU⟩
    have hslice : (varrhoBranch n).re • (1 : DivisionOctonionReal) +
        (varrhoBranch n).im • U.1 = sliceEmbed U.1 (varrhoBranch n) :=
      (sliceEmbed_def U.1 (varrhoBranch n)).symm
    rw [hslice, exp_sliceEmbed hU_sph, exp_varrhoBranch]

/-- **Asymptotic shell radius (`cor:shells`)**: `(varrhoBranch n).im / (2 * π * n) → 1`
as `n → ∞`. -/
theorem tendsto_varrhoBranch_im_div_two_pi_mul :
    Tendsto (fun n : ℕ ↦ (varrhoBranch n).im / (2 * Real.pi * n)) atTop (𝓝 1) := by
  have hlo : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (varrhoBranch n).im / (2 * Real.pi * n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h2pi_pos : 0 < 2 * Real.pi * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    rw [le_div_iff₀ h2pi_pos, one_mul]
    linarith [varrhoBranch_im_gt n]
  have hhi : ∀ᶠ n : ℕ in atTop,
      (varrhoBranch n).im / (2 * Real.pi * n) ≤ 1 + (1 : ℝ) / (4 * n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2pi_pos : 0 < 2 * Real.pi * (n : ℝ) := by nlinarith [Real.pi_pos]
    have hlt := (varrhoBranch_im_lt n).le
    rw [div_le_iff₀ h2pi_pos]
    have hfrac : Real.pi / 2 = (1 / (4 * (n : ℝ))) * (2 * Real.pi * (n : ℝ)) := by
      field_simp [hn_ne]
      ring
    linarith
  have hlim_hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (4 * (n : ℝ))) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa using tendsto_const_nhds.add ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- Exact remainder limit `(varrhoBranch n).im - 2 * π * n → π / 2` as `n → ∞`. -/
theorem tendsto_varrhoBranch_im_sub_two_pi_mul :
    Tendsto (fun n : ℕ ↦ (varrhoBranch n).im - 2 * Real.pi * n)
      atTop (𝓝 (Real.pi / 2)) := by
  have hcos_tends :
      Tendsto (fun n : ℕ ↦ Real.cos ((varrhoBranch n).im - 2 * Real.pi * n))
        atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        Real.cos ((varrhoBranch n).im - 2 * Real.pi * n) =
          Real.log ‖varrhoBranch n‖ / ‖varrhoBranch n‖ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have hexp := exp_varrhoBranch n
      have hre : (varrhoBranch n).re =
          Real.exp (varrhoBranch n).re * Real.cos (varrhoBranch n).im := by
        have h := congrArg Complex.re hexp
        rw [Complex.exp_re] at h
        exact h.symm
      have hnorm : ‖varrhoBranch n‖ = Real.exp (varrhoBranch n).re := by
        conv_lhs => rw [← hexp, Complex.norm_exp]
      have hre_log : (varrhoBranch n).re = Real.log ‖varrhoBranch n‖ := by
        rw [hnorm, Real.log_exp]
      have hcos_per : Real.cos ((varrhoBranch n).im - 2 * Real.pi * n) =
          Real.cos (varrhoBranch n).im := by
        rw [show (varrhoBranch n).im - 2 * Real.pi * n =
          (varrhoBranch n).im - (n : ℝ) * (2 * Real.pi) by ring,
          Real.cos_sub_nat_mul_two_pi]
      have hnorm_ne : ‖varrhoBranch n‖ ≠ 0 := by
        intro h0
        have him0 := congrArg Complex.im (norm_eq_zero.mp h0)
        have him_pos : 0 < (varrhoBranch n).im := by
          have : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
          linarith [varrhoBranch_im_gt n]
        rw [Complex.zero_im] at him0
        linarith
      rw [hcos_per, eq_div_iff hnorm_ne]
      calc
        Real.cos (varrhoBranch n).im * ‖varrhoBranch n‖
            = Real.exp (varrhoBranch n).re * Real.cos (varrhoBranch n).im := by
              rw [hnorm, mul_comm]
        _ = (varrhoBranch n).re := hre.symm
        _ = Real.log ‖varrhoBranch n‖ := hre_log
    have hnorm_atTop : Tendsto (fun n : ℕ ↦ ‖varrhoBranch n‖) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_)
        (tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos)
      calc
        2 * Real.pi * (n : ℝ) = 2 * (n : ℝ) * Real.pi := by ring
        _ ≤ (varrhoBranch n).im := (varrhoBranch_im_gt n).le
        _ ≤ |(varrhoBranch n).im| := le_abs_self _
        _ ≤ ‖varrhoBranch n‖ := Complex.abs_im_le_norm _
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact (hlog_div.comp hnorm_atTop).congr' (heq.mono fun _ h ↦ h.symm)
  have hsub : ∀ᶠ n : ℕ in atTop,
      (varrhoBranch n).im - 2 * Real.pi * n =
        Real.arccos (Real.cos ((varrhoBranch n).im - 2 * Real.pi * n)) := by
    filter_upwards [Filter.eventually_ge_atTop 0] with n _
    have hlo : 0 ≤ (varrhoBranch n).im - 2 * Real.pi * n := by
      linarith [varrhoBranch_im_gt n]
    have hhi : (varrhoBranch n).im - 2 * Real.pi * n ≤ Real.pi := by
      linarith [varrhoBranch_im_lt n, Real.pi_pos]
    exact (Real.arccos_cos hlo hhi).symm
  have harc := (Real.continuous_arccos.tendsto 0).comp hcos_tends
  rw [Real.arccos_zero] at harc
  exact harc.congr' (hsub.mono fun _ h ↦ h.symm)

/-- **Asymptotic shell spacing (`cor:shells`)**: successive shells are spaced by the exponential
period `2 * π`: `(varrhoBranch (n + 1)).im - (varrhoBranch n).im → 2 * π`. -/
theorem tendsto_varrhoBranch_im_succ_sub :
    Tendsto (fun n : ℕ ↦ (varrhoBranch (n + 1)).im - (varrhoBranch n).im)
      atTop (𝓝 (2 * Real.pi)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (varrhoBranch (n + 1)).im - 2 * Real.pi * (n + 1))
      atTop (𝓝 (Real.pi / 2)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_varrhoBranch_im_sub_two_pi_mul
  have hdiff := h1.sub tendsto_varrhoBranch_im_sub_two_pi_mul
  rw [sub_self] at hdiff
  have hshift := hdiff.const_add (2 * Real.pi)
  rw [add_zero] at hshift
  refine hshift.congr fun n ↦ by ring

/-- Quantized-spectrum level spacing (`cor:shells` / `thm:spectrum`):
`‖Complex.exp (spectrumSol (n + 1))‖ - ‖Complex.exp (spectrumSol n)‖ → 2 * π`
as `n → ∞`. -/
theorem tendsto_norm_exp_spectrumSol_succ_sub :
    Tendsto (fun n : ℕ ↦
      ‖Complex.exp (spectrumSol (n + 1))‖ - ‖Complex.exp (spectrumSol n)‖)
      atTop (𝓝 (2 * Real.pi)) := by
  have h1 :
      Tendsto (fun n : ℕ ↦ ‖Complex.exp (spectrumSol (n + 1))‖ - 2 * Real.pi * (n + 1))
        atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_norm_exp_spectrumSol_sub
  have hdiff := h1.sub tendsto_norm_exp_spectrumSol_sub
  rw [sub_zero] at hdiff
  have hshift := hdiff.const_add (2 * Real.pi)
  rw [add_zero] at hshift
  refine hshift.congr fun n ↦ by ring

/-! ### Section 13: Real Self-Reference Constant $\Omega = W(1)$ -/

/-- **Section 13 (`L474`)**: the equation `x * Real.exp x = 1` has a unique real solution $\Omega$,
satisfying `0.5671 < Ω < 0.5672`. -/
theorem existsUnique_omega_real :
    ∃! x : ℝ, x * Real.exp x = 1 ∧ (0.5671 : ℝ) < x ∧ x < (0.5672 : ℝ) := by
  have hf_cont : Continuous (fun x : ℝ ↦ x * Real.exp x - 1) :=
    (continuous_id.mul Real.continuous_exp).sub continuous_const
  have hf_mono : StrictMonoOn (fun x : ℝ ↦ x * Real.exp x - 1) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hderiv : HasDerivAt (fun t : ℝ ↦ t * Real.exp t - 1) ((x + 1) * Real.exp x) x := by
      have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).sub (hasDerivAt_const x 1)
      refine h.congr_deriv ?_
      simp only [id_eq, sub_zero]
      ring
    rw [hderiv.deriv]
    exact mul_pos (by linarith) (Real.exp_pos x)
  have hxL_ub : Real.exp 0.5671 ≤
      (∑ m ∈ Finset.range 6, (0.5671 : ℝ) ^ m / (m.factorial : ℝ)) +
        (0.5671 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) :=
    Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide)
  have hxL_neg : (0.5671 : ℝ) * Real.exp 0.5671 - 1 < 0 := by
    have hnum : (0.5671 : ℝ) * ((∑ m ∈ Finset.range 6,
        (0.5671 : ℝ) ^ m / (m.factorial : ℝ)) +
        (0.5671 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6)) < 1 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmul : (0.5671 : ℝ) * Real.exp 0.5671 ≤
        (0.5671 : ℝ) * ((∑ m ∈ Finset.range 6, (0.5671 : ℝ) ^ m / (m.factorial : ℝ)) +
          (0.5671 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6)) :=
      mul_le_mul_of_nonneg_left hxL_ub (by norm_num)
    linarith
  have hxU_lb : ∑ m ∈ Finset.range 6, (0.5672 : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp 0.5672 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 6
  have hxU_pos : 0 < (0.5672 : ℝ) * Real.exp 0.5672 - 1 := by
    have hnum : 1 < (0.5672 : ℝ) *
        ∑ m ∈ Finset.range 6, (0.5672 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmul : (0.5672 : ℝ) * ∑ m ∈ Finset.range 6, (0.5672 : ℝ) ^ m / (m.factorial : ℝ) ≤
        (0.5672 : ℝ) * Real.exp 0.5672 :=
      mul_le_mul_of_nonneg_left hxU_lb (by norm_num)
    linarith
  have hmem0 : (0 : ℝ) ∈
      Icc ((0.5671 : ℝ) * Real.exp 0.5671 - 1) ((0.5672 : ℝ) * Real.exp 0.5672 - 1) :=
    ⟨hxL_neg.le, hxU_pos.le⟩
  obtain ⟨ω, hω_mem, hω_eq⟩ :=
    intermediate_value_Icc (f := fun x : ℝ ↦ x * Real.exp x - 1)
      (by norm_num : (0.5671 : ℝ) ≤ 0.5672) hf_cont.continuousOn hmem0
  have hω_eq' : ω * Real.exp ω - 1 = 0 := hω_eq
  have hω_gt : (0.5671 : ℝ) < ω := lt_of_le_of_ne hω_mem.1 fun h ↦ by
    have h0 : (0.5671 : ℝ) * Real.exp 0.5671 - 1 = 0 := by rw [h]; exact hω_eq'
    linarith
  have hω_lt : ω < (0.5672 : ℝ) := lt_of_le_of_ne hω_mem.2 fun h ↦ by
    have h0 : (0.5672 : ℝ) * Real.exp 0.5672 - 1 = 0 := by rw [← h]; exact hω_eq'
    linarith
  refine ⟨ω, ⟨sub_eq_zero.mp hω_eq', hω_gt, hω_lt⟩, ?_⟩
  rintro y ⟨hy_eq, hy_lo, _⟩
  have hfy : y * Real.exp y - 1 = ω * Real.exp ω - 1 := by
    rw [hω_eq']
    exact sub_eq_zero.mpr hy_eq
  exact hf_mono.injOn (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ ω) hfy

end Papers.arxiv_2606_01668

end
