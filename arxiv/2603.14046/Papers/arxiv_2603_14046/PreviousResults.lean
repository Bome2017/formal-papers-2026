module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset

import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Frobenius Adapted Charts and Foliation Characterizations of Null Force-Free Fields

This module formalizes, under standard Lean axioms, Section 2 (`Previous Results`) of Govind Menon
and Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*,
`arXiv:2603.14046v1`:
* Frobenius adapted charts (`AdaptedNullChart`, `adaptedNullChart_exists`,
  `AdaptedNullChart.inducedForm`) with transverse projection $x_{\mathrm{trans}} = (x^3, x^4)$,
  entries $\alpha_3, \alpha_4, l_3, l_4$, and factor $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$.
* Equipartition characterization of leaf-constant force-free fields (`theorem1_existunifianl_iff`,
  `theorem1_existunifianl_unit_iff`, `theorem1_existunifianl_forward`,
  `theorem1_existunifianl_converse_nonzero`,
  `AdaptedNullChart.isClosed_and_isNull_of_leafFunction`).
* Null field sheet foliations vs. null force-free solutions
  (`corollary1_nullFieldSheetFoliation_forward`, `corollary1_nullFieldSheetFoliation_converse`,
  `isNullFieldSheetFoliation_of_wedge_solution`) and foliation widening (`rotatedSpanField`,
  `orthogonalSpanField`, `theorem2_hatsoltheo`, `theorem2_hatsoltheo_foliation`).

## Source correspondence (`Arxiv_macro.tex`)
* Eq. (1) (`\label{adaptedF}`, lines 160--166) and Eq. (4) (`\label{chart2frame}`, lines 205--233):
  `AdaptedNullChart`, `adaptedNullChart_exists`, `AdaptedNullChart.inducedForm`.
* Theorem 1 (`\label{existunifianl}`, lines 205--233): `theorem1_existunifianl_forward`,
  `theorem1_existunifianl_converse_nonzero`, `theorem1_existunifianl_unit_iff`,
  `theorem1_existunifianl_iff`.
* Corollary 1 (lines 283--285): `corollary1_nullFieldSheetFoliation_forward`,
  `corollary1_nullFieldSheetFoliation_converse`, `isNullFieldSheetFoliation_of_wedge_solution`.
* Theorem 2 (`\label{hatsoltheo}`, lines 294--298): `theorem2_hatsoltheo`,
  `theorem2_hatsoltheo_foliation`.

## Formalization Notes
None.
-/

public section
open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
namespace Papers.arxiv_2603_14046
local notation "TVec(" I ", " E ", " M ")" => Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "GMet(" I ", " M ")" => ContMDiffNondegenerateMetric (I := I) (M := M)

section AdaptedCharts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_pullbackTangentFromTarget
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (χ : PartialDiffeomorph I 𝓘(ℝ, P) M P ∞) (ξ : P) :
    ContMDiff I I.tangent ∞ (T% (fun y : (⟨χ.source, χ.open_source⟩ : Opens M) ↦
      (tangentSpaceOpenEquiv (I := I) y).symm (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ))) := by
  let U : Opens M := ⟨χ.source, χ.open_source⟩
  have hsymm_lift : ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun z ↦ TotalSpace.mk' E (χ.symm z) (mfderiv 𝓘(ℝ, P) I χ.symm z ξ)) χ.target :=
    χ.symm.contMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp) χ.open_target ξ
  have hχU : ContMDiff I 𝓘(ℝ, P) ∞ (fun y : U ↦ χ y.1) :=
    χ.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ y.2
  let F : U → TangentBundle I M := fun y ↦
    TotalSpace.mk' E (χ.symm (χ y.1)) (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)
  have hF : ContMDiff I I.tangent ∞ F := hsymm_lift.comp_contMDiff hχU fun y ↦ χ.map_source y.2
  intro x₀; rw [contMDiffAt_section_iff]
  let eU := trivializationAt E (TangentSpace I : U → Type _) x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  have hFx₀_mem : F x₀ ∈ eM.source := by
    have hinv : χ.symm (χ x₀.1) = x₀.1 := χ.left_inv x₀.2
    change χ.symm (χ x₀.1) ∈ eM.baseSet; rw [hinv]
    exact mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  have hev : (fun y : U ↦ (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm
        (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)⟩).2) =ᶠ[𝓝 x₀] fun y : U ↦ (eM (F y)).2 := by
    filter_upwards [
      eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x₀),
      hF.continuous.continuousAt.eventually (eM.open_source.mem_nhds hFx₀_mem),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hyU hyF hsymm
    set z : E := (eM (F y)).2
    have hMz : eM.symmL ℝ (χ.symm (χ y.1)) z = mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ := by
      have happ : eM ⟨(F y).proj, eM.symmL ℝ (F y).proj z⟩ = eM (F y) := by
        rw [eM.symmL_apply hyF, eM.apply_mk_symm hyF]; exact Prod.ext (eM.coe_fst hyF).symm rfl
      apply (eM.continuousLinearEquivAt ℝ (F y).proj hyF).injective
      change (eM ⟨(F y).proj, eM.symmL ℝ (F y).proj z⟩).2 = (eM (F y)).2; rw [happ]
    have htrans : ∀ (x' : M) (_ : x' = y.1) (w : TangentSpace I x'),
        eM.symmL ℝ x' z = w → (tangentSpaceOpenEquiv (I := I) y).symm w = eU.symmL ℝ y z := by
      rintro x' rfl w hw
      exact (tangentSpaceOpenEquiv (I := I) y).injective
        (by rw [ContinuousLinearEquiv.apply_symm_apply, hsymm z, hw])
    rw [htrans (χ.symm (χ y.1)) (χ.left_inv y.2) _ hMz, eU.symmL_apply hyU, eU.apply_mk_symm hyU]
  have hbase : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y : U ↦ (eM (F y)).2) x₀ := by
    have h := (contMDiffAt_totalSpace_iff.mp (hF x₀)).2
    have hinv : (F x₀).proj = x₀.1 := χ.left_inv x₀.2
    change ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun x : U ↦ (trivializationAt E (TangentSpace I : M → Type _) (F x₀).proj (F x)).2) x₀ at h
    rwa [hinv] at h
  exact hbase.congr_of_eventuallyEq hev

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mfderiv_comp_symm_eq_id
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (χ : PartialDiffeomorph I 𝓘(ℝ, P) M P ∞) {y : M} (hy : y ∈ χ.source) :
    (mfderiv I 𝓘(ℝ, P) χ y).comp (mfderiv 𝓘(ℝ, P) I χ.symm (χ y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, P) (χ y)) := by
  have hsymmd : MDifferentiableAt 𝓘(ℝ, P) I χ.symm (χ y) :=
    (χ.symm.contMDiffOn.contMDiffAt (χ.open_target.mem_nhds (χ.map_source hy))).mdifferentiableAt
      (by simp)
  have hχd : MDifferentiableAt I 𝓘(ℝ, P) χ y :=
    (χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hy' : χ.symm (χ y) = y := χ.left_inv hy
  have h : HasMFDerivAt I 𝓘(ℝ, P) χ (χ.symm (χ y)) (mfderiv I 𝓘(ℝ, P) χ y) := by
    rw [hy']; exact hχd.hasMFDerivAt
  have hid := (hasMFDerivAt_id (I := 𝓘(ℝ, P)) (χ y)).congr_of_eventuallyEq
    (eventually_of_mem (χ.open_target.mem_nhds (χ.map_source hy)) fun _ hz ↦ χ.right_inv hz)
  exact (h.comp (χ y) hsymmd.hasMFDerivAt).mfderiv.symm.trans hid.mfderiv

/-- Bundled Frobenius adapted coordinate chart `(U, χ)` for a foliation-adapted null frame
`(s, l, α, n)` of `D`: flat coordinates $\chi : U \to \mathbb{R}^2 \times \mathbb{R}^2$ whose
transverse projection $(x^3, x^4)$ annihilates $l$ and $s$, dual transverse coordinate fields
$(E_3, E_4)$, and smooth nonvanishing $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$ satisfying
$\kappa (\alpha^\flat \wedge l^\flat) = dx^3 \wedge dx^4$. -/
structure AdaptedNullChart (g : GMet(I, M))
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (s l α n : TVec(I, E, M)) where
  /-- Open chart neighborhood in `M`. -/ U : Opens M
  /-- Frobenius partial diffeomorphism to `Euc2 × Euc2`. -/
  chart : PartialDiffeomorph I 𝓘(ℝ, Euc2 × Euc2) M (Euc2 × Euc2) ∞
  /-- Identification of `U` with `chart.source`. -/ source_eq : (U : Set M) = chart.source
  /-- Transverse coordinate vector fields `(E₃, E₄)` dual to `(dx³, dx⁴)`. -/
  transVec : Fin 2 → TVec(I, E, U)
  /-- Smooth conformal factor $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$. -/ kappa : U → ℝ
  /-- Smoothness of `kappa` on `U`. -/ contMDiff_kappa : ContMDiff I 𝓘(ℝ, ℝ) ∞ kappa
  /-- Nonvanishing of `kappa` on `U`. -/ kappa_ne_zero : ∀ y : U, kappa y ≠ 0
  /-- Leaf-annihilation of transverse coordinates along `l`. -/
  mfderiv_trans_l : ∀ y : U,
    mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y (restrictSection U l y) = 0
  /-- Leaf-annihilation of transverse coordinates along `s`. -/
  mfderiv_trans_s : ∀ y : U,
    mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y (restrictSection U s y) = 0
  /-- Explicit formula $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$ in terms of `(E₃, E₄)`. -/
  kappa_eq_inv_det : ∀ y : U,
    let gU := g.restrictOpenTangentSpace U
    kappa y = (gU y (restrictSection U α y) (transVec 0 y) *
        gU y (restrictSection U l y) (transVec 1 y) -
      gU y (restrictSection U α y) (transVec 1 y) *
        gU y (restrictSection U l y) (transVec 0 y))⁻¹
  /-- Wedge-product identity $\kappa (\alpha^\flat_U \wedge l^\flat_U) = dx^3 \wedge dx^4$. -/
  kappa_smul_wedge_eq : ∀ y : U,
    let dx := (NormedSpace.fromTangentSpace (chart y.1).2).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y)
    let dx3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc2 →L[ℝ] ℝ).comp dx
    let dx4 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc2 →L[ℝ] ℝ).comp dx
    kappa y • (SmoothForm.wedge
        (flatForm (g.restrictOpenTangentSpace U) (restrictSection U α))
        (flatForm (g.restrictOpenTangentSpace U) (restrictSection U l))).1 y =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) dx3)
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) dx4)

namespace AdaptedNullChart
variable {g : GMet(I, M)} {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
/-- Transverse coordinate map $x_{\mathrm{trans}} = (x^3, x^4) : U \to \mathbb{R}^2$. -/
def xTrans (C : AdaptedNullChart g D s l α n) (y : C.U) : Euc2 := (C.chart y.1).2
@[simp, grind =] theorem xTrans_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.xTrans y = (C.chart y.1).2 := by rfl
/-- Transition matrix entry $\alpha_3 = g(\alpha, \partial / \partial x^3)$ on `C.U`. -/
def alpha3 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U α y) (C.transVec 0 y)
/-- Transition matrix entry $\alpha_4 = g(\alpha, \partial / \partial x^4)$ on `C.U`. -/
def alpha4 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U α y) (C.transVec 1 y)
/-- Transition matrix entry $l_3 = g(l, \partial / \partial x^3)$ on `C.U`. -/
def l3 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U l y) (C.transVec 0 y)
/-- Transition matrix entry $l_4 = g(l, \partial / \partial x^4)$ on `C.U`. -/
def l4 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U l y) (C.transVec 1 y)
/-- Transition determinant $\alpha_3 l_4 - \alpha_4 l_3$ on `C.U`. -/
def frameDet (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  C.alpha3 y * C.l4 y - C.alpha4 y * C.l3 y
@[simp, grind =] theorem frameDet_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.frameDet y = C.alpha3 y * C.l4 y - C.alpha4 y * C.l3 y := by rfl
/-- Inverse-determinant formula and nonvanishing of `C.frameDet` on `C.U`. -/
theorem kappa_eq_frameDet_inv_and_ne_zero (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.kappa y = (C.frameDet y)⁻¹ ∧ C.frameDet y ≠ 0 :=
  let hk : C.kappa y = (C.frameDet y)⁻¹ := C.kappa_eq_inv_det y
  ⟨hk, fun h0 ↦ C.kappa_ne_zero y (by rw [hk, h0, inv_zero])⟩
/-- Smoothness of the transverse coordinate submersion `C.xTrans` on `C.U`. -/
theorem contMDiff_xTrans (C : AdaptedNullChart g D s l α n) : ContMDiff I 𝓘(ℝ, Euc2) ∞ C.xTrans :=
  (ContinuousLinearMap.snd ℝ Euc2 Euc2).contDiff.contMDiff.comp
    (C.chart.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ C.source_eq ▸ y.2)

/-- Standard coordinate 2-form $u(z) \, dz^0 \wedge dz^1$ on $\mathbb{R}^2$. -/
def baseTwoForm (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) : SmoothForm 𝓘(ℝ, Euc2) Euc2 ℝ 2 :=
  let e0 := ContinuousAlternatingMap.ofSubsingleton ℝ Euc2 ℝ (0 : Fin 1)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc2 →L[ℝ] ℝ)
  let e1 := ContinuousAlternatingMap.ofSubsingleton ℝ Euc2 ℝ (0 : Fin 1)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc2 →L[ℝ] ℝ)
  let ω0 := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ e0 e1
  ⟨fun z ↦ u z • ω0.compContinuousLinearMap (NormedSpace.fromTangentSpace z).toContinuousLinearMap,
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun z₀ v ↦ by
      let tr := trivializationAt Euc2 (TangentSpace 𝓘(ℝ, Euc2) : Euc2 → Type _) z₀
      have hev : (fun z : Euc2 ↦
          (u z • ω0.compContinuousLinearMap (NormedSpace.fromTangentSpace z).toContinuousLinearMap)
            (fun i ↦ tr.symmL ℝ z (v i))) =ᶠ[𝓝 z₀] fun z ↦ u z * ω0 v := by
        refine Filter.Eventually.of_forall fun z ↦ ?_
        change u z * ω0 (fun i ↦ NormedSpace.fromTangentSpace z (tr.symmL ℝ z (v i))) = u z * ω0 v
        congr 2; ext i; rw [TangentBundle.symmL_model_space]; rfl
      exact (hu.contDiffAt.contMDiffAt.mul contMDiffAt_const).congr_of_eventuallyEq
        hev).mem_smoothBundleForms⟩

/-- Every smooth 2-form $u(z) \, dz^0 \wedge dz^1$ on $\mathbb{R}^2$ is closed. -/
theorem isClosed_baseTwoForm (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) : (baseTwoForm u hu).IsClosed :=
  SmoothForm.isClosed_of_finrank_le (by simp) (baseTwoForm u hu)
/-- Electromagnetic 2-form $F = u(x^3, x^4) \, dx^3 \wedge dx^4$ on `C.U`. -/
def inducedForm (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    SmoothForm I C.U ℝ 2 :=
  SmoothForm.mpullback C.xTrans C.contMDiff_xTrans (baseTwoForm u hu)
/-- Closedness $dF = 0$ of `C.inducedForm u hu` on `C.U`. -/
theorem isClosed_inducedForm (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ)
    (hu : ContDiff ℝ ∞ u) : (C.inducedForm u hu).IsClosed :=
  (isClosed_baseTwoForm u hu).mpullback C.xTrans C.contMDiff_xTrans

/-- Frame wedge representation $F_y = (u(x_{\mathrm{trans}}(y)) \cdot \kappa(y))
(\alpha^\flat \wedge l^\flat)_y$ of `C.inducedForm u hu`. -/
theorem inducedForm_apply (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ)
    (hu : ContDiff ℝ ∞ u) (y : C.U) :
    (C.inducedForm u hu).1 y = (u (C.xTrans y) * C.kappa y) •
      (SmoothForm.wedge (flatForm (g.restrictOpenTangentSpace C.U) (restrictSection C.U α))
        (flatForm (g.restrictOpenTangentSpace C.U) (restrictSection C.U l))).1 y := by
  rw [mul_smul, C.kappa_smul_wedge_eq y]; ext w
  have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hw, inducedForm, SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  change (baseTwoForm u hu).1 (C.xTrans y) _ = _; dsimp only [baseTwoForm]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply]
  have hf : ((NormedSpace.fromTangentSpace (C.xTrans y)).toContinuousLinearMap ∘
      fun i : Fin 2 ↦ mfderiv I 𝓘(ℝ, Euc2) C.xTrans y (![w 0, w 1] i)) =
      ![NormedSpace.fromTangentSpace (C.chart y.1).2
          (mfderiv I 𝓘(ℝ, Euc2) (fun z : C.U ↦ (C.chart z.1).2) y (w 0)),
        NormedSpace.fromTangentSpace (C.chart y.1).2
          (mfderiv I 𝓘(ℝ, Euc2) (fun z : C.U ↦ (C.chart z.1).2) y (w 1))] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hf, ContinuousAlternatingMap.pairedWedge_apply_one_one,
    ContinuousAlternatingMap.pairedWedge_apply_one_one]; rfl

private theorem contMDiff_leafWeight (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ)
    (hu : ContDiff ℝ ∞ u) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : C.U ↦ u (C.xTrans z) * C.kappa z) :=
  (hu.contMDiff.comp C.contMDiff_xTrans).mul C.contMDiff_kappa

/-- Smoothness and leaf-constancy of $u \circ x_{\mathrm{trans}}$ on `C.U`. -/
theorem leafFunction_smooth_and_const_on_leaves (C : AdaptedNullChart g D s l α n)
    (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (u ∘ C.xTrans) ∧ ∀ y : C.U,
      mvfderiv I (u ∘ C.xTrans) y (restrictSection C.U l y) = 0 ∧
      mvfderiv I (u ∘ C.xTrans) y (restrictSection C.U s y) = 0 := by
  refine ⟨hu.contMDiff.comp C.contMDiff_xTrans, fun y ↦ ?_⟩
  have hcomp := mfderiv_comp y (hu.contDiffAt.contMDiffAt.mdifferentiableAt (by simp))
    (C.contMDiff_xTrans.mdifferentiableAt (by simp))
  exact ⟨by erw [mvfderiv_apply_eq_mfderiv_apply, hcomp, ContinuousLinearMap.comp_apply,
    C.mfderiv_trans_l y, map_zero]; rfl,
    by erw [mvfderiv_apply_eq_mfderiv_apply, hcomp, ContinuousLinearMap.comp_apply,
      C.mfderiv_trans_s y, map_zero]; rfl⟩

/-- For every smooth leaf function $u$, `C.inducedForm u hu` is closed and algebraically null. -/
theorem isClosed_and_isNull_of_leafFunction (C : AdaptedNullChart g D s l α n)
    (htet : IsNullTetrad g s l α n) (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    (C.inducedForm u hu).IsClosed ∧
      ∀ y : C.U, IsNullEMFieldAt (g.restrictOpenTangentSpace C.U) (C.inducedForm u hu) y := by
  refine ⟨C.isClosed_inducedForm u hu, fun y ↦ ?_⟩
  have htetU := (isNullTetrad_iff _ _ _ _ _).mp (isNullTetrad_restrict g C.U htet)
  exact isNullEMFieldAt_of_smul_wedge_flat (g.restrictOpenTangentSpace C.U)
    (restrictSection C.U α) (restrictSection C.U l) (C.inducedForm u hu)
    (fun z ↦ u (C.xTrans z) * C.kappa z) (C.inducedForm_apply u hu)
    (htetU y).2.2.2.1 (((g.restrictOpenTangentSpace C.U).apply_comm y _ _).trans
      (htetU y).2.2.2.2.2.2.2.2.1)
end AdaptedNullChart

/-- Existence of a local Frobenius adapted coordinate chart `(U, χ)` around any point `x₀ : M` for
any foliation-adapted null frame `(s, l, α, n)` on a boundaryless smooth 4-manifold. -/
theorem adaptedNullChart_exists [I.Boundaryless] (g : GMet(I, M)) (h4 : Module.finrank ℝ E = 4)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x₀ : M) :
    ∃ C : AdaptedNullChart g D s l α n, x₀ ∈ C.U := by
  obtain ⟨htet, _, hD, hinv⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  obtain ⟨e, W, he, hx₀e, hW2, hflat⟩ :=
    hinv.exists_flatChart (m := (⊤ : ℕ∞)) (n := (∞ : ℕ∞ω)) le_top (by simp)
      (isContMDiffDistribution_of_isFoliationAdaptedFrame g hframe)
      BoundarylessManifold.isInteriorPoint
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  obtain ⟨T, hT⟩ := W.exists_isCompl
  have hT2 : Module.finrank ℝ T = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hT; omega
  let eW := ((Module.finBasisOfFinrankEq ℝ W hW2).equiv (PiLp.basisFun 2 ℝ (Fin 2))
    (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  let eT := ((Module.finBasisOfFinrankEq ℝ T hT2).equiv (PiLp.basisFun 2 ℝ (Fin 2))
    (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  let L := (Submodule.prodEquivOfIsCompl W T hT).symm.toContinuousLinearEquiv.trans
    (eW.prodCongr eT)
  let χ := Φ.trans (L.toPartialDiffeomorph (n := ∞)); let U : Opens M := ⟨χ.source, χ.open_source⟩
  have hΦ_eq : (Φ : M → E) = I ∘ e := e.coe_toPartialDiffeomorphOfMemMaximalAtlas he
  have hx₀U : x₀ ∈ U := by
    change x₀ ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source
    rw [PartialDiffeomorph.trans_source]; refine ⟨?_, by simp⟩; simpa [Φ] using hx₀e
  let E3 : TVec(I, E, U) := ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm
      (mfderiv 𝓘(ℝ, Euc2 × Euc2) I χ.symm (χ y.1) (0, EuclideanSpace.single 0 (1 : ℝ))),
    contMDiff_pullbackTangentFromTarget χ (0, EuclideanSpace.single 0 (1 : ℝ))⟩
  let E4 : TVec(I, E, U) := ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm
      (mfderiv 𝓘(ℝ, Euc2 × Euc2) I χ.symm (χ y.1) (0, EuclideanSpace.single 1 (1 : ℝ))),
    contMDiff_pullbackTangentFromTarget χ (0, EuclideanSpace.single 1 (1 : ℝ))⟩
  let transVec : Fin 2 → TVec(I, E, U) := ![E3, E4]
  let gU := g.restrictOpenTangentSpace U; let sU := restrictSection U s
  let lU := restrictSection U l; let αU := restrictSection U α; let nU := restrictSection U n
  have htetU := (isNullTetrad_iff _ _ _ _ _).mp (isNullTetrad_restrict g U htet)
  let det34 : U → ℝ := fun y ↦
    gU y (αU y) (E3 y) * gU y (lU y) (E4 y) - gU y (αU y) (E4 y) * gU y (lU y) (E3 y)
  have hdet_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ det34 := by
    have hpair : ∀ A B : TVec(I, E, U), ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ gU y (A y) (B y)) :=
      fun A B y ↦ (contMDiffAt_totalSpace_iff.mp (ContMDiffAt.clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := fun _ : U ↦ ℝ) (gU.contMDiff y) (A.contMDiff y) (B.contMDiff y))).2
    exact ((hpair αU E3).mul (hpair lU E4)).sub ((hpair αU E4).mul (hpair lU E3))
  let xTrans : U → Euc2 := fun y ↦ (χ y.1).2
  have hmf_χ : ∀ y : U, mfderiv I 𝓘(ℝ, Euc2 × Euc2) χ y.1 =
      (L : E →L[ℝ] Euc2 × Euc2).comp (mfderiv I 𝓘(ℝ, E) Φ y.1) := fun y ↦ by
    have hyΦ : y.1 ∈ Φ.source := by
      have hy' : y.1 ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source := y.2
      rw [PartialDiffeomorph.trans_source] at hy'; exact hy'.1
    have hΦd : MDifferentiableAt I 𝓘(ℝ, E) Φ y.1 :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hyΦ)).mdifferentiableAt (by simp)
    have hLd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Euc2 × Euc2) L (Φ y.1) :=
      (L.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have hL_coe : (L.toPartialDiffeomorph (n := ∞) : E → Euc2 × Euc2) = L := funext fun z ↦
      congrFun (congrArg PartialEquiv.toFun
        (L.toPartialDiffeomorph_toPartialEquiv (n := ∞))) z
    have hχ_eq : (χ : M → Euc2 × Euc2) = L ∘ Φ := by
      change ⇑(Φ.trans (L.toPartialDiffeomorph (n := ∞))) = L ∘ Φ
      rw [PartialDiffeomorph.coe_trans, hL_coe]
    rw [hχ_eq, mfderiv_comp y.1 hLd hΦd, L.mfderiv_eq]; rfl
  have hdx_apply : ∀ (y : U) (v : TangentSpace I y), mfderiv I 𝓘(ℝ, Euc2) xTrans y v =
      (mfderiv I 𝓘(ℝ, Euc2 × Euc2) χ y.1 (tangentSpaceOpenEquiv (I := I) y v)).2 := fun y v ↦ by
    let pr2 := ContinuousLinearMap.snd ℝ Euc2 Euc2
    have hcomp : xTrans = (pr2 ∘ χ) ∘ (Subtype.val : U → M) := rfl
    have hχd : MDifferentiableAt I 𝓘(ℝ, Euc2 × Euc2) χ y.1 :=
      (χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds y.2)).mdifferentiableAt (by simp)
    have hsnd : MDifferentiableAt 𝓘(ℝ, Euc2 × Euc2) 𝓘(ℝ, Euc2) pr2 (χ y.1) :=
      (pr2.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    rw [hcomp, mfderiv_comp y (hsnd.comp y.1 hχd)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero), mfderiv_comp y.1 hsnd hχd,
      pr2.mfderiv_eq, mfderiv_subtype_val]; rfl
  have hdx_ker : ∀ (y : U) (v : TangentSpace I y), tangentSpaceOpenEquiv (I := I) y v ∈ D y.1 →
      mfderiv I 𝓘(ℝ, Euc2) xTrans y v = 0 := fun y v hv ↦ by
    have hyΦ : y.1 ∈ e.source := by
      have hy' : y.1 ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source := y.2
      rw [PartialDiffeomorph.trans_source] at hy'; simpa [Φ] using hy'.1
    have hvW : mfderiv I 𝓘(ℝ, E) Φ y.1 (tangentSpaceOpenEquiv (I := I) y v) ∈ W := by
      rw [hΦ_eq, ← hflat y.1 hyΦ]; exact ⟨_, hv, rfl⟩
    rw [hdx_apply, hmf_χ y]
    change eT ((Submodule.prodEquivOfIsCompl W T hT).symm
      (mfderiv I 𝓘(ℝ, E) Φ y.1 (tangentSpaceOpenEquiv (I := I) y v))).2 = 0
    rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W T hT).mpr hvW, map_zero]
  have hdx_l : ∀ y : U, mfderiv I 𝓘(ℝ, Euc2) xTrans y (lU y) = 0 := fun y ↦ hdx_ker y (lU y)
    (by rw [tangentSpaceOpenEquiv_restrictSection, hD y.1]; exact Submodule.subset_span (by simp))
  have hdx_s : ∀ y : U, mfderiv I 𝓘(ℝ, Euc2) xTrans y (sU y) = 0 := fun y ↦ hdx_ker y (sU y)
    (by rw [tangentSpaceOpenEquiv_restrictSection, hD y.1]; exact Submodule.subset_span (by simp))
  have hdx_Ei : ∀ (i : Fin 2) (y : U),
      mfderiv I 𝓘(ℝ, Euc2) xTrans y (transVec i y) = EuclideanSpace.single i (1 : ℝ) := fun i y ↦ by
    have hvec : tangentSpaceOpenEquiv (I := I) y (transVec i y) =
        mfderiv 𝓘(ℝ, Euc2 × Euc2) I χ.symm (χ y.1) (0, EuclideanSpace.single i (1 : ℝ)) := by
      fin_cases i <;> exact (tangentSpaceOpenEquiv (I := I) y).apply_symm_apply _
    rw [hdx_apply, hvec]
    exact congrArg Prod.snd
      (DFunLike.congr_fun (mfderiv_comp_symm_eq_id χ y.2) (0, EuclideanSpace.single i (1 : ℝ)))
  let dxAt (y : U) := (NormedSpace.fromTangentSpace (xTrans y)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ, Euc2) xTrans y)
  let prAt (y : U) (i : Fin 2) : TangentSpace I y →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Euc2 →L[ℝ] ℝ).comp (dxAt y)
  have hpr_l : ∀ (y : U) (i : Fin 2), prAt y i (lU y) = 0 := fun y i ↦ by
    simp only [prAt, dxAt, ContinuousLinearMap.comp_apply, hdx_l y, map_zero]
  have hpr_s : ∀ (y : U) (i : Fin 2), prAt y i (sU y) = 0 := fun y i ↦ by
    simp only [prAt, dxAt, ContinuousLinearMap.comp_apply, hdx_s y, map_zero]
  have hpr_E : ∀ (y : U) (i j : Fin 2), prAt y i (transVec j y) = if i = j then 1 else 0 :=
    fun y i j ↦ by
      simp only [prAt, dxAt, ContinuousLinearMap.comp_apply, hdx_Ei j y]
      change (EuclideanSpace.single j (1 : ℝ) : Euc2) i = _; simp [PiLp.single_apply]
  have hspan_top : ∀ y : U,
      Submodule.span ℝ ({lU y, sU y, E3 y, E4 y} : Set (TangentSpace I y)) = ⊤ := fun y ↦ by
    have h4y : Module.finrank ℝ (TangentSpace I y) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
    have hli : LinearIndependent ℝ ![lU y, sU y, E3 y, E4 y] := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      have hci : ∀ j : Fin 2, c (if j = 0 then 2 else 3) = 0 := fun j ↦ by
        have hj := congrArg (prAt y j) hc; rw [map_sum, map_zero, Fin.sum_univ_four] at hj
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, map_smul, smul_eq_mul] at hj
        change c 0 * prAt y j (lU y) + c 1 * prAt y j (sU y) +
          c 2 * prAt y j (transVec 0 y) + c 3 * prAt y j (transVec 1 y) = 0 at hj
        fin_cases j <;> (rw [hpr_l, hpr_s, hpr_E, hpr_E] at hj; norm_num at hj; exact hj)
      have hc2 : c 2 = 0 := hci 0; have hc3 : c 3 = 0 := hci 1
      have hc01 : c 0 • lU y + c 1 • sU y = 0 := by
        have hsum := hc; rw [Fin.sum_univ_four] at hsum
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three] at hsum
        rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hsum; exact hsum
      have h01 := Fintype.linearIndependent_iff.mp
        (linearIndependent_l_s_of_isNullTetrad gU (isNullTetrad_restrict g U htet) y)
        ![c 0, c 1] (by rw [Fin.sum_univ_two]; exact hc01)
      intro i; fin_cases i; exacts [h01 0, h01 1, hc2, hc3]
    have hr := hli.span_eq_top_of_card_eq_finrank (by simp [h4y])
    have hrange : Set.range ![lU y, sU y, E3 y, E4 y] = {lU y, sU y, E3 y, E4 y} := by
      ext v; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [← hrange]
  have honeForm_decomp : ∀ (y : U) (u : TVec(I, E, U))
      (hul : gU y (u y) (lU y) = 0) (hus : gU y (u y) (sU y) = 0) (v : TangentSpace I y),
      gU y (u y) v = gU y (u y) (E3 y) * prAt y 0 v + gU y (u y) (E4 y) * prAt y 1 v :=
    fun y u hul hus v ↦ by
      have hv_mem : v ∈ Submodule.span ℝ ({lU y, sU y, E3 y, E4 y} : Set (TangentSpace I y)) := by
        rw [hspan_top y]; exact Submodule.mem_top
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        simp only [map_add, ha, hb]; ring) (fun r a _ ha ↦ by
        simp only [map_smul, smul_eq_mul, ha]; ring) hv_mem
      rintro w (rfl | rfl | rfl | rfl)
      · rw [hul, hpr_l y 0, hpr_l y 1]; ring
      · rw [hus, hpr_s y 0, hpr_s y 1]; ring
      · change gU y (u y) (E3 y) = gU y (u y) (E3 y) * prAt y 0 (transVec 0 y) +
          gU y (u y) (E4 y) * prAt y 1 (transVec 0 y)
        rw [hpr_E y 0 0, hpr_E y 1 0]; norm_num
      · change gU y (u y) (E4 y) = gU y (u y) (E3 y) * prAt y 0 (transVec 1 y) +
          gU y (u y) (E4 y) * prAt y 1 (transVec 1 y)
        rw [hpr_E y 0 1, hpr_E y 1 1]; norm_num
  have hwedge_eq : ∀ y : U,
      (SmoothForm.wedge (flatForm gU αU) (flatForm gU lU)).1 y =
        det34 y • ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (prAt y 0))
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (prAt y 1)) :=
    fun y ↦ by
      have hαl := (gU.apply_comm y (αU y) (lU y)).trans (htetU y).2.2.2.2.2.2.2.2.1
      have hαs := (gU.apply_comm y (αU y) (sU y)).trans (htetU y).2.2.2.2.2.2.1
      have hls := (gU.apply_comm y (lU y) (sU y)).trans (htetU y).2.2.2.2.2.1
      ext w; have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hw, SmoothForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.pairedWedge_apply_one_one]
      simp only [flatForm_apply, Matrix.cons_val_zero,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul]
      rw [honeForm_decomp y αU hαl hαs (w 0), honeForm_decomp y αU hαl hαs (w 1),
        honeForm_decomp y lU (htetU y).2.2.2.1 hls (w 0),
        honeForm_decomp y lU (htetU y).2.2.2.1 hls (w 1)]
      dsimp only [det34]; ring
  have hdet_ne : ∀ y : U, det34 y ≠ 0 := fun y h0 ↦ by
    have heval := congrArg (fun η : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![αU y, nU y])
      (hwedge_eq y)
    rw [h0, zero_smul, SmoothForm.wedge_apply_one_one] at heval
    simp only [flatForm_apply, Matrix.cons_val_zero] at heval
    have hln : gU y (lU y) (nU y) = -1 := (gU.apply_comm y (lU y) (nU y)).trans (htetU y).2.2.1
    rw [(htetU y).2.1, hln, (htetU y).2.2.2.2.2.2.2.2.2, (htetU y).2.2.2.2.2.2.2.2.1] at heval
    norm_num at heval
  refine ⟨⟨U, χ, rfl, transVec, fun y ↦ (det34 y)⁻¹, hdet_sm.inv₀ hdet_ne,
      fun y ↦ inv_ne_zero (hdet_ne y), hdx_l, hdx_s, fun _ ↦ rfl, fun y ↦ ?_⟩, hx₀U⟩
  rw [hwedge_eq y, smul_smul, inv_mul_cancel₀ (hdet_ne y), one_smul]
end AdaptedCharts

section PreviousResultsTheorems
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Kernel span and dimension for any simple wedge $F = \psi (\alpha^\flat \wedge l^\flat)$ in a 4D
smooth null tetrad $(s, l, \alpha, n)$ with $\psi(x) \ne 0$. -/
theorem fieldKernelSubmodule_wedge_flat_eq_span (g : GMet(I, M)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n) (ψ : M → ℝ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    {x : M} (hψx : ψ x ≠ 0) :
    fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x} ∧
      Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2 := by
  obtain ⟨_, hαα, hnl, hll, _, hsl, hsα, _, hlα, hαn⟩ := (isNullTetrad_iff g s l α n).mp htet x
  have hαl := (g.apply_comm x (α x) (l x)).trans hlα
  have hαs := (g.apply_comm x (α x) (s x)).trans hsα
  have hls := (g.apply_comm x (l x) (s x)).trans hsl
  have hln := (g.apply_comm x (l x) (n x)).trans hnl
  have hker : fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x} := by
    ext v; rw [mem_fieldKernelSubmodule_iff]; constructor
    · intro hv; have hvα := hv (α x); have hvn := hv (n x)
      rw [hF x, ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one] at hvα hvn
      simp only [flatForm_apply, Matrix.cons_val_zero, smul_eq_mul, hαα, hlα, hαn, hln] at hvα hvn
      have hvl : g x v (l x) = 0 := (g.apply_comm x v (l x)).trans
        (by linarith [(mul_eq_zero.mp hvα).resolve_left hψx])
      have hvα0 : g x v (α x) = 0 := (g.apply_comm x v (α x)).trans
        (by linarith [(mul_eq_zero.mp hvn).resolve_left hψx])
      have hexp := tetrad_expand g h4 htet x v
      rw [hvα0, hvl, zero_smul, zero_smul, add_zero, sub_zero, sub_eq_add_neg, ← neg_smul,
        add_comm] at hexp
      exact hexp ▸ Submodule.mem_span_pair.mpr ⟨-g x v (n x), g x v (s x), rfl⟩
    · intro hv w; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
      rw [hF x, ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one]
      simp [flatForm_apply, map_add, map_smul, hαl, hαs, hll, hls]
  refine ⟨hker, ?_⟩; rw [← fieldKernelSubmodule_def, hker]
  have hr : Set.range ![l x, s x] = {l x, s x} := by
    ext u; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [← hr, finrank_span_eq_card (linearIndependent_l_s_of_isNullTetrad g htet x), Fintype.card_fin]

/-- Sufficiency of equipartition in an adapted chart: under `AdmitsEquipartition g l s α`, for
every smooth $u : \mathbb{R}^2 \to \mathbb{R}$, `C.inducedForm u hu` is closed, everywhere null,
and force-free on `C.U`, and yields an `IsNullForceFreeSolution` whenever
$u \circ x_{\mathrm{trans}}$ is everywhere nonzero on `C.U`. -/
theorem theorem1_existunifianl_forward (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) (heq : AdmitsEquipartition g l s α)
    (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    ((C.inducedForm u hu).IsClosed ∧
      (∀ y : C.U, IsNullEMFieldAt (g.restrictOpenTangentSpace C.U) (C.inducedForm u hu) y) ∧
      IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        (C.inducedForm u hu)) ∧
      ((∀ y : C.U, u (C.xTrans y) ≠ 0) →
        IsNullForceFreeSolution (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
          (C.inducedForm u hu)) := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  obtain ⟨hcl, hnull⟩ := C.isClosed_and_isNull_of_leafFunction htet u hu
  have htetU := isNullTetrad_restrict g C.U htet
  have hff : IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
      (C.inducedForm u hu) := (isForceFreeEMField_iff _ _ _ _).mpr fun y ↦
    (isForceFreeEMFieldAt_iff _ _ _ _ _).mpr fun v ↦ by
      rw [f_emCurrentVec_eq_of_isClosed (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        htetU (isNullGeodesicField_restrict g C.U hgeod) _ (C.contMDiff_leafWeight u hu)
        (C.inducedForm u hu) (C.inducedForm_apply u hu) hcl y v,
        (admitsEquipartition_iff _ _ _ _).mp (admitsEquipartition_restrict g C.U heq) y,
        sub_self, mul_zero, zero_mul]
  exact ⟨⟨hcl, hnull, hff⟩, fun hunz ↦ (isNullForceFreeSolution_iff _ _ _ _).mpr
    ⟨hcl, hnull, hff, fun y ↦ (fieldKernelSubmodule_wedge_flat_eq_span
      (g.restrictOpenTangentSpace C.U) h4 htetU _ (C.inducedForm u hu) (C.inducedForm_apply u hu)
      (mul_ne_zero (hunz y) (C.kappa_ne_zero y))).2⟩⟩

/-- Pointwise converse in an adapted chart: if `C.inducedForm u hu` is force-free at $y \in C.U$
and $u(x_{\mathrm{trans}}(y)) \ne 0$, then equipartition of null mean curvature holds at $y$. -/
theorem theorem1_existunifianl_converse_nonzero (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) {y : C.U}
    (hff : IsForceFreeEMFieldAt (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
      (C.inducedForm u hu) y) (huy : u (C.xTrans y) ≠ 0) :
    g y.1 (g.leviCivitaConnection l y.1 (s y.1)) (s y.1) =
      g y.1 (g.leviCivitaConnection l y.1 (α y.1)) (α y.1) := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have heqU := (isForceFreeEMFieldAt_wedge_flat_iff (g.restrictOpenTangentSpace C.U)
    (o.restrict C.U) h4 (isNullTetrad_restrict g C.U htet)
    (isNullGeodesicField_restrict g C.U hgeod) _ (C.contMDiff_leafWeight u hu)
    (C.inducedForm u hu) (C.inducedForm_apply u hu) (C.isClosed_inducedForm u hu)
    (mul_ne_zero huy (C.kappa_ne_zero y))).mp hff
  rwa [g_restrictOpenTangentSpace_leviCivita, g_restrictOpenTangentSpace_leviCivita] at heqU

/-- Unit-normalization equivalence ($u \equiv 1$) on `C.U`. -/
theorem theorem1_existunifianl_unit_iff (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        (C.inducedForm (fun _ ↦ 1) contDiff_const) ↔
      AdmitsEquipartition (g.restrictOpenTangentSpace C.U)
        (restrictSection C.U l) (restrictSection C.U s) (restrictSection C.U α) := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [isForceFreeEMField_iff, admitsEquipartition_iff]
  exact forall_congr' fun y ↦
    isForceFreeEMFieldAt_wedge_flat_iff (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
      (isNullTetrad_restrict g C.U htet) (isNullGeodesicField_restrict g C.U hgeod)
      _ (C.contMDiff_leafWeight (fun _ ↦ 1) contDiff_const)
      (C.inducedForm (fun _ ↦ 1) contDiff_const) (C.inducedForm_apply (fun _ ↦ 1) contDiff_const)
      (C.isClosed_inducedForm (fun _ ↦ 1) contDiff_const)
      (mul_ne_zero one_ne_zero (C.kappa_ne_zero y))

/-- Exact biconditional characterization of equipartition on `C.U` by the class of smooth
leaf-constant fields $F = (u \circ x_{\mathrm{trans}}) \kappa (\alpha^\flat \wedge l^\flat)$. -/
theorem theorem1_existunifianl_iff (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    (∀ (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u),
      IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        (C.inducedForm u hu)) ↔
      AdmitsEquipartition (g.restrictOpenTangentSpace C.U)
        (restrictSection C.U l) (restrictSection C.U s) (restrictSection C.U α) := by
  refine ⟨fun hall ↦ (theorem1_existunifianl_unit_iff g o h4 C hframe).mp
    (hall (fun _ ↦ 1) contDiff_const), fun heqU u hu ↦ ?_⟩
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [isForceFreeEMField_iff]; intro y; rw [isForceFreeEMFieldAt_iff]; intro v
  rw [f_emCurrentVec_eq_of_isClosed (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
    (isNullTetrad_restrict g C.U htet) (isNullGeodesicField_restrict g C.U hgeod)
    _ (C.contMDiff_leafWeight u hu) (C.inducedForm u hu) (C.inducedForm_apply u hu)
    (C.isClosed_inducedForm u hu) y v, (admitsEquipartition_iff _ _ _ _).mp heqU y, sub_self,
    mul_zero, zero_mul]

/-- Every null field sheet foliation admits around every point $x_0 \in M$ an adapted chart `C` in
which every nonvanishing smooth leaf function $u(x^3, x^4) \ne 0$ defines a local
`IsNullForceFreeSolution` on `C.U`. -/
theorem corollary1_nullFieldSheetFoliation_forward [I.Boundaryless] (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (x₀ : M) :
    ∃ C : AdaptedNullChart g D s l α n, x₀ ∈ C.U ∧
      ∀ (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u), (∀ y : C.U, u (C.xTrans y) ≠ 0) →
        IsNullForceFreeSolution (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
          (C.inducedForm u hu) := by
  obtain ⟨hframe, heq⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  obtain ⟨C, hx₀⟩ := adaptedNullChart_exists g h4 hframe x₀
  exact ⟨C, hx₀, fun u hu hunz ↦ (theorem1_existunifianl_forward g o h4 C hframe heq u hu).2 hunz⟩

/-- For any smooth null tetrad $(s, l, \alpha, n)$ with affinely parameterized null geodesic vector
field $l$ and nowhere-vanishing smooth function $\psi$ such that $F = \psi (\alpha^\flat \wedge
l^\flat)$ is closed and force-free, `fieldKernelSubmodule F` is an `IsNullFieldSheetFoliation`. -/
theorem isNullFieldSheetFoliation_of_wedge_solution (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψ_ne : ∀ x, ψ x ≠ 0) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hcl : F.IsClosed) (hff : IsForceFreeEMField g o h4 F) :
    IsNullFieldSheetFoliation g (fieldKernelSubmodule F) s l α n := by
  have hker : ∀ x, fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x} :=
    fun x ↦ (fieldKernelSubmodule_wedge_flat_eq_span g h4 htet ψ F hF (hψ_ne x)).1
  have heq : AdmitsEquipartition g l s α := (admitsEquipartition_iff g l s α).mpr fun x ↦
    (isForceFreeEMFieldAt_wedge_flat_iff g o h4 htet hgeod ψ hψ F hF hcl (hψ_ne x)).mp
      ((isForceFreeEMField_iff g o h4 F).mp hff x)
  exact (isNullFieldSheetFoliation_iff g _ s l α n).mpr
    ⟨(isFoliationAdaptedFrame_iff g _ s l α n).mpr
      ⟨htet, hgeod, hker, isInvolutiveDistribution_fieldKernelSubmodule F hcl⟩, heq⟩

/-- Any `IsNullForceFreeSolution` $F$ generates a smooth rank-2 characteristic foliation
`fieldSheetFoliationOfSolution g hsol` with distribution `fieldKernelSubmodule F`, and for any
smooth null tetrad $(s, l, \alpha, n)$ spanning $\ker F_x = \mathrm{span}_{\mathbb{R}}\{l_x, s_x\}$
with null geodesic $l$, `fieldKernelSubmodule F` is an `IsNullFieldSheetFoliation`. -/
theorem corollary1_nullFieldSheetFoliation_converse (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (hsol : IsNullForceFreeSolution g o h4 F) :
    (∀ x : M, (fieldSheetFoliationOfSolution g hsol).distribution x = fieldKernelSubmodule F x) ∧
      ∀ {s l α n : TVec(I, E, M)}, IsNullTetrad g s l α n → IsNullGeodesicField g l →
        (∀ x : M, fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x}) →
        IsNullFieldSheetFoliation g (fieldKernelSubmodule F) s l α n := by
  obtain ⟨hcl, _, hff, hrank⟩ := (isNullForceFreeSolution_iff g o h4 F).mp hsol
  refine ⟨fieldSheetFoliationOfSolution_distribution g hsol,
    fun {s l α n} htet hgeod hspan ↦ ?_⟩
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  let ψ : M → ℝ := fun x ↦ -F.1 x ![α x, n x]
  have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := fun x₀ ↦ by
    have hv := (F.contMDiff.contMDiffAt (x := x₀)).continuousAlternatingMap_bundle_apply (b := id)
      (v := ![fun y ↦ α y, fun y ↦ n y]) fun i ↦ by
        fin_cases i; exacts [α.contMDiff x₀, n.contMDiff x₀]
    have h := (contMDiffAt_totalSpace_iff.mp hv).2
    have hfun : ∀ z : M, (fun i ↦ ![fun y ↦ α y, fun y ↦ n y] i z) = ![α z, n z] :=
      fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
    simp only [hfun] at h
    exact (by simpa using h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ F.1 z ![α z, n z]) x₀).neg
  have hF_eq : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x := fun x ↦ by
    obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet' x
    have hln := (g.apply_comm x (l x) (n x)).trans hnl
    have hls := (g.apply_comm x (l x) (s x)).trans hsl
    have hns := (g.apply_comm x (n x) (s x)).trans hsn
    have hαs := (g.apply_comm x (α x) (s x)).trans hsα
    have hαl := (g.apply_comm x (α x) (l x)).trans hlα
    have hnα := (g.apply_comm x (n x) (α x)).trans hαn
    have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
      rw [TauCeti.finrank_tangentSpace, h4]; simp
    let b : Module.Basis (Fin 4) ℝ (TangentSpace I x) := basisOfLinearIndependentOfCardEqFinrank
      (tetrad_linearIndependent (g x).toBilinForm (s x) (l x) (α x) (n x)
        hss hαα hnl hln hll hnn hsl hls hsα hαs hsn hns hlα hαl hαn hnα).2 hcard
    have hb : ∀ i : Fin 4, b i = ![s x, l x, α x, n x] i :=
      fun i ↦ congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank _ hcard) i
    have hker_l : ∀ w, F.1 x ![l x, w] = 0 := (mem_fieldKernelSubmodule_iff F x (l x)).mp
      (by rw [hspan x]; exact Submodule.subset_span (Set.mem_insert _ _))
    have hker_s : ∀ w, F.1 x ![s x, w] = 0 := (mem_fieldKernelSubmodule_iff F x (s x)).mp
      (by rw [hspan x]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (by simp)))
    have hswap : ∀ u v, F.1 x ![u, v] = -F.1 x ![v, u] := fun u v ↦ by
      simpa [Matrix.cons_swap] using (F.1 x).map_swap ![v, u] Fin.zero_ne_one
    have hker_lr : ∀ u, F.1 x ![u, l x] = 0 := fun u ↦ by rw [hswap, hker_l, neg_zero]
    have hker_sr : ∀ u, F.1 x ![u, s x] = 0 := fun u ↦ by rw [hswap, hker_s, neg_zero]
    have hself : ∀ u, F.1 x ![u, u] = 0 := fun u ↦
      (F.1 x).map_eq_zero_of_eq _ (show (![u, u] : Fin 2 → _) 0 = _ by rfl) Fin.zero_ne_one
    refine continuousAlternatingMap_eq_of_apply_basis b (F.1 x) _ fun f ↦ ?_
    have hf : b ∘ f = ![b (f 0), b (f 1)] := funext fun r ↦ by fin_cases r <;> rfl
    rw [hf, ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one]
    simp only [flatForm_apply, Matrix.cons_val_zero, smul_eq_mul, hb]
    generalize f 0 = i0; generalize f 1 = i1
    fin_cases i0 <;> fin_cases i1 <;>
      first
      | (simp [hker_s, hαs, hls]; done)
      | (simp [hker_l, hαl, hll]; done)
      | (simp [hker_sr, hαs, hαn, hls]; done)
      | (simp [hker_lr, hαl, hαn, hll]; done)
      | (simp [hself, ψ, hαα, hln, hαn, hlα]; done)
      | (change F.1 x ![n x, α x] = _; rw [hswap (n x) (α x)]; simp [ψ, hαα, hln, hαn, hlα])
  have hψ_ne : ∀ x, ψ x ≠ 0 := fun x h0 ↦ by
    have hF0 : F.1 x = 0 := by rw [hF_eq x, h0, zero_smul]
    have hker_top : LinearMap.ker (F.bilinFormAt x) = ⊤ := by
      ext v; rw [← fieldKernelSubmodule_def, mem_fieldKernelSubmodule_iff, hF0]; simp
    have hdim := hrank x
    rw [hker_top, finrank_top, TauCeti.finrank_tangentSpace, h4] at hdim; omega
  exact isNullFieldSheetFoliation_of_wedge_solution g o h4 htet hgeod ψ hψ hψ_ne F hF_eq hcl hff

omit [FiniteDimensional ℝ E] in
/-- Smooth transverse combination $\hat s = A s + B \alpha$. -/
def rotatedSpanField (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) : TVec(I, E, M) :=
  ⟨fun x ↦ A x • s x + B x • α x,
    (ContMDiff.smul_section hA s.contMDiff).add_section (ContMDiff.smul_section hB α.contMDiff)⟩
omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem rotatedSpanField_apply (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) (x : M) :
    rotatedSpanField s α A B hA hB x = A x • s x + B x • α x := by rfl
omit [FiniteDimensional ℝ E] in
/-- Smooth orthogonal transverse companion $\hat\alpha = -B s + A \alpha$. -/
def orthogonalSpanField (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) : TVec(I, E, M) :=
  ⟨fun x ↦ (-B x) • s x + A x • α x,
    (ContMDiff.smul_section hB.neg s.contMDiff).add_section (ContMDiff.smul_section hA α.contMDiff)⟩
omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem orthogonalSpanField_apply (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) (x : M) :
    orthogonalSpanField s α A B hA hB x = (-B x) • s x + A x • α x := by rfl

/-- Widening of null field sheet foliations under uniform equipartition: if $(s, l, \alpha, n)$ is
adapted to a null field sheet foliation $D$ admitting uniform equipartition and $A^2 + B^2 = 1$
everywhere with $\hat D_x = \mathrm{span}_{\mathbb{R}}\{l_x, A(x) s_x + B(x) \alpha_x\}$
involutive, then $(\hat s, l, \hat\alpha, n)$ is a null field sheet foliation frame for $\hat D$
and also admits uniform equipartition. -/
theorem theorem2_hatsoltheo (g : GMet(I, M))
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (hunif : AdmitsUniformEquipartition g l s α)
    (A B : M → ℝ) (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hunit : ∀ x : M, A x ^ 2 + B x ^ 2 = 1) {Dhat : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hDhat : ∀ x : M, Dhat x = Submodule.span ℝ {l x, rotatedSpanField s α A B hA hB x})
    (hinv : IsInvolutiveDistribution I Dhat) :
    IsNullFieldSheetFoliation g Dhat
        (rotatedSpanField s α A B hA hB) l (orthogonalSpanField s α A B hA hB) n ∧
      AdmitsUniformEquipartition g l
        (rotatedSpanField s α A B hA hB) (orthogonalSpanField s α A B hA hB) := by
  obtain ⟨hframe, _⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  obtain ⟨heq, hcross⟩ := (admitsUniformEquipartition_iff g l s α).mp hunif
  let sh := rotatedSpanField s α A B hA hB; let ah := orthogonalSpanField s α A B hA hB
  have htet_hat : IsNullTetrad g sh l ah n := (isNullTetrad_iff g sh l ah n).mpr fun x ↦
    isNullTetradAt_orthoRotation g (s x) (l x) (α x) (n x)
      ((isNullTetrad_iff g s l α n).mp htet x) (hunit x)
  have heq_hat : AdmitsEquipartition g l sh ah := (admitsEquipartition_iff g l sh ah).mpr fun x ↦ by
    rw [rotatedSpanField_apply, orthogonalSpanField_apply,
      cov_diag_linear_comb g l s α x (A x) (B x), cov_diag_linear_comb g l s α x (-B x) (A x),
      ((admitsEquipartition_iff g l s α).mp heq) x, hcross x]; ring
  have hunif_hat : AdmitsUniformEquipartition g l sh ah := by
    rw [admitsUniformEquipartition_iff]; refine ⟨heq_hat, fun x ↦ ?_⟩
    rw [rotatedSpanField_apply, orthogonalSpanField_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linear_combination (A x ^ 2 - B x ^ 2) * (hcross x) -
      (2 * A x * B x) * (((admitsEquipartition_iff g l s α).mp heq) x)
  exact ⟨(isNullFieldSheetFoliation_iff g Dhat sh l ah n).mpr
    ⟨(isFoliationAdaptedFrame_iff g Dhat sh l ah n).mpr ⟨htet_hat, hgeod, hDhat, hinv⟩, heq_hat⟩,
    hunif_hat⟩

/-- Smooth rank-2 null foliation `TauCeti.Foliation I ∞ M 2` induced by the widened distribution
$\hat D = \mathrm{span}_{\mathbb{R}}\{l, A s + B \alpha\}$ under uniform equipartition. -/
theorem theorem2_hatsoltheo_foliation (g : GMet(I, M))
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (hunif : AdmitsUniformEquipartition g l s α)
    (A B : M → ℝ) (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hunit : ∀ x : M, A x ^ 2 + B x ^ 2 = 1) {Dhat : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hDhat : ∀ x : M, Dhat x = Submodule.span ℝ {l x, rotatedSpanField s α A B hA hB x})
    (hinv : IsInvolutiveDistribution I Dhat) :
    let hframe_hat := ((isNullFieldSheetFoliation_iff g Dhat
      (rotatedSpanField s α A B hA hB) l (orthogonalSpanField s α A B hA hB) n).mp
      (theorem2_hatsoltheo g hfs hunif A B hA hB hunit hDhat hinv).1).1
    IsNullFoliation g (foliationOfAdaptedFrame g hframe_hat) ∧
      (∀ x : M, (foliationOfAdaptedFrame g hframe_hat).distribution x = Dhat x) := by
  intro hframe_hat
  exact ⟨isNullFoliation_foliationOfAdaptedFrame g hframe_hat,
    foliationOfAdaptedFrame_distribution g hframe_hat⟩
end PreviousResultsTheorems
end Papers.arxiv_2603_14046
end
