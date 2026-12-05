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

public import Papers.arxiv_2608_21053.MassStokes

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.LinearAlgebra.Alternating.Append
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Curry
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# The Mass Identity for `arXiv:2608.21053`

Complex null-set parametrization, Fubini integration, the mass identity `\cref{lem:mass}`
(`\eqref{eq:mass-identity}`), and centered base ball lower bounds for Mingchen Xia and
Kewei Zhang, *"A counterexample to the bounded mass property"* (`arXiv:2608.21053`).

## Main declarations

- `fsAffineDensity`, `fsAffineDensity_pos`, `continuous_fsAffineDensity`: affine-chart
  Fubini–Study volume density `ω_FS²`.
- `mass_identity`: `\cref{lem:mass}` (`\eqref{eq:mass-identity}`).
- `baseBall`, `isOpen_baseBall`, `measurableSet_baseBall`,
  `setIntegral_baseBall_fsAffineDensity_pos`, `setIntegral_baseBall_hopfFiberEnergy_le`,
  `le_integralTopForm_perturbedForm_ω₀_baseBall`,
  `mul_setIntegral_baseBall_le_integralTopForm_perturbedForm_ω₀`: centered ball lower bounds.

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

private lemma one_lt_exp_one_mi : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos

private lemma contMDiffAt_to_punctured_mi {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedSpace 𝕜 (Fin 3 → ℂ)]
    {f : M → PuncturedNormed (Fin 3 → ℂ)} {x : M} (hc : ContinuousAt f x)
    (hf : ContMDiffAt I 𝓘(𝕜, Fin 3 → ℂ) ∞ (fun y ↦ (f y).1) x) :
    ContMDiffAt I 𝓘(𝕜, Fin 3 → ℂ) ∞ f x := by
  rw [contMDiffAt_iff_target, show ⇑(extChartAt 𝓘(𝕜, Fin 3 → ℂ) (f x)) = Subtype.val from
    funext fun y ↦ by simp [extChartAt, PuncturedNormed.chartAt_apply]]
  exact ⟨hc, hf⟩

/-! ### 1. Complex Parametrization Infrastructure -/

private def stdComplexBasis (n : ℕ) : Module.Basis (Fin (2 * n)) ℝ (Fin n → ℂ) :=
  (Pi.basisFun ℂ (Fin n)).complexToReal.reindex (complexRealIndexEquiv n)

private lemma stdComplexBasis_even {n : ℕ} (a : Fin n) :
    stdComplexBasis n ⟨2 * a.val, by omega⟩ = Pi.single a (1 : ℂ) := by
  have h : (complexRealIndexEquiv n).symm ⟨2 * a.val, by omega⟩ = (a, 0) :=
    (complexRealIndexEquiv n).symm_apply_eq.mpr (Fin.ext (by simp))
  simp [stdComplexBasis, Module.Basis.reindex_apply, h, Module.Basis.complexToReal_apply]

private lemma stdComplexBasis_odd {n : ℕ} (a : Fin n) :
    stdComplexBasis n ⟨2 * a.val + 1, by omega⟩ = Pi.single a Complex.I := by
  have h : (complexRealIndexEquiv n).symm ⟨2 * a.val + 1, by omega⟩ = (a, 1) :=
    (complexRealIndexEquiv n).symm_apply_eq.mpr (Fin.ext (by simp))
  dsimp only [stdComplexBasis]
  rw [Module.Basis.reindex_apply, h, Module.Basis.complexToReal_apply]
  ext j; by_cases hj : j = a <;> simp [hj]

private lemma stdComplexBasis_orientation (n : ℕ) :
    (stdComplexBasis n).orientation = Orientation.reindex ℝ (Fin n → ℂ) (finCongr (by simp))
      (TauCeti.complexOrientation (Fin n → ℂ)) := by
  rw [stdComplexBasis, Module.Basis.orientation_reindex]
  exact (Pi.basisFun ℂ (Fin n)).complexOrientation_eq_reindex (Module.finrank_fin_fun ℂ).symm

private lemma stdComplexBasis_addHaar (n : ℕ) :
    (stdComplexBasis n).addHaar = (volume : Measure (Fin n → ℂ)) := by
  rw [stdComplexBasis, Module.Basis.addHaar_reindex]
  refine (Module.Basis.addHaar_eq_iff _ (volume : Measure (Fin n → ℂ))).mpr ?_
  have hrepr (z : ℂ) : Complex.basisOneI.repr z = ![z.re, z.im] := by
    rw [show z = z.re • Complex.basisOneI 0 + z.im • Complex.basisOneI 1 by
      simp [Complex.re_add_im], map_add, map_smul, map_smul,
      Complex.basisOneI.repr_self, Complex.basisOneI.repr_self]
    ext i; fin_cases i <;> simp
  have hpar : (((Pi.basisFun ℂ (Fin n)).complexToReal).parallelepiped : Set (Fin n → ℂ)) =
      Set.univ.pi fun _ : Fin n ↦ Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [Module.Basis.coe_parallelepiped, _root_.parallelepiped_basis_eq]; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_univ, true_imp_iff, Prod.forall, mem_preimage,
      mem_prod, Complex.measurableEquivRealProd_apply, Module.Basis.complexToReal_repr_apply,
      Pi.basisFun_repr, hrepr]
    exact ⟨fun h i ↦ ⟨by simpa using h i 0, by simpa using h i 1⟩,
      fun h i k ↦ by fin_cases k <;> [exact (h i).1; exact (h i).2]⟩
  rw [hpar, volume_pi, Measure.pi_pi]; refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num

private lemma orientation_map_fromTangentSpace_symm {n : ℕ} (z : Fin n → ℂ) :
    Orientation.map (Fin (2 * n)) (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toLinearEquiv
        (Orientation.reindex ℝ (Fin n → ℂ) (finCongr (by simp))
          (TauCeti.complexOrientation (Fin n → ℂ))) =
      Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) z) (finCongr (by simp))
        ((complexManifoldOrientation (Fin n → ℂ) (Fin n → ℂ)).orientationAt z) := by
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation]
  change Orientation.map (Fin (2 * n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) _ = _
  rw [Orientation.map_refl, Equiv.refl_apply]; rfl

private theorem integralTopForm_complex_param {N : Type*} [TopologicalSpace N]
    {n : ℕ} [NeZero n] [ChartedSpace (Fin n → ℂ) N] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ N]
    [CompactSpace N] (o : Manifold.Orientation 𝓘(ℝ, Fin n → ℂ) N (Fin (2 * n)))
    (ho_eq : o = (complexManifoldOrientation (Fin n → ℂ) N).reindex (finCongr (by simp)))
    (φ : SmoothForm 𝓘(ℝ, Fin n → ℂ) N ℝ (2 * n)) {Q : (Fin n → ℂ) → N}
    (hQ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Q)
    {D : Set (Fin n → ℂ)} (hD : MeasurableSet D) {Z : Set N}
    (hZ : IsNullSet 𝓘(ℝ, Fin n → ℂ) Z) (himage : Q '' D = Zᶜ) (hinj : InjOn Q D) :
    IntegrableOn (fun z ↦ φ.1 (Q z) (fun j ↦
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Q z (stdComplexBasis n j))) D volume ∧
      integralTopForm o φ.1 = ∫ z in D, φ.1 (Q z) (fun j ↦
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Q z (stdComplexBasis n j)) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩; obtain ⟨l, hl⟩ := o.exists_lift
  let B := stdComplexBasis n; let loc (z : Fin n → ℂ) := (hQ z).restrictScalars ℝ
  let e (z : Fin n → ℂ) : (Fin n → ℂ) ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) (Q z) :=
    (NormedSpace.fromTangentSpace z).symm.trans ((loc z).mfderivToContinuousLinearEquiv (by simp))
  have he_coe (z v : Fin n → ℂ) : e z v = mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Q z v :=
    DFunLike.congr_fun ((loc z).mfderivToContinuousLinearEquiv_coe (by simp)) v
  have hd : ∀ z ∈ D, HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Q z
      ((e z).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) := fun z _ ↦ by
    rw [show (e z).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap
        = mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Q z from
      ContinuousLinearMap.ext fun v ↦ he_coe z v]
    exact ((hQ.restrictScalars ℝ).contMDiff z).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have ho : ∀ z ∈ D, Orientation.map (Fin (2 * n)) (e z).toLinearEquiv B.orientation =
      l.orientationAt (Q z) := fun z _ ↦ by
    have hEor := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ Q z
      ((loc z).mfderivToContinuousLinearEquiv (by simp))
      ((loc z).mfderivToContinuousLinearEquiv_coe (by simp))).mp
        ((hQ z).isOrientationPreservingAt_complexManifoldOrientation ∞)
    rw [← Manifold.Orientation.orientationAt_mk l (Q z), hl, ho_eq,
      Manifold.Orientation.orientationAt_reindex, stdComplexBasis_orientation,
      show (e z).toLinearEquiv = ((NormedSpace.fromTangentSpace z).symm.toLinearEquiv).trans
        ((loc z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv from rfl,
      Orientation.map_trans, orientation_map_fromTangentSpace_symm z, Orientation.map_reindex, hEor]
  have hi : IntegrableTopForm φ.1 :=
    (φ.isSmoothForm.of_le bot_le).integrableTopForm (isClosed_tsupport _).isCompact B
  have hQc : ContinuousOn Q D := fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt
  obtain ⟨m, α, s, hsm, hsrc, hpieces, hcover, hform⟩ :=
    exists_chart_partition_integralTopForm l B
  let V : (Fin n → ℂ) → ℝ := fun z ↦ φ.1 (Q z) (fun i ↦ e z (B i))
  have hpiece (j : Fin m) : IntegrableOn V (D ∩ Q ⁻¹' s j) B.addHaar ∧
      (Orientation.signBasis l.modelOrientation B : ℝ) *
          (∫ y in (extChartAt 𝓘(ℝ, Fin n → ℂ) (α j)) '' s j,
            RoughForm.signedInChartAt φ.1 B (α j) (fun x ↦ l.signAt (α j) x) y ∂B.addHaar) =
        ∫ z in D ∩ Q ⁻¹' s j, V z ∂B.addHaar := by
    let S := D ∩ Q ⁻¹' s j
    let d (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := ((trivializationAt (Fin n → ℂ)
      (TangentSpace 𝓘(ℝ, Fin n → ℂ)) (α j)).continuousLinearMapAt ℝ (Q z)).comp
        (e z).toContinuousLinearMap
    have hd' {z : Fin n → ℂ} (hz : z ∈ S) :
        HasFDerivAt (extChartAt 𝓘(ℝ, Fin n → ℂ) (α j) ∘ Q) (d z) z :=
      (hd z hz.1).hasFDerivAt_extChartAt_comp (e := (e z).toContinuousLinearMap)
        (by simpa using hsrc j hz.2)
    have hS : MeasurableSet S := (hsm j).measurableSet_inter_preimage hQc hD (α j) (hsrc j)
    have hp := l.integrableOn_and_integral_chart_parameter_piece B φ.1 hi (α j) hS d
      (fun z hz ↦ (hd' hz).hasFDerivWithinAt) (fun x hx y hy he ↦
        hinj hx.1 hy.1 ((extChartAt 𝓘(ℝ, Fin n → ℂ) (α j)).injOn (hsrc j hx.2) (hsrc j hy.2) he))
      V fun z hz ↦ by
        rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ (hsrc j hz.2), ← (hd' hz).fderiv]
        linear_combination l.sign_mul_abs_det_mul_inChartAt_eq B φ.1 Q z (α j)
          (by simpa using hsrc j hz.2) (e z) (hd z hz.1) (ho z hz.1)
    have him_sdiff : B.addHaar ((extChartAt 𝓘(ℝ, Fin n → ℂ) (α j)) '' s j \
        (extChartAt 𝓘(ℝ, Fin n → ℂ) (α j) ∘ Q) '' S) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (hZ.chartwise (α j) B.addHaar)
      rcases hy with ⟨⟨x, hxs, rfl⟩, hnot⟩
      refine ⟨x, ⟨?_, hsrc j hxs⟩, rfl⟩
      by_contra hmem
      rw [← compl_compl Z, mem_compl_iff, not_not, ← himage] at hmem
      obtain ⟨z, hzD, rfl⟩ := hmem
      exact hnot ⟨z, ⟨hzD, hxs⟩, rfl⟩
    refine ⟨hp.1, ?_⟩
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := B.addHaar)
      ((hsm j).image_extChartAt (α j) (hsrc j)).nullMeasurableSet
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨Q z, hz.2, rfl⟩)
      ((measure_eq_zero_iff_ae_notMem.mp him_sdiff).mono fun _ hnot hmem ↦ absurd hmem hnot),
      hp.2]
  have hSD : (⋃ j, D ∩ Q ⁻¹' s j) = D := by
    simp only [← inter_iUnion, ← preimage_iUnion, hcover, preimage_univ, inter_univ]
  have hres : IntegrableOn V D B.addHaar ∧
      integralTopForm (Manifold.Orientation.mk l) φ.1 = ∫ z in D, V z ∂B.addHaar := by
    refine ⟨by rw [← hSD, integrableOn_finite_iUnion]; exact fun j ↦ (hpiece j).1, ?_⟩
    rw [hform φ.1 hi, Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ (hpiece j).2,
      ← integral_iUnion_fintype
        (fun j ↦ (hsm j).measurableSet_inter_preimage hQc hD (α j) (hsrc j))
        (fun j k hjk ↦ disjoint_left.mpr fun _ hz hz' ↦ disjoint_left.mp (hpieces hjk) hz.2 hz'.2)
        fun j ↦ (hpiece j).1, hSD]
  simpa only [V, B, he_coe, hl, stdComplexBasis_addHaar] using hres

private def hopfParam (z : Fin 3 → ℂ) : HopfThreefold :=
  hopfTrivMap (Fin.init z, ellipticProj (z 2))

private def hopfParamDomain : Set (Fin 3 → ℂ) :=
  {z : Fin 3 → ℂ | (z 2).re ∈ Set.Ioo 0 1 ∧ (z 2).im ∈ Set.Ioo 0 (2 * Real.pi)}

private lemma measurableSet_hopfParamDomain : MeasurableSet hopfParamDomain :=
  ((isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply 2))).inter
    (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 2)))).measurableSet

private lemma injOn_hopfParam_hopfParamDomain : InjOn hopfParam hopfParamDomain := by
  intro z hz z' hz' heq; have hpair := hopfTrivMap_injective heq
  have hinit : Fin.init z = Fin.init z' := congrArg Prod.fst hpair
  obtain ⟨l, hl⟩ := Quotient.exact (congrArg Prod.snd hpair)
  obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff l.1).mp l.2
  have hl' : (l : ℂ) + z' 2 = z 2 := hl
  have hre : (z 2).re - (z' 2).re = (m : ℝ) := by
    have h := congrArg Complex.re hl'; rw [hmn] at h; simp at h; linarith
  have him : (z 2).im - (z' 2).im = (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hl'; rw [hmn] at h; simp [mul_assoc] at h; linarith
  have hm0 : m = 0 := by
    have : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast (⟨by linarith [hz.1.1, hz'.1.2],
      by linarith [hz.1.2, hz'.1.1]⟩ : (-1 : ℝ) < m ∧ (m : ℝ) < 1)
    omega
  have hn0 : n = 0 := by
    have : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast (⟨by nlinarith [Real.two_pi_pos, hz.2.1,
      hz'.2.2], by nlinarith [Real.two_pi_pos, hz.2.2, hz'.2.1]⟩ : (-1 : ℝ) < n ∧ (n : ℝ) < 1)
    omega
  have hz2 : z 2 = z' 2 := Complex.ext (by rw [hm0] at hre; simp at hre; linarith)
    (by rw [hn0] at him; simp at him; linarith)
  ext k; fin_cases k <;> [exact congrFun hinit 0; exact congrFun hinit 1; exact hz2]

private def splitLastCLE : (Fin 3 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) × ℂ where
  toFun z := (Fin.init z, z 2); map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun p := Fin.snoc p.1 p.2
  left_inv z := by
    ext k; fin_cases k
    · rfl
    · rfl
    · exact Fin.snoc_last (z 2) (Fin.init z)
  right_inv p := Prod.ext (funext fun k ↦ by fin_cases k <;> simp [Fin.init, Fin.snoc])
    (by exact Fin.snoc_last (α := fun _ : Fin 3 ↦ ℂ) p.2 p.1)
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk (continuous_apply 2)
  continuous_invFun := continuous_pi fun k ↦ by
    fin_cases k <;> [exact (continuous_apply 0).comp continuous_fst;
      exact (continuous_apply 1).comp continuous_fst; exact continuous_snd]

private lemma isLocalDiffeomorph_hopfParam :
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ hopfParam :=
  have hq : IsLocalDiffeomorph 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, ℂ)) ∞
      (Prod.map (id : (Fin 2 → ℂ) → (Fin 2 → ℂ)) ellipticProj) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_ellipticProj
  fun z ↦ by
    rw [show hopfParam = (hopfTrivMap ∘ Prod.map (id : (Fin 2 → ℂ) → (Fin 2 → ℂ)) ellipticProj) ∘
        ⇑(splitLastCLE.toDiffeomorph (𝕜 := ℂ)) from
      funext fun u ↦ by
        dsimp only [hopfParam, Function.comp_apply, Prod.map_apply, id_eq, splitLastCLE]
        rfl]
    exact ((splitLastCLE.toDiffeomorph (𝕜 := ℂ)).isLocalDiffeomorph z).comp
      (hg := (hq (splitLastCLE z)).comp (hg := isLocalDiffeomorph_hopfTrivMap _))

private lemma isNullSet_compl_affineOpen_zero :
    IsNullSet 𝓘(ℝ, Fin 2 → ℂ) (Projectivization.affineOpen (K := ℂ) (0 : Fin 3))ᶜ := by
  let f (b : Bool) (t : ℂ) : ℙ ℂ (Fin 3 → ℂ) :=
    (affineChart (K := ℂ) (if b then 1 else 2)).symm (if b then ![0, t] else ![t, 0])
  have hf (b : Bool) : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (f b) := by
    cases b <;> exact ((contMDiff_affineChart_symm_real _ ∞).comp (contDiff_pi.mpr fun j ↦ by
      fin_cases j <;> first | exact contDiff_const | exact contDiff_id).contMDiff
      |>.mdifferentiable (by simp))
  have hsub : (Projectivization.affineOpen (K := ℂ) (0 : Fin 3))ᶜ ⊆
      Set.range (f true) ∪ Set.range (f false) := by
    intro y hy; induction y using Projectivization.ind with | h v hv =>
      have hv0 : v 0 = 0 :=
        by_contra fun hne ↦ hy ((Projectivization.mk_mem_affineOpen_iff 0 v hv).mpr hne)
      by_cases hv1 : v 1 ≠ 0
      · refine Or.inl ⟨v 2 / v 1, ?_⟩
        rw [show f true (v 2 / v 1) = (affineChart (K := ℂ) 1).symm ![0, v 2 / v 1] from rfl,
          affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
        exact ⟨(v 1)⁻¹, by ext k; fin_cases k <;>
          simp [Fin.insertNth, Fin.succAboveCases, hv0, inv_mul_cancel₀ hv1, div_eq_inv_mul]⟩
      · push Not at hv1
        have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (funext fun k ↦ by fin_cases k <;> simp [hv0, hv1, h2])
        refine Or.inr ⟨v 1 / v 2, ?_⟩
        rw [show f false (v 1 / v 2) = (affineChart (K := ℂ) 2).symm ![v 1 / v 2, 0] from rfl,
          affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
        exact ⟨(v 2)⁻¹, by ext k; fin_cases k <;>
          simp [Fin.insertNth, Fin.succAboveCases, hv0, hv1, inv_mul_cancel₀ hv2]⟩
  exact (((hf true).isNullSet_range_of_finrank_lt_finrank (by simp [finrank_real_of_complex])).union
    ((hf false).isNullSet_range_of_finrank_lt_finrank
      (by simp [finrank_real_of_complex]))).mono hsub

private lemma mdiff_hopfProj_exp {f : ℂ × ℂ → Fin 3 → ℂ} (hcd : ContDiff ℝ ∞ f)
    (hne : ∀ p, f p ≠ 0) :
    MDifferentiable 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun p ↦ hopfProjMap ⟨f p, hne p⟩) :=
  fun p ↦ ((contMDiff_hopfProjMap_real _).comp p (contMDiffAt_to_punctured_mi
    (Continuous.continuousAt (hcd.continuous.subtype_mk _))
    hcd.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)

private lemma isNullSet_compl_hopfParam_image :
    IsNullSet 𝓘(ℝ, Fin 3 → ℂ) (hopfParam '' hopfParamDomain)ᶜ := by
  let g (b : Bool) : ℂ × ℂ → HopfThreefold := fun p ↦ hopfProjMap ⟨Complex.exp p.2 •
    (if b then ![0, 1, p.1] else ![0, p.1, 1]), smul_ne_zero (Complex.exp_ne_zero p.2) (by
      cases b
      · exact fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 2)
      · exact fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 1))⟩
  let h (c : ℂ) : (Fin 2 → ℂ) × ℝ → HopfThreefold :=
    fun p ↦ hopfTrivMap (p.1, ellipticProj ((p.2 : ℂ) * c))
  have hg (b : Bool) : MDifferentiable 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin 3 → ℂ) (g b) := by
    have hexpR : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ Complex.exp p.2 := ((Complex.contDiff_exp
      (n := ∞)).comp (contDiff_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))).restrict_scalars ℝ
    cases b <;> exact mdiff_hopfProj_exp (hexpR.smul (contDiff_pi.mpr fun k ↦ by
      fin_cases k <;> first | exact contDiff_const | exact contDiff_fst)) _
  have htrivR : ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℂ) ∞ hopfTrivMap := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      isLocalDiffeomorph_hopfTrivMap.contMDiff.restrictScalars ℝ
  have helR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ellipticProj := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      isLocalDiffeomorph_ellipticProj.contMDiff.restrictScalars ℝ
  have hh (c : ℂ) : MDifferentiable 𝓘(ℝ, (Fin 2 → ℂ) × ℝ) 𝓘(ℝ, Fin 3 → ℂ) (h c) :=
    (htrivR.comp ((contDiff_fst (𝕜 := ℝ) (E := Fin 2 → ℂ) (F := ℝ)).contMDiff.prodMk
      (helR.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ)
        (E := Fin 2 → ℂ) (F := ℝ))).mul contDiff_const).contMDiff))).mdifferentiable (by simp)
  have hsub : (hopfParam '' hopfParamDomain)ᶜ ⊆
      Set.range (g true) ∪ Set.range (g false) ∪ Set.range (h 1) ∪ Set.range (h Complex.I) := by
    intro p hp
    by_cases hpU : p ∈ hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3)
    · rw [← range_hopfTrivMap] at hpU; obtain ⟨⟨ξ, w⟩, rfl⟩ := hpU
      obtain ⟨x, rfl⟩ := Quotient.exists_rep w
      let a := x.re - ⌊x.re⌋; let s := x.im / (2 * Real.pi) - ⌊x.im / (2 * Real.pi)⌋
      let w₀ : ℂ := (a : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I
      have ha : a ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hs : s ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hlat : x - w₀ ∈ ellipticLattice := by
        rw [mem_ellipticLattice_iff]; have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        refine ⟨⌊x.re⌋, ⌊x.im / (2 * Real.pi)⌋, Complex.ext (by simp [a, w₀]) ?_⟩
        simp only [w₀, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.mul_re, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
          Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one, Complex.intCast_im,
          Complex.intCast_re, s]; field_simp; ring
      have hel_eq : ellipticProj x = ellipticProj w₀ :=
        Quotient.sound ⟨⟨_, hlat⟩, by change (x - w₀) + w₀ = x; ring⟩
      change hopfTrivMap (ξ, ellipticProj x) ∈ _; rw [hel_eq]
      by_cases ha0 : a = 0
      · exact Or.inr ⟨(ξ, 2 * Real.pi * s), by simp [h, w₀, ha0]⟩
      · by_cases hs0 : s = 0
        · exact Or.inl (Or.inr ⟨(ξ, a), by simp [h, w₀, hs0]⟩)
        · let z := Fin.snoc (α := fun _ ↦ ℂ) ξ w₀
          have hz2 : z 2 = w₀ := Fin.snoc_last _ _
          exact absurd ⟨z, ⟨⟨by simpa [hz2, w₀] using lt_of_le_of_ne ha.1 (Ne.symm ha0),
              by simpa [hz2, w₀] using ha.2⟩,
            ⟨by simpa [hz2, w₀] using mul_pos Real.two_pi_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)),
              by simpa [hz2, w₀] using by nlinarith [Real.two_pi_pos, hs.2]⟩⟩,
            by rw [hopfParam, Fin.init_snoc, hz2, ← hel_eq]⟩ hp
    · obtain ⟨v, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_mi p
      have hv0 : v.1 0 = 0 :=
        by_contra fun hne ↦ hpU (by simpa [Projectivization.mk_mem_affineOpen_iff] using hne)
      by_cases hv1 : v.1 1 ≠ 0
      · left; left; left; refine ⟨(v.1 2 / v.1 1, Complex.log (v.1 1)), ?_⟩
        simp only [g]; congr 1; ext k; fin_cases k <;>
          simp [hv0, Complex.exp_log hv1, mul_div_cancel₀ _ hv1]
      · push Not at hv1
        have hv2 : v.1 2 ≠ 0 :=
          fun h2 ↦ v.2 (funext fun k ↦ by fin_cases k <;> simp [hv0, hv1, h2])
        left; left; right; refine ⟨(v.1 1 / v.1 2, Complex.log (v.1 2)), ?_⟩
        simp only [g]; congr 1; ext k; fin_cases k <;> simp [hv0, hv1, Complex.exp_log hv2]
  have hd1 : Module.finrank ℝ (ℂ × ℂ) < Module.finrank ℝ (Fin 3 → ℂ) := by
    simp [finrank_real_of_complex]
  have hd2 : Module.finrank ℝ ((Fin 2 → ℂ) × ℝ) < Module.finrank ℝ (Fin 3 → ℂ) := by
    simp [finrank_real_of_complex]
  exact (((((hg true).isNullSet_range_of_finrank_lt_finrank hd1).union
    ((hg false).isNullSet_range_of_finrank_lt_finrank hd1)).union
    ((hh 1).isNullSet_range_of_finrank_lt_finrank hd2)).union
    ((hh Complex.I).isNullSet_range_of_finrank_lt_finrank hd2)).mono hsub

private lemma hopfProjPlane_mfderiv_hopfParam (z : Fin 3 → ℂ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) hopfProjPlane (hopfParam z)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z v) =
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm (Fin.init z)
        ((NormedSpace.fromTangentSpace (Fin.init z)).symm
          (Fin.init (NormedSpace.fromTangentSpace z v))) := by
  let initCLM : (Fin 3 → ℂ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j.castSucc
  have hcomp : hopfProjPlane ∘ hopfParam = (affineChart (K := ℂ) 0).symm ∘ initCLM :=
    funext fun z' ↦ hopfProjPlane_hopfTrivMap (Fin.init z') (ellipticProj (z' 2))
  have hm1 := mfderiv_comp z ((contMDiff_hopfProjPlane_real (hopfParam z)).mdifferentiableAt
    (by simp)) (((isLocalDiffeomorph_hopfParam.restrictScalars ℝ).contMDiff z).mdifferentiableAt
      (by simp))
  have hm2 := mfderiv_comp z (((contMDiff_affineChart_symm_real 0 ∞)
      (initCLM z)).mdifferentiableAt (by simp))
    initCLM.hasFDerivAt.differentiableAt.mdifferentiableAt
  have heq := congrArg (fun f ↦ mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) f z v) hcomp
  rwa [hm1, hm2, ContinuousLinearMap.comp_apply, initCLM.hasFDerivAt.hasMFDerivAt.mfderiv] at heq

private lemma hopfProjPlane_mfderiv_hopfParam_init (z : Fin 3 → ℂ) (k : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) hopfProjPlane (hopfParam z)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z
          (stdComplexBasis 3 (Fin.castAdd 2 k))) =
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm (Fin.init z)
        (stdComplexBasis 2 k) := by
  refine (hopfProjPlane_mfderiv_hopfParam z _).trans ?_
  have heq : Fin.init (stdComplexBasis 3 (Fin.castAdd 2 k)) = stdComplexBasis 2 k := by
    have he (a : Fin 2) : Fin.init (stdComplexBasis 3 ⟨2 * a.castSucc.val, by omega⟩) =
        stdComplexBasis 2 ⟨2 * a.val, by omega⟩ := by
      rw [stdComplexBasis_even, stdComplexBasis_even]; fin_cases a <;> ext j <;> fin_cases j <;> rfl
    have ho (a : Fin 2) : Fin.init (stdComplexBasis 3 ⟨2 * a.castSucc.val + 1, by omega⟩) =
        stdComplexBasis 2 ⟨2 * a.val + 1, by omega⟩ := by
      rw [stdComplexBasis_odd, stdComplexBasis_odd]; fin_cases a <;> ext j <;> fin_cases j <;> rfl
    fin_cases k <;> [exact he 0; exact ho 0; exact he 1; exact ho 1]
  change mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm (Fin.init z)
    ((NormedSpace.fromTangentSpace (Fin.init z)).symm
      (Fin.init (stdComplexBasis 3 (Fin.castAdd 2 k)))) = _
  rw [NormedSpace.fromTangentSpace_symm_apply]; exact congrArg _ heq

private lemma hopfProjPlane_mfderiv_hopfParam_last (z : Fin 3 → ℂ) (i : Fin 2) :
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) hopfProjPlane (hopfParam z)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z
          (stdComplexBasis 3 (Fin.natAdd 4 i))) = 0 := by
  refine (hopfProjPlane_mfderiv_hopfParam z _).trans ?_
  have hinit0 : Fin.init (stdComplexBasis 3 (Fin.natAdd 4 i)) = 0 := by
    have h0 : Fin.init (stdComplexBasis 3 ⟨2 * (2 : Fin 3).val, by omega⟩) = 0 := by
      rw [stdComplexBasis_even]; ext j; fin_cases j <;> rfl
    have h1 : Fin.init (stdComplexBasis 3 ⟨2 * (2 : Fin 3).val + 1, by omega⟩) = 0 := by
      rw [stdComplexBasis_odd]; ext j; fin_cases j <;> rfl
    fin_cases i <;> [exact h0; exact h1]
  change mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm (Fin.init z)
    ((NormedSpace.fromTangentSpace (Fin.init z)).symm
      (Fin.init (stdComplexBasis 3 (Fin.natAdd 4 i)))) = 0
  rw [hinit0, map_zero, map_zero]

private lemma pairedWedge_block_two_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (σ₁ : E [⋀^Fin 2]→L[ℝ] ℝ) (σ₂ : E [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 6 → E)
    (h4 : σ₂.curryLeftTopological (v 4) = 0) (h5 : σ₂.curryLeftTopological (v 5) = 0) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ σ₁ σ₂ v =
      σ₁ ![v 4, v 5] * σ₂ (fun j : Fin 4 ↦ v (j.castAdd 2)) := by
  let μ := ContinuousLinearMap.mul ℝ ℝ
  let P := ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ σ₁ σ₂
  let vb : Fin 4 → E := fun j ↦ v (j.castAdd 2); let vf : Fin 2 → E := ![v 4, v 5]
  have hv_eq : P v = P (Matrix.vecCons (v 4) (Matrix.vecCons (v 5) vb)) := by
    have hL : Fin.append (Fin.append ![] vf) (Fin.append vb ![]) ∘ Fin.cast (by omega) =
        Matrix.vecCons (v 4) (Matrix.vecCons (v 5) vb) := by ext i; fin_cases i <;> rfl
    have hR : Fin.append (Fin.append ![] vb) (Fin.append vf ![]) = v := by
      ext i; fin_cases i <;> rfl
    change P.toAlternatingMap v =
      P.toAlternatingMap (Matrix.vecCons (v 4) (Matrix.vecCons (v 5) vb))
    rw [← hL, ← hR, AlternatingMap.map_append_append_comm P.toAlternatingMap ![] vb vf ![],
      show ((-1 : ℤˣ) ^ (4 * 2) : ℤˣ) = 1 by decide, one_smul]
  have hcast5 : Matrix.vecCons (v 5) vb ∘ Fin.cast (by omega) = Matrix.vecCons (v 5) vb := by
    ext i; fin_cases i <;> rfl
  change P v = _
  rw [hv_eq, ← ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    ContinuousAlternatingMap.curryLeftTopological_pairedWedge, h4,
    ContinuousAlternatingMap.pairedWedge_zero_right, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, smul_zero, add_zero, hcast5,
    ← ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    ContinuousAlternatingMap.curryLeftTopological_pairedWedge, h5,
    ContinuousAlternatingMap.pairedWedge_zero_right, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, smul_zero, add_zero, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [μ, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.curryLeftTopological_apply_apply]
  congr 1; congr 1; ext i; fin_cases i <;> rfl

private lemma wedge_dV_dcV_α_sq_hopfParam
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) (z : Fin 3 → ℂ) :
    (SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V))
          (realHalfDC (Fin 3 → ℂ) V)) (SmoothForm.wedge α α)).1 (hopfParam z)
        (fun j ↦ mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z (stdComplexBasis 3 j)) =
      2 * ‖hopfVertDel V (hopfParam z)‖ ^ 2 *
        ((fubiniStudyKahlerForm 2).wedgePow 2).1 ((affineChart (K := ℂ) 0).symm (Fin.init z))
          (fun k ↦ mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm
            (Fin.init z) (stdComplexBasis 2 k)) := by
  let σ₁ := SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V))
    (realHalfDC (Fin 3 → ℂ) V)
  let σ₂ := SmoothForm.wedge α α; let p := hopfParam z; let e₂ : Fin 3 → ℂ := Pi.single 2 1
  let v : Fin 6 → TangentSpace 𝓘(ℝ, Fin 3 → ℂ) p :=
    fun j ↦ mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z (stdComplexBasis 3 j)
  have hp_proj : hopfProjPlane p = (affineChart (K := ℂ) 0).symm (Fin.init z) :=
    hopfProjPlane_hopfTrivMap (Fin.init z) (ellipticProj (z 2))
  have hσ₂_eq : σ₂ = SmoothForm.mpullback hopfProjPlane contMDiff_hopfProjPlane_real
      ((fubiniStudyKahlerForm 2).wedgePow 2) := by
    dsimp only [σ₂]; rw [α_def, SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm,
      SmoothForm.mpullback_wedge]
  have hkill (i : Fin 2) : (σ₂.1 p).curryLeftTopological (v (Fin.natAdd 4 i)) = 0 := by
    ext w; rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, hσ₂_eq, SmoothForm.coe_mpullback,
      TauCeti.mpullback_apply, hp_proj]
    exact ((fubiniStudyKahlerForm 2).wedgePow 2).1 _ |>.map_coord_zero 0
      (hopfProjPlane_mfderiv_hopfParam_last z i)
  have hmf (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun ζ ↦ hopfFiberAction ζ p) 0 w =
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z (w • e₂) := by
    let φ : ℂ → Fin 3 → ℂ := fun ζ ↦ z + ζ • e₂
    have hlin : HasFDerivAt φ
        ((ContinuousLinearMap.id ℂ ℂ).smulRight e₂ |>.restrictScalars ℝ) 0 := by
      simpa [φ] using (hasFDerivAt_const z (0 : ℂ)).add
        (((ContinuousLinearMap.id ℂ ℂ).smulRight e₂).restrictScalars ℝ |>.hasFDerivAt (x := 0))
    have hcomp : (fun ζ ↦ hopfFiberAction ζ p) = hopfParam ∘ φ := funext fun ζ ↦ by
      have hi : Fin.init (φ ζ) = Fin.init z := by ext j; fin_cases j <;> simp [φ, Fin.init, e₂]
      have h2 : φ ζ 2 = ζ + z 2 := by simp [φ, e₂, add_comm]
      rw [Function.comp_apply, hopfParam, hi, h2,
        show p = hopfTrivMap (Fin.init z, ellipticProj (z 2)) from rfl,
        hopfFiberAction_hopfTrivMap]
    have h_u : ∀ u, u = z → (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam u
        ((NormedSpace.fromTangentSpace u).symm (w • e₂)) : Fin 3 → ℂ) =
        mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z (w • e₂) := fun _ hu ↦ by subst hu; rfl
    rw [hcomp, mfderiv_comp 0 (((isLocalDiffeomorph_hopfParam.restrictScalars ℝ).contMDiff
      (φ 0)).mdifferentiableAt (by simp)) hlin.differentiableAt.mdifferentiableAt]
    simp only [hlin.hasMFDerivAt.mfderiv]
    exact h_u (φ 0) (by simp [φ])
  have hmf_1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun ζ ↦ hopfFiberAction ζ p) 0 (1 : ℂ) = v 4 := by
    rw [hmf (1 : ℂ), one_smul]; exact congrArg _ (stdComplexBasis_even (2 : Fin 3)).symm
  have hmf_I :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun ζ ↦ hopfFiberAction ζ p) 0 Complex.I = v 5 := by
    rw [hmf Complex.I, show Complex.I • e₂ = Pi.single (2 : Fin 3) Complex.I from by
      ext j; by_cases hj : j = 2 <;> simp [e₂, hj]]
    exact congrArg _ (stdComplexBasis_odd (2 : Fin 3)).symm
  have hJ4 : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold p (v 4) =
      v 5 := by
    have hcomm := (isPseudoholomorphic_iff.mp (isPseudoholomorphic_ofComplexManifold_iff.mpr
      (isLocalDiffeomorph_hopfParam.contMDiff.mdifferentiable (by simp))) z).mfderiv_apply_commute
        (stdComplexBasis 3 4)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hcomm
    have hI4 : Complex.I • stdComplexBasis 3 4 = stdComplexBasis 3 5 := by
      rw [show stdComplexBasis 3 4 = Pi.single (2 : Fin 3) (1 : ℂ) from stdComplexBasis_even 2,
        show stdComplexBasis 3 5 = Pi.single (2 : Fin 3) Complex.I from stdComplexBasis_odd 2]
      ext j; by_cases hj : j = 2 <;> simp [hj]
    exact hcomm.symm.trans (congrArg _ hI4)
  have hJ5 : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold p (v 5) =
      -v 4 := by rw [← hJ4, SmoothAlmostComplexStructure.apply_apply]
  have hVdir (w : ℂ) : mvfderiv 𝓘(ℝ, Fin 3 → ℂ) V p
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun ζ ↦ hopfFiberAction ζ p) 0 w) =
      fderiv ℝ (fun ζ : ℂ ↦ V (hopfFiberAction ζ p)) 0 w := by
    have hw := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, ℂ)) 0
      (V.contMDiff.mdifferentiableAt (by simp)) ((contMDiff_hopfFiberAction_real.comp
        (contMDiff_id.prodMk (contMDiff_const (c := p)))).mdifferentiableAt (by simp))) w
    change _ = mvfderiv 𝓘(ℝ, Fin 3 → ℂ) V (hopfFiberAction 0 p) _ at hw
    rw [hopfFiberAction_zero p, mfderiv_eq_fderiv] at hw; exact hw.symm
  have hσ₁_eval : σ₁.1 p ![v 4, v 5] = 2 * ‖hopfVertDel V p‖ ^ 2 := by
    dsimp only [σ₁]
    rw [SmoothForm.wedge_apply_one_one, mextDerivₗ_zero_apply, mextDerivₗ_zero_apply,
      SmoothForm.ofFunction_apply_zero, realHalfDC_apply, realHalfDC_apply, hJ4, hJ5, map_neg,
      ← hmf_1, ← hmf_I, hVdir 1, hVdir Complex.I, hopfVertDel_def, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.normSq_ofNat, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num; ring
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    pairedWedge_block_two_four (σ₁.1 p) (σ₂.1 p) v (hkill 0) (hkill 1), hσ₁_eval,
    hσ₂_eq, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, hp_proj]
  congr 1; congr 1; funext j; exact hopfProjPlane_mfderiv_hopfParam_init z j

/-! ### 2. Fubini Integration, `\cref{lem:mass}`, and Base Ball Lower Bound -/

/-- The affine-chart Fubini–Study volume density `ω_FS²` evaluated on the standard oriented real
basis `(e₀, i e₀, e₁, i e₁)` of `Fin 2 → ℂ`. -/
@[irreducible]
def fsAffineDensity (ξ : Fin 2 → ℂ) : ℝ :=
  ((fubiniStudyKahlerForm 2).wedgePow 2).1 ((affineChart (K := ℂ) 0).symm ξ)
    (fun k ↦ mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm ξ
      (((Pi.basisFun ℂ (Fin 2)).complexToReal.reindex (complexRealIndexEquiv 2)) k))

/-- Definitional formula for `fsAffineDensity`. -/
theorem fsAffineDensity_def (ξ : Fin 2 → ℂ) :
    fsAffineDensity ξ = ((fubiniStudyKahlerForm 2).wedgePow 2).1
      ((affineChart (K := ℂ) 0).symm ξ)
      (fun k ↦ mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm ξ
        (((Pi.basisFun ℂ (Fin 2)).complexToReal.reindex (complexRealIndexEquiv 2)) k)) := by
  rw [fsAffineDensity]

/-- Strict positivity of `fsAffineDensity` everywhere on `Fin 2 → ℂ`. -/
theorem fsAffineDensity_pos (ξ : Fin 2 → ℂ) : 0 < fsAffineDensity ξ := by
  let Ψ : (Fin 2 → ℂ) → ℙ ℂ (Fin 3 → ℂ) := (affineChart (K := ℂ) 0).symm
  have hloc := (isLocalDiffeomorph_affineChart_symm (d := 2) 0).restrictScalars ℝ ξ
  let e : (Fin 2 → ℂ) ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (Ψ ξ) :=
    (NormedSpace.fromTangentSpace ξ).symm.trans (hloc.mfderivToContinuousLinearEquiv (by simp))
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (Ψ ξ)) :=
    (stdComplexBasis 2).map e.toLinearEquiv
  have hEor := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ Ψ ξ
    (hloc.mfderivToContinuousLinearEquiv (by simp))
    (hloc.mfderivToContinuousLinearEquiv_coe (by simp))).mp
      (((isLocalDiffeomorph_affineChart_symm (d := 2) 0) ξ)
        |>.isOrientationPreservingAt_complexManifoldOrientation ∞)
  have hfinR : Module.finrank ℝ (Fin 2 → ℂ) = 2 * 2 := (_root_.finrank_real_of_complex
    (Fin 2 → ℂ)).trans (congrArg (2 * ·) (Module.finrank_fin_fun ℂ))
  have hb_or : b.orientation = ((isKahler_fubiniStudyKahlerForm
      2).isNondegenerate.volumeOrientation hfinR).orientationAt (Ψ ξ) := by
    rw [(isKahler_fubiniStudyKahlerForm 2).tames.volumeOrientation_eq_complexManifoldOrientation
        (Module.finrank_fin_fun ℂ), Manifold.Orientation.orientationAt_reindex]
    change Orientation.map (Fin 4) e.toLinearEquiv (stdComplexBasis 2).orientation = _
    rw [stdComplexBasis_orientation,
      show e.toLinearEquiv = ((NormedSpace.fromTangentSpace ξ).symm.toLinearEquiv).trans
        (hloc.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv from rfl,
      Orientation.map_trans, orientation_map_fromTangentSpace_symm ξ, Orientation.map_reindex, hEor]
  have hpos := ((isKahler_fubiniStudyKahlerForm 2).isNondegenerate
    |>.orientation_eq_orientationAt_volumeOrientation_iff hfinR b).mp hb_or
  have hwp : ((fubiniStudyKahlerForm 2).wedgePow 2).1 (Ψ ξ) b =
      (2 : ℝ) * ((fubiniStudyKahlerForm 2).volumeForm 2).1 (Ψ ξ) b := by
    rw [SmoothTwoForm.volumeForm_apply, SmoothForm.wedgePow_apply]; norm_num; ring
  have he (v : Fin 2 → ℂ) : e v = mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) Ψ ξ v :=
    DFunLike.congr_fun (hloc.mfderivToContinuousLinearEquiv_coe (by simp)) _
  have hb_eq : ⇑b = fun k ↦ mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) Ψ ξ (stdComplexBasis 2 k) :=
    funext fun k ↦ by simp [b, he]
  rw [fsAffineDensity_def, show (((Pi.basisFun ℂ (Fin 2)).complexToReal.reindex
    (complexRealIndexEquiv 2)) : Fin 4 → Fin 2 → ℂ) = stdComplexBasis 2 from rfl, ← hb_eq, hwp]
  exact mul_pos two_pos hpos

/-- Continuity of `fsAffineDensity` on `Fin 2 → ℂ`. -/
theorem continuous_fsAffineDensity : Continuous fsAffineDensity := by
  let pb : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 4 := SmoothForm.mpullback
    (affineChart (K := ℂ) 0).symm (contMDiff_affineChart_symm_real 0 ∞)
    ((fubiniStudyKahlerForm 2).wedgePow 2)
  rw [show fsAffineDensity = fun ξ ↦ pb.1 ξ (stdComplexBasis 2) from funext fun ξ ↦ by
    rw [fsAffineDensity_def, SmoothForm.coe_mpullback]
    exact (TauCeti.mpullback_apply (affineChart (K := ℂ) 0).symm _ ξ (stdComplexBasis 2)).symm]
  exact (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℂ) ℝ (stdComplexBasis 2)).continuous.comp
    (isSmoothForm_modelSpace_iff.mp pb.isSmoothForm).continuous

private lemma integralTopForm_hopfFiberEnergy_fs
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    Integrable (fun ξ : Fin 2 → ℂ ↦
        hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ) volume ∧
      integralTopForm projectiveOrientation (SmoothForm.funSMulₗ (hopfFiberEnergySmooth V)
          ((fubiniStudyKahlerForm 2).wedgePow 2)).1 =
        ∫ ξ : Fin 2 → ℂ,
          hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ := by
  let φ₂ : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)) ℝ 4 :=
    SmoothForm.funSMulₗ (hopfFiberEnergySmooth V) ((fubiniStudyKahlerForm 2).wedgePow 2)
  have himΨ : (affineChart (K := ℂ) (0 : Fin 3)).symm '' Set.univ =
      (Projectivization.affineOpen (K := ℂ) (0 : Fin 3))ᶜᶜ := by
    rw [compl_compl, Set.image_univ]; ext y; refine ⟨by rintro ⟨ξ, rfl⟩; simp
      [affineChart_symm_apply, Projectivization.mk_mem_affineOpen_iff],
      fun hy ↦ ⟨affineChart 0 y, (affineChart (K := ℂ) 0).left_inv (by simpa using hy)⟩⟩
  have hp := integralTopForm_complex_param (n := 2) projectiveOrientation
    (by rw [projectiveOrientation_def, fubiniStudyOrientation_def]) φ₂
    (isLocalDiffeomorph_affineChart_symm 0) MeasurableSet.univ isNullSet_compl_affineOpen_zero
    himΨ fun x _ y _ h ↦ by
      have h' := congrArg (affineChart (K := ℂ) 0) h
      rwa [(affineChart (K := ℂ) 0).right_inv (by simp),
        (affineChart (K := ℂ) 0).right_inv (by simp)] at h'
  rw [show (fun ξ : Fin 2 → ℂ ↦ φ₂.1 ((affineChart (K := ℂ) 0).symm ξ) (fun k ↦ mfderiv
      𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm ξ (stdComplexBasis 2 k))) =
      fun ξ ↦ hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ from
    funext fun ξ ↦ by simp only [φ₂, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, hopfFiberEnergySmooth_apply, fsAffineDensity_def]; rfl] at hp
  rw [integrableOn_univ, setIntegral_univ] at hp; exact hp

private lemma integral_fiber_box (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯)
    (ξ : Fin 2 → ℂ) :
    (∫ w in {w : ℂ | w.re ∈ Set.Ioo 0 1 ∧ w.im ∈ Set.Ioo 0 (2 * Real.pi)},
        ‖hopfVertDel V (hopfTrivMap (ξ, ellipticProj w))‖ ^ 2) =
      2 * Real.pi * hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) := by
  let f_w : ℂ → ℝ := fun w ↦ ‖hopfVertDel V (hopfTrivMap (ξ, ellipticProj w))‖ ^ 2
  let g_ab : ℝ × ℝ → ℝ := fun ab ↦ f_w ((ab.1 : ℂ) + (ab.2 : ℂ) * Complex.I)
  have hℂ_to_R2 : (∫ w in {w : ℂ | w.re ∈ Set.Ioo 0 1 ∧ w.im ∈ Set.Ioo 0 (2 * Real.pi)}, f_w w) =
      ∫ ab in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi), g_ab ab := by
    have hpre := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding g_ab
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))
    rwa [show (fun w : ℂ ↦ g_ab (Complex.measurableEquivRealProd w)) = f_w from
      funext fun w ↦ by simp [g_ab, Complex.re_add_im]] at hpre
  have hf_cont : Continuous g_ab := by
    let p₀ := hopfTrivMap (ξ, ellipticProj 0)
    rw [show g_ab = (fun ζ : ℂ ↦ ‖hopfVertDel V (hopfFiberAction ζ p₀)‖ ^ 2) ∘
        fun ab : ℝ × ℝ ↦ (ab.1 : ℂ) + (ab.2 : ℂ) * Complex.I from
      funext fun ab ↦ by simp [g_ab, f_w, p₀]]
    exact (continuous_hopfVertDel_orbit V p₀).comp ((Complex.continuous_ofReal.comp
      continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hint_prod : (∫ ab in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi), g_ab ab) =
      ∫ a in Set.Ioo (0 : ℝ) 1, ∫ b in Set.Ioo (0 : ℝ) (2 * Real.pi), g_ab (a, b) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod _
      ((hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hscale (a : ℝ) : (∫ b in Set.Ioo (0 : ℝ) (2 * Real.pi), g_ab (a, b)) = (2 * Real.pi) *
      ∫ s in Set.Ico (0 : ℝ) 1, f_w ((a : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le
      Real.two_pi_pos.le, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hch := intervalIntegral.integral_comp_mul_left (fun b ↦ g_ab (a, b))
      (a := (0 : ℝ)) (b := 1) Real.two_pi_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul, g_ab] at hch
    rw [hch, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hfib_prod : (∫ a in Set.Ioo (0 : ℝ) 1, ∫ s in Set.Ico (0 : ℝ) 1,
        f_w ((a : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) =
      fiberIntegral fun w ↦ ‖fiberDel (fun u ↦ V (hopfTrivMap (ξ, u))) w‖ ^ 2 := by
    let g_as : ℝ × ℝ → ℝ := fun as ↦ g_ab (as.1, 2 * Real.pi * as.2)
    have hint_as : IntegrableOn g_as (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
        ((volume : Measure ℝ).prod volume) :=
      ((hf_cont.comp (continuous_fst.prodMk (continuous_const.mul
        continuous_snd))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
    have hsp := MeasureTheory.setIntegral_prod g_as hint_as
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico, ← hsp, fiberIntegral_def]
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun as _ ↦ by
      simp only [g_as, g_ab, f_w, hopfVertDel_hopfTrivMap]
  rw [hℂ_to_R2, hint_prod]; simp_rw [hscale, integral_const_mul, hfib_prod,
    ← hopfFiberEnergy_affineChart_symm]

/-- **The mass identity (`\cref{lem:mass}`, `\eqref{eq:mass-identity}`):**
for every smooth function `V : C^∞(X, ℝ)`,
`∫_X (ω₀ + dd^c V)^3 = ∫_X ω₀^3 + 12π ∫_{ℙ²} (∫_{π⁻¹(y)} |V_w|^2 dA_E) ω_FS^2(y)`. -/
theorem mass_identity (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm hopfOrientation ((ω₀.perturbedForm V).wedgePow 3).1 =
      integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
        12 * Real.pi * integralTopForm projectiveOrientation
          (SmoothForm.funSMulₗ (hopfFiberEnergySmooth V)
            ((fubiniStudyKahlerForm 2).wedgePow 2)).1 := by
  let φ₁ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ 6 := SmoothForm.wedge
    (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction V))
      (realHalfDC (Fin 3 → ℂ) V)) (SmoothForm.wedge α α)
  have hp₁ := integralTopForm_complex_param (n := 3) hopfOrientation hopfOrientation_def φ₁
    isLocalDiffeomorph_hopfParam measurableSet_hopfParamDomain isNullSet_compl_hopfParam_image
    (by simp) injOn_hopfParam_hopfParamDomain
  rw [show (fun z : Fin 3 → ℂ ↦ φ₁.1 (hopfParam z) (fun j ↦
        mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) hopfParam z (stdComplexBasis 3 j))) =
      fun z ↦ 2 * ‖hopfVertDel V (hopfParam z)‖ ^ 2 * fsAffineDensity (Fin.init z) from
    funext fun z ↦ (wedge_dV_dcV_α_sq_hopfParam V z).trans
      (congrArg (2 * ‖hopfVertDel V (hopfParam z)‖ ^ 2 * ·) (fsAffineDensity_def _).symm)] at hp₁
  have hint_split : (∫ z in hopfParamDomain,
        2 * ‖hopfVertDel V (hopfParam z)‖ ^ 2 * fsAffineDensity (Fin.init z)) =
      4 * Real.pi * ∫ ξ : Fin 2 → ℂ,
        hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ := by
    let e_pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) 2
    have hmp_pi := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) 2
    let S_ℂ : Set ℂ := {w : ℂ | w.re ∈ Set.Ioo 0 1 ∧ w.im ∈ Set.Ioo 0 (2 * Real.pi)}
    have hS_ℂ : MeasurableSet S_ℂ := (measurableSet_Ioo.preimage Complex.continuous_re.measurable
      ).inter (measurableSet_Ioo.preimage Complex.continuous_im.measurable)
    let G : ℂ × (Fin 2 → ℂ) → ℝ := fun p ↦ S_ℂ.indicator (fun w ↦
      2 * ‖hopfVertDel V (hopfTrivMap (p.2, ellipticProj w))‖ ^ 2 * fsAffineDensity p.2) p.1
    have hG_comp : hopfParamDomain.indicator (fun z ↦ 2 * ‖hopfVertDel V (hopfParam z)‖ ^ 2 *
          fsAffineDensity (Fin.init z)) = G ∘ e_pi := by
      ext z; dsimp only [Function.comp_apply, G]
      rw [show e_pi z = (z 2, Fin.init z) from Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)]
      by_cases hz : z ∈ hopfParamDomain
      · rw [Set.indicator_of_mem hz,
          Set.indicator_of_mem (by simpa [hopfParamDomain, S_ℂ] using hz)]
        rfl
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (by simpa [hopfParamDomain, S_ℂ] using hz)]
    have hint_G : Integrable G ((volume : Measure ℂ).prod (volume : Measure (Fin 2 → ℂ))) :=
      (hmp_pi.integrable_comp_emb e_pi.measurableEmbedding).mp
        (by rw [← hG_comp, integrable_indicator_iff measurableSet_hopfParamDomain]; exact hp₁.1)
    have hfiber (ξ : Fin 2 → ℂ) : (∫ w : ℂ, G (w, ξ)) = 4 * Real.pi *
        (hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ) := by
      rw [show (fun w : ℂ ↦ G (w, ξ)) = S_ℂ.indicator (fun w ↦ (2 * fsAffineDensity ξ) *
            ‖hopfVertDel V (hopfTrivMap (ξ, ellipticProj w))‖ ^ 2) from funext fun w ↦ by
          dsimp only [G]; congr 1; funext w'; ring,
        integral_indicator hS_ℂ, integral_const_mul, integral_fiber_box V ξ]; ring
    rw [← integral_indicator measurableSet_hopfParamDomain, hG_comp]; simp_rw [Function.comp_apply]
    rw [hmp_pi.integral_comp' G, Measure.volume_eq_prod, integral_prod_symm G hint_G]
    simp_rw [hfiber, integral_const_mul]
  have hsub := integralTopForm_perturbedForm_ω₀_sub_eq V
  change _ = 3 * integralTopForm hopfOrientation φ₁.1 at hsub
  rw [hp₁.2, hint_split, ← (integralTopForm_hopfFiberEnergy_fs V).2] at hsub; linarith

/-- Centered affine coordinate ball `B = {ξ ∈ ℂ² | ‖ξ₀‖² + ‖ξ₁‖² < e⁻³}` in
`\eqref{eq:mass-identity}`. -/
def baseBall : Set (Fin 2 → ℂ) := {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 < Real.exp (-3)}

/-- Definitional characterization of `baseBall`. -/
theorem baseBall_def :
    baseBall = {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 < Real.exp (-3)} := by
  rw [baseBall]

/-- `baseBall` is open in `Fin 2 → ℂ`. -/
theorem isOpen_baseBall : IsOpen baseBall :=
  isOpen_Iio.preimage (((continuous_apply 0).norm.pow 2).add ((continuous_apply 1).norm.pow 2))

/-- `baseBall` is measurable in `Fin 2 → ℂ`. -/
theorem measurableSet_baseBall : MeasurableSet baseBall := isOpen_baseBall.measurableSet

private lemma integrableOn_baseBall_of_continuous {f : (Fin 2 → ℂ) → ℝ} (hf : Continuous f) :
    IntegrableOn f baseBall volume := by
  refine (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Fin 2 → ℂ) (Real.exp (-3) + 1))).mono_set fun ξ hξ ↦ ?_
  rw [baseBall_def] at hξ; dsimp at hξ
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j; have : ‖ξ j‖ ^ 2 ≤ Real.exp (-3) := by
    fin_cases j
    · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hξ.le
    · exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hξ.le
  nlinarith [norm_nonneg (ξ j), Real.exp_pos (-3)]

/-- The Fubini–Study integral `∫_{baseBall} fsAffineDensity` is strictly positive. -/
theorem setIntegral_baseBall_fsAffineDensity_pos : 0 < ∫ ξ in baseBall, fsAffineDensity ξ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ξ ↦ (fsAffineDensity_pos ξ).le)
      (integrableOn_baseBall_of_continuous continuous_fsAffineDensity),
    show Function.support fsAffineDensity ∩ baseBall = baseBall from by
      ext ξ; simp [(fsAffineDensity_pos ξ).ne']]
  exact isOpen_baseBall.measure_pos volume ⟨0, by simp [baseBall_def, Real.exp_pos]⟩

/-- Dropping the nonnegative complement of `baseBall` bounds `∫_{ℙ²} E(V) ω_FS²` from below. -/
theorem setIntegral_baseBall_hopfFiberEnergy_le
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    (∫ ξ in baseBall,
        hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ) ≤
      integralTopForm projectiveOrientation
        (SmoothForm.funSMulₗ (hopfFiberEnergySmooth V)
          ((fubiniStudyKahlerForm 2).wedgePow 2)).1 := by
  have hp₂ := integralTopForm_hopfFiberEnergy_fs V; rw [hp₂.2]
  exact setIntegral_le_integral hp₂.1 (ae_of_all _ fun ξ ↦
    mul_nonneg (hopfFiberEnergy_nonneg V _) (fsAffineDensity_pos ξ).le)

/-- Ball lower bound from `\cref{lem:mass}`:
`∫_X ω₀^3 + 12π ∫_{baseBall} E(V) ω_FS² ≤ ∫_X (ω₀ + dd^c V)^3`. -/
theorem le_integralTopForm_perturbedForm_ω₀_baseBall
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
        12 * Real.pi * ∫ ξ in baseBall,
          hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ ≤
      integralTopForm hopfOrientation ((ω₀.perturbedForm V).wedgePow 3).1 := by
  rw [mass_identity V]; exact add_le_add_right (mul_le_mul_of_nonneg_left
    (setIntegral_baseBall_hopfFiberEnergy_le V) (by positivity)) _

/-- Uniform lower bound over `baseBall`: if `C ≤ hopfFiberEnergy V ((affineChart 0).symm ξ)` on
`baseBall`, then `∫_X ω₀^3 + 12π C ∫_{baseBall} fsAffineDensity ≤ ∫_X (ω₀ + dd^c V)^3`. -/
theorem mul_setIntegral_baseBall_le_integralTopForm_perturbedForm_ω₀
    (V : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯) {C : ℝ}
    (hC : ∀ ξ ∈ baseBall, C ≤ hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ)) :
    integralTopForm hopfOrientation (ω₀.wedgePow 3).1 +
        12 * Real.pi * (C * ∫ ξ in baseBall, fsAffineDensity ξ) ≤
      integralTopForm hopfOrientation ((ω₀.perturbedForm V).wedgePow 3).1 := by
  have hle : C * ∫ ξ in baseBall, fsAffineDensity ξ ≤ ∫ ξ in baseBall,
      hopfFiberEnergy V ((affineChart (K := ℂ) 0).symm ξ) * fsAffineDensity ξ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((integrableOn_baseBall_of_continuous
      continuous_fsAffineDensity).const_mul C) (integrableOn_baseBall_of_continuous
        (((contMDiff_hopfFiberEnergy V).continuous.comp
          (contMDiff_affineChart_symm_real 0 ∞).continuous).mul continuous_fsAffineDensity))
      measurableSet_baseBall fun ξ hξ ↦ mul_le_mul_of_nonneg_right
        (hC ξ hξ) (fsAffineDensity_pos ξ).le
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hle (by positivity)) _)
    (le_integralTopForm_perturbedForm_ω₀_baseBall V)

end Papers.arxiv_2608_21053

end
