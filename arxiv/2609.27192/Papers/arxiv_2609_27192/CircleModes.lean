module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Papers.arxiv_2609_27192.RotationalSymmetryModes

/-!
# Great-Circle Fourier Modes, `SO(3)`-Invariant Subspaces, and the Exceptional Cubic Case

This module re-exports the planar projection, great-circle Fourier, and rotational-symmetry mode
foundations (`PlanarProjection`, `GreatCircleFourier`, `RotationalSymmetryModes`) and formalizes
the closed `SO(3)`-invariant subspaces $V_{A^c}$, $V_{2,3}$, $\mathcal{V}_{A^c}$, and
$\mathcal{V}_{2,3}$ together with the exceptional cubic witness ($q = 3$) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_27192.equatorPointS2`, `Papers.arxiv_2609_27192.so3ActCont`,
  `Papers.arxiv_2609_27192.so3ActLp`, `Papers.arxiv_2609_27192.rotatedEquatorFourierCLM`
- `Papers.arxiv_2609_27192.allowedModeContSubmodule`,
  `Papers.arxiv_2609_27192.mem_allowedModeContSubmodule_iff_forall_greatCircle`,
  `Papers.arxiv_2609_27192.vanishingMode23ContSubmodule`,
  `Papers.arxiv_2609_27192.allowedModeContSubmodule_le_vanishingMode23`
- `Papers.arxiv_2609_27192.allowedModeLpClosure`,
  `Papers.arxiv_2609_27192.vanishingMode23LpClosure`,
  `Papers.arxiv_2609_27192.allowedModeLpClosure_le_vanishingMode23`,
  `Papers.arxiv_2609_27192.so3ActLp_mem_allowedModeLpClosure`,
  `Papers.arxiv_2609_27192.so3ActLp_mem_vanishingMode23LpClosure`
- `Papers.arxiv_2609_27192.cubicSphereFun`,
  `Papers.arxiv_2609_27192.cubicSphereFun_greatCircle_modes`,
  `Papers.arxiv_2609_27192.cubicSphereFun_dihedral_three`,
  `Papers.arxiv_2609_27192.cubicSphereFun_threeFold_not_affine`

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`):
- Section 4.3: `\label{Adm1}`, `\label{Adm2}`, `\label{dlp4}`, `\label{votjetoda1}`
  (lines 372–394, 422–537).
- Section 5.1: `\label{prop:cubic}`, Remarks, and `\label{cor-Main}` Part 2 (lines 167, 938–1014).
-/

public section

open scoped Matrix RealInnerProductSpace InnerProductSpace Pointwise Topology ComplexConjugate
open MeasureTheory Metric Set

namespace Papers.arxiv_2609_27192

open LinearIsometryEquiv ConvexBody

/-! ### Subspaces $V_{A^c}$, $V_{2,3}$, $\mathcal{V}_{A^c}$, and $\mathcal{V}_{2,3}$ -/

section SO3InvariantSubspaces

/-- Canonical unit-sphere carrier $S^2 \subset \mathbb{R}^3$. -/
abbrev SphereS2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Parametrized point $(\cos\theta, \sin\theta, 0) \in S^2$ on the horizontal equator of $S^2$. -/
noncomputable def equatorPointS2 (θ : ℝ) : SphereS2 :=
  greatCirclePoint
    (e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (by simp) (by simp) (by rw [EuclideanSpace.inner_single_right]; simp) θ

/-- Definitional unfolding of `equatorPointS2`. -/
theorem equatorPointS2_def (θ : ℝ) :
    equatorPointS2 θ =
      greatCirclePoint
        (e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (by simp) (by simp) (by rw [EuclideanSpace.inner_single_right]; simp) θ := (rfl)

/-- Coercion of `equatorPointS2 θ` to `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem coe_equatorPointS2 (θ : ℝ) :
    (equatorPointS2 θ : EuclideanSpace ℝ (Fin 3)) =
      greatCircleVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) θ := by
  rw [equatorPointS2_def, coe_greatCirclePoint]

/-- Continuity of `equatorPointS2`. -/
@[continuity, fun_prop]
theorem continuous_equatorPointS2 : Continuous equatorPointS2 :=
  continuous_greatCirclePoint _ _ _

/-- Left-regular isometric action $(g \cdot f)(u) = f(g^{-1} u)$ of $g \in SO(3)$ on
$C(S^2, \mathbb{C})$. -/
noncomputable def so3ActCont (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    C(SphereS2, ℂ) →L[ℂ] C(SphereS2, ℂ) :=
  ContinuousLinearMap.mk (LinearMap.mk
    ⟨fun f ↦ ⟨fun u ↦ f (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹ u),
      f.continuous.comp (Matrix.SpecialOrthogonalGroup.continuous_actSphere_right g⁻¹)⟩,
      fun f₁ f₂ ↦ by ext u; rfl⟩
    (fun c f ↦ by ext u; rfl))
    (ContinuousMap.continuous_precomp
      ⟨Matrix.SpecialOrthogonalGroup.actSphere g⁻¹,
        Matrix.SpecialOrthogonalGroup.continuous_actSphere_right g⁻¹⟩)

/-- Pointwise evaluation of `so3ActCont g f`. -/
@[simp, grind =]
theorem so3ActCont_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (f : C(SphereS2, ℂ)) (u : SphereS2) :
    so3ActCont g f u = f (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹ u) := (rfl)

/-- Left-regular isometric action of $g \in SO(3)$ on
$L^2(S^2, \sigma_{S^2}; \mathbb{C})$ induced by `MeasureTheory.Lp.compMeasurePreservingₗᵢ`. -/
noncomputable def so3ActLp (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹)
    (Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere g⁻¹)).toContinuousLinearMap

/-- Definitional unfolding of `so3ActLp`. -/
theorem so3ActLp_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ActLp g =
      (Lp.compMeasurePreservingₗᵢ ℂ (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹)
        (Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere g⁻¹)).toContinuousLinearMap :=
  (rfl)

/-- Intertwining of `so3ActCont` and `so3ActLp` along `ContinuousMap.toLp`. -/
theorem toLp_so3ActCont (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : C(SphereS2, ℂ)) :
    ContinuousMap.toLp (E := ℂ) 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ
        (so3ActCont g f) =
      so3ActLp g (ContinuousMap.toLp (E := ℂ) 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ f) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hmp := Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere g⁻¹
  apply Lp.ext
  have h1 : (ContinuousMap.toLp (E := ℂ) 2 μ ℂ (so3ActCont g f) : SphereS2 → ℂ) =ᵐ[μ]
      so3ActCont g f :=
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) μ (𝕜 := ℂ) (so3ActCont g f)
  have h2 : (so3ActLp g (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f) : SphereS2 → ℂ) =ᵐ[μ]
      fun u ↦ (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f : SphereS2 → ℂ)
        (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹ u) :=
    Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f) hmp
  have h3 : (fun u ↦ (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f : SphereS2 → ℂ)
      (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹ u)) =ᵐ[μ]
      fun u ↦ f (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹ u) :=
    hmp.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) μ (𝕜 := ℂ) f)
  exact h1.trans (h2.trans h3).symm

/-- Continuous linear functional $f \mapsto \widehat{(g^{-1} \cdot f)|_{S^1}}(m) =
\frac{1}{2\pi}\int_0^{2\pi} f(g(\cos\theta, \sin\theta, 0)) e^{-i m \theta}\,d\theta$ on
$C(S^2, \mathbb{C})$. -/
noncomputable def rotatedEquatorFourierCLM (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : ℤ) : C(SphereS2, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ circleFourierCoeff
        (fun θ ↦ f (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ))) m
      map_add' := fun f₁ f₂ ↦ circleFourierCoeff_add
        (f₁.continuous.comp ((Matrix.SpecialOrthogonalGroup.continuous_actSphere_right g).comp
          continuous_equatorPointS2))
        (f₂.continuous.comp ((Matrix.SpecialOrthogonalGroup.continuous_actSphere_right g).comp
          continuous_equatorPointS2)) m
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact circleFourierCoeff_const_mul c _ m }
    1
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, circleFourierCoeff_def, norm_mul, norm_inv,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        one_mul]
      have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖f (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ)) *
            Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ ‖f‖ := by
        intro θ _
        rw [norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact f.norm_coe_le_norm _
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      calc (2 * Real.pi)⁻¹ *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              f (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ)) *
                Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖
          ≤ (2 * Real.pi)⁻¹ * (‖f‖ * |2 * Real.pi - 0|) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ‖f‖ := by
            rw [sub_zero, abs_of_pos Real.two_pi_pos]
            field_simp [hpi])

/-- Pointwise evaluation of `rotatedEquatorFourierCLM g m f`. -/
@[simp, grind =]
theorem rotatedEquatorFourierCLM_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : ℤ) (f : C(SphereS2, ℂ)) :
    rotatedEquatorFourierCLM g m f =
      circleFourierCoeff
        (fun θ ↦ f (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ))) m := (rfl)

/-- Interaction of `rotatedEquatorFourierCLM` with `so3ActCont`:
`rotatedEquatorFourierCLM g m (so3ActCont h f) = rotatedEquatorFourierCLM (h⁻¹ * g) m f`. -/
theorem rotatedEquatorFourierCLM_so3ActCont (g h : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : ℤ) (f : C(SphereS2, ℂ)) :
    rotatedEquatorFourierCLM g m (so3ActCont h f) =
      rotatedEquatorFourierCLM (h⁻¹ * g) m f := by
  simp only [rotatedEquatorFourierCLM_apply, so3ActCont_apply,
    Matrix.SpecialOrthogonalGroup.actSphere_mul]

private lemma exists_so3_greatCircle_eq (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ θ : ℝ, Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ) =
        greatCirclePoint h₁ h₂ h₁₂ θ := by
  let s : Set (Fin 3) := {(0 : Fin 3), 1}
  let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, 0]
  have hv_orth : Orthonormal ℝ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have h₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rwa [real_inner_comm]
    rcases hi with rfl | h1i <;> rcases hj with rfl | h1j
    · simp [s, v₀, h₁]
    · have hj1 : j = 1 := Set.mem_singleton_iff.mp h1j
      subst hj1
      have hne : (⟨0, by simp [s]⟩ : s) ≠ ⟨1, by simp [s]⟩ := by decide
      simp [hne, v₀, h₁₂]
    · have hi1 : i = 1 := Set.mem_singleton_iff.mp h1i
      subst hi1
      have hne : (⟨1, by simp [s]⟩ : s) ≠ ⟨0, by simp [s]⟩ := by decide
      simp [hne, v₀, h₂₁]
    · have hi1 : i = 1 := Set.mem_singleton_iff.mp h1i
      have hj1 : j = 1 := Set.mem_singleton_iff.mp h1j
      subst hi1; subst hj1
      simp [v₀, h₂]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = e₁ := hb 0 (by simp [s])
  have hb1 : b 1 = e₂ := hb 1 (by simp [s])
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hM₀_mul : M₀ᵀ * M₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hbij : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.norm_eq_one]
      · simp [hij, b.orthonormal.inner_eq_zero hij]
    rw [← hbij, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [M₀, mul_comm]
  have hM₀_orth : M₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    exact hM₀_mul
  have hdet_sq : M₀.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hM₀_mul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · let g : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨M₀, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hM₀_orth, hdet1⟩⟩
    refine ⟨g, fun θ ↦ Subtype.ext ?_⟩
    rw [Matrix.SpecialOrthogonalGroup.coe_actSphere, coe_equatorPointS2, coe_greatCirclePoint,
      greatCircleVec_def, _root_.map_add, _root_.map_smul, _root_.map_smul,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single]
    have hcol0 : WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ).col 0) = e₁ := by
      ext i; simp [g, M₀, hb0]
    have hcol1 : WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ).col 1) = e₂ := by
      ext i; simp [g, M₀, hb1]
    rw [hcol0, hcol1, greatCircleVec_def]
  · let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    have hD_orth : D ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]
    have hD_det : D.det = -1 := by simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := M₀ * D
    have hM₁_orth : M₁ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hM₀_orth hD_orth
    have hM₁_det : M₁.det = 1 := by
      rw [Matrix.det_mul, hdet_neg1, hD_det]; norm_num
    let g : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨M₁, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hM₁_orth, hM₁_det⟩⟩
    refine ⟨g, fun θ ↦ Subtype.ext ?_⟩
    rw [Matrix.SpecialOrthogonalGroup.coe_actSphere, coe_equatorPointS2, coe_greatCirclePoint,
      greatCircleVec_def, _root_.map_add, _root_.map_smul, _root_.map_smul,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single]
    have hcol0 : WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ).col 0) = e₁ := by
      ext i; simp [g, M₁, D, M₀, Matrix.mul_apply, Fin.sum_univ_three, hb0]
    have hcol1 : WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ).col 1) = e₂ := by
      ext i; simp [g, M₁, D, M₀, Matrix.mul_apply, Fin.sum_univ_three, hb1]
    rw [hcol0, hcol1, greatCircleVec_def]

/-- The subspace $V_{A^c} \le C(S^2, \mathbb{C})$ of continuous functions whose circle Fourier
coefficients on every `SO(3)`-rotated equator vanish outside `allowedCircleModes q`. -/
noncomputable def allowedModeContSubmodule (q : ℕ) : Submodule ℂ C(SphereS2, ℂ) :=
  ⨅ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : {m : ℤ // m ∉ allowedCircleModes q}),
    LinearMap.ker (rotatedEquatorFourierCLM g m.1 : C(SphereS2, ℂ) →ₗ[ℂ] ℂ)

/-- Membership in `allowedModeContSubmodule q`. -/
@[simp, grind =]
theorem mem_allowedModeContSubmodule_iff {q : ℕ} {f : C(SphereS2, ℂ)} :
    f ∈ allowedModeContSubmodule q ↔
      ∀ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {m : ℤ},
        m ∉ allowedCircleModes q → rotatedEquatorFourierCLM g m f = 0 := by
  simp only [allowedModeContSubmodule, Submodule.mem_iInf, Subtype.forall, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Equivalence between `SO(3)`-rotated equator mode vanishing (`allowedModeContSubmodule q`) and
vanishing along all great circles `(e₁, e₂)` on $S^2$. -/
theorem mem_allowedModeContSubmodule_iff_forall_greatCircle {q : ℕ} {f : C(SphereS2, ℂ)} :
    f ∈ allowedModeContSubmodule q ↔
      ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
        (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {m : ℤ}, m ∉ allowedCircleModes q →
          circleFourierCoeff (fun θ ↦ f (greatCirclePoint h₁ h₂ h₁₂ θ)) m = 0 := by
  rw [mem_allowedModeContSubmodule_iff]
  constructor
  · intro hf e₁ e₂ h₁ h₂ h₁₂ m hm
    obtain ⟨g, hg⟩ := exists_so3_greatCircle_eq e₁ e₂ h₁ h₂ h₁₂
    have hfg : (fun θ ↦ f (greatCirclePoint h₁ h₂ h₁₂ θ)) =
        fun θ ↦ f (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ)) := by
      funext θ; rw [hg θ]
    rw [hfg]
    exact hf g hm
  · intro hf g m hm
    let U := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g
    let e₁ := U (EuclideanSpace.single 0 1)
    let e₂ := U (EuclideanSpace.single 1 1)
    have h₁ : ‖e₁‖ = 1 := by
      change ‖U (EuclideanSpace.single 0 1)‖ = 1
      rw [U.norm_map]; simp
    have h₂ : ‖e₂‖ = 1 := by
      change ‖U (EuclideanSpace.single 1 1)‖ = 1
      rw [U.norm_map]; simp
    have h₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
      change ⟪U (EuclideanSpace.single 0 1), U (EuclideanSpace.single 1 1)⟫_ℝ = 0
      rw [U.inner_map_map, EuclideanSpace.inner_single_right]; simp
    have hpt (θ : ℝ) : Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ) =
        greatCirclePoint h₁ h₂ h₁₂ θ := by
      apply Subtype.ext
      rw [Matrix.SpecialOrthogonalGroup.coe_actSphere, coe_equatorPointS2, coe_greatCirclePoint,
        greatCircleVec_def, _root_.map_add, _root_.map_smul, _root_.map_smul, greatCircleVec_def]
    rw [rotatedEquatorFourierCLM_apply]
    have hfn : (fun θ ↦ f (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ))) =
        fun θ ↦ f (greatCirclePoint h₁ h₂ h₁₂ θ) := funext fun θ ↦ by rw [hpt θ]
    rw [hfn]
    exact hf e₁ e₂ h₁ h₂ h₁₂ hm

/-- Uniform closedness of $V_{A^c} = \text{allowedModeContSubmodule } q$ in $C(S^2, \mathbb{C})$. -/
theorem isClosed_allowedModeContSubmodule (q : ℕ) :
    IsClosed (allowedModeContSubmodule q : Set C(SphereS2, ℂ)) := by
  rw [allowedModeContSubmodule, Submodule.coe_iInf]
  refine isClosed_iInter fun g ↦ ?_
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun m ↦ (rotatedEquatorFourierCLM g m.1).isClosed_ker

/-- `SO(3)`-invariance of `allowedModeContSubmodule q`. -/
theorem so3ActCont_mem_allowedModeContSubmodule {q : ℕ}
    (h : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {f : C(SphereS2, ℂ)}
    (hf : f ∈ allowedModeContSubmodule q) :
    so3ActCont h f ∈ allowedModeContSubmodule q := by
  rw [mem_allowedModeContSubmodule_iff] at hf ⊢
  intro g m hm
  rw [rotatedEquatorFourierCLM_so3ActCont]
  exact hf (h⁻¹ * g) hm

/-- The subspace $V_{2,3} \le C(S^2, \mathbb{C})$ of continuous functions whose modes $\pm 2, \pm 3$
vanish on every `SO(3)`-rotated equator. -/
noncomputable def vanishingMode23ContSubmodule : Submodule ℂ C(SphereS2, ℂ) :=
  ⨅ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m : ({2, -2, 3, -3} : Set ℤ)),
    LinearMap.ker (rotatedEquatorFourierCLM g m.1 : C(SphereS2, ℂ) →ₗ[ℂ] ℂ)

/-- Membership in `vanishingMode23ContSubmodule`. -/
@[simp, grind =]
theorem mem_vanishingMode23ContSubmodule_iff {f : C(SphereS2, ℂ)} :
    f ∈ vanishingMode23ContSubmodule ↔
      ∀ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {m : ℤ},
        m ∈ ({2, -2, 3, -3} : Set ℤ) → rotatedEquatorFourierCLM g m f = 0 := by
  simp only [vanishingMode23ContSubmodule, Submodule.mem_iInf, Subtype.forall, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Uniform closedness of $V_{2,3}$ in $C(S^2, \mathbb{C})$. -/
theorem isClosed_vanishingMode23ContSubmodule :
    IsClosed (vanishingMode23ContSubmodule : Set C(SphereS2, ℂ)) := by
  rw [vanishingMode23ContSubmodule, Submodule.coe_iInf]
  refine isClosed_iInter fun g ↦ ?_
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun m ↦ (rotatedEquatorFourierCLM g m.1).isClosed_ker

/-- `SO(3)`-invariance of `vanishingMode23ContSubmodule`. -/
theorem so3ActCont_mem_vanishingMode23ContSubmodule
    (h : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {f : C(SphereS2, ℂ)}
    (hf : f ∈ vanishingMode23ContSubmodule) :
    so3ActCont h f ∈ vanishingMode23ContSubmodule := by
  rw [mem_vanishingMode23ContSubmodule_iff] at hf ⊢
  intro g m hm
  rw [rotatedEquatorFourierCLM_so3ActCont]
  exact hf (h⁻¹ * g) hm

private lemma not_dvd_of_abs_lt {q : ℕ} (hq : 4 ≤ q) {m : ℤ} (hm0 : m ≠ 0) (hm_lt : m.natAbs < 4) :
    ¬ ((q : ℤ) ∣ m) := by
  intro hdiv
  have hle : q ≤ m.natAbs := Int.natAbs_le_of_dvd_ne_zero hdiv hm0
  omega

/-- For every `q ≥ 4`, $\{\pm 2, \pm 3\} \cap A_q = \emptyset$, so
`allowedModeContSubmodule q ≤ vanishingMode23ContSubmodule` ($V_{A^c} \subseteq V_{2,3}$). -/
theorem allowedModeContSubmodule_le_vanishingMode23 {q : ℕ} (hq : 4 ≤ q) :
    allowedModeContSubmodule q ≤ vanishingMode23ContSubmodule := by
  intro f hf
  rw [mem_vanishingMode23ContSubmodule_iff]
  rw [mem_allowedModeContSubmodule_iff] at hf
  intro g m hm
  refine hf g ?_
  rw [mem_allowedCircleModes_iff]
  rcases hm with rfl | rfl | rfl | rfl
  · rintro (h | h | h | hdiv)
    · omega
    · omega
    · omega
    · exact not_dvd_of_abs_lt hq (by decide) (by decide) hdiv
  · rintro (h | h | h | hdiv)
    · omega
    · omega
    · omega
    · exact not_dvd_of_abs_lt hq (by decide) (by decide) hdiv
  · rintro (h | h | h | hdiv)
    · omega
    · omega
    · omega
    · exact not_dvd_of_abs_lt hq (by decide) (by decide) hdiv
  · rintro (h | h | h | hdiv)
    · omega
    · omega
    · omega
    · exact not_dvd_of_abs_lt hq (by decide) (by decide) hdiv

/-- Continuous linear embedding `C(SphereS2, ℂ) →L[ℂ] Lp ℂ 2 σ_{S^2}`. -/
noncomputable def sphereS2ToLpCLM :
    C(SphereS2, ℂ) →L[ℂ]
      Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  ContinuousMap.toLp (E := ℂ) 2
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ

/-- Definitional unfolding of `sphereS2ToLpCLM`. -/
theorem sphereS2ToLpCLM_def :
    sphereS2ToLpCLM =
      ContinuousMap.toLp (E := ℂ) 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ := (rfl)

/-- Application formula for `sphereS2ToLpCLM`. -/
@[simp, grind =]
theorem sphereS2ToLpCLM_apply (f : C(SphereS2, ℂ)) :
    sphereS2ToLpCLM f =
      ContinuousMap.toLp (E := ℂ) 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ f := (rfl)

/-- Closure $\mathcal{V}_{A^c} \le L^2(S^2)$ of the image of `allowedModeContSubmodule q` under
`ContinuousMap.toLp`. -/
noncomputable def allowedModeLpClosure (q : ℕ) :
    Submodule ℂ (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :=
  ((allowedModeContSubmodule q).map sphereS2ToLpCLM.toLinearMap).topologicalClosure

/-- Definitional unfolding of `allowedModeLpClosure`. -/
theorem allowedModeLpClosure_def (q : ℕ) :
    allowedModeLpClosure q =
      ((allowedModeContSubmodule q).map sphereS2ToLpCLM.toLinearMap).topologicalClosure := (rfl)

/-- Closure $\mathcal{V}_{2,3} \le L^2(S^2)$ of the image of `vanishingMode23ContSubmodule` under
`ContinuousMap.toLp`. -/
noncomputable def vanishingMode23LpClosure :
    Submodule ℂ (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :=
  (vanishingMode23ContSubmodule.map sphereS2ToLpCLM.toLinearMap).topologicalClosure

/-- Definitional unfolding of `vanishingMode23LpClosure`. -/
theorem vanishingMode23LpClosure_def :
    vanishingMode23LpClosure =
      (vanishingMode23ContSubmodule.map sphereS2ToLpCLM.toLinearMap).topologicalClosure := (rfl)

/-- Closedness of $\mathcal{V}_{A^c}$ in $L^2(S^2)$. -/
theorem isClosed_allowedModeLpClosure (q : ℕ) :
    IsClosed (allowedModeLpClosure q :
      Set (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))) := by
  rw [allowedModeLpClosure_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Closedness of $\mathcal{V}_{2,3}$ in $L^2(S^2)$. -/
theorem isClosed_vanishingMode23LpClosure :
    IsClosed (vanishingMode23LpClosure :
      Set (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))) := by
  rw [vanishingMode23LpClosure_def]
  exact Submodule.isClosed_topologicalClosure _

/-- For `q ≥ 4`, $\mathcal{V}_{A^c} \le \mathcal{V}_{2,3}$ in $L^2(S^2)$. -/
theorem allowedModeLpClosure_le_vanishingMode23 {q : ℕ} (hq : 4 ≤ q) :
    allowedModeLpClosure q ≤ vanishingMode23LpClosure := by
  rw [allowedModeLpClosure_def, vanishingMode23LpClosure_def]
  exact Submodule.topologicalClosure_mono
    (Submodule.map_mono (allowedModeContSubmodule_le_vanishingMode23 hq))

/-- `SO(3)`-invariance of $\mathcal{V}_{A^c}$ in $L^2(S^2)$. -/
theorem so3ActLp_mem_allowedModeLpClosure {q : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ allowedModeLpClosure q) :
    so3ActLp g F ∈ allowedModeLpClosure q := by
  let W := (allowedModeContSubmodule q).map sphereS2ToLpCLM.toLinearMap
  have hmap : W ≤ (allowedModeLpClosure q).comap (so3ActLp g).toLinearMap := by
    rintro _ ⟨f, hf, rfl⟩
    change so3ActLp g (sphereS2ToLpCLM f) ∈ allowedModeLpClosure q
    rw [show sphereS2ToLpCLM f = ContinuousMap.toLp (E := ℂ) 2 _ ℂ f from rfl,
      ← toLp_so3ActCont g f, allowedModeLpClosure_def]
    exact Submodule.le_topologicalClosure W ⟨so3ActCont g f,
      so3ActCont_mem_allowedModeContSubmodule g hf, rfl⟩
  have hclosed : IsClosed ((allowedModeLpClosure q).comap (so3ActLp g).toLinearMap :
      Set (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))) := by
    change IsClosed ((so3ActLp g) ⁻¹' (allowedModeLpClosure q : Set _))
    exact (isClosed_allowedModeLpClosure q).preimage (so3ActLp g).continuous
  rw [allowedModeLpClosure_def] at hF
  exact Submodule.topologicalClosure_minimal W hmap hclosed hF

/-- `SO(3)`-invariance of $\mathcal{V}_{2,3}$ in $L^2(S^2)$. -/
theorem so3ActLp_mem_vanishingMode23LpClosure
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ vanishingMode23LpClosure) :
    so3ActLp g F ∈ vanishingMode23LpClosure := by
  let W := vanishingMode23ContSubmodule.map sphereS2ToLpCLM.toLinearMap
  have hmap : W ≤ vanishingMode23LpClosure.comap (so3ActLp g).toLinearMap := by
    rintro _ ⟨f, hf, rfl⟩
    change so3ActLp g (sphereS2ToLpCLM f) ∈ vanishingMode23LpClosure
    rw [show sphereS2ToLpCLM f = ContinuousMap.toLp (E := ℂ) 2 _ ℂ f from rfl,
      ← toLp_so3ActCont g f, vanishingMode23LpClosure_def]
    exact Submodule.le_topologicalClosure W ⟨so3ActCont g f,
      so3ActCont_mem_vanishingMode23ContSubmodule g hf, rfl⟩
  have hclosed : IsClosed (vanishingMode23LpClosure.comap (so3ActLp g).toLinearMap :
      Set (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))) := by
    change IsClosed ((so3ActLp g) ⁻¹' (vanishingMode23LpClosure : Set _))
    exact isClosed_vanishingMode23LpClosure.preimage (so3ActLp g).continuous
  rw [vanishingMode23LpClosure_def] at hF
  exact Submodule.topologicalClosure_minimal W hmap hclosed hF

end SO3InvariantSubspaces

/-! ### The Exceptional Cubic Case ($q = 3$) -/

section CubicCase

/-- The cubic homogeneous sphere function $f(u) = u_0 u_1 u_2$ on $S^{n-1} \subset \mathbb{R}^n$
for $n \ge 3$. -/
def cubicSphereFun {n : ℕ} (hn : 3 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (u : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, by omega⟩ *
    (u : EuclideanSpace ℝ (Fin n)).ofLp ⟨1, by omega⟩ *
    (u : EuclideanSpace ℝ (Fin n)).ofLp ⟨2, by omega⟩

/-- Definitional unfolding of `cubicSphereFun`. -/
theorem cubicSphereFun_def {n : ℕ} (hn : 3 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cubicSphereFun hn u =
      (u : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, by omega⟩ *
        (u : EuclideanSpace ℝ (Fin n)).ofLp ⟨1, by omega⟩ *
        (u : EuclideanSpace ℝ (Fin n)).ofLp ⟨2, by omega⟩ := (rfl)

/-- Continuity of `cubicSphereFun hn`. -/
@[continuity, fun_prop]
theorem continuous_cubicSphereFun {n : ℕ} (hn : 3 ≤ n) : Continuous (cubicSphereFun hn) := by
  unfold cubicSphereFun
  have hc (i : Fin n) : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (u : EuclideanSpace ℝ (Fin n)).ofLp i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  exact ((hc ⟨0, by omega⟩).mul (hc ⟨1, by omega⟩)).mul (hc ⟨2, by omega⟩)

/-- Along every great circle in $S^{n-1}$ ($n \ge 3$), the restriction of `cubicSphereFun hn` is
supported solely on Fourier modes $\{\pm 1, \pm 3\}$, and hence vanishes outside
`allowedCircleModes 3`. -/
theorem cubicSphereFun_greatCircle_modes {n : ℕ} (hn : 3 ≤ n)
    (e₁ e₂ : EuclideanSpace ℝ (Fin n)) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    (∃ b₁ c₁ b₃ c₃ : ℝ, ∀ θ : ℝ,
      cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) =
        b₁ * Real.cos θ + c₁ * Real.sin θ + (b₃ * Real.cos (3 * θ) + c₃ * Real.sin (3 * θ))) ∧
    (∀ {m : ℤ}, m ∉ ({1, -1, 3, -3} : Set ℤ) →
      circleFourierCoeff
        (fun θ ↦ (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) ∧
    (∀ {m : ℤ}, m ∉ allowedCircleModes 3 →
      circleFourierCoeff
        (fun θ ↦ (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let p : MvPolynomial (Fin n) ℝ := MvPolynomial.X i₀ * MvPolynomial.X i₁ * MvPolynomial.X i₂
  have hp : p.IsHomogeneous 3 := by
    have h0 : (MvPolynomial.X i₀ : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ i₀
    have h1 : (MvPolynomial.X i₁ : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ i₁
    have h2 : (MvPolynomial.X i₂ : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ i₂
    simpa [p] using (h0.mul h1).mul h2
  have hp_eval (θ : ℝ) :
      cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) =
        MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp p := by
    simp [cubicSphereFun_def, p, i₀, i₁, i₂]
  obtain ⟨b, c, hsupp, hexp⟩ := eval_greatCircleVec_parity p hp e₁ e₂
  have hb0 : b 0 = 0 ∧ c 0 = 0 := hsupp 0 (Or.inr (by decide))
  have hb2 : b 2 = 0 ∧ c 2 = 0 := hsupp 2 (Or.inr (by decide))
  have htrig_form (θ : ℝ) :
      cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) =
        b 1 * Real.cos θ + c 1 * Real.sin θ +
          (b 3 * Real.cos (3 * θ) + c 3 * Real.sin (3 * θ)) := by
    rw [hp_eval θ, hexp θ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hb0.1, hb0.2, hb2.1, hb2.2, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
  have hcoeff13 {m : ℤ} (hm : m ∉ ({1, -1, 3, -3} : Set ℤ)) :
      circleFourierCoeff
        (fun θ ↦ (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0 := by
    have hfn : (fun θ ↦ (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) =
        fun θ ↦ (MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp p : ℂ) :=
      funext fun θ ↦ by rw [hp_eval θ]
    rw [hfn]
    refine circleFourierCoeff_eval_greatCircleVec_eq_zero p hp e₁ e₂ ?_
    by_cases hgt : 3 < m.natAbs
    · exact Or.inl hgt
    · right
      intro hmod
      rw [Int.ModEq] at hmod
      apply hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  refine ⟨⟨b 1, c 1, b 3, c 3, htrig_form⟩, fun hm ↦ hcoeff13 hm, fun {m} hm ↦ hcoeff13 ?_⟩
  intro hm13
  apply hm
  rw [mem_allowedCircleModes_iff]
  rcases hm13 with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr ⟨1, by ring⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨-1, by ring⟩))

/-- Dihedral $D_3$ symmetry of the degree-$3$ part: after subtracting the linear translation term
$b_1 \cos\theta + c_1 \sin\theta$, every great-circle restriction
$b_3 \cos(3\theta) + c_3 \sin(3\theta)$ of `cubicSphereFun hn` is invariant under both the
$2\pi/3$-rotation and a reflection $\theta \mapsto 2\theta_0 - \theta$. -/
theorem cubicSphereFun_dihedral_three (b₃ c₃ : ℝ) :
    (∀ θ : ℝ, b₃ * Real.cos (3 * (θ + 2 * Real.pi / 3)) +
        c₃ * Real.sin (3 * (θ + 2 * Real.pi / 3)) =
      b₃ * Real.cos (3 * θ) + c₃ * Real.sin (3 * θ)) ∧
    (∃ θ₀ : ℝ, ∀ θ : ℝ,
      b₃ * Real.cos (3 * (2 * θ₀ - θ)) + c₃ * Real.sin (3 * (2 * θ₀ - θ)) =
        b₃ * Real.cos (3 * θ) + c₃ * Real.sin (3 * θ)) := by
  constructor
  · intro θ
    have hangle : 3 * (θ + 2 * Real.pi / 3) = 3 * θ + 2 * Real.pi := by ring
    rw [hangle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · by_cases hzero : b₃ ^ 2 + c₃ ^ 2 = 0
    · have hb0 : b₃ = 0 := by nlinarith [sq_nonneg b₃, sq_nonneg c₃]
      have hc0 : c₃ = 0 := by nlinarith [sq_nonneg b₃, sq_nonneg c₃]
      refine ⟨0, fun θ ↦ by simp [hb0, hc0]⟩
    · have hpos : 0 < b₃ ^ 2 + c₃ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      let r : ℝ := √(b₃ ^ 2 + c₃ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hsq : (b₃ / r) ^ 2 + (c₃ / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
      have hx1 : -1 ≤ b₃ / r := by nlinarith [sq_nonneg (c₃ / r)]
      have hx2 : b₃ / r ≤ 1 := by nlinarith [sq_nonneg (c₃ / r)]
      have hsin_sq : Real.sin (Real.arccos (b₃ / r)) ^ 2 = (c₃ / r) ^ 2 := by
        have htrig := Real.cos_sq_add_sin_sq (Real.arccos (b₃ / r))
        rw [Real.cos_arccos hx1 hx2] at htrig
        linarith
      obtain ⟨φ, hcosφ, hsinφ⟩ : ∃ φ : ℝ, b₃ / r = Real.cos φ ∧ c₃ / r = Real.sin φ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs | hs
        · exact ⟨Real.arccos (b₃ / r), (Real.cos_arccos hx1 hx2).symm, hs.symm⟩
        · exact ⟨-Real.arccos (b₃ / r),
            by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
            by rw [Real.sin_neg, hs, neg_neg]⟩
      have hb₃ : b₃ = r * Real.cos φ := by
        rw [← hcosφ, mul_div_cancel₀ _ hr_pos.ne']
      have hc₃ : c₃ = r * Real.sin φ := by
        rw [← hsinφ, mul_div_cancel₀ _ hr_pos.ne']
      refine ⟨φ / 3, fun θ ↦ ?_⟩
      rw [hb₃, hc₃]
      have h1 : r * Real.cos φ * Real.cos (3 * (2 * (φ / 3) - θ)) +
          r * Real.sin φ * Real.sin (3 * (2 * (φ / 3) - θ)) =
          r * Real.cos (3 * (2 * (φ / 3) - θ) - φ) := by
        rw [Real.cos_sub]; ring
      have h2 : r * Real.cos φ * Real.cos (3 * θ) + r * Real.sin φ * Real.sin (3 * θ) =
          r * Real.cos (3 * θ - φ) := by
        rw [Real.cos_sub]; ring
      rw [h1, h2]
      have hang : 3 * (2 * (φ / 3) - θ) - φ = -(3 * θ - φ) := by ring
      rw [hang, Real.cos_neg]

/-- Exceptional $q = 3$ spherical witness: for every $n \ge 3$, `cubicSphereFun hn` satisfies the
$3$-fold planar rotational symmetry equation up to linear terms on every `2`-dimensional subspace
$P \le \mathbb{R}^n$, yet is not the restriction to $S^{n-1}$ of any affine function
$u \mapsto c + \langle v, u \rangle$ (and in particular is not constant up to linear terms). -/
theorem cubicSphereFun_threeFold_not_affine {n : ℕ} (hn : 3 ≤ n) :
    (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / 3) ∧
        ∃ a : P, ∀ u : Metric.sphere (0 : P) 1,
          cubicSphereFun hn ⟨((u : P) : EuclideanSpace ℝ (Fin n)),
            mem_sphere_zero_iff_norm.mpr (by
              change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ =
          cubicSphereFun hn ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)),
            mem_sphere_zero_iff_norm.mpr (by
              change ‖φ (u : P)‖ = 1
              rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ + ⟪a, (u : P)⟫_ℝ) ∧
    ¬ (∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin n)),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          cubicSphereFun hn u = c + ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
  constructor
  · have hiff := exists_planeRotation_add_inner_eq_iff_circleFourierCoeff
      (f := cubicSphereFun hn) (continuous_cubicSphereFun hn) (q := 3) le_rfl
    have hcast : (2 * Real.pi / (3 : ℕ) : ℝ) = 2 * Real.pi / 3 := by norm_num
    rw [hcast] at hiff
    rw [hiff]
    intro e₁ e₂ h₁ h₂ h₁₂ m hm
    exact (cubicSphereFun_greatCircle_modes hn e₁ e₂ h₁ h₂ h₁₂).2.2 hm
  · rintro ⟨c, v, hcv⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    have hi01 : i₀ ≠ i₁ := by
      intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
    have hi02 : i₀ ≠ i₂ := by
      intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
    have hi12 : i₁ ≠ i₂ := by
      intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
    have hnorm3 (x₀ x₁ x₂ : ℝ) (hsq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1) :
        ‖x₀ • EuclideanSpace.single i₀ (1 : ℝ) +
          x₁ • EuclideanSpace.single i₁ (1 : ℝ) +
          x₂ • EuclideanSpace.single i₂ (1 : ℝ)‖ = 1 := by
      have hnsq : ‖x₀ • EuclideanSpace.single i₀ (1 : ℝ) +
          x₁ • EuclideanSpace.single i₁ (1 : ℝ) +
          x₂ • EuclideanSpace.single i₂ (1 : ℝ)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_right,
          EuclideanSpace.inner_single_right]
        simp [hi01, hi02, hi12, hi01.symm, hi02.symm, hi12.symm]
        linarith
      nlinarith [norm_nonneg (x₀ • EuclideanSpace.single i₀ (1 : ℝ) +
        x₁ • EuclideanSpace.single i₁ (1 : ℝ) +
        x₂ • EuclideanSpace.single i₂ (1 : ℝ))]
    let mkUnit (x₀ x₁ x₂ : ℝ) (hsq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨x₀ • EuclideanSpace.single i₀ 1 + x₁ • EuclideanSpace.single i₁ 1 +
        x₂ • EuclideanSpace.single i₂ 1,
        mem_sphere_zero_iff_norm.mpr (hnorm3 x₀ x₁ x₂ hsq)⟩
    have heval_mk (x₀ x₁ x₂ : ℝ) (hsq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1) :
        cubicSphereFun hn (mkUnit x₀ x₁ x₂ hsq) = x₀ * x₁ * x₂ := by
      simp [cubicSphereFun_def, mkUnit, i₀, i₁, i₂, hi01, hi02, hi12,
        hi01.symm, hi02.symm, hi12.symm]
    have hinner_mk (x₀ x₁ x₂ : ℝ) (hsq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1) :
        ⟪v, (mkUnit x₀ x₁ x₂ hsq : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          x₀ * v.ofLp i₀ + x₁ * v.ofLp i₁ + x₂ * v.ofLp i₂ := by
      simp only [mkUnit, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    have hsq1 : (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by norm_num
    have hsq2 : (-1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by norm_num
    have hsq3 : (0 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 = 1 := by norm_num
    have hsq4 : (0 : ℝ) ^ 2 + (-1) ^ 2 + 0 ^ 2 = 1 := by norm_num
    have hsq5 : (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 := by norm_num
    have hsq6 : (0 : ℝ) ^ 2 + 0 ^ 2 + (-1) ^ 2 = 1 := by norm_num
    have hc1 := hcv (mkUnit 1 0 0 hsq1)
    have hc2 := hcv (mkUnit (-1) 0 0 hsq2)
    have hc3 := hcv (mkUnit 0 1 0 hsq3)
    have hc4 := hcv (mkUnit 0 (-1) 0 hsq4)
    have hc5 := hcv (mkUnit 0 0 1 hsq5)
    have hc6 := hcv (mkUnit 0 0 (-1) hsq6)
    rw [heval_mk 1 0 0 hsq1, hinner_mk 1 0 0 hsq1] at hc1
    rw [heval_mk (-1) 0 0 hsq2, hinner_mk (-1) 0 0 hsq2] at hc2
    rw [heval_mk 0 1 0 hsq3, hinner_mk 0 1 0 hsq3] at hc3
    rw [heval_mk 0 (-1) 0 hsq4, hinner_mk 0 (-1) 0 hsq4] at hc4
    rw [heval_mk 0 0 1 hsq5, hinner_mk 0 0 1 hsq5] at hc5
    rw [heval_mk 0 0 (-1) hsq6, hinner_mk 0 0 (-1) hsq6] at hc6
    have hc_zero : c = 0 := by linarith
    have hv0 : v.ofLp i₀ = 0 := by linarith
    have hv1 : v.ofLp i₁ = 0 := by linarith
    have hv2 : v.ofLp i₂ = 0 := by linarith
    let s : ℝ := (√3)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hs_sq : s ^ 2 + s ^ 2 + s ^ 2 = 1 := by
      have h3 : s ^ 2 = 1 / 3 := by
        dsimp only [s]
        rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
      linarith
    have hc7 := hcv (mkUnit s s s hs_sq)
    rw [heval_mk s s s hs_sq, hinner_mk s s s hs_sq, hc_zero, hv0, hv1, hv2] at hc7
    have hs_cube : s * s * s > 0 := mul_pos (mul_pos hs_pos hs_pos) hs_pos
    linarith

end CubicCase

end Papers.arxiv_2609_27192

end
