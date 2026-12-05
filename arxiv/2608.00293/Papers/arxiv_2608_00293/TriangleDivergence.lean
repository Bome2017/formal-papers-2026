module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.PeriodicBox
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Planar Triangular-Domain Divergence Theorem

Defines closed planar triangles $T = \mathrm{conv}\{v_0, v_1, v_2\}$ via affine parameterization of
the standard $2$-simplex, outward edge unit normals, and arc-length boundary flux integrals, and
proves the 2D divergence theorem on non-degenerate triangles via change of variables, Fubini's
theorem, and the fundamental theorem of calculus.

## Main declarations

- `standardSimplex2`, `triangleDomain`, `triangleSignedArea2`, `triangleEdgeOutwardNormal`,
  `triangleEdgeFlux`, `triangleBoundaryFlux`: triangular domain geometry and boundary flux.
- `triangleEdgeOutwardNormal_spec`: unit norm, orthogonality, and outward orientation along edges.
- `triangle_div_eq_boundary_flux_coord`: divergence theorem for $C^1$ planar vector fields on
  non-degenerate triangles.

## Source correspondence

- `7-asymptotics.tex` (`\eqref{eq:forcebalance}`, lines 118--140).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators

/-- Standard closed $2$-simplex $\{(s, t) \in \mathbb{R}^2 \mid 0 \le s,\; 0 \le t,\;
s + t \le 1\}$. -/
@[expose] def standardSimplex2 : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Defining formula for `standardSimplex2`. -/
theorem standardSimplex2_def :
    standardSimplex2 = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := rfl

/-- Closed triangular domain $T = \mathrm{conv}\{v_0, v_1, v_2\} \subset \mathbb{R}^2$
parameterized as the affine image of `standardSimplex2`. -/
@[expose] def triangleDomain (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun q : ℝ × ℝ ↦ v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀)) '' standardSimplex2

/-- Defining formula for `triangleDomain`. -/
theorem triangleDomain_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triangleDomain v₀ v₁ v₂ =
      (fun q : ℝ × ℝ ↦ v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀)) '' standardSimplex2 := rfl

/-- Twice the signed area $\det [v_1 - v_0 \mid v_2 - v_0]$ of the triangle $(v_0, v_1, v_2)$. -/
@[expose] def triangleSignedArea2 (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)

/-- Defining formula for `triangleSignedArea2`. -/
theorem triangleSignedArea2_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triangleSignedArea2 v₀ v₁ v₂ =
      (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) := rfl

/-- Outward unit normal along the edge $[a, b]$ of a non-degenerate triangle with signed-area
orientation sign $s \in \{-1, 1\}$. -/
@[expose] noncomputable def triangleEdgeOutwardNormal (s : ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (s * ‖b - a‖⁻¹) • !₂[b 1 - a 1, -(b 0 - a 0)]

/-- Defining formula for `triangleEdgeOutwardNormal`. -/
theorem triangleEdgeOutwardNormal_def (s : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeOutwardNormal s a b = (s * ‖b - a‖⁻¹) • !₂[b 1 - a 1, -(b 0 - a 0)] := rfl

/-- Arc-length boundary flux $\int_0^1 F((1 - r) a + r b,\, \nu_{ab})\, \|b - a\|\,dr$ along one
edge $[a, b]$ of a triangle. -/
@[expose] noncomputable def triangleEdgeFlux (s : ℝ) (a b : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∫ r in (0 : ℝ)..1, ‖b - a‖ • F ((1 - r) • a + r • b) (triangleEdgeOutwardNormal s a b)

/-- Defining formula for `triangleEdgeFlux`. -/
theorem triangleEdgeFlux_def (s : ℝ) (a b : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeFlux s a b F =
      ∫ r in (0 : ℝ)..1,
        ‖b - a‖ • F ((1 - r) • a + r • b) (triangleEdgeOutwardNormal s a b) := rfl

/-- Total outward boundary flux $\int_{\partial T} F(y, \nu(y))\,dS(y)$ summed over the three
edges $(v_0, v_1)$, $(v_1, v_2)$, and $(v_2, v_0)$ of $T = \mathrm{conv}\{v_0, v_1, v_2\}$. -/
@[expose] noncomputable def triangleBoundaryFlux (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := if 0 ≤ triangleSignedArea2 v₀ v₁ v₂ then 1 else -1
  triangleEdgeFlux s v₀ v₁ F + triangleEdgeFlux s v₁ v₂ F + triangleEdgeFlux s v₂ v₀ F

/-- Defining formula for `triangleBoundaryFlux`. -/
theorem triangleBoundaryFlux_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    triangleBoundaryFlux v₀ v₁ v₂ F =
      let s : ℝ := if 0 ≤ triangleSignedArea2 v₀ v₁ v₂ then 1 else -1
      triangleEdgeFlux s v₀ v₁ F + triangleEdgeFlux s v₁ v₂ F +
        triangleEdgeFlux s v₂ v₀ F := rfl

private lemma euclid2_inner_eq_sum (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = ∑ c : Fin 2, x c * y c := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Compactness of `standardSimplex2`. -/
theorem standardSimplex2_isCompact : IsCompact standardSimplex2 := by
  have hsub : standardSimplex2 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
    exact ⟨⟨hs, by linarith⟩, ⟨ht, by linarith⟩⟩
  have hclosed : IsClosed standardSimplex2 :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Compactness of `triangleDomain v₀ v₁ v₂`. -/
theorem triangleDomain_isCompact (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (triangleDomain v₀ v₁ v₂) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀)) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  rw [triangleDomain_def]
  exact standardSimplex2_isCompact.image hcont

/-- Measurability of `triangleDomain v₀ v₁ v₂`. -/
theorem triangleDomain_measurableSet (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (triangleDomain v₀ v₁ v₂) :=
  (triangleDomain_isCompact v₀ v₁ v₂).measurableSet

private lemma sub_ne_zero_of_signedArea2_ne_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hD : triangleSignedArea2 a b c ≠ 0) : b - a ≠ 0 := by
  intro h0
  have h00 : b 0 - a 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have h01 : b 1 - a 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  apply hD
  rw [triangleSignedArea2_def, h00, h01]
  ring

private lemma triangleSignedArea2_cyclic₁ (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triangleSignedArea2 v₁ v₂ v₀ = triangleSignedArea2 v₀ v₁ v₂ := by
  simp only [triangleSignedArea2_def]
  ring

private lemma triangleSignedArea2_cyclic₂ (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triangleSignedArea2 v₂ v₀ v₁ = triangleSignedArea2 v₀ v₁ v₂ := by
  simp only [triangleSignedArea2_def]
  ring

/-- Verification that `triangleEdgeOutwardNormal` has unit norm, is orthogonal to $b - a$, and
points strictly outward from the opposite vertex $c$ whenever `triangleSignedArea2 a b c ≠ 0`. -/
theorem triangleEdgeOutwardNormal_spec (a b c : EuclideanSpace ℝ (Fin 2))
    (hD : triangleSignedArea2 a b c ≠ 0) :
    let s : ℝ := if 0 ≤ triangleSignedArea2 a b c then 1 else -1
    let ν := triangleEdgeOutwardNormal s a b
    ‖ν‖ = 1 ∧ inner ℝ ν (b - a) = 0 ∧ inner ℝ ν (c - a) < 0 := by
  intro s ν
  have hne : b - a ≠ 0 := sub_ne_zero_of_signedArea2_ne_zero hD
  have hnorm_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  have hrot_norm : ‖(!₂[b 1 - a 1, -(b 0 - a 0)] : EuclideanSpace ℝ (Fin 2))‖ = ‖b - a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      euclid2_inner_eq_sum, euclid2_inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    ring
  have hs_abs : |s| = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ν]
    rw [triangleEdgeOutwardNormal_def, norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
      abs_of_pos (inv_pos.mpr hnorm_pos), hrot_norm, inv_mul_cancel₀ hnorm_pos.ne']
  · dsimp [ν]
    rw [triangleEdgeOutwardNormal_def, real_inner_smul_left, euclid2_inner_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring
  · dsimp [ν]
    rw [triangleEdgeOutwardNormal_def, real_inner_smul_left, euclid2_inner_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    have hcomb :
        (b 1 - a 1) * (c 0 - a 0) + -(b 0 - a 0) * (c 1 - a 1) =
          -triangleSignedArea2 a b c := by
      rw [triangleSignedArea2_def]
      ring
    rw [hcomb]
    have hs_pos : 0 < s * triangleSignedArea2 a b c := by
      dsimp [s]
      by_cases hd : 0 ≤ triangleSignedArea2 a b c
      · simp only [hd, ↓reduceIte, one_mul]
        exact lt_of_le_of_ne hd hD.symm
      · simp only [hd, ↓reduceIte]
        nlinarith [lt_of_not_ge hd]
    have hinv_pos : 0 < ‖b - a‖⁻¹ := inv_pos.mpr hnorm_pos
    nlinarith

private lemma triangle_setIntegral_eq_simplex (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hD : triangleSignedArea2 v₀ v₁ v₂ ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ y in triangleDomain v₀ v₁ v₂, f y ∂MeasureTheory.volume =
      |triangleSignedArea2 v₀ v₁ v₂| *
        ∫ q in standardSimplex2,
          f (v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀))
          ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))
  have he_apply : ∀ z : EuclideanSpace ℝ (Fin 2), e z = (z 0, z 1) := fun _ ↦ rfl
  let S_eucl : Set (EuclideanSpace ℝ (Fin 2)) := e ⁻¹' standardSimplex2
  have hS_meas : MeasurableSet S_eucl :=
    standardSimplex2_isCompact.measurableSet.preimage e.measurable
  let d₁ : EuclideanSpace ℝ (Fin 2) := v₁ - v₀
  let d₂ : EuclideanSpace ℝ (Fin 2) := v₂ - v₀
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight d₁ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight d₂
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ v₀ + A z
  have hΦ_eq : ∀ z : EuclideanSpace ℝ (Fin 2), Φ z = v₀ + z 0 • d₁ + z 1 • d₂ := by
    intro z
    simp [Φ, A, add_assoc]
  have himg : Φ '' S_eucl = triangleDomain v₀ v₁ v₂ := by
    rw [triangleDomain_def]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, hz, (hΦ_eq z).symm⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨!₂[q.1, q.2], ?_, ?_⟩
      · simpa [S_eucl, he_apply] using hq
      · simp [hΦ_eq, d₁, d₂]
  have hderiv : ∀ z ∈ S_eucl, HasFDerivWithinAt Φ A S_eucl z := by
    intro z _
    have hc := ((hasFDerivAt_const v₀ z).add A.hasFDerivAt).hasFDerivWithinAt (s := S_eucl)
    convert hc using 1
    exact (zero_add A).symm
  have hInj : Set.InjOn Φ S_eucl := by
    intro z₁ _ z₂ _ hz
    have hdiff : Φ z₁ - Φ z₂ = (z₁ 0 - z₂ 0) • d₁ + (z₁ 1 - z₂ 1) • d₂ := by
      rw [hΦ_eq z₁, hΦ_eq z₂]
      module
    rw [hz, sub_self] at hdiff
    have h0 : (z₁ 0 - z₂ 0) * d₁ 0 + (z₁ 1 - z₂ 1) * d₂ 0 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hdiff
      simpa using hc.symm
    have h1 : (z₁ 0 - z₂ 0) * d₁ 1 + (z₁ 1 - z₂ 1) * d₂ 1 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hdiff
      simpa using hc.symm
    dsimp [d₁, d₂] at h0 h1
    have hz0 : triangleSignedArea2 v₀ v₁ v₂ * (z₁ 0 - z₂ 0) = 0 := by
      rw [triangleSignedArea2_def]
      linear_combination (v₂ 1 - v₀ 1) * h0 - (v₂ 0 - v₀ 0) * h1
    have hz1 : triangleSignedArea2 v₀ v₁ v₂ * (z₁ 1 - z₂ 1) = 0 := by
      rw [triangleSignedArea2_def]
      linear_combination -(v₁ 1 - v₀ 1) * h0 + (v₁ 0 - v₀ 0) * h1
    have e0 : z₁ 0 = z₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hD)
    have e1 : z₁ 1 = z₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left hD)
    ext i
    fin_cases i <;> assumption
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      triangleSignedArea2 v₀ v₁ v₂ := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Matrix.det_fin_two]
    have hA0 : A (b 0) = d₁ := by
      ext i
      simp [b, A]
    have hA1 : A (b 1) = d₂ := by
      ext i
      simp [b, A]
    have hm00 : LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        0 0 = d₁ 0 := by
      rw [LinearMap.toMatrix_apply]
      change (b.repr (A (b 0))) 0 = d₁ 0
      rw [hA0, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    have hm10 : LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        1 0 = d₁ 1 := by
      rw [LinearMap.toMatrix_apply]
      change (b.repr (A (b 0))) 1 = d₁ 1
      rw [hA0, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    have hm01 : LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        0 1 = d₂ 0 := by
      rw [LinearMap.toMatrix_apply]
      change (b.repr (A (b 1))) 0 = d₂ 0
      rw [hA1, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    have hm11 : LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        1 1 = d₂ 1 := by
      rw [LinearMap.toMatrix_apply]
      change (b.repr (A (b 1))) 1 = d₂ 1
      rw [hA1, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hm00, hm10, hm01, hm11, triangleSignedArea2_def]
    dsimp [d₁, d₂]
    ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hS_meas hderiv hInj f
  rw [← himg, hcov]
  have hdet_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      |A.det| • f (Φ z) = |triangleSignedArea2 v₀ v₁ v₂| * f (Φ z) := by
    intro z
    change |LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| •
        f (Φ z) =
      |triangleSignedArea2 v₀ v₁ v₂| * f (Φ z)
    rw [hdet, smul_eq_mul]
  simp_rw [hdet_eq, MeasureTheory.integral_const_mul]
  congr 1
  have hpre := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun q : ℝ × ℝ ↦ f (v₀ + q.1 • d₁ + q.2 • d₂)) standardSimplex2
  change (∫ z in S_eucl, f (Φ z) ∂MeasureTheory.volume) =
    ∫ q in standardSimplex2, f (v₀ + q.1 • d₁ + q.2 • d₂) ∂MeasureTheory.volume
  rw [← hpre]
  refine MeasureTheory.setIntegral_congr_fun hS_meas fun z _ ↦ ?_
  rw [hΦ_eq z, he_apply]

private lemma simplex_setIntegral_fubini_st {h : ℝ × ℝ → ℝ} (hc : Continuous h) :
    ∫ q in standardSimplex2, h q ∂(MeasureTheory.volume.prod MeasureTheory.volume) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), h (s, t) := by
  have hint_on : MeasureTheory.IntegrableOn h standardSimplex2
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hc.continuousOn.integrableOn_compact standardSimplex2_isCompact
  have hint : MeasureTheory.Integrable (standardSimplex2.indicator h)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hint_on.integrable_indicator standardSimplex2_isCompact.measurableSet
  rw [← MeasureTheory.integral_indicator standardSimplex2_isCompact.measurableSet,
    MeasureTheory.integral_prod _ hint]
  have houter : ∀ s : ℝ,
      (∫ t : ℝ, standardSimplex2.indicator h (s, t)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ ∫ t in (0 : ℝ)..(1 - s), h (s, t)) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have heq_set : (fun t : ℝ ↦ standardSimplex2.indicator h (s, t)) =
          (Set.Icc (0 : ℝ) (1 - s)).indicator (fun t ↦ h (s, t)) := by
        ext t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
        · have hst : (s, t) ∈ standardSimplex2 := ⟨hs.1, ht.1, by linarith [ht.2]⟩
          rw [Set.indicator_of_mem hst, Set.indicator_of_mem ht]
        · have hst : (s, t) ∉ standardSimplex2 := by
            rintro ⟨_, h1, h2⟩
            exact ht ⟨h1, by linarith⟩
          rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem ht]
      rw [heq_set, MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    · rw [Set.indicator_of_notMem hs]
      have hzero : (fun t : ℝ ↦ standardSimplex2.indicator h (s, t)) = 0 := by
        ext t
        have hst : (s, t) ∉ standardSimplex2 := by
          rintro ⟨h1, h2, h3⟩
          exact hs ⟨h1, by linarith⟩
        simp [Set.indicator_of_notMem hst]
      simp [hzero]
  simp_rw [houter, MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma simplex_setIntegral_fubini_ts {h : ℝ × ℝ → ℝ} (hc : Continuous h) :
    ∫ q in standardSimplex2, h q ∂(MeasureTheory.volume.prod MeasureTheory.volume) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), h (s, t) := by
  have hint_on : MeasureTheory.IntegrableOn h standardSimplex2
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hc.continuousOn.integrableOn_compact standardSimplex2_isCompact
  have hint : MeasureTheory.Integrable (standardSimplex2.indicator h)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hint_on.integrable_indicator standardSimplex2_isCompact.measurableSet
  rw [← MeasureTheory.integral_indicator standardSimplex2_isCompact.measurableSet,
    MeasureTheory.integral_prod_symm _ hint]
  have houter : ∀ t : ℝ,
      (∫ s : ℝ, standardSimplex2.indicator h (s, t)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ ∫ s in (0 : ℝ)..(1 - t), h (s, t)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have heq_set : (fun s : ℝ ↦ standardSimplex2.indicator h (s, t)) =
          (Set.Icc (0 : ℝ) (1 - t)).indicator (fun s ↦ h (s, t)) := by
        ext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) (1 - t)
        · have hst : (s, t) ∈ standardSimplex2 := ⟨hs.1, ht.1, by linarith [hs.2]⟩
          rw [Set.indicator_of_mem hst, Set.indicator_of_mem hs]
        · have hst : (s, t) ∉ standardSimplex2 := by
            rintro ⟨h1, _, h2⟩
            exact hs ⟨h1, by linarith⟩
          rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hs]
      rw [heq_set, MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2)]
    · rw [Set.indicator_of_notMem ht]
      have hzero : (fun s : ℝ ↦ standardSimplex2.indicator h (s, t)) = 0 := by
        ext s
        have hst : (s, t) ∉ standardSimplex2 := by
          rintro ⟨h1, h2, h3⟩
          exact ht ⟨h2, by linarith⟩
        simp [Set.indicator_of_notMem hst]
      simp [hzero]
  simp_rw [houter, MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Coordinate divergence theorem for any $C^1$ planar vector field $(F_0, F_1)$ on a
non-degenerate triangle $T = \mathrm{conv}\{v_0, v_1, v_2\}$:
$$\int_T (\partial_0 F_0 + \partial_1 F_1)\,dy = \int_{\partial T} F \cdot \nu\,dS.$$ -/
theorem triangle_div_eq_boundary_flux_coord
    (F₀ F₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (hF0 : ContDiff ℝ 1 F₀) (hF1 : ContDiff ℝ 1 F₁)
    (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (hD : triangleSignedArea2 v₀ v₁ v₂ ≠ 0) :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let s : ℝ := if 0 ≤ triangleSignedArea2 v₀ v₁ v₂ then 1 else -1
    ∫ y in triangleDomain v₀ v₁ v₂, (fderiv ℝ F₀ y e₀ + fderiv ℝ F₁ y e₁) ∂MeasureTheory.volume =
      (∫ r in (0 : ℝ)..1,
          inner ℝ !₂[F₀ ((1 - r) • v₀ + r • v₁), F₁ ((1 - r) • v₀ + r • v₁)]
            (triangleEdgeOutwardNormal s v₀ v₁) * ‖v₁ - v₀‖) +
        (∫ r in (0 : ℝ)..1,
          inner ℝ !₂[F₀ ((1 - r) • v₁ + r • v₂), F₁ ((1 - r) • v₁ + r • v₂)]
            (triangleEdgeOutwardNormal s v₁ v₂) * ‖v₂ - v₁‖) +
        (∫ r in (0 : ℝ)..1,
          inner ℝ !₂[F₀ ((1 - r) • v₂ + r • v₀), F₁ ((1 - r) • v₂ + r • v₀)]
            (triangleEdgeOutwardNormal s v₂ v₀) * ‖v₀ - v₂‖) := by
  intro e₀ e₁ s
  let d₁ : EuclideanSpace ℝ (Fin 2) := v₁ - v₀
  let d₂ : EuclideanSpace ℝ (Fin 2) := v₂ - v₀
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ v₀ + q.1 • d₁ + q.2 • d₂
  have hΦ_cont : Continuous Φ :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  let Ftilde : ℝ × ℝ → ℝ := fun q ↦ d₂ 1 * F₀ (Φ q) - d₂ 0 * F₁ (Φ q)
  let Gtilde : ℝ × ℝ → ℝ := fun q ↦ -d₁ 1 * F₀ (Φ q) + d₁ 0 * F₁ (Φ q)
  let Fs : ℝ × ℝ → ℝ := fun q ↦
    d₂ 1 * fderiv ℝ F₀ (Φ q) d₁ - d₂ 0 * fderiv ℝ F₁ (Φ q) d₁
  let Gt : ℝ × ℝ → ℝ := fun q ↦
    -d₁ 1 * fderiv ℝ F₀ (Φ q) d₂ + d₁ 0 * fderiv ℝ F₁ (Φ q) d₂
  have hF0_diff : Differentiable ℝ F₀ := hF0.differentiable (by norm_num)
  have hF1_diff : Differentiable ℝ F₁ := hF1.differentiable (by norm_num)
  have hFs_cont : Continuous Fs :=
    (continuous_const.mul
      (((hF0.continuous_fderiv (by norm_num)).comp hΦ_cont).clm_apply continuous_const)).sub
      (continuous_const.mul
        (((hF1.continuous_fderiv (by norm_num)).comp hΦ_cont).clm_apply continuous_const))
  have hGt_cont : Continuous Gt :=
    (continuous_const.mul
      (((hF0.continuous_fderiv (by norm_num)).comp hΦ_cont).clm_apply continuous_const)).add
      (continuous_const.mul
        (((hF1.continuous_fderiv (by norm_num)).comp hΦ_cont).clm_apply continuous_const))
  have hFtilde_cont : Continuous Ftilde :=
    (continuous_const.mul ((hF0.continuous (n := 1)).comp hΦ_cont)).sub
      (continuous_const.mul ((hF1.continuous (n := 1)).comp hΦ_cont))
  have hGtilde_cont : Continuous Gtilde :=
    (continuous_const.mul ((hF0.continuous (n := 1)).comp hΦ_cont)).add
      (continuous_const.mul ((hF1.continuous (n := 1)).comp hΦ_cont))
  have hFs_deriv : ∀ s₀ t₀ : ℝ, HasDerivAt (fun s₁ ↦ Ftilde (s₁, t₀)) (Fs (s₀, t₀)) s₀ := by
    intro s₀ t₀
    have hΦ_s : HasDerivAt (fun s₁ ↦ Φ (s₁, t₀)) d₁ s₀ := by
      have hc := ((hasDerivAt_const s₀ v₀).add ((hasDerivAt_id s₀).smul_const d₁)).add
        (hasDerivAt_const s₀ (t₀ • d₂))
      convert hc using 1
      · funext s₁
        simp [Φ]
      · simp
    have h0 := (hF0_diff (Φ (s₀, t₀))).hasFDerivAt.comp_hasDerivAt s₀ hΦ_s
    have h1 := (hF1_diff (Φ (s₀, t₀))).hasFDerivAt.comp_hasDerivAt s₀ hΦ_s
    exact (h0.const_mul (d₂ 1)).sub (h1.const_mul (d₂ 0))
  have hGt_deriv : ∀ s₀ t₀ : ℝ, HasDerivAt (fun t₁ ↦ Gtilde (s₀, t₁)) (Gt (s₀, t₀)) t₀ := by
    intro s₀ t₀
    have hΦ_t : HasDerivAt (fun t₁ ↦ Φ (s₀, t₁)) d₂ t₀ := by
      have hc := (hasDerivAt_const t₀ (v₀ + s₀ • d₁)).add ((hasDerivAt_id t₀).smul_const d₂)
      convert hc using 1
      · funext t₁
        simp [Φ]
      · simp
    have h0 := (hF0_diff (Φ (s₀, t₀))).hasFDerivAt.comp_hasDerivAt t₀ hΦ_t
    have h1 := (hF1_diff (Φ (s₀, t₀))).hasFDerivAt.comp_hasDerivAt t₀ hΦ_t
    exact (h0.const_mul (-d₁ 1)).add (h1.const_mul (d₁ 0))
  have hd_decomp : ∀ v : EuclideanSpace ℝ (Fin 2), v = v 0 • e₀ + v 1 • e₁ := by
    intro v
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hpt : ∀ q : ℝ × ℝ, Fs q + Gt q =
      triangleSignedArea2 v₀ v₁ v₂ * (fderiv ℝ F₀ (Φ q) e₀ + fderiv ℝ F₁ (Φ q) e₁) := by
    intro q
    have hf0_1 : fderiv ℝ F₀ (Φ q) d₁ =
        d₁ 0 * fderiv ℝ F₀ (Φ q) e₀ + d₁ 1 * fderiv ℝ F₀ (Φ q) e₁ := by
      nth_rw 1 [hd_decomp d₁]
      simp
    have hf0_2 : fderiv ℝ F₀ (Φ q) d₂ =
        d₂ 0 * fderiv ℝ F₀ (Φ q) e₀ + d₂ 1 * fderiv ℝ F₀ (Φ q) e₁ := by
      nth_rw 1 [hd_decomp d₂]
      simp
    have hf1_1 : fderiv ℝ F₁ (Φ q) d₁ =
        d₁ 0 * fderiv ℝ F₁ (Φ q) e₀ + d₁ 1 * fderiv ℝ F₁ (Φ q) e₁ := by
      nth_rw 1 [hd_decomp d₁]
      simp
    have hf1_2 : fderiv ℝ F₁ (Φ q) d₂ =
        d₂ 0 * fderiv ℝ F₁ (Φ q) e₀ + d₂ 1 * fderiv ℝ F₁ (Φ q) e₁ := by
      nth_rw 1 [hd_decomp d₂]
      simp
    dsimp [Fs, Gt]
    rw [hf0_1, hf0_2, hf1_1, hf1_2, triangleSignedArea2_def]
    dsimp [d₁, d₂]
    ring
  have hS_fs :
      ∫ q in standardSimplex2, Fs q ∂(MeasureTheory.volume.prod MeasureTheory.volume) =
        (∫ r in (0 : ℝ)..1, Ftilde (r, 1 - r)) - ∫ r in (0 : ℝ)..1, Ftilde (0, r) := by
    rw [simplex_setIntegral_fubini_ts hFs_cont]
    have hinner : ∀ t : ℝ,
        (∫ s₁ in (0 : ℝ)..(1 - t), Fs (s₁, t)) = Ftilde (1 - t, t) - Ftilde (0, t) := fun t ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s₁ _ ↦ hFs_deriv s₁ t)
        ((hFs_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (1 - t))
    simp_rw [hinner]
    have hcA : IntervalIntegrable (fun t : ℝ ↦ Ftilde (1 - t, t)) MeasureTheory.volume 0 1 :=
      (hFtilde_cont.comp
        ((continuous_const.sub continuous_id).prodMk continuous_id)).intervalIntegrable 0 1
    have hcB : IntervalIntegrable (fun t : ℝ ↦ Ftilde (0, t)) MeasureTheory.volume 0 1 :=
      (hFtilde_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hcA hcB]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ Ftilde (r, 1 - r)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simpa [sub_sub_cancel] using hsub
  have hS_gt :
      ∫ q in standardSimplex2, Gt q ∂(MeasureTheory.volume.prod MeasureTheory.volume) =
        (∫ r in (0 : ℝ)..1, Gtilde (r, 1 - r)) - ∫ r in (0 : ℝ)..1, Gtilde (r, 0) := by
    rw [simplex_setIntegral_fubini_st hGt_cont]
    have hinner : ∀ s₁ : ℝ,
        (∫ t₁ in (0 : ℝ)..(1 - s₁), Gt (s₁, t₁)) = Gtilde (s₁, 1 - s₁) - Gtilde (s₁, 0) :=
      fun s₁ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t₁ _ ↦ hGt_deriv s₁ t₁)
        ((hGt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (1 - s₁))
    simp_rw [hinner]
    have hcA : IntervalIntegrable (fun r : ℝ ↦ Gtilde (r, 1 - r)) MeasureTheory.volume 0 1 :=
      (hGtilde_cont.comp
        (continuous_id.prodMk (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    have hcB : IntervalIntegrable (fun r : ℝ ↦ Gtilde (r, 0)) MeasureTheory.volume 0 1 :=
      (hGtilde_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hcA hcB]
  have hS_sum :
      ∫ q in standardSimplex2,
          triangleSignedArea2 v₀ v₁ v₂ * (fderiv ℝ F₀ (Φ q) e₀ + fderiv ℝ F₁ (Φ q) e₁)
          ∂(MeasureTheory.volume.prod MeasureTheory.volume) =
        ((∫ r in (0 : ℝ)..1, Ftilde (r, 1 - r) + Gtilde (r, 1 - r)) -
          ∫ r in (0 : ℝ)..1, Gtilde (r, 0)) - ∫ r in (0 : ℝ)..1, Ftilde (0, r) := by
    simp_rw [← hpt]
    rw [MeasureTheory.integral_add
      (hFs_cont.continuousOn.integrableOn_compact standardSimplex2_isCompact)
      (hGt_cont.continuousOn.integrableOn_compact standardSimplex2_isCompact),
      hS_fs, hS_gt]
    have hc1 : IntervalIntegrable (fun r : ℝ ↦ Ftilde (r, 1 - r)) MeasureTheory.volume 0 1 :=
      (hFtilde_cont.comp
        (continuous_id.prodMk (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun r : ℝ ↦ Gtilde (r, 1 - r)) MeasureTheory.volume 0 1 :=
      (hGtilde_cont.comp
        (continuous_id.prodMk (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hc1 hc2]
    ring
  have hLHS_cov :
      ∫ y in triangleDomain v₀ v₁ v₂, (fderiv ℝ F₀ y e₀ + fderiv ℝ F₁ y e₁) ∂MeasureTheory.volume =
        s * ∫ q in standardSimplex2,
            triangleSignedArea2 v₀ v₁ v₂ * (fderiv ℝ F₀ (Φ q) e₀ + fderiv ℝ F₁ (Φ q) e₁)
            ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [triangle_setIntegral_eq_simplex v₀ v₁ v₂ hD, MeasureTheory.integral_const_mul]
    have hΦ_pt : ∀ q : ℝ × ℝ, v₀ + q.1 • (v₁ - v₀) + q.2 • (v₂ - v₀) = Φ q := fun _ ↦ rfl
    simp_rw [hΦ_pt]
    have hsD : s * triangleSignedArea2 v₀ v₁ v₂ = |triangleSignedArea2 v₀ v₁ v₂| := by
      dsimp [s]
      by_cases hd : 0 ≤ triangleSignedArea2 v₀ v₁ v₂
      · simp [hd, abs_of_nonneg hd]
      · simp [hd, abs_of_neg (lt_of_not_ge hd)]
    rw [← hsD, mul_assoc]
  have hedge_pt : ∀ (a b : EuclideanSpace ℝ (Fin 2)), b - a ≠ 0 →
      ∀ y : EuclideanSpace ℝ (Fin 2),
        inner ℝ !₂[F₀ y, F₁ y] (triangleEdgeOutwardNormal s a b) * ‖b - a‖ =
          s * ((b 1 - a 1) * F₀ y - (b 0 - a 0) * F₁ y) := by
    intro a b hne y
    have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [triangleEdgeOutwardNormal_def, real_inner_smul_right, euclid2_inner_eq_sum,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hn]
    ring
  have hne01 : v₁ - v₀ ≠ 0 := sub_ne_zero_of_signedArea2_ne_zero hD
  have hne12 : v₂ - v₁ ≠ 0 :=
    sub_ne_zero_of_signedArea2_ne_zero (by rwa [triangleSignedArea2_cyclic₁])
  have hne20 : v₀ - v₂ ≠ 0 :=
    sub_ne_zero_of_signedArea2_ne_zero (by rwa [triangleSignedArea2_cyclic₂])
  have hE01 :
      (∫ r in (0 : ℝ)..1,
          inner ℝ !₂[F₀ ((1 - r) • v₀ + r • v₁), F₁ ((1 - r) • v₀ + r • v₁)]
            (triangleEdgeOutwardNormal s v₀ v₁) * ‖v₁ - v₀‖) =
        s * (-∫ r in (0 : ℝ)..1, Gtilde (r, 0)) := by
    simp_rw [hedge_pt v₀ v₁ hne01, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hp : (1 - r) • v₀ + r • v₁ = Φ (r, 0) := by
      simp only [Φ, d₁, d₂]
      module
    rw [hp]
    simp [Gtilde, d₁]
    ring
  have hE12 :
      (∫ r in (0 : ℝ)..1,
          inner ℝ !₂[F₀ ((1 - r) • v₁ + r • v₂), F₁ ((1 - r) • v₁ + r • v₂)]
            (triangleEdgeOutwardNormal s v₁ v₂) * ‖v₂ - v₁‖) =
        s * ∫ r in (0 : ℝ)..1, (Ftilde (r, 1 - r) + Gtilde (r, 1 - r)) := by
    simp_rw [hedge_pt v₁ v₂ hne12, intervalIntegral.integral_const_mul]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦
        (v₂ 1 - v₁ 1) * F₀ (r • v₁ + (1 - r) • v₂) -
          (v₂ 0 - v₁ 0) * F₁ (r • v₁ + (1 - r) • v₂))
      (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    have hrev :
        (∫ r in (0 : ℝ)..1,
          (v₂ 1 - v₁ 1) * F₀ ((1 - r) • v₁ + r • v₂) -
            (v₂ 0 - v₁ 0) * F₁ ((1 - r) • v₁ + r • v₂)) =
          ∫ r in (0 : ℝ)..1,
            (v₂ 1 - v₁ 1) * F₀ (r • v₁ + (1 - r) • v₂) -
              (v₂ 0 - v₁ 0) * F₁ (r • v₁ + (1 - r) • v₂) := by
      simpa [sub_sub_cancel] using hcomp
    rw [hrev]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hp : r • v₁ + (1 - r) • v₂ = Φ (r, 1 - r) := by
      simp only [Φ, d₁, d₂]
      module
    rw [hp]
    simp [Ftilde, Gtilde, d₁, d₂]
    ring
  have hE20 :
      (∫ r in (0 : ℝ)..1,
          inner ℝ !₂[F₀ ((1 - r) • v₂ + r • v₀), F₁ ((1 - r) • v₂ + r • v₀)]
            (triangleEdgeOutwardNormal s v₂ v₀) * ‖v₀ - v₂‖) =
        s * (-∫ r in (0 : ℝ)..1, Ftilde (0, r)) := by
    simp_rw [hedge_pt v₂ v₀ hne20, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦
        (v₀ 1 - v₂ 1) * F₀ (r • v₂ + (1 - r) • v₀) -
          (v₀ 0 - v₂ 0) * F₁ (r • v₂ + (1 - r) • v₀))
      (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    have hrev :
        (∫ r in (0 : ℝ)..1,
          (v₀ 1 - v₂ 1) * F₀ ((1 - r) • v₂ + r • v₀) -
            (v₀ 0 - v₂ 0) * F₁ ((1 - r) • v₂ + r • v₀)) =
          ∫ r in (0 : ℝ)..1,
            (v₀ 1 - v₂ 1) * F₀ (r • v₂ + (1 - r) • v₀) -
              (v₀ 0 - v₂ 0) * F₁ (r • v₂ + (1 - r) • v₀) := by
      simpa [sub_sub_cancel] using hcomp
    rw [hrev]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hp : r • v₂ + (1 - r) • v₀ = Φ (0, r) := by
      simp only [Φ, d₁, d₂]
      module
    rw [hp]
    simp [Ftilde, d₂]
    ring
  rw [hLHS_cov, hS_sum, hE01, hE12, hE20]
  ring

end Papers.arxiv_2608_00293
