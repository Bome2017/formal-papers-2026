module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.GraphFlatness
public import Papers.arxiv_2609_27646.VariableReturnsModel

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euler Identities, Hessian Rank Bridge, and Effective Two-Input Sufficiency

Formalization of Euler's radial identities (`\eqref{euler-hessian}`), the Hessian-gradient
rank bridge, and Proposition 6.1 from Section 6 of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
Turki,
Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`).

## Main declarations

- **Hessian-gradient bridge**: `Papers.arxiv_2609_27646.inner_fderiv_gradient_eq`,
  `Papers.arxiv_2609_27646.rank_fderiv_gradient_eq_rank_hessianMatrix`,
  `Papers.arxiv_2609_27646.hessianMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2609_27646.exists_smul_of_rank_le_one`.
- **Euler identities (`\eqref{euler-hessian}`)**:
  `Papers.arxiv_2609_27646.IsHomogeneousOn.fderiv_apply_self_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.inner_gradient_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.fderiv_fderiv_apply_self_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.hessianMatrix_mulVec_self_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.fderiv_gradient_apply_self_eq`.
- **Effective two-dimensional sufficiency**:
  `Papers.arxiv_2609_27646.isFlatGraphOn_comp_linear_fin_two`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 6, lines 1386–1437):
- `\label{prop:effective-two}`: `Papers.arxiv_2609_27646.isFlatGraphOn_comp_linear_fin_two`.
- `\eqref{euler-hessian}`: `Papers.arxiv_2609_27646.IsHomogeneousOn.fderiv_apply_self_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.inner_gradient_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.fderiv_fderiv_apply_self_eq`,
  `Papers.arxiv_2609_27646.IsHomogeneousOn.hessianMatrix_mulVec_self_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Filter Matrix Module Set Topology
open TauCeti.PDE (hessianMatrix hessianMatrix_apply hessianMatrix_isSymm)
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

/-! ### Part 1: Hessian-gradient rank bridge and Euler identities -/

section EulerAndRankBridge

/-- Inner-product identification of the derivative of the gradient with the second Fréchet
derivative: `⟪D(∇ F)(x)(u), v⟫_ℝ = D²F(x)(u, v)`. -/
theorem inner_fderiv_gradient_eq {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x u v : EuclideanSpace ℝ (Fin n)} :
    ⟪fderiv ℝ (∇ F) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ F) x u v := by
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hGrad : ∇ F = L₁ ∘ fderiv ℝ F := by
    funext y
    rfl
  have hFd : fderiv ℝ F = L₂ ∘ ∇ F := by
    funext y
    ext w
    change (fderiv ℝ F y) w = ⟪∇ F y, w⟫_ℝ
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).symm
  have hCLM : fderiv ℝ (∇ F) x = L₁ ∘L fderiv ℝ (fderiv ℝ F) x := by
    by_cases hdiff : DifferentiableAt ℝ (fderiv ℝ F) x
    · rw [hGrad]
      exact (L₁.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    · have hndiff : ¬ DifferentiableAt ℝ (∇ F) x := by
        intro hg
        exact hdiff (hFd ▸ L₂.differentiableAt.comp x hg)
      rw [fderiv_zero_of_not_differentiableAt hndiff, fderiv_zero_of_not_differentiableAt hdiff,
        ContinuousLinearMap.comp_zero]
  rw [hCLM]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (fderiv ℝ F) x u), v⟫_ℝ = fderiv ℝ (fderiv ℝ F) x u v
  exact InnerProductSpace.toDual_symm_apply

/-- Rank identification between `D(∇ F)(x)` and `TauCeti.PDE.hessianMatrix F x`. -/
theorem rank_fderiv_gradient_eq_rank_hessianMatrix {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap) =
      (hessianMatrix F x).rank := by
  let H : Matrix (Fin n) (Fin n) ℝ := hessianMatrix F x
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (∇ F) x).toLinearMap = Hᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply]
    change (b.repr (fderiv ℝ (∇ F) x (b j))) i = hessianMatrix F x j i
    rw [EuclideanSpace.basisFun_repr, hessianMatrix_apply, ← inner_fderiv_gradient_eq]
    have hb_j : b j = EuclideanSpace.single j (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    have hinner : ((fderiv ℝ (∇ F) x) (b j)) i =
        ⟪(fderiv ℝ (∇ F) x) (EuclideanSpace.single j (1 : ℝ)),
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [hb_j, EuclideanSpace.inner_single_right]
      simp
    exact hinner
  rw [← LinearMap.rank_toMatrix (fderiv ℝ (∇ F) x).toLinearMap b.toBasis b.toBasis, hmat,
    Matrix.rank_transpose]

private lemma basis_expand_euclidean_cls {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma fderiv_gradient_apply_eq_zero_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x u : EuclideanSpace ℝ (Fin n)} :
    fderiv ℝ (∇ F) x u = 0 ↔ ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ F) x u v = 0 := by
  constructor
  · intro h v
    rw [← inner_fderiv_gradient_eq, h, inner_zero_left]
  · intro h
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_fderiv_gradient_eq, h v, inner_zero_left]

private lemma hessianMatrix_mulVec_apply {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x u : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    ((hessianMatrix F x) *ᵥ WithLp.ofLp u) i =
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single i 1) u := by
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [basis_expand_euclidean_cls u]
  simp only [map_sum, map_smul, smul_eq_mul, hessianMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Kernel correspondence between `TauCeti.PDE.hessianMatrix F x` and `fderiv ℝ (∇ F) x` when
`F` is `C²` at `x`. -/
theorem hessianMatrix_mulVec_eq_zero_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x u : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) :
    (hessianMatrix F x) *ᵥ WithLp.ofLp u = 0 ↔ fderiv ℝ (∇ F) x u = 0 := by
  rw [fderiv_gradient_apply_eq_zero_iff]
  constructor
  · intro hmul v
    have hbasis : ∀ i : Fin n, fderiv ℝ (fderiv ℝ F) x u (EuclideanSpace.single i 1) = 0 := by
      intro i
      rw [(hF.isSymmSndFDerivAt (by simp)).eq u (EuclideanSpace.single i 1),
        ← hessianMatrix_mulVec_apply i, hmul, Pi.zero_apply]
    conv_lhs => rw [basis_expand_euclidean_cls v]
    simp only [map_sum, map_smul, smul_eq_mul, hbasis, mul_zero, Finset.sum_const_zero]
  · intro hf
    ext i
    rw [Pi.zero_apply, hessianMatrix_mulVec_apply i, (hF.isSymmSndFDerivAt (by simp)).eq]
    exact hf (EuclideanSpace.single i 1)

/-- If `(hessianMatrix F x).rank ≤ 1` and `w₀ ≠ 0` lies in the range of `fderiv ℝ (∇ F) x`, then
every image vector of `fderiv ℝ (∇ F) x` is a scalar multiple of `w₀`. -/
theorem exists_smul_of_rank_le_one {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hrank : (hessianMatrix F x).rank ≤ 1)
    {w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ∈ LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap)
    (hne : w₀ ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, fderiv ℝ (∇ F) x v = c • w₀ := by
  have hr : Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap) = 1 := by
    refine le_antisymm ?_ ?_
    · rwa [rank_fderiv_gradient_eq_rank_hessianMatrix]
    · have hneBot : LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap ≠ ⊥ := by
        intro hbot
        apply hne
        rw [← Submodule.mem_bot (R := ℝ), ← hbot]
        exact hw₀
      exact Nat.one_le_iff_ne_zero.mpr (Submodule.finrank_eq_zero.not.mpr hneBot)
  have hEq : LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap = Submodule.span ℝ {w₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hr hw₀ hne
  have hvMem : fderiv ℝ (∇ F) x v ∈ Submodule.span ℝ {w₀} := by
    rw [← hEq]
    exact LinearMap.mem_range_self _ v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvMem
  exact ⟨c, hc.symm⟩

/-- **Euler's identity (Fréchet derivative form)**: if `U ⊆ ℝⁿ` is open and `F` is differentiable
at `x ∈ U` and relatively homogeneous of degree `β` on `U`, then `DF(x)(x) = β * F x`. -/
theorem IsHomogeneousOn.fderiv_apply_self_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hHom : IsHomogeneousOn U β F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hDiff : DifferentiableAt ℝ F x) :
    fderiv ℝ F x x = β * F x := by
  have hMem : (fun t : ℝ ↦ t • x) ⁻¹' U ∩ Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := by
    refine inter_mem ?_ (isOpen_Ioi.mem_nhds zero_lt_one)
    exact ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hx))
  have hEv : (fun t : ℝ ↦ F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ β * F x :=
    Filter.eventually_of_mem hMem fun t ht ↦ hHom x hx t ht.2 ht.1
  have hL : HasDerivAt (fun t : ℝ ↦ F (t • x)) (fderiv ℝ F x x) 1 := by
    have hRay : HasDerivAt (fun t : ℝ ↦ t • x) x (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hF1 : HasFDerivAt F (fderiv ℝ F x) ((1 : ℝ) • x) := by
      simpa [one_smul] using hDiff.hasFDerivAt
    exact hF1.comp_hasDerivAt 1 hRay
  have hR : HasDerivAt (fun t : ℝ ↦ t ^ β * F x) (β * F x) 1 := by
    have hPow := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := β) (Or.inl one_ne_zero)
    simpa using hPow.mul_const (F x)
  exact (hL.congr_of_eventuallyEq hEv.symm).unique hR

/-- **Euler's identity (inner-product gradient form)**:
`⟪x, ∇ F x⟫_ℝ = β * F x`. -/
theorem IsHomogeneousOn.inner_gradient_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hHom : IsHomogeneousOn U β F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hDiff : DifferentiableAt ℝ F x) :
    ⟪x, ∇ F x⟫_ℝ = β * F x := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  exact hHom.fderiv_apply_self_eq hU hx hDiff

/-- **Hessian-radial identity (Fréchet form)**: if `U ⊆ ℝⁿ` is open and
`F` is `C²` on `U` and relatively homogeneous of degree `β` on `U`, then
`D²F(x)(x) = (β - 1) • DF(x)` at every `x ∈ U`. -/
theorem IsHomogeneousOn.fderiv_fderiv_apply_self_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hHom : IsHomogeneousOn U β F)
    (hF : ContDiffOn ℝ 2 F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ F) x x = (β - 1) • fderiv ℝ F x := by
  have hDiffOn : DifferentiableOn ℝ F U := hF.differentiableOn (by decide)
  have hEv : (fun y ↦ fderiv ℝ F y y) =ᶠ[𝓝 x] fun y ↦ β * F y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
      hHom.fderiv_apply_self_eq hU hy (hDiffOn.differentiableAt (hU.mem_nhds hy))
  have hF_at : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
  have hFd_diff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hId_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y) x :=
    differentiableAt_id
  have hL : HasFDerivAt (fun y ↦ fderiv ℝ F y y)
      (fderiv ℝ F x + (fderiv ℝ (fderiv ℝ F) x).flip x) x := by
    simpa [ContinuousLinearMap.comp_id] using
      hFd_diff.hasFDerivAt.clm_apply hId_diff.hasFDerivAt
  have hR : HasFDerivAt (fun y ↦ β * F y) (β • fderiv ℝ F x) x :=
    ((hF_at.differentiableAt (by decide)).hasFDerivAt).const_mul β
  have hEq : fderiv ℝ F x + (fderiv ℝ (fderiv ℝ F) x).flip x = β • fderiv ℝ F x :=
    (hL.congr_of_eventuallyEq hEv.symm).unique hR
  ext v
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hEq
  simp only [add_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul] at hv
  rw [(hF_at.isSymmSndFDerivAt (by simp)).eq v x] at hv
  change fderiv ℝ (fderiv ℝ F) x x v = ((β - 1) • fderiv ℝ F x) v
  simp only [smul_apply, smul_eq_mul]
  linarith

/-- **Hessian-radial identity (matrix form)**:
`hessianMatrix F x *ᵥ WithLp.ofLp x = (β - 1) • WithLp.ofLp (∇ F x)`. -/
theorem IsHomogeneousOn.hessianMatrix_mulVec_self_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hHom : IsHomogeneousOn U β F)
    (hF : ContDiffOn ℝ 2 F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    hessianMatrix F x *ᵥ WithLp.ofLp x = (β - 1) • WithLp.ofLp (∇ F x) := by
  have hF_at : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
  have hRadial := hHom.fderiv_fderiv_apply_self_eq hU hF hx
  ext i
  rw [hessianMatrix_mulVec_apply i, Pi.smul_apply, smul_eq_mul,
    (hF_at.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1) x, hRadial]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  have hi : (∇ F x) i = fderiv ℝ F x (EuclideanSpace.single i 1) := by
    have h1 := EuclideanSpace.inner_single_right i (1 : ℝ) (∇ F x)
    simp only [one_mul, RCLike.conj_to_real] at h1
    rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
  exact hi.symm

/-- **Gradient derivative radial identity**: for `U` open and `F ∈ C²(U)` relatively
homogeneous of degree `β`, `D(∇ F)(x)(x) = (β - 1) • ∇ F x`. -/
theorem IsHomogeneousOn.fderiv_gradient_apply_self_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {β : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hHom : IsHomogeneousOn U β F)
    (hF : ContDiffOn ℝ 2 F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    fderiv ℝ (∇ F) x x = (β - 1) • ∇ F x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_fderiv_gradient_eq, hHom.fderiv_fderiv_apply_self_eq hU hF hx, real_inner_smul_left]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  rw [gradient, InnerProductSpace.toDual_symm_apply]

end EulerAndRankBridge

/-! ### Part 2: Effective two-dimensional sufficiency (Proposition 6.1) -/

section PropositionEffectiveTwo

private lemma hessianMatrix_zero_of_isHomogeneousOn_one_at_zero
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : ContDiffOn ℝ 2 G W)
    (hHom : IsHomogeneousOn W 1 G) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ W) :
    hessianMatrix G 0 = 0 := by
  obtain ⟨r, hr, hrBall⟩ := Metric.isOpen_iff.mp hW 0 h0
  have hG_at0 : DifferentiableAt ℝ G 0 :=
    (hG.contDiffAt (hW.mem_nhds h0)).differentiableAt (by decide)
  have hG0 : G 0 = 0 := by
    have hScale := hHom 0 h0 (2 : ℝ) two_pos (by simpa using h0)
    rw [smul_zero, Real.rpow_one] at hScale
    linarith
  have hEq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, G y = fderiv ℝ G 0 y := by
    intro y hy
    have hyW : y ∈ W := hrBall hy
    have hRay : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
    have hPre : (fun t : ℝ ↦ t • y) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      hRay.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds h0)
    obtain ⟨δ, hδ, _⟩ := Metric.mem_nhds_iff.mp hPre
    have hTendsto1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (t • y) - G 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ G 0 y)) := by
      have hLine : HasDerivAt (fun t : ℝ ↦ t • y) y 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
      have hG0At : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • y) := by
        simpa [zero_smul] using hG_at0.hasFDerivAt
      have hDeriv0 : HasDerivAt (fun t : ℝ ↦ G (t • y)) (fderiv ℝ G 0 y) 0 :=
        hG0At.comp_hasDerivAt 0 hLine
      have hSlopeLim := hDeriv0.tendsto_slope_zero_right
      simpa [slope, vsub_eq_sub, smul_eq_mul, zero_smul, sub_zero] using hSlopeLim
    have hEv : (fun t : ℝ ↦ t⁻¹ * (G (t • y) - G 0)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ G y := by
      filter_upwards [inter_mem (Ioo_mem_nhdsGT hδ) (nhdsWithin_le_nhds hPre)] with t ht
      have htPos : 0 < t := ht.1.1
      have hty : t • y ∈ W := ht.2
      rw [hHom y hyW t htPos hty, Real.rpow_one, hG0, sub_zero, ← mul_assoc,
        inv_mul_cancel₀ htPos.ne', one_mul]
    have hTendsto2 : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (t • y) - G 0)) (𝓝[>] (0 : ℝ)) (𝓝 (G y)) :=
      tendsto_const_nhds.congr' hEv.symm
    exact tendsto_nhds_unique hTendsto2 hTendsto1
  have hEvBall : G =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] fun y ↦ fderiv ℝ G 0 y :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) hEq
  have hFdEv : fderiv ℝ G =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] fun _ ↦ fderiv ℝ G 0 := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr hEvBall] with y hy
    rw [hy.fderiv_eq, ContinuousLinearMap.fderiv]
  have hSnd0 : fderiv ℝ (fderiv ℝ G) 0 = 0 := by
    rw [hFdEv.fderiv_eq]
    exact fderiv_const_apply (fderiv ℝ G 0)
  ext i j
  rw [hessianMatrix_apply, hSnd0]
  simp

private lemma rank_hessianMatrix_degOne_fin_two_le_one
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : ContDiffOn ℝ 2 G W)
    (hHom : IsHomogeneousOn W 1 G) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ W) :
    (hessianMatrix G z).rank ≤ 1 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [hessianMatrix_zero_of_isHomogeneousOn_one_at_zero hW hG hHom hz]
    simp
  · have hKer : hessianMatrix G z *ᵥ WithLp.ofLp z = 0 := by
      have hRad := hHom.hessianMatrix_mulVec_self_eq hW hG hz
      simpa [sub_self] using hRad
    have hNotInj : ¬ Function.Injective (hessianMatrix G z).mulVec := by
      intro hInj
      apply hz0
      have hFun : WithLp.ofLp z = 0 := hInj (by simpa [Matrix.mulVec_zero] using hKer)
      ext i
      exact congrFun hFun i
    have hLt : (hessianMatrix G z).rank < 2 := by
      by_contra hGe
      have hEq : (hessianMatrix G z).rank = Fintype.card (Fin 2) :=
        le_antisymm (Matrix.rank_le_card_width _) (by simpa using not_lt.mp hGe)
      exact hNotInj ((Matrix.rank_eq_card_iff_mulVec_injective _).mp hEq)
    omega

/-- **Effective two-dimensional sufficiency**: if `V ⊆ ℝⁿ` and `W ⊆ ℝ²` are open,
`A : ℝⁿ →L[ℝ] ℝ²` maps `V` into `W`, and `G ∈ C²(W)` is relatively homogeneous of degree one on
`W`, then the graph hypersurface of `G ∘ A` is flat on `V`. -/
theorem isFlatGraphOn_comp_linear_fin_two {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hV : IsOpen V) (hW : IsOpen W) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : ContDiffOn ℝ 2 G W) (hAV : Set.MapsTo A V W)
    (hHom : IsHomogeneousOn W 1 G) :
    IsFlatGraphOn V (fun x ↦ G (A x)) := by
  let L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toLinearMap.toAffineMap
  have hL : Set.MapsTo L V W := hAV
  have hG_comp : ContDiffOn ℝ 2 (G ∘ L) V := hG.comp A.contDiff.contDiffOn hL
  rw [show (fun x ↦ G (A x)) = G ∘ L from rfl,
    isFlatGraphOn_iff_rank_hessianMatrix_le_one hV hG_comp]
  exact rank_hessianMatrix_comp_affine_le_one hW hG L hL fun z hz ↦
    rank_hessianMatrix_degOne_fin_two_le_one hW hG hHom hz

end PropositionEffectiveTwo

end

end Papers.arxiv_2609_27646
