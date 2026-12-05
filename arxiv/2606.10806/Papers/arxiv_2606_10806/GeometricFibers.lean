module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Chen, Xiang Jiang, "Moonshine: An
   Autonomous Mathematical Research Agent Centered on Conjecture Generation", arXiv:2606.10806
   (v1), https://arxiv.org/abs/2606.10806v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2606_10806.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Order.IntermediateValue

/-!
# Neural Jacobian Conjecture: Geometric-Topological Proof for Width `N = n + 1`

This module formalizes Section 3.2.3 (*Geometric-topological proof: the hidden-layer submanifold
and one-dimensional fibers*) of Xiaoyang Chen and Xiang Jiang, *Moonshine: An Autonomous
Mathematical Research Agent Centered on Conjecture Generation* (`arXiv:2606.10806v1`).

## Main declarations

* `unitCube`, `logitLevelSet`, `fiberInterval`: open unit cube `(0, 1)^N`, logit-coordinate
  defining functional `Φ(z) = λ · (logit(z) - c)`, and affine fiber interval
  `I_p = {t ∈ ℝ : p + t k ∈ (0, 1)^{n+1}}`.
* `AffineRidgeSigmoidNet.mem_hiddenManifold_iff_logitLevelSet_eq_zero`: level-set characterization
  `X_1 = {z ∈ (0, 1)^{n+1} : Φ(z) = 0}`.
* `tangentHidden`, `kernel_not_mem_tangentSpace`: Lemma 3.4, showing that the output kernel
  direction `k` is nowhere tangent to `X_1`.
* `hasDerivAt_logitLevelSet_line`, `pairing_inv_sigmoidDerivDiag_ne_zero`: derivative formula
  `g'(t_0) = λ · D(x_0)⁻¹ k` and nondegeneracy `g'(t_0) ≠ 0` at every zero of `g`.
* `det_mul_mul_eq_const_mul_det_mul_pairing`, `sign_det_mul_mul_eq_mul_sign_pairing`: Lemma 3.5,
  relating `det(A L B)` to `det L · (λ · L⁻¹ k)` and comparing their signs when `det L > 0`.
* `opposite_sign_deriv_of_adjacent_zeros`, `eq_zero_of_same_sign_deriv_at_zeros`: one-dimensional
  sign alternation of `g'` at adjacent nondegenerate zeros and isolation/uniqueness via compactness.
* `AffineRidgeSigmoidNet.injective_of_succ_width_geometric`: global injectivity of every
  positive-Jacobian affine-ridge sigmoid network of width `N = n + 1`.

## Source correspondence

* Section 3.2.3 (`arXiv:2606.10806v1`) -> `unitCube`, `logitLevelSet`, `fiberInterval`,
  `AffineRidgeSigmoidNet.mem_hiddenManifold_iff_logitLevelSet_eq_zero`.
* Section 3.2.3, Lemma 3.4 -> `tangentHidden`, `kernel_not_mem_tangentSpace`.
* Section 3.2.3, Lemma 3.5 -> `det_mul_mul_eq_const_mul_det_mul_pairing`,
  `sign_det_mul_mul_eq_mul_sign_pairing`.
* Section 3.2.3 -> `opposite_sign_deriv_of_adjacent_zeros`, `eq_zero_of_same_sign_deriv_at_zeros`,
  `AffineRidgeSigmoidNet.injective_of_succ_width_geometric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10806

open scoped Matrix Topology

/-! ### Helper lemmas for invertibility, rank, linear functionals, and sign -/

private lemma bijective_mulVecLin_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.det ≠ 0) : Function.Bijective M.mulVecLin := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.mk0 _ hM)
  rcases hu with ⟨u, rfl⟩
  refine ⟨fun v w hvw ↦ ?_, fun v ↦ ⟨(↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v, ?_⟩⟩
  · have hvw' : (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := hvw
    calc v = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑u) *ᵥ v := by simp
      _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((u : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec]
      _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
        rw [hvw']
      _ = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑u) *ᵥ w := by
        rw [Matrix.mulVec_mulVec]
      _ = w := by simp
  · calc (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)
        = ((u : Matrix (Fin n) (Fin n) ℝ) * ↑u⁻¹) *ᵥ v :=
          Matrix.mulVec_mulVec v _ _
      _ = v := by simp

private lemma det_ne_zero_of_injective_mulVecLin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hinj : Function.Injective M.mulVecLin) : M.det ≠ 0 := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero] at hrk
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrk
  have hbij : Function.Bijective M.mulVecLin := ⟨hinj, LinearMap.range_eq_top.mp htop⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.mulVecLin hbij
  let N : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hN : ∀ v : Fin n → ℝ, N *ᵥ v = e.symm v := fun v ↦ by simp [N]
  have hMN : M * N = 1 := by
    ext i j
    have h1 : M *ᵥ (N *ᵥ Pi.single j 1) = Pi.single j 1 := by
      rw [hN]
      exact e.apply_symm_apply (Pi.single j 1)
    have h2 := congrFun h1 i
    change (M *ᵥ N.col j) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
  intro hdet
  have h1 : (M * N).det = (1 : Matrix (Fin n) (Fin n) ℝ).det := congrArg Matrix.det hMN
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private lemma dotProduct_self_ne_zero_of_ne_zero {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) :
    dotProduct v v ≠ 0 := by
  intro hdot
  apply hv
  ext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ v j * v j := fun j _ ↦ mul_self_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma range_eq_top_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (phi : V →ₗ[ℝ] ℝ) (hphi : phi ≠ 0) : LinearMap.range phi = ⊤ := by
  have hex : ∃ w₀ : V, phi w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hphi (LinearMap.ext hall)
  rcases hex with ⟨w₀, hw₀⟩
  refine LinearMap.range_eq_top.mpr fun y ↦ ⟨(y / phi w₀) • w₀, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀]

private lemma real_sign_mul (a b : ℝ) :
    Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,
      Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb,
      Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb,
      Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb,
      Real.sign_of_pos (mul_pos ha hb)]
    norm_num

/-! ### Level-set characterization in logit coordinates (Section 3.2.3) -/

/-- The open unit cube `(0, 1)^N ⊂ ℝ^N`. -/
@[expose] def unitCube (N : ℕ) : Set (Fin N → ℝ) :=
  {z : Fin N → ℝ | ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1}

@[simp]
lemma mem_unitCube_iff {N : ℕ} {z : Fin N → ℝ} :
    z ∈ unitCube N ↔ ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- The open unit cube `(0, 1)^N` is open in `ℝ^N`. -/
theorem isOpen_unitCube (N : ℕ) : IsOpen (unitCube N) := by
  have heq : unitCube N = ⋂ i : Fin N, {z : Fin N → ℝ | z i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)

/-- The open unit cube `(0, 1)^N` is convex in `ℝ^N`. -/
theorem convex_unitCube (N : ℕ) : Convex ℝ (unitCube N) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioo (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The logit-coordinate defining functional `Φ(z) = λ · (logit(z) - c)` on `(0, 1)^N`. -/
@[expose] noncomputable def logitLevelSet {N : ℕ} (lam c z : Fin N → ℝ) : ℝ :=
  dotProduct lam (vecLogit z - c)

lemma logitLevelSet_def {N : ℕ} (lam c z : Fin N → ℝ) :
    logitLevelSet lam c z = dotProduct lam (vecLogit z - c) :=
  rfl

@[simp]
lemma logitLevelSet_apply {N : ℕ} (lam c z : Fin N → ℝ) :
    logitLevelSet lam c z = dotProduct lam (vecLogit z - c) :=
  rfl

/-- The open fiber interval `I_p = {t ∈ ℝ : p + t k ∈ (0, 1)^N}` along a direction `k`. -/
@[expose] def fiberInterval {N : ℕ} (p k : Fin N → ℝ) : Set ℝ :=
  {t : ℝ | p + t • k ∈ unitCube N}

@[simp]
lemma mem_fiberInterval_iff {N : ℕ} {p k : Fin N → ℝ} {t : ℝ} :
    t ∈ fiberInterval p k ↔ p + t • k ∈ unitCube N :=
  Iff.rfl

/-- The fiber interval `I_p` is open in `ℝ`. -/
theorem isOpen_fiberInterval {N : ℕ} (p k : Fin N → ℝ) : IsOpen (fiberInterval p k) := by
  have hcont : Continuous (fun t : ℝ ↦ p + t • k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (isOpen_unitCube N).preimage hcont

/-- The fiber interval `I_p` is convex in `ℝ`. -/
theorem convex_fiberInterval {N : ℕ} (p k : Fin N → ℝ) : Convex ℝ (fiberInterval p k) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  rw [mem_fiberInterval_iff] at ht₁ ht₂ ⊢
  have hlin : p + (a • t₁ + b • t₂) • k = a • (p + t₁ • k) + b • (p + t₂ • k) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc p i + (a * t₁ + b * t₂) * k i
        = (a + b) * p i + (a * t₁ + b * t₂) * k i := by rw [hab, one_mul]
      _ = a * (p i + t₁ * k i) + b * (p i + t₂ * k i) := by ring
  rw [hlin]
  exact convex_unitCube N ht₁ ht₂ ha hb hab

namespace AffineRidgeSigmoidNet

/-- `0` lies in the fiber interval `I_p` whenever `p ∈ X_1`. -/
theorem zero_mem_fiberInterval {n N : ℕ} {net : AffineRidgeSigmoidNet n N}
    {p : Fin N → ℝ} (hp : p ∈ net.hiddenManifold) (k : Fin N → ℝ) :
    (0 : ℝ) ∈ fiberInterval p k := by
  rw [hiddenManifold_def, Set.mem_range] at hp
  rcases hp with ⟨x, rfl⟩
  rw [mem_fiberInterval_iff, zero_smul, add_zero, mem_unitCube_iff]
  exact vecSigmoid_mem_Ioo _

/-- For `net : AffineRidgeSigmoidNet n (n + 1)` with positive Jacobian determinant, the input
weight matrix `W⁽¹⁾` has full column rank `n`. -/
theorem finrank_range_inputWeights_of_isPositiveJacobian {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    Module.finrank ℝ (LinearMap.range net.inputWeights.mulVecLin) = n := by
  have hbij := bijective_mulVecLin_of_det_ne_zero (hpos 0).ne'
  have hinj : Function.Injective net.inputWeights.mulVecLin := by
    intro u v huv
    apply hbij.1
    change (jacobianMatrix net 0) *ᵥ u = (jacobianMatrix net 0) *ᵥ v
    rw [jacobianMatrix_eval, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : net.inputWeights *ᵥ u = net.inputWeights *ᵥ v := huv
    rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hrk := LinearMap.finrank_range_add_finrank_ker net.inputWeights.mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_fin] at hrk
  exact hrk

/-- For `net : AffineRidgeSigmoidNet n (n + 1)` with positive Jacobian determinant, the output
kernel `X_2 = ker W⁽²⁾` is one-dimensional. -/
theorem finrank_outputKernel_of_isPositiveJacobian {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    Module.finrank ℝ net.outputKernel = 1 := by
  have hbij := bijective_mulVecLin_of_det_ne_zero (hpos 0).ne'
  have hsurj : Function.Surjective net.outputWeights.mulVecLin := by
    intro y
    rcases hbij.2 y with ⟨x, hx⟩
    refine ⟨(net.sigmoidDerivDiag 0 * net.inputWeights) *ᵥ x, ?_⟩
    change net.outputWeights *ᵥ ((net.sigmoidDerivDiag 0 * net.inputWeights) *ᵥ x) = y
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← jacobianMatrix_eval]
    exact hx
  have hrk := LinearMap.finrank_range_add_finrank_ker net.outputWeights.mulVecLin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  simp only [Module.finrank_pi, Fintype.card_fin] at hrk
  rw [outputKernel_def]
  omega

/-- Existence of a nonzero generator `k` of the one-dimensional output kernel `X_2 = ℝ k`. -/
theorem exists_outputKernel_generator {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    ∃ k : Fin (n + 1) → ℝ, k ≠ 0 ∧ k ∈ net.outputKernel ∧ net.outputKernel = ℝ ∙ k := by
  have hdim := net.finrank_outputKernel_of_isPositiveJacobian hpos
  have hne_bot : net.outputKernel ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    exact zero_ne_one hdim
  obtain ⟨k, hk_mem, hk_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨k, hk_ne, hk_mem, ?_⟩
  have hle : ℝ ∙ k ≤ net.outputKernel :=
    (Submodule.span_singleton_le_iff_mem k net.outputKernel).mpr hk_mem
  have hspan_dim : Module.finrank ℝ (ℝ ∙ k) = 1 := finrank_span_singleton hk_ne
  exact (Submodule.eq_of_le_of_finrank_eq hle (hspan_dim.trans hdim.symm)).symm

/-- Existence of a nonzero normal vector `λ ∈ (Im W⁽¹⁾)⊥`. -/
theorem exists_orthogonal_inputWeights_functional {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    ∃ lam : Fin (n + 1) → ℝ, lam ≠ 0 ∧
      ∀ u : Fin n → ℝ, dotProduct lam (net.inputWeights *ᵥ u) = 0 := by
  have hrkB : net.inputWeights.rank = n :=
    net.finrank_range_inputWeights_of_isPositiveJacobian hpos
  have hrkBt : (net.inputWeightsᵀ).rank = n := by
    rw [Matrix.rank_transpose, hrkB]
  have hdim := LinearMap.finrank_range_add_finrank_ker (net.inputWeightsᵀ).mulVecLin
  change (net.inputWeightsᵀ).rank +
    Module.finrank ℝ (LinearMap.ker (net.inputWeightsᵀ).mulVecLin) =
    Module.finrank ℝ (Fin (n + 1) → ℝ) at hdim
  simp only [hrkBt, Module.finrank_pi, Fintype.card_fin] at hdim
  have hker_dim : Module.finrank ℝ (LinearMap.ker (net.inputWeightsᵀ).mulVecLin) = 1 := by
    omega
  have hne_bot : LinearMap.ker (net.inputWeightsᵀ).mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_dim
    exact zero_ne_one hker_dim
  obtain ⟨lam, hlam_ker, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨lam, hlam_ne, fun u ↦ ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hlam_ker
  have htrans : dotProduct lam (net.inputWeights *ᵥ u) =
      dotProduct (net.inputWeightsᵀ *ᵥ lam) u := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htrans, hlam_ker, zero_dotProduct]

/-- Level-set characterization of the hidden-layer manifold in `(0, 1)^{n+1}`:
`X_1 = {z ∈ (0, 1)^{n+1} : Φ(z) = 0}` where `Φ(z) = λ · (logit(z) - c)`. -/
theorem mem_hiddenManifold_iff_logitLevelSet_eq_zero {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian)
    {lam : Fin (n + 1) → ℝ} (hlam : lam ≠ 0)
    (horth : ∀ u : Fin n → ℝ, dotProduct lam (net.inputWeights *ᵥ u) = 0)
    (z : Fin (n + 1) → ℝ) :
    z ∈ net.hiddenManifold ↔ z ∈ unitCube (n + 1) ∧ logitLevelSet lam net.hiddenBias z = 0 := by
  let phi : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ dotProduct lam w
      map_add' := fun w₁ w₂ ↦ dotProduct_add lam w₁ w₂
      map_smul' := fun r w ↦ by simp [dotProduct_smul] }
  have hphi_ne : phi ≠ 0 := by
    intro h0
    have hlam0 : phi lam = 0 := by simp [h0]
    exact dotProduct_self_ne_zero_of_ne_zero hlam hlam0
  have hker_phi_dim : Module.finrank ℝ (LinearMap.ker phi) = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker phi
    rw [range_eq_top_of_ne_zero phi hphi_ne, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  have hrange_eq_ker : LinearMap.range net.inputWeights.mulVecLin = LinearMap.ker phi := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact horth u
    · rw [net.finrank_range_inputWeights_of_isPositiveJacobian hpos, hker_phi_dim]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨vecSigmoid_mem_Ioo _, ?_⟩
    rw [logitLevelSet_apply, hiddenLayer_def, vecLogit_vecSigmoid, add_sub_cancel_right]
    exact horth x
  · rintro ⟨hz_cube, hlevel⟩
    have hmem_ker : vecLogit z - net.hiddenBias ∈ LinearMap.ker phi := hlevel
    rw [← hrange_eq_ker, LinearMap.mem_range] at hmem_ker
    rcases hmem_ker with ⟨x, hx⟩
    have hx' : net.inputWeights *ᵥ x + net.hiddenBias = vecLogit z :=
      (sub_eq_iff_eq_add.mp hx.symm).symm
    refine ⟨x, ?_⟩
    rw [hiddenLayer_def, hx', vecSigmoid_vecLogit hz_cube]

/-- Intersection points of the affine line `p + ℝ k` with `X_1` correspond to zeros of
`g(t) = Φ(p + t k)` on `I_p`. -/
theorem add_smul_mem_hiddenManifold_iff {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian)
    {lam : Fin (n + 1) → ℝ} (hlam : lam ≠ 0)
    (horth : ∀ u : Fin n → ℝ, dotProduct lam (net.inputWeights *ᵥ u) = 0)
    (p k : Fin (n + 1) → ℝ) (t : ℝ) :
    p + t • k ∈ net.hiddenManifold ↔
      t ∈ fiberInterval p k ∧ logitLevelSet lam net.hiddenBias (p + t • k) = 0 :=
  net.mem_hiddenManifold_iff_logitLevelSet_eq_zero hpos hlam horth (p + t • k)

/-- At `t = 0`, `g(0) = Φ(p) = 0` for `p ∈ X_1`. -/
theorem logitLevelSet_zero_of_mem_hiddenManifold {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian)
    {lam : Fin (n + 1) → ℝ} (hlam : lam ≠ 0)
    (horth : ∀ u : Fin n → ℝ, dotProduct lam (net.inputWeights *ᵥ u) = 0)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ net.hiddenManifold) (k : Fin (n + 1) → ℝ) :
    logitLevelSet lam net.hiddenBias (p + (0 : ℝ) • k) = 0 := by
  rw [zero_smul, add_zero]
  exact ((net.mem_hiddenManifold_iff_logitLevelSet_eq_zero hpos hlam horth p).mp hp).2

end AffineRidgeSigmoidNet

/-! ### Lemma 3.4: Output kernel is nowhere tangent to `X_1` -/

/-- The tangent subspace `T_{z_0} X_1 = D(x_0)(Im W⁽¹⁾) ⊂ ℝ^{n+1}` at `z_0 = h(x_0)`. -/
@[expose] noncomputable def tangentHidden {n : ℕ} (net : AffineRidgeSigmoidNet n (n + 1))
    (x₀ : Fin n → ℝ) : Submodule ℝ (Fin (n + 1) → ℝ) :=
  Submodule.map (net.sigmoidDerivDiag x₀).mulVecLin (LinearMap.range net.inputWeights.mulVecLin)

lemma tangentHidden_def {n : ℕ} (net : AffineRidgeSigmoidNet n (n + 1)) (x₀ : Fin n → ℝ) :
    tangentHidden net x₀ =
      Submodule.map (net.sigmoidDerivDiag x₀).mulVecLin
        (LinearMap.range net.inputWeights.mulVecLin) :=
  rfl

/-- **Lemma 3.4 (`arXiv:2606.10806v1`, Section 3.2.3)**:
At every point `z_0 = h(x_0) ∈ X_1`, the nonzero output kernel vector `k ∈ ker W⁽²⁾ \ {0}`
does not lie in the tangent space `T_{z_0} X_1 = D(x_0)(Im W⁽¹⁾)`. -/
theorem kernel_not_mem_tangentSpace {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian)
    {k : Fin (n + 1) → ℝ} (hk_mem : k ∈ net.outputKernel) (hk_ne : k ≠ 0)
    (x₀ : Fin n → ℝ) :
    k ∉ tangentHidden net x₀ := by
  intro htan
  rw [tangentHidden_def, Submodule.mem_map] at htan
  rcases htan with ⟨_, ⟨v, rfl⟩, hv⟩
  rw [AffineRidgeSigmoidNet.outputKernel_def, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk_mem
  have hv' : (net.sigmoidDerivDiag x₀) *ᵥ (net.inputWeights *ᵥ v) = k := hv
  have hjac : (jacobianMatrix net x₀) *ᵥ v = 0 := by
    rw [AffineRidgeSigmoidNet.jacobianMatrix_eval, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hv', hk_mem]
  have hbij := bijective_mulVecLin_of_det_ne_zero (hpos x₀).ne'
  have hv0 : v = 0 := hbij.1 (hjac.trans (map_zero _).symm)
  apply hk_ne
  rw [← hv', hv0, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma sigmoidDerivDiag_inv_mulVec {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x₀ : Fin n → ℝ) (k : Fin N → ℝ) (i : Fin N) :
    ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) i =
      (net.hiddenLayer x₀ i * (1 - net.hiddenLayer x₀ i))⁻¹ * k i := by
  let D := net.sigmoidDerivDiag x₀
  let Dinv : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun j ↦ (net.hiddenLayer x₀ j * (1 - net.hiddenLayer x₀ j))⁻¹
  have hmul : D * Dinv = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [D, Dinv, AffineRidgeSigmoidNet.sigmoidDerivDiag_apply,
      AffineRidgeSigmoidNet.hiddenLayer_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hpos1 : 0 < Real.sigmoid ((net.inputWeights *ᵥ x₀ + net.hiddenBias) a) :=
        Real.sigmoid_pos _
      have hpos2 : 0 < 1 - Real.sigmoid ((net.inputWeights *ᵥ x₀ + net.hiddenBias) a) :=
        sub_pos.mpr (Real.sigmoid_lt_one _)
      have hne : Real.sigmoid ((net.inputWeights *ᵥ x₀ + net.hiddenBias) a) *
          (1 - Real.sigmoid ((net.inputWeights *ᵥ x₀ + net.hiddenBias) a)) ≠ 0 :=
        (mul_pos hpos1 hpos2).ne'
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, mul_inv_rev]
        field_simp [hne]
      · intro c _ hca
        simp [hca.symm]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : a = c
      · subst hac
        simp [hab]
      · simp [hac]
  have hinv : D⁻¹ = Dinv := Matrix.inv_eq_right_inv hmul
  change (D⁻¹ *ᵥ k) i = _
  rw [hinv]
  simp [Dinv, Matrix.mulVec_diagonal]

/-- Derivative formula along the fiber line: at `z_0 = p + t_0 k = h(x_0)`,
`g'(t_0) = dΦ_{z_0}(k) = λ · D(x_0)⁻¹ k`. -/
theorem hasDerivAt_logitLevelSet_line {n : ℕ} (net : AffineRidgeSigmoidNet n (n + 1))
    (lam p k : Fin (n + 1) → ℝ) {t₀ : ℝ} {x₀ : Fin n → ℝ}
    (hz₀ : p + t₀ • k = net.hiddenLayer x₀) :
    HasDerivAt (fun t ↦ logitLevelSet lam net.hiddenBias (p + t • k))
      (dotProduct lam ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k)) t₀ := by
  have hcoord : ∀ i : Fin (n + 1),
      HasDerivAt
        (fun t : ℝ ↦ lam i * (Real.log ((p i + t * k i) / (1 - (p i + t * k i))) -
          net.hiddenBias i))
        (lam i * (((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) i)) t₀ := by
    intro i
    have hval : p i + t₀ * k i = net.hiddenLayer x₀ i := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz₀ i
    have hy_pos : 0 < p i + t₀ * k i := by
      rw [hval]
      exact (vecSigmoid_mem_Ioo _ i).1
    have hy_lt : p i + t₀ * k i < 1 := by
      rw [hval]
      exact (vecSigmoid_mem_Ioo _ i).2
    have hy_ne : p i + t₀ * k i ≠ 0 := hy_pos.ne'
    have h1y_ne : 1 - (p i + t₀ * k i) ≠ 0 := (sub_pos.mpr hy_lt).ne'
    have hratio_ne : (p i + t₀ * k i) / (1 - (p i + t₀ * k i)) ≠ 0 :=
      div_ne_zero hy_ne h1y_ne
    have hlin : HasDerivAt (fun t : ℝ ↦ p i + t * k i) (k i) t₀ := by
      simpa using ((hasDerivAt_id t₀).mul_const (k i)).const_add (p i)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - (p i + t * k i)) (-k i) t₀ := by
      simpa using (hasDerivAt_const t₀ (1 : ℝ)).fun_sub hlin
    have hdiv : HasDerivAt (fun t : ℝ ↦ (p i + t * k i) / (1 - (p i + t * k i)))
        ((k i * (1 - (p i + t₀ * k i)) - (p i + t₀ * k i) * (-k i)) /
          (1 - (p i + t₀ * k i)) ^ 2) t₀ :=
      hlin.div hden h1y_ne
    have hlog : HasDerivAt
        (fun t : ℝ ↦ Real.log ((p i + t * k i) / (1 - (p i + t * k i))))
        (((p i + t₀ * k i) / (1 - (p i + t₀ * k i)))⁻¹ *
          ((k i * (1 - (p i + t₀ * k i)) - (p i + t₀ * k i) * (-k i)) /
            (1 - (p i + t₀ * k i)) ^ 2)) t₀ :=
      HasDerivAt.comp t₀ (Real.hasDerivAt_log hratio_ne) hdiv
    have hder_eq :
        ((p i + t₀ * k i) / (1 - (p i + t₀ * k i)))⁻¹ *
          ((k i * (1 - (p i + t₀ * k i)) - (p i + t₀ * k i) * (-k i)) /
            (1 - (p i + t₀ * k i)) ^ 2) =
        ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) i := by
      rw [sigmoidDerivDiag_inv_mulVec, ← hval]
      field_simp [hy_ne, h1y_ne]
      ring
    rw [hder_eq] at hlog
    exact (hlog.sub_const (net.hiddenBias i)).const_mul (lam i)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin (n + 1),
        lam i * (Real.log ((p i + t * k i) / (1 - (p i + t * k i))) - net.hiddenBias i))
      (∑ i : Fin (n + 1), lam i * (((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) i)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hcoord i
  have heq_fn :
      (fun t : ℝ ↦ ∑ i : Fin (n + 1),
        lam i * (Real.log ((p i + t * k i) / (1 - (p i + t * k i))) - net.hiddenBias i)) =
      (fun t : ℝ ↦ logitLevelSet lam net.hiddenBias (p + t • k)) := by
    ext t
    simp [logitLevelSet_apply, dotProduct, vecLogit_apply]
  rw [heq_fn] at hsum
  exact hsum

/-- Nondegeneracy at every zero: `g'(t_0) = λ · D(x_0)⁻¹ k ≠ 0` (consequence of Lemma 3.4). -/
theorem pairing_inv_sigmoidDerivDiag_ne_zero {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian)
    {lam : Fin (n + 1) → ℝ} (hlam : lam ≠ 0)
    (horth : ∀ u : Fin n → ℝ, dotProduct lam (net.inputWeights *ᵥ u) = 0)
    {k : Fin (n + 1) → ℝ} (hk_mem : k ∈ net.outputKernel) (hk_ne : k ≠ 0)
    (x₀ : Fin n → ℝ) :
    dotProduct lam ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) ≠ 0 := by
  intro hpair0
  let v := (net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k
  have hrange : v ∈ LinearMap.range net.inputWeights.mulVecLin := by
    let phi : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ dotProduct lam w
        map_add' := fun w₁ w₂ ↦ dotProduct_add lam w₁ w₂
        map_smul' := fun r w ↦ by simp [dotProduct_smul] }
    have hphi_ne : phi ≠ 0 := by
      intro h0
      have hlam0 : phi lam = 0 := by simp [h0]
      exact dotProduct_self_ne_zero_of_ne_zero hlam hlam0
    have hker_phi_dim : Module.finrank ℝ (LinearMap.ker phi) = n := by
      have hrk := LinearMap.finrank_range_add_finrank_ker phi
      rw [range_eq_top_of_ne_zero phi hphi_ne, finrank_top, Module.finrank_self,
        Module.finrank_pi, Fintype.card_fin] at hrk
      omega
    have hrange_eq_ker : LinearMap.range net.inputWeights.mulVecLin = LinearMap.ker phi := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact horth u
      · rw [net.finrank_range_inputWeights_of_isPositiveJacobian hpos, hker_phi_dim]
    rw [hrange_eq_ker]
    exact hpair0
  have hD_det_unit : IsUnit (net.sigmoidDerivDiag x₀).det :=
    IsUnit.mk0 _ (net.det_sigmoidDerivDiag_pos x₀).ne'
  have hDv : (net.sigmoidDerivDiag x₀) *ᵥ v = k := by
    change (net.sigmoidDerivDiag x₀) *ᵥ ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) = k
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD_det_unit, Matrix.one_mulVec]
  apply kernel_not_mem_tangentSpace hpos hk_mem hk_ne x₀
  rw [tangentHidden_def, Submodule.mem_map]
  exact ⟨v, hrange, hDv⟩

/-! ### Lemma 3.5: Determinant comparison and sign identity -/

private def appendCol {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (q : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ Fin.lastCases (q i) (fun j' ↦ M i j') j

private lemma appendCol_eq_updateCol {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (q : Fin (n + 1) → ℝ) :
    appendCol M q = Matrix.updateCol (appendCol M 0) (Fin.last n) q := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [appendCol]
  · simp [appendCol]

private lemma det_appendCol_add {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (q₁ q₂ : Fin (n + 1) → ℝ) :
    (appendCol M (q₁ + q₂)).det = (appendCol M q₁).det + (appendCol M q₂).det := by
  rw [appendCol_eq_updateCol M (q₁ + q₂), Matrix.det_updateCol_add,
    ← appendCol_eq_updateCol M q₁, ← appendCol_eq_updateCol M q₂]

private lemma det_appendCol_smul {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (r : ℝ) (q : Fin (n + 1) → ℝ) :
    (appendCol M (r • q)).det = r * (appendCol M q).det := by
  rw [appendCol_eq_updateCol M (r • q), Matrix.det_updateCol_smul,
    ← appendCol_eq_updateCol M q]

private lemma det_appendCol_mulVec_eq_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (u : Fin n → ℝ) :
    (appendCol M (M *ᵥ u)).det = 0 := by
  have hu : u = ∑ j' : Fin n, u j' • Pi.single j' 1 := by
    ext j'
    simp [Pi.single_apply]
  have hMu : M *ᵥ u = ∑ j' : Fin n, u j' • (M *ᵥ Pi.single j' 1) := by
    conv_lhs => rw [hu]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Matrix.mulVec_smul]
  suffices hlin : ∀ s : Finset (Fin n),
      (appendCol M (∑ j' ∈ s, u j' • (M *ᵥ Pi.single j' 1))).det = 0 by
    rw [hMu]
    exact hlin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : (appendCol M 0).det = 0 := by
      rw [← zero_smul ℝ (0 : Fin (n + 1) → ℝ), det_appendCol_smul, zero_mul]
    exact h0
  | @insert j' s' hj' ih =>
    rw [Finset.sum_insert hj', det_appendCol_add, det_appendCol_smul, ih, add_zero]
    have hcol : ∀ i : Fin (n + 1),
        appendCol M (M *ᵥ Pi.single j' 1) i (Fin.castSucc j') =
          appendCol M (M *ᵥ Pi.single j' 1) i (Fin.last n) := fun i ↦ by
      simp [appendCol, Matrix.mulVec_single]
    rw [Matrix.det_zero_of_column_eq (Fin.castSucc_ne_last j') hcol, mul_zero]

private lemma appendCol_mulVec_lastCases {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (q : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ) :
    appendCol M q *ᵥ w =
      M *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j')) + w (Fin.last n) • q := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, appendCol, Fin.lastCases_castSucc,
    Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mul_appendCol {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (n + 1)) (Fin n) ℝ) (q : Fin (n + 1) → ℝ) :
    L * appendCol B q = appendCol (L * B) (L *ᵥ q) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, appendCol]
  · simp [Matrix.mul_apply, appendCol]

/-- **Lemma 3.5 (`arXiv:2606.10806v1`, Section 3.2.3)**:
If `A ∈ ℝ^{n × (n+1)}` and `B ∈ ℝ^{(n+1) × n}` satisfy `rank A = rank B = n`, `ker A = ℝ k`
(`k ≠ 0`), and `0 ≠ λ ∈ (Im B)⊥`, then there exists `C ≠ 0` such that
`det(A L B) = C det L · (λ · L⁻¹ k)` for every `L ∈ GL_{n+1}(ℝ)`. -/
theorem det_mul_mul_eq_const_mul_det_mul_pairing {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℝ) (B : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hA : A.rank = n) (hB : B.rank = n)
    {k : Fin (n + 1) → ℝ} (hk : k ≠ 0) (hkerA : LinearMap.ker A.mulVecLin = ℝ ∙ k)
    {lam : Fin (n + 1) → ℝ} (hlam : lam ≠ 0)
    (horthB : ∀ u : Fin n → ℝ, dotProduct lam (B *ᵥ u) = 0) :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsUnit L.det →
      (A * L * B).det = C * L.det * dotProduct lam (L⁻¹ *ᵥ k) := by
  have hA_top : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hA)
  have hex_i₀ : ∃ i₀ : Fin (n + 1), k i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  rcases hex_i₀ with ⟨i₀, hki₀⟩
  let U : Matrix (Fin (n + 1)) (Fin n) ℝ :=
    fun i j' ↦ if i = Fin.succAbove i₀ j' then 1 else 0
  have hUk_det : (appendCol U k).det ≠ 0 := by
    refine det_ne_zero_of_injective_mulVecLin fun w₁ w₂ hw ↦ ?_
    change appendCol U k *ᵥ w₁ = appendCol U k *ᵥ w₂ at hw
    have hw0 : (appendCol U k) *ᵥ (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub, hw, sub_self]
    rw [appendCol_mulVec_lastCases] at hw0
    have h_i₀ : ((U *ᵥ fun j' ↦ (w₁ - w₂) (Fin.castSucc j')) +
        (w₁ - w₂) (Fin.last n) • k) i₀ = 0 := congrFun hw0 i₀
    have hUi₀ : (U *ᵥ fun j' ↦ (w₁ - w₂) (Fin.castSucc j')) i₀ = 0 := by
      simp [U, Matrix.mulVec, dotProduct]
    rw [Pi.add_apply, hUi₀, zero_add, Pi.smul_apply, smul_eq_mul] at h_i₀
    have ht0 : (w₁ - w₂) (Fin.last n) = 0 := (mul_eq_zero.mp h_i₀).resolve_right hki₀
    have hu0 : ∀ j' : Fin n, (w₁ - w₂) (Fin.castSucc j') = 0 := by
      intro j'
      have h_j' := congrFun hw0 (Fin.succAbove i₀ j')
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht0, zero_mul, add_zero] at h_j'
      have hUj' : (U *ᵥ fun l ↦ (w₁ - w₂) (Fin.castSucc l)) (Fin.succAbove i₀ j') =
          (w₁ - w₂) (Fin.castSucc j') := by
        simp only [U, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j']
        · simp
        · intro l _ hlj
          have hne : Fin.succAbove i₀ j' ≠ Fin.succAbove i₀ l :=
            fun h ↦ hlj (Fin.succAbove_right_injective h).symm
          simp [hne]
        · intro hj'
          exact absurd (Finset.mem_univ j') hj'
      rw [hUj'] at h_j'
      exact h_j'
    ext j
    rw [← sub_eq_zero]
    exact Fin.lastCases ht0 hu0 j
  have hAk : A *ᵥ k = 0 := by
    have hk_ker : k ∈ LinearMap.ker A.mulVecLin := by
      rw [hkerA]
      exact Submodule.mem_span_singleton_self k
    exact hk_ker
  have hAU_det : (A * U).det ≠ 0 := by
    have hsurj : Function.Surjective (A * U).mulVecLin := by
      intro y
      have hy_mem : y ∈ LinearMap.range A.mulVecLin := by
        rw [hA_top]
        trivial
      rcases hy_mem with ⟨v, hv⟩
      obtain ⟨w, hw⟩ := (bijective_mulVecLin_of_det_ne_zero hUk_det).2 v
      refine ⟨fun j' : Fin n ↦ w (Fin.castSucc j'), ?_⟩
      change (A * U) *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j')) = y
      have hw' : U *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j')) + w (Fin.last n) • k = v := by
        rw [← appendCol_mulVec_lastCases]
        exact hw
      calc (A * U) *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j'))
          = A *ᵥ (U *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j'))) := by
            rw [Matrix.mulVec_mulVec]
        _ = A *ᵥ (U *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j'))) +
              w (Fin.last n) • (A *ᵥ k) := by
            rw [hAk, smul_zero, add_zero]
        _ = A *ᵥ (U *ᵥ (fun j' : Fin n ↦ w (Fin.castSucc j')) + w (Fin.last n) • k) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = A *ᵥ v := by rw [hw']
        _ = y := hv
    exact det_ne_zero_of_injective_mulVecLin (LinearMap.injective_iff_surjective.mpr hsurj)
  let cA : ℝ := (A * U).det / (appendCol U k).det
  have hcA : cA ≠ 0 := div_ne_zero hAU_det hUk_det
  have hAM_eq : ∀ M : Matrix (Fin (n + 1)) (Fin n) ℝ,
      (A * M).det = cA * (appendCol M k).det := by
    intro M
    let W : Matrix (Fin (n + 1)) (Fin n) ℝ := (appendCol U k)⁻¹ * M
    let Y : Matrix (Fin n) (Fin n) ℝ := fun i' j' ↦ W (Fin.castSucc i') j'
    let alpha : Fin n → ℝ := fun j' ↦ W (Fin.last n) j'
    have hUW : (appendCol U k) * W = M := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hUk_det), Matrix.one_mul]
    have hM_decomp : ∀ (i : Fin (n + 1)) (j' : Fin n),
        M i j' = (U * Y) i j' + k i * alpha j' := by
      intro i j'
      have h1 := congrFun (congrFun hUW i) j'
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol, Fin.lastCases_castSucc,
        Fin.lastCases_last] at h1
      exact h1.symm
    have hAM_mat : A * M = (A * U) * Y := by
      ext r j'
      simp only [Matrix.mul_apply, hM_decomp, mul_add, Finset.sum_add_distrib]
      have hsum1 : ∑ i : Fin (n + 1), A r i * ∑ l : Fin n, U i l * Y l j' =
          ∑ l : Fin n, (∑ i : Fin (n + 1), A r i * U i l) * Y l j' := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hsum2 : ∑ i : Fin (n + 1), A r i * (k i * alpha j') = 0 := by
        have hfact : ∑ i : Fin (n + 1), A r i * (k i * alpha j') =
            (∑ i : Fin (n + 1), A r i * k i) * alpha j' := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hAkr : ∑ i : Fin (n + 1), A r i * k i = 0 := congrFun hAk r
        rw [hfact, hAkr, zero_mul]
      rw [hsum1, hsum2, add_zero]
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun r c ↦ Fin.lastCases
        (Fin.lastCases (1 : ℝ) (fun j' ↦ alpha j') c)
        (fun i' ↦ Fin.lastCases (0 : ℝ) (fun j' ↦ Y i' j') c) r
    have hMk_mat : appendCol M k = (appendCol U k) * T := by
      ext i c
      refine Fin.lastCases ?_ (fun j' ↦ ?_) c
      · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [appendCol, T]
      · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [appendCol, hM_decomp, Matrix.mul_apply, T]
    have hT_det : T.det = Y.det := by
      rw [Matrix.det_succ_column T (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · have hsub : T.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = Y := by
          ext i' j'
          simp [Matrix.submatrix, T]
        simp only [T, Fin.lastCases_last, mul_one, hsub]
        have heven : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [heven, one_mul]
      · intro r _ hr
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
        simp [T]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hAM_mat, hMk_mat, Matrix.det_mul, Matrix.det_mul, hT_det]
    dsimp [cA]
    field_simp [hUk_det]
  let phiB : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ (appendCol B q).det
      map_add' := det_appendCol_add B
      map_smul' := fun r q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact det_appendCol_smul B r q }
  let psiLam : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ dotProduct lam q
      map_add' := dotProduct_add lam
      map_smul' := fun r q ↦ by simp [dotProduct_smul] }
  have hB_inj : Function.Injective B.mulVecLin := by
    have hrk := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    change B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) =
      Module.finrank ℝ (Fin n → ℝ) at hrk
    simp only [hB, Module.finrank_pi, Fintype.card_fin] at hrk
    have hker0 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  have hrangeB_ne_top : LinearMap.range B.mulVecLin ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ (LinearMap.range B.mulVecLin) = n + 1 := by
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    change B.rank = n + 1 at hdim
    omega
  have hphiB_ne : phiB ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∉ LinearMap.range B.mulVecLin := by
      by_contra hall
      push Not at hall
      exact hrangeB_ne_top (Submodule.eq_top_iff'.mpr hall)
    intro h0
    have hdet0 : (appendCol B q₀).det = 0 := by
      change phiB q₀ = 0
      rw [h0]
      simp
    have hnot_inj : ¬Function.Injective (appendCol B q₀).mulVecLin :=
      fun hinj ↦ det_ne_zero_of_injective_mulVecLin hinj hdet0
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨w, hw0, hw_ne⟩
    rw [Matrix.mulVecLin_apply, appendCol_mulVec_lastCases] at hw0
    by_cases ht : w (Fin.last n) = 0
    · rw [ht, zero_smul, add_zero] at hw0
      have hu0 : (fun j' : Fin n ↦ w (Fin.castSucc j')) = 0 :=
        hB_inj (hw0.trans (map_zero _).symm)
      apply hw_ne
      ext j
      exact Fin.lastCases ht (fun j' ↦ congrFun hu0 j') j
    · apply hq₀
      refine ⟨-(w (Fin.last n))⁻¹ • (fun j' : Fin n ↦ w (Fin.castSucc j')), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
      have h1 : w (Fin.last n) • q₀ = -(B *ᵥ fun j' ↦ w (Fin.castSucc j')) :=
        eq_neg_of_add_eq_zero_right hw0
      calc -(w (Fin.last n))⁻¹ • (B *ᵥ fun j' ↦ w (Fin.castSucc j'))
          = (w (Fin.last n))⁻¹ • (-(B *ᵥ fun j' ↦ w (Fin.castSucc j'))) := by
            rw [neg_smul, smul_neg]
        _ = (w (Fin.last n))⁻¹ • (w (Fin.last n) • q₀) := by rw [← h1]
        _ = ((w (Fin.last n))⁻¹ * w (Fin.last n)) • q₀ := smul_smul _ _ _
        _ = q₀ := by rw [inv_mul_cancel₀ ht, one_smul]
  have hpsiLam_ne : psiLam ≠ 0 := by
    intro h0
    exact dotProduct_self_ne_zero_of_ne_zero hlam (by change psiLam lam = 0; rw [h0]; simp)
  have hker_eq : LinearMap.ker phiB = LinearMap.ker psiLam := by
    have hdim_phiB : Module.finrank ℝ (LinearMap.ker phiB) = n := by
      have hrk := LinearMap.finrank_range_add_finrank_ker phiB
      rw [range_eq_top_of_ne_zero phiB hphiB_ne, finrank_top, Module.finrank_self,
        Module.finrank_pi, Fintype.card_fin] at hrk
      omega
    have hdim_psiLam : Module.finrank ℝ (LinearMap.ker psiLam) = n := by
      have hrk := LinearMap.finrank_range_add_finrank_ker psiLam
      rw [range_eq_top_of_ne_zero psiLam hpsiLam_ne, finrank_top, Module.finrank_self,
        Module.finrank_pi, Fintype.card_fin] at hrk
      omega
    have hle1 : LinearMap.range B.mulVecLin ≤ LinearMap.ker phiB := by
      rintro _ ⟨u, rfl⟩
      exact det_appendCol_mulVec_eq_zero B u
    have hle2 : LinearMap.range B.mulVecLin ≤ LinearMap.ker psiLam := by
      rintro _ ⟨u, rfl⟩
      exact horthB u
    have heq1 : LinearMap.range B.mulVecLin = LinearMap.ker phiB :=
      Submodule.eq_of_le_of_finrank_eq hle1 (hB.trans hdim_phiB.symm)
    have heq2 : LinearMap.range B.mulVecLin = LinearMap.ker psiLam :=
      Submodule.eq_of_le_of_finrank_eq hle2 (hB.trans hdim_psiLam.symm)
    exact heq1.symm.trans heq2
  have hpsi_lam_ne : psiLam lam ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hlam
  have hphi_lam_ne : phiB lam ≠ 0 := by
    intro h0
    have hmem : lam ∈ LinearMap.ker phiB := h0
    rw [hker_eq] at hmem
    exact hpsi_lam_ne hmem
  let cB : ℝ := phiB lam / psiLam lam
  have hcB : cB ≠ 0 := div_ne_zero hphi_lam_ne hpsi_lam_ne
  have hBq_eq : ∀ q : Fin (n + 1) → ℝ,
      (appendCol B q).det = cB * dotProduct lam q := by
    intro q
    let r := psiLam q / psiLam lam
    have hdiff : q - r • lam ∈ LinearMap.ker psiLam := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
      dsimp [r]
      field_simp [hpsi_lam_ne]
      ring
    rw [← hker_eq, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hdiff
    change (appendCol B q).det = r * phiB lam at hdiff
    rw [hdiff]
    dsimp [r, cB]
    change (dotProduct lam q / psiLam lam) * phiB lam = (phiB lam / psiLam lam) * dotProduct lam q
    ring
  refine ⟨cA * cB, mul_ne_zero hcA hcB, fun L hL ↦ ?_⟩
  have hLk : L *ᵥ (L⁻¹ *ᵥ k) = k := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
  have hLBk : appendCol (L * B) k = L * appendCol B (L⁻¹ *ᵥ k) := by
    rw [mul_appendCol, hLk]
  rw [Matrix.mul_assoc, hAM_eq (L * B), hLBk, Matrix.det_mul, hBq_eq (L⁻¹ *ᵥ k)]
  ring

/-- Sign corollary of Lemma 3.5: when `det L > 0`,
`sgn det(A L B) = sgn C · sgn(λ · L⁻¹ k)`. -/
theorem sign_det_mul_mul_eq_mul_sign_pairing {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℝ) (B : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hA : A.rank = n) (hB : B.rank = n)
    {k : Fin (n + 1) → ℝ} (hk : k ≠ 0) (hkerA : LinearMap.ker A.mulVecLin = ℝ ∙ k)
    {lam : Fin (n + 1) → ℝ} (hlam : lam ≠ 0)
    (horthB : ∀ u : Fin n → ℝ, dotProduct lam (B *ᵥ u) = 0) :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, 0 < L.det →
      Real.sign (A * L * B).det = Real.sign C * Real.sign (dotProduct lam (L⁻¹ *ᵥ k)) := by
  obtain ⟨C, hC, hdet⟩ :=
    det_mul_mul_eq_const_mul_det_mul_pairing A B hA hB hk hkerA hlam horthB
  refine ⟨C, hC, fun L hL ↦ ?_⟩
  rw [hdet L (IsUnit.mk0 _ hL.ne'), real_sign_mul, real_sign_mul, Real.sign_of_pos hL, mul_one]

/-! ### One-dimensional sign alternation at adjacent zeros and isolation -/

private lemma pos_on_Ioo_of_deriv_pos_left (g g' : ℝ → ℝ) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt g (g' t) t)
    (hg₁ : g t₁ = 0) (hnozero : ∀ t ∈ Set.Ioo t₁ t₂, g t ≠ 0) (hd₁ : 0 < g' t₁) :
    ∀ t ∈ Set.Ioo t₁ t₂, 0 < g t := by
  have hcont : ContinuousOn g (Set.Icc t₁ t₂) :=
    fun t ht_mem ↦ (hg t ht_mem).continuousAt.continuousWithinAt
  have htend := (hg t₁ (Set.left_mem_Icc.mpr ht.le)).tendsto_slope_zero_right
  have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s⁻¹ • (g (t₁ + s) - g t₁) :=
    htend.eventually (lt_mem_nhds hd₁)
  have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) (t₂ - t₁) :=
    Ioo_mem_nhdsGT (sub_pos.mpr ht)
  obtain ⟨s₀, hs₀_pos, hs₀_mem⟩ := (hev1.and hev2).exists
  have ha_mem : t₁ + s₀ ∈ Set.Ioo t₁ t₂ := ⟨by linarith [hs₀_mem.1], by linarith [hs₀_mem.2]⟩
  have hga_pos : 0 < g (t₁ + s₀) := by
    rw [smul_eq_mul, hg₁, sub_zero] at hs₀_pos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hs₀_mem.1)).mp hs₀_pos
  intro t ht_mem
  rcases lt_or_gt_of_ne (hnozero t ht_mem) with hneg | hpos
  · exfalso
    rcases le_total (t₁ + s₀) t with hat | hta
    · have hsub : Set.Icc (t₁ + s₀) t ⊆ Set.Icc t₁ t₂ :=
        Set.Icc_subset_Icc ha_mem.1.le ht_mem.2.le
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (g t) (g (t₁ + s₀)) := ⟨hneg, hga_pos⟩
      obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Ioo' hat (hcont.mono hsub) h0_mem
      exact hnozero c ⟨ha_mem.1.trans hc_mem.1, hc_mem.2.trans ht_mem.2⟩ hgc
    · have hsub : Set.Icc t (t₁ + s₀) ⊆ Set.Icc t₁ t₂ :=
        Set.Icc_subset_Icc ht_mem.1.le ha_mem.2.le
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (g t) (g (t₁ + s₀)) := ⟨hneg, hga_pos⟩
      obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Ioo hta (hcont.mono hsub) h0_mem
      exact hnozero c ⟨ht_mem.1.trans hc_mem.1, hc_mem.2.trans ha_mem.2⟩ hgc
  · exact hpos

private lemma opposite_sign_deriv_of_adjacent_zeros_pos (g g' : ℝ → ℝ) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt g (g' t) t)
    (hg₁ : g t₁ = 0) (hg₂ : g t₂ = 0)
    (hnozero : ∀ t ∈ Set.Ioo t₁ t₂, g t ≠ 0) (hd₁ : 0 < g' t₁) (hd₂ : g' t₂ ≠ 0) :
    Real.sign (g' t₁) = -Real.sign (g' t₂) := by
  have hpos_Ioo := pos_on_Ioo_of_deriv_pos_left g g' ht hg hg₁ hnozero hd₁
  have htend := (hg t₂ (Set.right_mem_Icc.mpr ht.le)).tendsto_slope_zero_left
  have hev1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Set.Ioo (t₁ - t₂) 0 :=
    Ioo_mem_nhdsLT (sub_neg.mpr ht)
  have hev2 : ∀ᶠ s in 𝓝[<] (0 : ℝ), s⁻¹ • (g (t₂ + s) - g t₂) ≤ 0 := by
    refine hev1.mono fun s hs ↦ ?_
    have hmem : t₂ + s ∈ Set.Ioo t₁ t₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hgs : 0 < g (t₂ + s) := hpos_Ioo (t₂ + s) hmem
    rw [smul_eq_mul, hg₂, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs.2.le) hgs.le
  have hd₂_le : g' t₂ ≤ 0 := le_of_tendsto htend hev2
  have hd₂_lt : g' t₂ < 0 := lt_of_le_of_ne hd₂_le hd₂
  rw [Real.sign_of_pos hd₁, Real.sign_of_neg hd₂_lt]
  norm_num

/-- **One-dimensional adjacent zeros sign alternation (Section 3.2.3)**:
If `g` is differentiable on `[t_1, t_2]` (`t_1 < t_2`), vanishes at `t_1` and `t_2` with no zeros
in `(t_1, t_2)`, and `g'(t_1) ≠ 0`, `g'(t_2) ≠ 0`, then `sgn g'(t_1) = -sgn g'(t_2)`. -/
theorem opposite_sign_deriv_of_adjacent_zeros (g g' : ℝ → ℝ) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt g (g' t) t)
    (hg₁ : g t₁ = 0) (hg₂ : g t₂ = 0)
    (hnozero : ∀ t ∈ Set.Ioo t₁ t₂, g t ≠ 0) (hd₁ : g' t₁ ≠ 0) (hd₂ : g' t₂ ≠ 0) :
    Real.sign (g' t₁) = -Real.sign (g' t₂) := by
  rcases lt_or_gt_of_ne hd₁ with hd₁_neg | hd₁_pos
  · have hneg := opposite_sign_deriv_of_adjacent_zeros_pos (fun t ↦ -g t) (fun t ↦ -g' t) ht
      (fun t ht_mem ↦ (hg t ht_mem).neg) (by simp [hg₁]) (by simp [hg₂])
      (fun t ht_mem ↦ neg_ne_zero.mpr (hnozero t ht_mem)) (neg_pos.mpr hd₁_neg)
      (neg_ne_zero.mpr hd₂)
    rw [Real.sign_neg, Real.sign_neg] at hneg
    linarith
  · exact opposite_sign_deriv_of_adjacent_zeros_pos g g' ht hg hg₁ hg₂ hnozero hd₁_pos hd₂

private lemma eq_zero_of_same_sign_deriv_at_zeros_pos {I : Set ℝ} (hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) (g g' : ℝ → ℝ) (ε : ℝ)
    (hg : ∀ t ∈ I, HasDerivAt g (g' t) t) (hg0 : g 0 = 0)
    (hsign : ∀ t ∈ I, g t = 0 → g' t ≠ 0 ∧ Real.sign (g' t) = ε)
    {lam₀ : ℝ} (hlamI : lam₀ ∈ I) (hglam : g lam₀ = 0) (hlam_pos : 0 < lam₀) : False := by
  have hsubI : Set.Icc (0 : ℝ) lam₀ ⊆ I := hI.ordConnected.out h0 hlamI
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) lam₀) :=
    fun t ht ↦ (hg t (hsubI ht)).continuousAt.continuousWithinAt
  let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) lam₀ | g t = 0}
  have hZ_closed : IsClosed Z :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_compact : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset hZ_closed (fun _ ht ↦ ht.1)
  have hisol : ∀ z ∈ Z, ∃ δ > 0, ∀ t, dist t z < δ → t ∈ Z → t = z := by
    intro z hz
    have hdz : g' z ≠ 0 := (hsign z (hsubI hz.1) hz.2).1
    have htend := hasDerivAt_iff_tendsto_slope_zero.mp (hg z (hsubI hz.1))
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp htend) ‖g' z‖ (norm_pos_iff.mpr hdz)
    refine ⟨δ, hδ_pos, fun t hdist htZ ↦ ?_⟩
    by_contra hne
    have hs_ne : t - z ≠ 0 := sub_ne_zero.mpr hne
    have hs_dist : dist (t - z) 0 < δ := by
      simpa [Real.dist_eq] using hdist
    have hsl := hδ hs_ne hs_dist
    rw [smul_eq_mul, add_sub_cancel, htZ.2, hz.2, sub_zero, mul_zero, dist_zero_left] at hsl
    exact lt_irrefl _ hsl
  choose δ hδ_pos hδ_ball using hisol
  have hZ_finite : Z.Finite := by
    obtain ⟨s, hs_cov⟩ := hZ_compact.elim_finite_subcover
      (fun z : Z ↦ Metric.ball (z : ℝ) (δ z.1 z.2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos z hz)⟩)
    refine Set.Finite.subset (s.image Subtype.val).finite_toSet fun t ht ↦ ?_
    have hmem : t ∈ ⋃ z ∈ s, Metric.ball (z : ℝ) (δ z.1 z.2) := hs_cov ht
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨z, hz, hball⟩
    have htz : t = z.1 := hδ_ball z.1 z.2 t hball ht
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨z, Finset.mem_coe.mpr hz, htz.symm⟩
  let S : Finset ℝ := hZ_finite.toFinset
  have hlam_mem_S : lam₀ ∈ S :=
    hZ_finite.mem_toFinset.mpr ⟨Set.right_mem_Icc.mpr hlam_pos.le, hglam⟩
  let S' : Finset ℝ := S.erase 0
  have hS'_ne : S'.Nonempty :=
    ⟨lam₀, Finset.mem_erase.mpr ⟨hlam_pos.ne', hlam_mem_S⟩⟩
  let t₂ : ℝ := S'.min' hS'_ne
  have ht₂_mem_S' : t₂ ∈ S' := Finset.min'_mem S' hS'_ne
  have ht₂_ne : t₂ ≠ 0 := (Finset.mem_erase.mp ht₂_mem_S').1
  have ht₂_Z : t₂ ∈ Z := hZ_finite.mem_toFinset.mp (Finset.mem_of_mem_erase ht₂_mem_S')
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_Z.1.1 ht₂_ne.symm
  have hnozero : ∀ t ∈ Set.Ioo (0 : ℝ) t₂, g t ≠ 0 := by
    intro t ht_mem hgt
    have ht_Z : t ∈ Z :=
      ⟨⟨ht_mem.1.le, ht_mem.2.le.trans ht₂_Z.1.2⟩, hgt⟩
    have ht_S' : t ∈ S' :=
      Finset.mem_erase.mpr ⟨ht_mem.1.ne', hZ_finite.mem_toFinset.mpr ht_Z⟩
    exact not_lt_of_ge (Finset.min'_le S' t ht_S') ht_mem.2
  have hsub02 : Set.Icc (0 : ℝ) t₂ ⊆ I :=
    Set.Subset.trans (Set.Icc_subset_Icc_right ht₂_Z.1.2) hsubI
  obtain ⟨hd0, hsign0⟩ := hsign 0 h0 hg0
  obtain ⟨hdt₂, hsignt₂⟩ := hsign t₂ (hsubI ht₂_Z.1) ht₂_Z.2
  have hopp := opposite_sign_deriv_of_adjacent_zeros g g' ht₂_pos
    (fun t ht ↦ hg t (hsub02 ht)) hg0 ht₂_Z.2 hnozero hd0 hdt₂
  rw [hsign0, hsignt₂] at hopp
  have heps0 : ε = 0 := by linarith
  rw [heps0] at hsign0
  exact hd0 (Real.sign_eq_zero_iff.mp hsign0)

/-- **Compactness isolation and uniqueness of zeros (Section 3.2.3)**:
If `g : I → ℝ` is differentiable on a convex interval `I` containing `0`, `g(0) = 0`, and every
zero `t ∈ I` has nonzero derivative of the same fixed sign `ε`, then `g^{-1}(0) = {0}`. -/
theorem eq_zero_of_same_sign_deriv_at_zeros {I : Set ℝ} (hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) (g g' : ℝ → ℝ) (ε : ℝ)
    (hg : ∀ t ∈ I, HasDerivAt g (g' t) t) (hg0 : g 0 = 0)
    (hsign : ∀ t ∈ I, g t = 0 → g' t ≠ 0 ∧ Real.sign (g' t) = ε)
    {t : ℝ} (htI : t ∈ I) (hgt : g t = 0) : t = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
  · let Ineg : Set ℝ := {s : ℝ | -s ∈ I}
    have hIneg : Convex ℝ Ineg := by
      intro s₁ hs₁ s₂ hs₂ a b ha hb hab
      change -(a * s₁ + b * s₂) ∈ I
      have heq : -(a * s₁ + b * s₂) = a * (-s₁) + b * (-s₂) := by ring
      rw [heq]
      exact hI hs₁ hs₂ ha hb hab
    have h0neg : (0 : ℝ) ∈ Ineg := by
      change -(0 : ℝ) ∈ I
      simpa using h0
    have hg_neg : ∀ s ∈ Ineg, HasDerivAt (fun u ↦ g (-u)) (-g' (-s)) s := by
      intro s hs
      have hc := HasDerivAt.comp s (hg (-s) hs) (hasDerivAt_neg s)
      rw [mul_neg_one] at hc
      exact hc
    have hsign_neg : ∀ s ∈ Ineg, g (-s) = 0 → -g' (-s) ≠ 0 ∧ Real.sign (-g' (-s)) = -ε := by
      intro s hs hgs
      obtain ⟨hd, hsg⟩ := hsign (-s) hs hgs
      exact ⟨neg_ne_zero.mpr hd, by rw [Real.sign_neg, hsg]⟩
    have hneg_mem : -t ∈ Ineg := by
      change -(-t) ∈ I
      simpa using htI
    exact eq_zero_of_same_sign_deriv_at_zeros_pos hIneg h0neg (fun u ↦ g (-u)) (fun u ↦ -g' (-u))
      (-ε) hg_neg (by simpa using hg0) hsign_neg hneg_mem
      (by simpa using hgt) (neg_pos.mpr ht_neg)
  · exact eq_zero_of_same_sign_deriv_at_zeros_pos hI h0 g g' ε hg hg0 hsign htI hgt ht_pos

/-! ### Main Theorem (`thm:Nnplus1`): Global injectivity for `N = n + 1` -/

namespace AffineRidgeSigmoidNet

/-- **Theorem (`arXiv:2606.10806v1`, Section 3.2.3, geometric-topological proof)**:
Every one-hidden-layer affine-ridge sigmoid network `F : ℝ^n → ℝ^n` of width `N = n + 1`
satisfying `det DF(x) > 0` for all `x ∈ ℝ^n` is globally injective. -/
theorem injective_of_succ_width_geometric {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    Function.Injective net := by
  have hrkB : net.inputWeights.rank = n :=
    net.finrank_range_inputWeights_of_isPositiveJacobian hpos
  have hB_inj : Function.Injective net.inputWeights.mulVecLin := by
    have hrk := LinearMap.finrank_range_add_finrank_ker net.inputWeights.mulVecLin
    change net.inputWeights.rank + Module.finrank ℝ (LinearMap.ker net.inputWeights.mulVecLin) =
      Module.finrank ℝ (Fin n → ℝ) at hrk
    simp only [hrkB, Module.finrank_pi, Fintype.card_fin] at hrk
    have hker0 : Module.finrank ℝ (LinearMap.ker net.inputWeights.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  rw [net.injective_iff_geometricFiberUnique_of_injective_inputWeights hB_inj]
  obtain ⟨k, hk_ne, hk_mem, hkerA⟩ := net.exists_outputKernel_generator hpos
  obtain ⟨lam, hlam_ne, horthB⟩ := net.exists_orthogonal_inputWeights_functional hpos
  have hrkA : net.outputWeights.rank = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker net.outputWeights.mulVecLin
    change net.outputWeights.rank + Module.finrank ℝ net.outputKernel =
      Module.finrank ℝ (Fin (n + 1) → ℝ) at hrk
    simp only [net.finrank_outputKernel_of_isPositiveJacobian hpos, Module.finrank_pi,
      Fintype.card_fin] at hrk
    omega
  obtain ⟨C, hC_ne, hsign_det⟩ := sign_det_mul_mul_eq_mul_sign_pairing
    net.outputWeights net.inputWeights hrkA hrkB hk_ne hkerA hlam_ne horthB
  let eps : ℝ := Real.sign C
  intro p hp
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv_ker, hv_man⟩
    rw [hkerA, Submodule.mem_span_singleton] at hv_ker
    rcases hv_ker with ⟨t₀, ht₀⟩
    have hv_eq : v = p + t₀ • k := eq_add_of_sub_eq' ht₀.symm
    rw [hv_eq] at hv_man ⊢
    let g : ℝ → ℝ := fun t ↦ logitLevelSet lam net.hiddenBias (p + t • k)
    let g' : ℝ → ℝ := fun t ↦
      ∑ i : Fin (n + 1),
        lam i * (((p i + t * k i) * (1 - (p i + t * k i)))⁻¹ * k i)
    have hI_conv : Convex ℝ (fiberInterval p k) := convex_fiberInterval p k
    have h0_mem : (0 : ℝ) ∈ fiberInterval p k := zero_mem_fiberInterval hp k
    have hg0 : g 0 = 0 := net.logitLevelSet_zero_of_mem_hiddenManifold hpos hlam_ne horthB hp k
    have hg_deriv : ∀ t ∈ fiberInterval p k, HasDerivAt g (g' t) t := by
      intro t htI
      rw [mem_fiberInterval_iff, mem_unitCube_iff] at htI
      have hcoord : ∀ i : Fin (n + 1),
          HasDerivAt
            (fun s : ℝ ↦ lam i * (Real.log ((p i + s * k i) / (1 - (p i + s * k i))) -
              net.hiddenBias i))
            (lam i * (((p i + t * k i) * (1 - (p i + t * k i)))⁻¹ * k i)) t := by
        intro i
        have hy_pos : 0 < p i + t * k i := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (htI i).1
        have hy_lt : p i + t * k i < 1 := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (htI i).2
        have hy_ne : p i + t * k i ≠ 0 := hy_pos.ne'
        have h1y_ne : 1 - (p i + t * k i) ≠ 0 := (sub_pos.mpr hy_lt).ne'
        have hratio_ne : (p i + t * k i) / (1 - (p i + t * k i)) ≠ 0 :=
          div_ne_zero hy_ne h1y_ne
        have hlin : HasDerivAt (fun s : ℝ ↦ p i + s * k i) (k i) t := by
          simpa using ((hasDerivAt_id t).mul_const (k i)).const_add (p i)
        have hden : HasDerivAt (fun s : ℝ ↦ 1 - (p i + s * k i)) (-k i) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hlin
        have hdiv : HasDerivAt (fun s : ℝ ↦ (p i + s * k i) / (1 - (p i + s * k i)))
            ((k i * (1 - (p i + t * k i)) - (p i + t * k i) * (-k i)) /
              (1 - (p i + t * k i)) ^ 2) t :=
          hlin.div hden h1y_ne
        have hlog : HasDerivAt
            (fun s : ℝ ↦ Real.log ((p i + s * k i) / (1 - (p i + s * k i))))
            (((p i + t * k i) / (1 - (p i + t * k i)))⁻¹ *
              ((k i * (1 - (p i + t * k i)) - (p i + t * k i) * (-k i)) /
                (1 - (p i + t * k i)) ^ 2)) t :=
          HasDerivAt.comp t (Real.hasDerivAt_log hratio_ne) hdiv
        have hder_eq :
            ((p i + t * k i) / (1 - (p i + t * k i)))⁻¹ *
              ((k i * (1 - (p i + t * k i)) - (p i + t * k i) * (-k i)) /
                (1 - (p i + t * k i)) ^ 2) =
            ((p i + t * k i) * (1 - (p i + t * k i)))⁻¹ * k i := by
          field_simp [hy_ne, h1y_ne]
          ring
        rw [hder_eq] at hlog
        exact (hlog.sub_const (net.hiddenBias i)).const_mul (lam i)
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ i : Fin (n + 1),
            lam i * (Real.log ((p i + s * k i) / (1 - (p i + s * k i))) - net.hiddenBias i))
          (g' t) t :=
        HasDerivAt.fun_sum fun i _ ↦ hcoord i
      have heq_fn :
          (fun s : ℝ ↦ ∑ i : Fin (n + 1),
            lam i * (Real.log ((p i + s * k i) / (1 - (p i + s * k i))) - net.hiddenBias i)) =
          g := by
        ext s
        simp [g, logitLevelSet_apply, dotProduct, vecLogit_apply]
      rw [heq_fn] at hsum
      exact hsum
    have hsign : ∀ t ∈ fiberInterval p k, g t = 0 → g' t ≠ 0 ∧ Real.sign (g' t) = eps := by
      intro t htI hgt
      have hmem : p + t • k ∈ net.hiddenManifold :=
        (net.add_smul_mem_hiddenManifold_iff hpos hlam_ne horthB p k t).mpr ⟨htI, hgt⟩
      rcases hmem with ⟨x₀, hx₀⟩
      have hg't : g' t = dotProduct lam ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k) := by
        simp only [g', dotProduct, sigmoidDerivDiag_inv_mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hval : p i + t * k i = net.hiddenLayer x₀ i := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx₀.symm i
        rw [hval]
      rw [hg't]
      refine ⟨pairing_inv_sigmoidDerivDiag_ne_zero hpos hlam_ne horthB hk_mem hk_ne x₀, ?_⟩
      have hs := hsign_det (net.sigmoidDerivDiag x₀) (net.det_sigmoidDerivDiag_pos x₀)
      have hjac_pos :
          0 < (net.outputWeights * net.sigmoidDerivDiag x₀ * net.inputWeights).det := by
        rw [← jacobianMatrix_eval]
        exact hpos x₀
      rw [Real.sign_of_pos hjac_pos] at hs
      have heps_sq : eps * eps = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero C hC_ne with hneg | hposC
        · simp [eps, hneg]
        · simp [eps, hposC]
      have hmul := congrArg (fun r ↦ eps * r) hs
      change eps * 1 = eps * (eps * Real.sign (dotProduct lam ((net.sigmoidDerivDiag x₀)⁻¹ *ᵥ k)))
        at hmul
      rw [mul_one, ← mul_assoc, heps_sq, one_mul] at hmul
      exact hmul.symm
    obtain ⟨ht₀_mem, hgt₀⟩ :=
      (net.add_smul_mem_hiddenManifold_iff hpos hlam_ne horthB p k t₀).mp hv_man
    have ht₀_zero : t₀ = 0 :=
      eq_zero_of_same_sign_deriv_at_zeros hI_conv h0_mem g g' eps hg_deriv hg0 hsign ht₀_mem hgt₀
    rw [ht₀_zero, zero_smul, add_zero]
  · rintro rfl
    rw [sub_self]
    exact ⟨Submodule.zero_mem _, hp⟩

end AffineRidgeSigmoidNet

end Papers.arxiv_2606_10806
