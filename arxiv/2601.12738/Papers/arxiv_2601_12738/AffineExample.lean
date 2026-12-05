module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2601_12738.GlobalMonotonicity
public import Papers.arxiv_2601_12738.InertialConvergence
public import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Singular Non-Monotone Affine System and Repaired GIPPA Convergence

This module formalizes the first concrete example in Section 5 ("Numerical Examples",
lines 1488–1550) of `arXiv:2601.12738v1` and establishes intended-domain joint non-vacuity
instantiations of both the bijective-kernel and singular-kernel convergence theorems of Section 4
(`Papers.arxiv_2601_12738.InertialConvergence`) on a singular non-monotone affine operator on
$\mathbb{R}^3$:

For $F(x) = A x - b$ on `EuclideanSpace ℝ (Fin 3)` with
$A = \begin{bmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix}$ and
$b = (14, 32, 50)^\top$, we establish non-monotonicity of $F$, nonemptiness of $\mathrm{zer}(F)$
witnessed by $x^* = (1, 2, 3)^\top$, bijectivity of $v_1 = B_2$, well-definedness of the warped
resolvents $J_A^{v_2}$ and $J_{\gamma F}^{v_2}$ for $\gamma > 0$ with $v_2 = E_{11}$, failure of
global pair monotonicity for $(F, v_1)$ and $(F, v_2)$, Lipschitz $R$-continuity of $F^{-1}$ at
$0$ (Hoffman error bound via the generalized-inverse identity for $A + u u^\top$), and
strongly-weakly closed graph of $F$. Using the rank-$1$ kernel repairs
$v_1^{\mathrm{rep}} = A + u u^\top$ (invertible) and $v_2^{\mathrm{rep}} = u u^\top$ (singular
rank-$1$, non-bijective) with the stepsize and inertial schedules
$\gamma_n = \frac{1}{10} + \frac{3/10}{n + 10}$ and
$\alpha_n = \min\bigl\{\frac{3}{10}, \frac{n}{n + 10}\bigr\}$, we instantiate both the bijective
convergence theorem (yielding weak and norm convergence to a zero of $F$) and the non-bijective
convergence theorems (yielding $\mathrm{dist}(x_n, \mathrm{zer}(F)) \to 0$ and optimality of all
sequential weak cluster points).

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- Singular affine system and schedules: `example51VecB`, `example51VecB_def`, `example51Op`,
  `example51Op_def`, `example51Op_apply`, `example51Sol`, `example51Sol_def`,
  `example51KernelV1`, `example51KernelV1_def`, `example51KernelV1_apply`,
  `example51KernelV2`, `example51KernelV2_def`, `example51KernelV2_apply`,
  `example51RepairV1`, `example51RepairV1_def`, `example51RepairV1_apply`,
  `example51RepairV2`, `example51RepairV2_def`, `example51RepairV2_apply`,
  `example51Gamma`, `example51Gamma_def`, `example51Gamma_apply`,
  `example51Alpha`, `example51Alpha_def`, `example51Alpha_apply`,
  `example51Gamma_pos`, `iInf_example51Gamma`, `iInf_example51Gamma_pos`,
  `monotone_example51Alpha`, `example51Alpha_mem_Icc`.
- Singular affine analysis and repaired `GIPPA` convergence:
  `not_isSetMonotone_example51Op`, `example51Sol_mem_zeroSet`, `example51_zeroSet_nonempty`,
  `bijective_example51KernelV1`, `isWellDefinedWarpedResolvent_remark32A_v2`,
  `isWellDefinedWarpedResolvent_example51_v2`, `not_isMonotonePair_example51_v1`,
  `not_isMonotonePair_example51_v2`, `isRContinuousAt_opInv_example51Op`,
  `hasStronglyWeaklyClosedGraph_example51Op`, `bijective_example51RepairV1`,
  `isMonotonePair_example51_repairV1`, `isMonotoneWarpedKernel_example51_repairV1`,
  `example51_gippa_convergence_repairV1`, `not_bijective_example51RepairV2`,
  `isMonotonePair_example51_repairV2`, `isMonotoneWarpedKernel_example51_repairV2`,
  `example51_gippa_singular_kernel_asymptotic_regularity`,
  `example51_gippa_singular_kernel_infDist_zero`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 5,
lines 1488–1550):
- Example 5.1, first kernel $v_1$ and schedules (`\label{error0}`, lines 1488–1524):
  `example51VecB`, `example51Op`, `example51Sol`, `example51KernelV1`, `example51Gamma`,
  `example51Alpha`, `not_isSetMonotone_example51Op`, `example51Sol_mem_zeroSet`,
  `example51_zeroSet_nonempty`, `bijective_example51KernelV1`, `not_isMonotonePair_example51_v1`,
  `example51RepairV1`, `isMonotoneWarpedKernel_example51_repairV1`,
  `example51_gippa_convergence_repairV1`.
- Example 5.1, singular coordinate kernel $v_2$ (lines 1531–1550):
  `example51KernelV2`, `isWellDefinedWarpedResolvent_remark32A_v2`,
  `isWellDefinedWarpedResolvent_example51_v2`, `not_isMonotonePair_example51_v2`,
  `isRContinuousAt_opInv_example51Op`, `hasStronglyWeaklyClosedGraph_example51Op`,
  `example51RepairV2`, `not_bijective_example51RepairV2`,
  `isMonotoneWarpedKernel_example51_repairV2`,
  `example51_gippa_singular_kernel_asymptotic_regularity`,
  `example51_gippa_singular_kernel_infDist_zero`.

## Formalization Notes

In Example 5.1 (lines 1498–1502 and 1532–1544 of `arXiv:2601.12738v1`), the affine operator
$F(x) = A x - b$ uses the same $3 \times 3$ matrix $A$ and perturbations $v_1 = B_2 = A + E_{11}$
and $v_2 = B_1 = E_{11}$ discussed in Section 3.1 (lines 559–565):
- As stated in the paper, $v_1$ is invertible (`bijective_example51KernelV1`) and the warped
  resolvents $J_A^{v_2}$ and $J_{\gamma F}^{v_2}$ ($\gamma > 0$) are single-valued and everywhere
  defined since $\det(\gamma A + B_1) = -3 \gamma^2 \ne 0$
  (`isWellDefinedWarpedResolvent_remark32A_v2`, `isWellDefinedWarpedResolvent_example51_v2`).
- However, because $F(x) - F(y) = A(x - y)$, global pair monotonicity of $(F, v_1)$ and $(F, v_2)$
  on $\mathbb{R}^3$ fails at $x = (100, -201, 100)^\top$ and $y = (0, 0, 0)^\top$
  (`not_isMonotonePair_example51_v1`, `not_isMonotonePair_example51_v2`). Replacing $E_{11}$ by the
  rank-$1$ kernel perturbation $A_1 = u u^\top$ with $u = (1, -2, 1)^\top \in \ker A \cap \ker
  A^\top$ yields both an invertible globally monotone companion $v_1^{\mathrm{rep}} = A + A_1$
  (`example51RepairV1`) and a singular rank-$1$ globally monotone companion
  $v_2^{\mathrm{rep}} = A_1$ (`example51RepairV2`) satisfying all hypotheses of Section 4's
  convergence theorems (`example51_gippa_convergence_repairV1`,
  `example51_gippa_singular_kernel_infDist_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix

/-! ### Finite-Dimensional Euclidean and Matrix Helpers -/

section EuclideanHelpers

private lemma tendsto_of_tendsto_toWeakSpace_euclidean {ι : Type*} [Finite ι]
    {x : ℕ → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ ι) (x k)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ ι) x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hpi : Tendsto (fun k ↦ (e (x k) : ι → ℝ)) atTop (𝓝 (e x₀)) :=
    tendsto_pi_nhds.mpr fun i ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) (EuclideanSpace.proj i)
  exact (e.symm.continuous.tendsto (e x₀)).comp hpi

private lemma hasStronglyWeaklyClosedGraph_ofFun_of_continuous {ι : Type*} [Finite ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Continuous f) :
    HasStronglyWeaklyClosedGraph (ofFun f) := by
  rw [hasStronglyWeaklyClosedGraph_iff]
  intro x y x₀ y₀ hmem hx_weak hy_lim
  have hx_strong : Tendsto x atTop (𝓝 x₀) := tendsto_of_tendsto_toWeakSpace_euclidean hx_weak
  have hfx_lim : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)) := (hf.tendsto x₀).comp hx_strong
  have hy_eq : y = fun n ↦ f (x n) := funext fun n ↦ mem_ofFun_iff.mp (hmem n)
  rw [hy_eq] at hy_lim
  exact mem_ofFun_iff.mpr (tendsto_nhds_unique hy_lim hfx_lim)

private lemma leftInverse_toEuclideanLin_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    Function.LeftInverse M⁻¹.toEuclideanLin M.toEuclideanLin := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  intro x
  ext i
  have hmul : M⁻¹ *ᵥ (M *ᵥ x.ofLp) = x.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  exact congrFun hmul i

private lemma rightInverse_toEuclideanLin_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    Function.RightInverse M⁻¹.toEuclideanLin M.toEuclideanLin := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  intro y
  ext i
  have hmul : M *ᵥ (M⁻¹ *ᵥ y.ofLp) = y.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  exact congrFun hmul i

private lemma bijective_toEuclideanLin_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    Function.Bijective M.toEuclideanLin :=
  ⟨(leftInverse_toEuclideanLin_inv hM).injective,
    (rightInverse_toEuclideanLin_inv hM).surjective⟩

private lemma not_bijective_toEuclideanLin_of_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hdet : M.det = 0) :
    ¬ Function.Bijective M.toEuclideanLin := by
  rintro ⟨hinj, -⟩
  have hmul_inj : Function.Injective M.mulVec := fun u v huv ↦ by
    have heq : M.toEuclideanLin (WithLp.toLp 2 u) = M.toEuclideanLin (WithLp.toLp 2 v) := by
      ext i
      exact congrFun huv i
    exact congrArg WithLp.ofLp (hinj heq)
  have hunit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hmul_inj
  have hdet_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  rw [hdet] at hdet_unit
  exact not_isUnit_zero hdet_unit

private lemma isWellDefinedWarpedResolvent_of_bijective_add {H : Type*} [AddGroup H]
    {f v g : H → H} (hfg : ∀ z, f z + v z = g z) (hg : Function.Bijective g) :
    IsWellDefinedWarpedResolvent (ofFun f) v := by
  have hop : opAdd (ofFun f) (ofFun v) = ofFun g := by
    rw [opAdd_ofFun]
    exact congrArg ofFun (funext hfg)
  rw [isWellDefinedWarpedResolvent_iff, hop]
  refine ⟨isDisjointlyInjective_iff.mpr ?_, ?_⟩
  · intro z₁ z₂ w hw₁ hw₂
    rw [mem_ofFun_iff] at hw₁ hw₂
    exact hg.1 (hw₁.symm.trans hw₂)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hg.2 (v x)
    exact mem_operatorRange_iff.mpr ⟨z, mem_ofFun_iff.mpr hz.symm⟩

private lemma isWellDefinedWarpedResolvent_opSmul_affine_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} (b : EuclideanSpace ℝ ι)
    {γ : ℝ} (hunit : IsUnit (γ • A + B)) :
    IsWellDefinedWarpedResolvent
      (opSmul γ (ofFun fun x ↦ A.toEuclideanLin x - b)) B.toEuclideanLin := by
  rw [opSmul_ofFun]
  let M : Matrix ι ι ℝ := γ • A + B
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ M.toEuclideanLin z - γ • b
  have hfg : ∀ z : EuclideanSpace ℝ ι,
      γ • (A.toEuclideanLin z - b) + B.toEuclideanLin z = g z := fun z ↦ by
    have hlin : (γ • A + B).toEuclideanLin z = γ • A.toEuclideanLin z + B.toEuclideanLin z := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    dsimp only [g, M]
    rw [hlin, smul_sub]
    abel
  have hg_bij : Function.Bijective g := by
    obtain ⟨hinj, hsurj⟩ := bijective_toEuclideanLin_of_isUnit hunit
    refine ⟨fun z₁ z₂ hz ↦ hinj (sub_left_inj.mp hz), fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := hsurj (y + γ • b)
    exact ⟨z, by dsimp only [g]; rw [hz, add_sub_cancel_right]⟩
  exact isWellDefinedWarpedResolvent_of_bijective_add hfg hg_bij

private lemma isSetMonotone_ofFun_sub_const_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → H) (b : H) :
    IsSetMonotone (ofFun fun x ↦ f x - b) ↔ IsSetMonotone (ofFun f) := by
  simp only [isSetMonotone_ofFun_iff, isMonotoneOperator_iff, sub_sub_sub_cancel_right]

private lemma isMonotonePair_ofFun_sub_const_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g : H → H) (b : H) :
    IsMonotonePair (ofFun fun x ↦ f x - b) (ofFun g) ↔ IsMonotonePair (ofFun f) (ofFun g) := by
  simp only [isMonotonePair_ofFun_iff, sub_sub_sub_cancel_right]

end EuclideanHelpers

/-! ### Singular Non-Monotone Affine System and Repaired GIPPA Convergence -/

section Example51

/-- Right-hand side vector $b = (14, 32, 50)^\top \in \mathbb{R}^3$ of the singular affine system
$F(x) = A x - b$. -/
def example51VecB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![14, 32, 50]

/-- Definitional unfolding of `example51VecB`. -/
theorem example51VecB_def : example51VecB = WithLp.toLp 2 ![14, 32, 50] := rfl

/-- Singular non-monotone affine operator $F : \mathbb{R}^3 \to \mathbb{R}^3$ given by
$F(x) = A x - b$, where $A$ is `remark32A` and $b$ is `example51VecB`. -/
noncomputable def example51Op (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  remark32A.toEuclideanLin x - example51VecB

/-- Definitional unfolding of `example51Op`. -/
theorem example51Op_def (x : EuclideanSpace ℝ (Fin 3)) :
    example51Op x = remark32A.toEuclideanLin x - example51VecB := rfl

@[simp, grind =]
theorem example51Op_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example51Op x = remark32A.toEuclideanLin x - example51VecB := rfl

/-- Reference solution $x^* = (1, 2, 3)^\top \in \mathbb{R}^3$ satisfying $A x^* = b$. -/
def example51Sol : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 2, 3]

/-- Definitional unfolding of `example51Sol`. -/
theorem example51Sol_def : example51Sol = WithLp.toLp 2 ![1, 2, 3] := rfl

/-- Invertible continuous linear kernel $v_1 : \mathbb{R}^3 \to_L \mathbb{R}^3$ induced by
`remark32B2` ($= A + E_{11}$). -/
noncomputable def example51KernelV1 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  remark32B2.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `example51KernelV1`. -/
theorem example51KernelV1_def :
    example51KernelV1 = remark32B2.toEuclideanLin.toContinuousLinearMap := rfl

@[simp, grind =]
theorem example51KernelV1_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example51KernelV1 x = remark32B2.toEuclideanLin x := rfl

/-- Singular rank-$1$ coordinate kernel $v_2 : \mathbb{R}^3 \to_L \mathbb{R}^3$ induced by
`remark32B1` ($= E_{11}$). -/
noncomputable def example51KernelV2 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  remark32B1.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `example51KernelV2`. -/
theorem example51KernelV2_def :
    example51KernelV2 = remark32B1.toEuclideanLin.toContinuousLinearMap := rfl

@[simp, grind =]
theorem example51KernelV2_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example51KernelV2 x = remark32B1.toEuclideanLin x := rfl

/-- Repaired invertible continuous linear kernel $v_1^{\mathrm{rep}} : \mathbb{R}^3 \to_L
\mathbb{R}^3$ induced by `remark32RepairB2` ($= A + u u^\top$, $u = (1, -2, 1)^\top$). -/
noncomputable def example51RepairV1 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  remark32RepairB2.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `example51RepairV1`. -/
theorem example51RepairV1_def :
    example51RepairV1 = remark32RepairB2.toEuclideanLin.toContinuousLinearMap := rfl

@[simp, grind =]
theorem example51RepairV1_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example51RepairV1 x = remark32RepairB2.toEuclideanLin x := rfl

/-- Repaired singular rank-$1$ continuous linear kernel $v_2^{\mathrm{rep}} : \mathbb{R}^3 \to_L
\mathbb{R}^3$ induced by `remark32RepairA1` ($= u u^\top$, $u = (1, -2, 1)^\top$). -/
noncomputable def example51RepairV2 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  remark32RepairA1.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `example51RepairV2`. -/
theorem example51RepairV2_def :
    example51RepairV2 = remark32RepairA1.toEuclideanLin.toContinuousLinearMap := rfl

@[simp, grind =]
theorem example51RepairV2_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example51RepairV2 x = remark32RepairA1.toEuclideanLin x := rfl

/-- Stepsize schedule $\gamma_n = \frac{1}{10} + \frac{3 / 10}{n + 10}$ for $n \in \mathbb{N}$. -/
noncomputable def example51Gamma (n : ℕ) : ℝ :=
  1 / 10 + (3 / 10) / ((n : ℝ) + 10)

/-- Definitional unfolding of `example51Gamma`. -/
theorem example51Gamma_def (n : ℕ) :
    example51Gamma n = 1 / 10 + (3 / 10) / ((n : ℝ) + 10) := rfl

@[simp, grind =]
theorem example51Gamma_apply (n : ℕ) :
    example51Gamma n = 1 / 10 + (3 / 10) / ((n : ℝ) + 10) := rfl

/-- Inertial parameter schedule $\alpha_n = \min\bigl\{\frac{3}{10}, \frac{n}{n + 10}\bigr\}$ for
$n \in \mathbb{N}$. -/
noncomputable def example51Alpha (n : ℕ) : ℝ :=
  min (3 / 10) ((n : ℝ) / ((n : ℝ) + 10))

/-- Definitional unfolding of `example51Alpha`. -/
theorem example51Alpha_def (n : ℕ) :
    example51Alpha n = min (3 / 10) ((n : ℝ) / ((n : ℝ) + 10)) := rfl

@[simp, grind =]
theorem example51Alpha_apply (n : ℕ) :
    example51Alpha n = min (3 / 10) ((n : ℝ) / ((n : ℝ) + 10)) := rfl

/-- Every stepsize $\gamma_n = \frac{1}{10} + \frac{3/10}{n + 10}$ is strictly positive. -/
theorem example51Gamma_pos (n : ℕ) : 0 < example51Gamma n := by
  rw [example51Gamma_def]
  positivity

/-- The infimum $\inf_{n \in \mathbb{N}} \gamma_n$ of `example51Gamma` equals $\frac{1}{10}$. -/
theorem iInf_example51Gamma : (⨅ n, example51Gamma n) = 1 / 10 := by
  have hlb : ∀ n : ℕ, (1 / 10 : ℝ) ≤ example51Gamma n := fun n ↦ by
    rw [example51Gamma_def]
    have hpos : (0 : ℝ) ≤ (3 / 10) / ((n : ℝ) + 10) := by positivity
    linarith
  refine le_antisymm ?_ (le_ciInf hlb)
  have hlim : Tendsto example51Gamma atTop (𝓝 (1 / 10)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (3 / 10 : ℝ) / ((n : ℝ) + 10)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hadd : Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) + (3 / 10 : ℝ) / ((n : ℝ) + 10))
        atTop (𝓝 ((1 / 10 : ℝ) + 0)) := tendsto_const_nhds.add hdiv
    simpa only [add_zero, ← example51Gamma_def] using hadd
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    ciInf_le ⟨1 / 10, by rintro _ ⟨k, rfl⟩; exact hlb k⟩ n)

/-- Positivity of $\inf_{n \in \mathbb{N}} \gamma_n$ for `example51Gamma`. -/
theorem iInf_example51Gamma_pos : 0 < ⨅ n, example51Gamma n := by
  rw [iInf_example51Gamma]
  norm_num

/-- The inertial schedule `example51Alpha` is nondecreasing on $\mathbb{N}$. -/
theorem monotone_example51Alpha : Monotone example51Alpha := by
  intro m n hmn
  rw [example51Alpha_def, example51Alpha_def]
  refine min_le_min_left (3 / 10) ?_
  have hm : (0 : ℝ) < (m : ℝ) + 10 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 10 := by positivity
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  rw [div_le_div_iff₀ hm hn]
  linarith

/-- Every inertial parameter `example51Alpha n` belongs to $[0, 3/10]$. -/
theorem example51Alpha_mem_Icc (n : ℕ) : example51Alpha n ∈ Set.Icc (0 : ℝ) (3 / 10) := by
  rw [example51Alpha_def]
  exact ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩

/-- The affine operator `example51Op` is not monotone on $\mathbb{R}^3$. -/
theorem not_isSetMonotone_example51Op : ¬ IsSetMonotone (ofFun example51Op) := by
  have heq : example51Op = fun x ↦ remark32A.toEuclideanLin x - example51VecB := rfl
  rw [heq, isSetMonotone_ofFun_sub_const_iff, ← isMonotoneMatrix_iff_isSetMonotone_toEuclideanLin]
  exact not_isMonotoneMatrix_remark32A

private lemma remark32A_example51Sol : remark32A.toEuclideanLin example51Sol = example51VecB := by
  ext i
  rw [example51Sol_def, example51VecB_def]
  change (remark32A *ᵥ ![1, 2, 3]) i = (![14, 32, 50] : Fin 3 → ℝ) i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · change (1 : ℝ) * 1 + 2 * 2 + 3 * 3 = 14; norm_num
  · change (4 : ℝ) * 1 + 5 * 2 + 6 * 3 = 32; norm_num
  · change (7 : ℝ) * 1 + 8 * 2 + 9 * 3 = 50; norm_num

/-- The vector $x^* = (1, 2, 3)^\top$ is a zero of `example51Op`. -/
theorem example51Sol_mem_zeroSet : example51Sol ∈ zeroSet (ofFun example51Op) := by
  rw [zeroSet_ofFun, Set.mem_ofPred_eq, example51Op_apply, remark32A_example51Sol, sub_self]

/-- The solution set $\mathrm{zer}(F)$ of `example51Op` is nonempty. -/
theorem example51_zeroSet_nonempty : (zeroSet (ofFun example51Op)).Nonempty :=
  ⟨example51Sol, example51Sol_mem_zeroSet⟩

/-- The perturbed kernel `example51KernelV1` ($v_1 = B_2$) is bijective on $\mathbb{R}^3$. -/
theorem bijective_example51KernelV1 : Function.Bijective example51KernelV1 :=
  bijective_toEuclideanLin_of_isUnit isUnit_remark32B2

/-- The warped resolvent $J_A^{v_2}$ of `remark32A` with respect to the singular rank-$1$ kernel
`example51KernelV2` ($v_2 = E_{11}$) is single-valued and everywhere defined on $\mathbb{R}^3$. -/
theorem isWellDefinedWarpedResolvent_remark32A_v2 :
    IsWellDefinedWarpedResolvent (ofFun remark32A.toEuclideanLin) example51KernelV2 := by
  have hunit : IsUnit ((1 : ℝ) • remark32A + remark32B1) := by
    rw [one_smul, ← remark32B2_eq_add]
    exact isUnit_remark32B2
  have hwd := isWellDefinedWarpedResolvent_opSmul_affine_of_isUnit 0 hunit
  have hv : (⇑example51KernelV2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      remark32B1.toEuclideanLin := rfl
  rw [hv]
  simpa only [sub_zero, opSmul_one] using hwd

/-- For every positive stepsize $\gamma > 0$, the warped resolvent $J_{\gamma F}^{v_2}$ of
`example51Op` with respect to `example51KernelV2` ($v_2 = E_{11}$) is well-defined on
$\mathbb{R}^3$ since $\det(\gamma A + B_1) = -3 \gamma^2 \ne 0$. -/
theorem isWellDefinedWarpedResolvent_example51_v2 {γ : ℝ} (hγ : 0 < γ) :
    IsWellDefinedWarpedResolvent (opSmul γ (ofFun example51Op)) example51KernelV2 := by
  have hunit : IsUnit (γ • remark32A + remark32B1) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_smul_remark32A_add_remark32B1, isUnit_iff_ne_zero]
    have hpos : 0 < γ ^ 2 := sq_pos_of_pos hγ
    linarith
  exact isWellDefinedWarpedResolvent_opSmul_affine_of_isUnit example51VecB hunit

/-- The pair `(ofFun example51Op, ofFun example51KernelV1)` is not globally monotone on
$\mathbb{R}^3$. -/
theorem not_isMonotonePair_example51_v1 :
    ¬ IsMonotonePair (ofFun example51Op) (ofFun example51KernelV1) := by
  have heq : example51Op = fun x ↦ remark32A.toEuclideanLin x - example51VecB := rfl
  have hv : (⇑example51KernelV1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      remark32B2.toEuclideanLin := rfl
  rw [heq, hv, isMonotonePair_ofFun_sub_const_iff]
  exact not_isMonotonePair_remark32_B2

/-- The pair `(ofFun example51Op, ofFun example51KernelV2)` is not globally monotone on
$\mathbb{R}^3$. -/
theorem not_isMonotonePair_example51_v2 :
    ¬ IsMonotonePair (ofFun example51Op) (ofFun example51KernelV2) := by
  have heq : example51Op = fun x ↦ remark32A.toEuclideanLin x - example51VecB := rfl
  have hv : (⇑example51KernelV2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      remark32B1.toEuclideanLin := rfl
  rw [heq, hv, isMonotonePair_ofFun_sub_const_iff]
  exact not_isMonotonePair_remark32_B1

/-- Hoffman error bound / $R$-continuity at $0$ for the inverse relation $F^{-1}$ of `example51Op`:
using the invertible orthogonal-kernel perturbation $B_2^{\mathrm{rep}} = A + A_1$ with
$A_1^\top A = 0$, every $x \in F^{-1}(y)$ satisfies $x - (B_2^{\mathrm{rep}})^{-1} y \in F^{-1}(0)$,
giving Lipschitz $R$-continuity of `opInv (ofFun example51Op)` at $0$. -/
theorem isRContinuousAt_opInv_example51Op :
    IsRContinuousAt (opInv (ofFun example51Op)) 0 := by
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    remark32RepairB2⁻¹.toEuclideanLin.toContinuousLinearMap
  let K : ℝ := max ‖R‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_right : ∀ y : EuclideanSpace ℝ (Fin 3),
      remark32RepairB2.toEuclideanLin (R y) = y :=
    rightInverse_toEuclideanLin_inv isUnit_remark32RepairB2
  have horth : ∀ z v : EuclideanSpace ℝ (Fin 3),
      ⟪remark32RepairA1.toEuclideanLin z, remark32A.toEuclideanLin v⟫_ℝ = 0 := fun z v ↦ by
    have hdot : ⟪remark32RepairA1.toEuclideanLin z, remark32A.toEuclideanLin v⟫_ℝ =
        ⟪z, (remark32RepairA1ᵀ * remark32A).toEuclideanLin v⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hdot, transpose_remark32RepairA1_mul_eq_zero]
    simp
  rw [isRContinuousAt_iff]
  refine ⟨1, zero_lt_one, fun r ↦ K * r, fun r hr ↦ mul_nonneg hK_pos.le hr,
    fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left hab hK_pos.le, mul_zero K, ?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ K * r) := continuous_const.mul continuous_id
    have h0 : Tendsto (fun r : ℝ ↦ K * r) (𝓝 0) (𝓝 (K * 0)) := hcont.tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · intro y _ x hx
    rw [mem_opInv_iff, mem_ofFun_iff, example51Op_apply, ← remark32A_example51Sol,
      ← map_sub] at hx
    let z : EuclideanSpace ℝ (Fin 3) := R y
    have hBz : remark32A.toEuclideanLin z + remark32RepairA1.toEuclideanLin z = y := by
      have h1 := hR_right y
      rw [remark32RepairB2_def, map_add, LinearMap.add_apply] at h1
      exact h1
    have hA1z : remark32RepairA1.toEuclideanLin z = 0 := by
      have hsum : ⟪remark32RepairA1.toEuclideanLin z,
          remark32A.toEuclideanLin z + remark32RepairA1.toEuclideanLin z⟫_ℝ =
          ⟪remark32RepairA1.toEuclideanLin z, remark32A.toEuclideanLin (x - example51Sol)⟫_ℝ := by
        rw [hBz, hx]
      rw [inner_add_right, horth z z, horth z (x - example51Sol), zero_add,
        real_inner_self_eq_norm_sq] at hsum
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
    have hAz : remark32A.toEuclideanLin z = y := by
      rw [hA1z, add_zero] at hBz
      exact hBz
    have hx_orig : remark32A.toEuclideanLin x - example51VecB = y := by
      rw [← remark32A_example51Sol, ← map_sub]
      exact hx.symm
    have hx0_mem : x - z ∈ opInv (ofFun example51Op) 0 := by
      rw [mem_opInv_iff, mem_ofFun_iff, example51Op_apply, map_sub, hAz]
      have h0 : remark32A.toEuclideanLin x - y - example51VecB = 0 := by
        calc remark32A.toEuclideanLin x - y - example51VecB
            = (remark32A.toEuclideanLin x - example51VecB) - y := by abel
          _ = 0 := by rw [hx_orig, sub_self]
      exact h0.symm
    rw [sub_zero]
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · have hy_eq : y = 0 := norm_eq_zero.mp hy0.symm
      subst hy_eq
      have hz0 : z = 0 := map_zero R
      refine Set.mem_add.mpr ⟨x, by simpa [hz0] using hx0_mem, 0, ?_, add_zero x⟩
      exact Set.mem_smul_set.mpr ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩
    · have hKy_pos : 0 < K * ‖y‖ := mul_pos hK_pos hy_pos
      let u : EuclideanSpace ℝ (Fin 3) := (K * ‖y‖)⁻¹ • z
      have hu_ball : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hKy_pos.le), inv_mul_le_iff₀ hKy_pos, mul_one]
        calc ‖z‖ = ‖R y‖ := rfl
          _ ≤ ‖R‖ * ‖y‖ := R.le_opNorm y
          _ ≤ K * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)
      refine Set.mem_add.mpr ⟨x - z, hx0_mem, z, ?_, sub_add_cancel x z⟩
      exact Set.mem_smul_set.mpr ⟨u, hu_ball, smul_inv_smul₀ hKy_pos.ne' z⟩

/-- The continuous affine operator `example51Op` on $\mathbb{R}^3$ has a strongly-weakly closed
graph. -/
theorem hasStronglyWeaklyClosedGraph_example51Op :
    HasStronglyWeaklyClosedGraph (ofFun example51Op) := by
  refine hasStronglyWeaklyClosedGraph_ofFun_of_continuous ?_
  have hcontA : Continuous remark32A.toEuclideanLin :=
    remark32A.toEuclideanLin.toContinuousLinearMap.continuous
  exact hcontA.sub continuous_const

/-- The repaired companion kernel `example51RepairV1` ($v_1^{\mathrm{rep}} = A + u u^\top$) is
bijective on $\mathbb{R}^3$. -/
theorem bijective_example51RepairV1 : Function.Bijective example51RepairV1 :=
  bijective_toEuclideanLin_of_isUnit isUnit_remark32RepairB2

/-- The pair `(ofFun example51Op, ofFun example51RepairV1)` is globally monotone on
$\mathbb{R}^3$. -/
theorem isMonotonePair_example51_repairV1 :
    IsMonotonePair (ofFun example51Op) (ofFun example51RepairV1) := by
  have heq : example51Op = fun x ↦ remark32A.toEuclideanLin x - example51VecB := rfl
  have hv : (⇑example51RepairV1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      remark32RepairB2.toEuclideanLin := rfl
  rw [heq, hv, isMonotonePair_ofFun_sub_const_iff]
  exact isMonotonePair_remark32_repairB2

/-- `example51Op`, the invertible repaired kernel `example51RepairV1`, and the stepsize schedule
`example51Gamma` satisfy `IsMonotoneWarpedKernel`. -/
theorem isMonotoneWarpedKernel_example51_repairV1 :
    IsMonotoneWarpedKernel (ofFun example51Op) example51RepairV1 example51Gamma := by
  rw [isMonotoneWarpedKernel_iff]
  refine ⟨example51Gamma_pos, isMonotonePair_example51_repairV1, fun n ↦ ?_⟩
  have hunit : IsUnit (example51Gamma n • remark32A + remark32RepairB2) := by
    have hrew : example51Gamma n • remark32A + remark32RepairB2 =
        (example51Gamma n + 1) • remark32A + remark32RepairA1 := by
      rw [remark32RepairB2_def, add_smul, one_smul, add_assoc]
    rw [hrew, Matrix.isUnit_iff_isUnit_det, det_smul_remark32A_add_remark32RepairA1,
      isUnit_iff_ne_zero]
    have hpos : 0 < (example51Gamma n + 1) ^ 2 :=
      sq_pos_of_pos (by linarith [example51Gamma_pos n])
    linarith
  exact isWellDefinedWarpedResolvent_opSmul_affine_of_isUnit example51VecB hunit

/-- Global weak and strong convergence of `GIPPA` on the singular non-monotone affine system
`example51Op` with the invertible repaired kernel `example51RepairV1` and schedules
`example51Gamma`, `example51Alpha`: for arbitrary initial points $x_0, x_1 \in \mathbb{R}^3$, the
trajectory converges weakly and in norm to a unique limit $x^* \in \mathrm{zer}(F)$. -/
theorem example51_gippa_convergence_repairV1 (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    ∃! xStar : EuclideanSpace ℝ (Fin 3),
      xStar ∈ zeroSet (ofFun example51Op) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 3))
          (gippaSeq (ofFun example51Op) example51RepairV1 example51Gamma
            example51Alpha x₀ x₁ n)) atTop
          (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 3)) xStar)) ∧
        Tendsto (gippaSeq (ofFun example51Op) example51RepairV1 example51Gamma
          example51Alpha x₀ x₁) atTop (𝓝 xStar) := by
  have hαBar : (3 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 3) := ⟨by norm_num, by norm_num⟩
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_weak⟩, huniq⟩ :=
    gippa_weak_convergence (x₀ := x₀) (x₁ := x₁)
      isMonotoneWarpedKernel_example51_repairV1 example51_zeroSet_nonempty
      monotone_example51Alpha hαBar example51Alpha_mem_Icc iInf_example51Gamma_pos
      hasStronglyWeaklyClosedGraph_example51Op bijective_example51RepairV1
  refine ⟨xStar, ⟨hxStar_mem, hxStar_weak,
    tendsto_of_tendsto_toWeakSpace_euclidean hxStar_weak⟩, ?_⟩
  rintro z ⟨hz_mem, hz_weak, -⟩
  exact huniq z ⟨hz_mem, hz_weak⟩

/-- The repaired rank-$1$ kernel `example51RepairV2` ($v_2^{\mathrm{rep}} = u u^\top$) is not
bijective on $\mathbb{R}^3$. -/
theorem not_bijective_example51RepairV2 : ¬ Function.Bijective example51RepairV2 := by
  have hdet : remark32RepairA1.det = 0 := by
    simpa using det_smul_remark32A_add_remark32RepairA1 0
  exact not_bijective_toEuclideanLin_of_det_eq_zero hdet

/-- The pair `(ofFun example51Op, ofFun example51RepairV2)` is globally monotone on
$\mathbb{R}^3$. -/
theorem isMonotonePair_example51_repairV2 :
    IsMonotonePair (ofFun example51Op) (ofFun example51RepairV2) := by
  have heq : example51Op = fun x ↦ remark32A.toEuclideanLin x - example51VecB := rfl
  have hv : (⇑example51RepairV2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      remark32RepairA1.toEuclideanLin := rfl
  rw [heq, hv, isMonotonePair_ofFun_sub_const_iff]
  exact isMonotonePair_remark32_repairA1

/-- Even though `example51RepairV2` is singular (rank-$1$), `example51Op`, `example51RepairV2`,
and `example51Gamma` satisfy `IsMonotoneWarpedKernel` since
$\det(\gamma_n A + A_1) = -108 \gamma_n^2 \ne 0$. -/
theorem isMonotoneWarpedKernel_example51_repairV2 :
    IsMonotoneWarpedKernel (ofFun example51Op) example51RepairV2 example51Gamma := by
  rw [isMonotoneWarpedKernel_iff]
  refine ⟨example51Gamma_pos, isMonotonePair_example51_repairV2, fun n ↦ ?_⟩
  have hunit : IsUnit (example51Gamma n • remark32A + remark32RepairA1) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_smul_remark32A_add_remark32RepairA1,
      isUnit_iff_ne_zero]
    have hpos : 0 < example51Gamma n ^ 2 := sq_pos_of_pos (example51Gamma_pos n)
    linarith
  exact isWellDefinedWarpedResolvent_opSmul_affine_of_isUnit example51VecB hunit

/-- Asymptotic warped regularity of `GIPPA` on `example51Op` with the singular rank-$1$ kernel
`example51RepairV2`: boundedness of $(\|v(x_n) - v(x^*)\|^2)$, summability of
$\sum_n \|v(x_{n+1}) - v(x_n)\|^2$, $\|v(y_n) - v(x_{n+1})\| \to 0$, and vanishing scaled graph
residuals $\gamma_n^{-1}(v(y_n) - v(x_{n+1})) \to 0$ in $F(x_{n+1})$. -/
theorem example51_gippa_singular_kernel_asymptotic_regularity
    (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    let x := gippaSeq (ofFun example51Op) example51RepairV2 example51Gamma example51Alpha x₀ x₁
    Bornology.IsBounded
        (Set.range fun n ↦ ‖example51RepairV2 (x n) - example51RepairV2 example51Sol‖ ^ 2) ∧
      Summable (fun n ↦ ‖example51RepairV2 (x (n + 1)) - example51RepairV2 (x n)‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖example51RepairV2 (gippaExtrap x example51Alpha n) -
        example51RepairV2 (x (n + 1))‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (example51Gamma n)⁻¹ •
        (example51RepairV2 (gippaExtrap x example51Alpha n) -
          example51RepairV2 (x (n + 1)))) atTop (𝓝 0) := by
  intro x
  have hαBar : (3 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 3) := ⟨by norm_num, by norm_num⟩
  have hbd := gippa_isBounded_and_summable_norm_sub_sq (x₀ := x₀) (x₁ := x₁)
    isMonotoneWarpedKernel_example51_repairV2 example51Sol_mem_zeroSet
    monotone_example51Alpha hαBar example51Alpha_mem_Icc
  have hextrap := gippa_tendsto_norm_extrap_sub_zero (x₀ := x₀) (x₁ := x₁)
    isMonotoneWarpedKernel_example51_repairV2 example51_zeroSet_nonempty
    monotone_example51Alpha hαBar example51Alpha_mem_Icc
  have hres := gippa_tendsto_residual_zero (x₀ := x₀) (x₁ := x₁)
    isMonotoneWarpedKernel_example51_repairV2 example51_zeroSet_nonempty
    monotone_example51Alpha hαBar example51Alpha_mem_Icc iInf_example51Gamma_pos
  exact ⟨hbd.1, hbd.2, hextrap, hres.1⟩

/-- Non-bijective convergence instantiation for `example51Op` with the singular rank-$1$ kernel
`example51RepairV2`: for arbitrary $x_0, x_1 \in \mathbb{R}^3$, the distance
$\mathrm{dist}(x_n, \mathrm{zer}(F))$ converges to $0$ as $n \to \infty$ and every sequential weak
cluster point of $(x_n)$ belongs to $\mathrm{zer}(F)$. -/
theorem example51_gippa_singular_kernel_infDist_zero
    (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun n ↦ Metric.infDist
        (gippaSeq (ofFun example51Op) example51RepairV2 example51Gamma example51Alpha x₀ x₁ n)
        (zeroSet (ofFun example51Op))) atTop (𝓝 0) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin 3),
        IsWeakSeqClusterPt
          (gippaSeq (ofFun example51Op) example51RepairV2 example51Gamma example51Alpha x₀ x₁)
          xStar →
        xStar ∈ zeroSet (ofFun example51Op) := by
  have hαBar : (3 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 3) := ⟨by norm_num, by norm_num⟩
  refine ⟨gippa_tendsto_infDist_zeroSet_zero (x₀ := x₀) (x₁ := x₁)
      isMonotoneWarpedKernel_example51_repairV2 example51_zeroSet_nonempty
      monotone_example51Alpha hαBar example51Alpha_mem_Icc iInf_example51Gamma_pos
      isRContinuousAt_opInv_example51Op,
    fun xStar hx ↦ gippa_weakSeqClusterPt_mem_zeroSet (x₀ := x₀) (x₁ := x₁)
      isMonotoneWarpedKernel_example51_repairV2 example51_zeroSet_nonempty
      monotone_example51Alpha hαBar example51Alpha_mem_Icc iInf_example51Gamma_pos
      hasStronglyWeaklyClosedGraph_example51Op hx⟩

end Example51

end Papers.arxiv_2601_12738
