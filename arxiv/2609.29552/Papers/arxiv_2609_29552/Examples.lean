module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Minh Thuan Tran, Thi Thanh
   Tien Pham, Kim Thuong Vo, "Reducing the Lipschitz Constant in Tseng Algorithm and the
   Convergence Analysis", arXiv:2609.29552, https://arxiv.org/abs/2609.29552v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29552.Preliminaries
public import Papers.arxiv_2609_29552.Convergence
public import Papers.arxiv_2609_29552.ExampleOperators

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 4 Numerical Examples: Non-Monotone Operator Splittings

Formalization of the four operator-splitting benchmark problems on `EuclideanSpace ℝ (Fin 3)` from
Section 4 of `arXiv:2609.29552v1` (Ba Khiet Le, Minh Thuan Tran, Thi Thanh Tien Pham, and Kim
Thuong Vo, *Reducing the Lipschitz Constant in Tseng Algorithm and the Convergence Analysis*,
`LTTT_2026.tex`, lines 521–767):

1. **Shared initial state**: initial iterate $x^0 = (1, 1, 1)^T$ (`exampleInitVec`).
2. **Example 1**: non-monotone splitting $(\mathrm{ofFun}\;A, B)$ at $\gamma = 2$ achieving global
   linear convergence with squared-norm factor $\frac{29}{50}$
   (`existsUnique_example1_tseng_linear_convergence`, `example1_tseng_initVec_linear_convergence`)
   and midpoint regularity (`existsUnique_example1_tseng_convergence`), contrasted with the
   classical $(0, A + B)$ step-size bound $\gamma < \frac{100}{982}$ (`example1_classical_step_lt`,
   `not_example1_classical_step_two`) and classical linear convergence at $\gamma = \frac{1}{20}$
   with factor $\frac{79}{100}$ (`existsUnique_example1_classical_tseng_linear_convergence`).
3. **Examples 2 and 3 ($A_M = \mathrm{diag}(\frac{1}{5}, 5, M)$ for $M \ge 5$, specialized to
   $M = 100$ and $M = 10^{10}$)**: monotone-but-not-strongly-monotone sums $A_M + B$ where
   $(\mathrm{ofFun}\;A_M, B)$ converges strongly at $\gamma = 2$ independent of $M$
   (`existsUnique_stiffDiag_tseng_convergence`, `existsUnique_example2_tseng_convergence`,
   `existsUnique_example3_tseng_convergence`), whereas classical $(0, A_M + B)$ step sizes obey
   $\gamma < \frac{1}{M}$ (`exampleStiffSumOp_classical_step_lt_inv`), with verified classical
   convergence at $\gamma = 0.008$ and $\gamma = 10^{-11}$.
4. **Example 4 ($0 \in N_C(x) + A x + B(x)$ on $C = [-1, 1]^3$)**: geometry of `unitCube3`,
   multi-valuedness of $A_1 = N_C + A$ (`exists_ne_mem_example4SetOp`), closed-form evaluation of
   $J_{2(N_C + A)}$ via $I + 2 A = F^T F$ (`resolvent_example4SetOp_two`), strict monotonicity of
   $A_M + B$ (`strictMono_inner_exampleStiffSumOp`), exact zero-set characterization
   (`mem_zeroSet_example4TotalOp_iff`, `existsUnique_mem_zeroSet_example4TotalOp`), and norm and
   weak convergence of $(N_C + A, B)$ at $\gamma = 2$ and $(N_C, A + B)$ at $\gamma = 0.008$.

## Main declarations

- Shared initial iterate: `exampleInitVec`.
- Example 1: `opAdd_example1LinearOp_exampleTrigOp`,
  `existsUnique_example1_tseng_linear_convergence`, `example1_tseng_initVec_linear_convergence`,
  `existsUnique_example1_tseng_convergence`, `example1_classical_step_lt`,
  `not_example1_classical_step_two`, `existsUnique_example1_classical_tseng_linear_convergence`,
  `example1_classical_tseng_initVec_linear_convergence`.
- Examples 2 & 3: `opAdd_exampleStiffDiagOp_exampleTrigOp`,
  `existsUnique_stiffDiag_tseng_convergence`, `exampleStiffSumOp_classical_step_lt_inv`,
  `existsUnique_stiffDiag_classical_tseng_convergence`, `existsUnique_example2_tseng_convergence`,
  `example2_tseng_initVec_convergence`, `example2_classical_step_lt`,
  `existsUnique_example2_classical_tseng_convergence`, `existsUnique_example3_tseng_convergence`,
  `example3_tseng_initVec_convergence`, `example3_classical_step_lt`,
  `existsUnique_example3_classical_tseng_convergence`.
- Example 4: `unitCube3`, `convexNormalCone_unitCube3_eq_singleton_zero_of_abs_lt_one`,
  `resolvent_convexNormalCone_unitCube3`, `example4Matrix`, `toEuclideanLin_example4Matrix`,
  `posSemidef_example4Matrix`, `example4SetOp`, `exists_ne_mem_example4SetOp`,
  `example4FactorMatrix`, `isUnit_det_example4FactorMatrix`, `one_add_two_smul_example4Matrix`,
  `isMaximalMonotone_example4SetOp`, `existsUnique_resolvent_example4SetOp`,
  `resolvent_example4SetOp_two`, `strictMono_inner_exampleStiffSumOp`,
  `isMaximalMonotone_example4TotalOp`, `mem_zeroSet_example4TotalOp_iff`,
  `existsUnique_mem_zeroSet_example4TotalOp`, `existsUnique_example4_tseng_convergence`,
  `example4_tseng_initVec_convergence`, `example4_classical_step_lt`,
  `existsUnique_example4_classical_tseng_convergence`.

## Source correspondence

Anchored to `LTTT_2026.tex` (`\label{sec5}`, lines 521–767):
- Initial point $x^0 = (1, 1, 1)^T$ (line 543): `exampleInitVec`.
- Example 1, `\label{fig:ex6}` (lines 523–579): Section 2 declarations.
- Example 2, `\label{tab:ex1}` (lines 582–636): Section 3
  general and $M = 100$ declarations.
- Example 3, `\label{tab:ex2}` (lines 638–696): Section 3
  $M = 10^{10}$ declarations.
- Example 4, `\label{tab:ex4}`
  (lines 698–767): Section 4 declarations.

## Formalization Notes

As documented in `Papers.arxiv_2609_29552.ExampleOperators`, line 540 of `LTTT_2026.tex`
(`arXiv:2609.29552v1`) quotes strong-monotonicity and Lipschitz constants $4.33$ and $9.67$ for the
Example 1 sum $A + B$, whereas off-diagonal trigonometric coupling places the sharp constants in
$[4.20, 4.21)$ and $(9.82, 9.83]$. Using the verified bounds $\alpha = \frac{21}{5}$,
$L = \frac{983}{100}$, and $L_{\min} > \frac{982}{100}$ preserves all qualitative conclusions of
Example 1 in Lean under standard Lean axioms.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_29552

open MonotoneOperator

/-! ### 1. Shared Initial State and Set-Valued Operator Sum Bridges -/

/-- Initial iterate $x^0 = (1, 1, 1)^T$ on `EuclideanSpace ℝ (Fin 3)` used in the numerical
splitting experiments. -/
def exampleInitVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
/-- Definitional formula for `exampleInitVec`. -/
theorem exampleInitVec_def : exampleInitVec = WithLp.toLp 2 ![1, 1, 1] := rfl
@[simp, grind =] theorem exampleInitVec_ofLp_zero : exampleInitVec.ofLp 0 = 1 := rfl
@[simp, grind =] theorem exampleInitVec_ofLp_one : exampleInitVec.ofLp 1 = 1 := rfl
@[simp, grind =] theorem exampleInitVec_ofLp_two : exampleInitVec.ofLp 2 = 1 := rfl

section OperatorBridges
variable {H : Type*}

private lemma opAdd_ofFun_zero_left [AddZeroClass H] (M : H → Set H) :
    opAdd (ofFun (0 : H → H)) M = M := by
  funext x; ext w
  simp only [mem_opAdd_iff, mem_ofFun_iff, Pi.zero_apply, exists_eq_left, zero_add, exists_eq_right]

private lemma mem_zeroSet_ofFun_iff [Zero H] {F : H → H} {x : H} :
    x ∈ zeroSet (ofFun F) ↔ F x = 0 := by rw [mem_zeroSet_iff, mem_ofFun_iff, eq_comm]

private lemma existsUnique_resolvent_ofFun_zero [AddCommMonoid H] [Module ℝ H] (γ : ℝ) (z : H) :
    ∃! y : H, y ∈ setResolvent (ofFun (0 : H → H)) γ z := by
  refine ⟨z, mem_setResolvent_iff.mpr ⟨0, mem_ofFun_iff.mpr rfl, by simp⟩, fun y hy ↦ ?_⟩
  obtain ⟨u, hu, hyz⟩ := mem_setResolvent_iff.mp hy
  rw [mem_ofFun_iff, Pi.zero_apply] at hu; subst hu; simpa using hyz

end OperatorBridges

private lemma isSetStronglyMonotone_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ μ₂ : ℝ} {M : H → Set H} (hμ : μ₁ ≤ μ₂) (h : IsSetStronglyMonotone μ₂ M) :
    IsSetStronglyMonotone μ₁ M :=
  fun x y _ _ hu hv ↦ (mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖x - y‖)).trans (h hu hv)

private lemma euclidean3_inner_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]

/-! ### 2. Example 1: Strongly Monotone Sum with Non-Monotone Trigonometric Perturbation -/

/-- Set-valued sum identity `opAdd (ofFun example1LinearOp) (ofFun exampleTrigOp) =
ofFun example1SumOp`. -/
theorem opAdd_example1LinearOp_exampleTrigOp :
    opAdd (ofFun example1LinearOp) (ofFun exampleTrigOp) = ofFun example1SumOp := by
  rw [opAdd_ofFun]; exact congrArg ofFun (funext fun x ↦ (example1SumOp_def x).symm)

/-- **Example 1 non-monotone Tseng linear convergence ($\gamma = 2$)**: `exampleTrigOp` is
non-monotone, yet Tseng's splitting algorithm on `(ofFun example1LinearOp, exampleTrigOp)` at
$\gamma = 2$ converges globally and linearly from any $x_0 \in \mathbb{R}^3$ to the unique zero
$x^\star$ of `example1SumOp` with squared-norm factor $\frac{29}{50}$. -/
theorem existsUnique_example1_tseng_linear_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3),
        example1SumOp xStar = 0 ∧
          (∀ k : ℕ, ‖tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀ k - xStar‖ ^ 2 ≤
            (29 / 50 : ℝ) ^ k * ‖x₀ - xStar‖ ^ 2) ∧
          (∀ k : ℕ, ‖tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀ k - xStar‖ ≤
            (Real.sqrt (29 / 50)) ^ k * ‖x₀ - xStar‖) ∧
          Filter.Tendsto (tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀)
            Filter.atTop (nhds xStar) := by
  have hAB : IsMaximalMonotone (opAdd (ofFun example1LinearOp) (ofFun exampleTrigOp)) := by
    rw [opAdd_example1LinearOp_exampleTrigOp]; exact isMaximalMonotone_ofFun_example1SumOp
  have hstrong : IsSetStronglyMonotone (21 / 100 : ℝ)
      (opAdd (ofFun example1LinearOp) (ofFun exampleTrigOp)) := by
    rw [opAdd_example1LinearOp_exampleTrigOp]
    exact isSetStronglyMonotone_mono (by norm_num) isSetStronglyMonotone_ofFun_example1SumOp
  have hstep : (2 : ℝ) ^ 2 * ((1 / 5 : NNReal) : ℝ) ^ 2 ≤ 1 - 2 * 2 * (21 / 100 : ℝ) := by norm_num
  have hrate : (1 - (2 : ℝ) * (21 / 100 : ℝ)) = (29 / 50 : ℝ) := by norm_num
  obtain ⟨xStar, ⟨hxStar, hsq, hnorm, htend⟩, -⟩ :=
    existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq lipschitzWith_exampleTrigOp
      (existsUnique_resolvent_example1LinearOp two_pos) hAB (by norm_num) hstrong two_pos hstep x₀
  rw [opAdd_example1LinearOp_exampleTrigOp, mem_zeroSet_ofFun_iff] at hxStar
  rw [hrate] at hsq hnorm
  exact ⟨not_isMonotoneOperator_exampleTrigOp, xStar, ⟨hxStar, hsq, hnorm, htend⟩,
    fun z hz ↦ existsUnique_example1SumOp_eq_zero.unique hz.1 hxStar⟩

/-- Specialization of `existsUnique_example1_tseng_linear_convergence` to `exampleInitVec`. -/
theorem example1_tseng_initVec_linear_convergence :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3),
        example1SumOp xStar = 0 ∧
          (∀ k : ℕ,
            ‖tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 exampleInitVec k - xStar‖ ^ 2 ≤
              (29 / 50 : ℝ) ^ k * ‖exampleInitVec - xStar‖ ^ 2) ∧
          (∀ k : ℕ,
            ‖tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 exampleInitVec k - xStar‖ ≤
              (Real.sqrt (29 / 50)) ^ k * ‖exampleInitVec - xStar‖) ∧
          Filter.Tendsto (tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 exampleInitVec)
            Filter.atTop (nhds xStar) :=
  existsUnique_example1_tseng_linear_convergence exampleInitVec

/-- **Example 1 non-monotone Tseng strong convergence and midpoint regularity ($\gamma = 2$)**:
at $\gamma = 2$ and $\varepsilon = \frac{21}{25}$, $\|x_k - y_k\| \to 0$ and both `tsengSplitSeq`
and `tsengSplitMidSeq` converge in norm to the unique zero of `example1SumOp`. -/
theorem existsUnique_example1_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k ↦ ‖tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀ k -
        tsengSplitMidSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), example1SumOp xStar = 0 ∧
        Tendsto (tsengSplitSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀) atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun example1LinearOp) exampleTrigOp 2 x₀) atTop (𝓝 xStar) := by
  have hAB : IsMaximalMonotone (opAdd (ofFun example1LinearOp) (ofFun exampleTrigOp)) := by
    rw [opAdd_example1LinearOp_exampleTrigOp]; exact isMaximalMonotone_ofFun_example1SumOp
  have hS : (zeroSet (opAdd (ofFun example1LinearOp) (ofFun exampleTrigOp))).Nonempty :=
    let ⟨xStar, hxStar, _⟩ := existsUnique_example1SumOp_eq_zero
    ⟨xStar, by rwa [opAdd_example1LinearOp_exampleTrigOp, mem_zeroSet_ofFun_iff]⟩
  have hstep : (2 : ℝ) ^ 2 * ((1 / 5 : NNReal) : ℝ) ^ 2 ≤ 1 - (21 / 25 : ℝ) := by norm_num
  have hdisp := tendsto_norm_tsengSplitSeq_sub_tsengSplitMidSeq_zero lipschitzWith_exampleTrigOp
    (existsUnique_resolvent_example1LinearOp two_pos) hAB hS two_pos (by norm_num) hstep x₀
  obtain ⟨xStar, ⟨hxStar, hx_tend, hy_tend⟩, -⟩ :=
    exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional lipschitzWith_exampleTrigOp
      (existsUnique_resolvent_example1LinearOp two_pos) hAB hS two_pos (by norm_num) hstep x₀
  rw [opAdd_example1LinearOp_exampleTrigOp, mem_zeroSet_ofFun_iff] at hxStar
  exact ⟨hdisp, xStar, ⟨hxStar, hx_tend, hy_tend⟩,
    fun z hz ↦ existsUnique_example1SumOp_eq_zero.unique hz.1 hxStar⟩

/-- **Example 1 classical step-size obstruction**: for any Lipschitz constant $L$ of `example1SumOp`
and $\gamma > 0$ with $\gamma^2 L^2 \le 1$, necessarily $\gamma < \frac{100}{982}$. -/
theorem example1_classical_step_lt {L : NNReal} (hlip : LipschitzWith L example1SumOp)
    {γ : ℝ} (hγ : 0 < γ) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1) : γ < 100 / 982 := by
  have hL_gt : (982 / 100 : NNReal) < L := by
    by_contra! hle; exact not_lipschitzWith_example1SumOp_982 (hlip.weaken hle)
  have hL_sq : (982 / 100 : ℝ) ^ 2 < (L : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self (by norm_num) (by exact_mod_cast hL_gt)
  have hmul : (γ * (982 / 100 : ℝ)) ^ 2 < 1 :=
    calc (γ * (982 / 100 : ℝ)) ^ 2 = γ ^ 2 * (982 / 100 : ℝ) ^ 2 := mul_pow _ _ 2
      _ < γ ^ 2 * (L : ℝ) ^ 2 := mul_lt_mul_of_pos_left hL_sq (sq_pos_of_pos hγ)
      _ ≤ 1 := hstep
  have hpos : 0 < γ * (982 / 100 : ℝ) := by positivity
  have hlt1 : γ * (982 / 100 : ℝ) < 1 := by nlinarith
  linarith

/-- Step size $\gamma = 2$ violates $\gamma^2 L^2 \le 1$ for every Lipschitz constant $L$ of
`example1SumOp`. -/
theorem not_example1_classical_step_two {L : NNReal} (hlip : LipschitzWith L example1SumOp) :
    ¬ ((2 : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ 1) := fun hstep ↦ by
  have hlt := example1_classical_step_lt hlip two_pos hstep; norm_num at hlt

/-- **Example 1 classical splitting linear convergence ($\gamma = \frac{1}{20}$)**: Tseng's
algorithm on `(ofFun 0, example1SumOp)` at $\gamma = \frac{1}{20}$ converges linearly from any
$x_0 \in \mathbb{R}^3$ to the unique zero $x^\star$ of `example1SumOp` with squared-norm contraction
factor $\frac{79}{100}$. -/
theorem existsUnique_example1_classical_tseng_linear_convergence
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃! xStar : EuclideanSpace ℝ (Fin 3), example1SumOp xStar = 0 ∧
      (∀ k : ℕ, ‖tsengSplitSeq (ofFun 0) example1SumOp (1 / 20 : ℝ) x₀ k - xStar‖ ^ 2 ≤
        (79 / 100 : ℝ) ^ k * ‖x₀ - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ‖tsengSplitSeq (ofFun 0) example1SumOp (1 / 20 : ℝ) x₀ k - xStar‖ ≤
        (Real.sqrt (79 / 100)) ^ k * ‖x₀ - xStar‖) ∧
      Filter.Tendsto (tsengSplitSeq (ofFun 0) example1SumOp (1 / 20 : ℝ) x₀)
        Filter.atTop (nhds xStar) := by
  let Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) := ofFun 0
  have hAB : IsMaximalMonotone (opAdd Z (ofFun example1SumOp)) := by
    rw [opAdd_ofFun_zero_left]; exact isMaximalMonotone_ofFun_example1SumOp
  have hstrong : IsSetStronglyMonotone (21 / 5 : ℝ) (opAdd Z (ofFun example1SumOp)) := by
    rw [opAdd_ofFun_zero_left]; exact isSetStronglyMonotone_ofFun_example1SumOp
  have hstep :
      (1 / 20 : ℝ) ^ 2 * ((983 / 100 : NNReal) : ℝ) ^ 2 ≤ 1 - 2 * (1 / 20 : ℝ) * (21 / 5 : ℝ) := by
    norm_num
  have hrate : (1 - (1 / 20 : ℝ) * (21 / 5 : ℝ)) = (79 / 100 : ℝ) := by norm_num
  obtain ⟨xStar, ⟨hxStar, hsq, hnorm, htend⟩, -⟩ :=
    existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq lipschitzWith_example1SumOp
      (existsUnique_resolvent_ofFun_zero (1 / 20 : ℝ)) hAB (by norm_num) hstrong (by norm_num)
      hstep x₀
  rw [opAdd_ofFun_zero_left, mem_zeroSet_ofFun_iff] at hxStar; rw [hrate] at hsq hnorm
  exact ⟨xStar, ⟨hxStar, hsq, hnorm, htend⟩,
    fun z hz ↦ existsUnique_example1SumOp_eq_zero.unique hz.1 hxStar⟩

/-- Specialization of `existsUnique_example1_classical_tseng_linear_convergence` to
`exampleInitVec`. -/
theorem example1_classical_tseng_initVec_linear_convergence :
    ∃! xStar : EuclideanSpace ℝ (Fin 3), example1SumOp xStar = 0 ∧
      (∀ k : ℕ, ‖tsengSplitSeq (ofFun 0) example1SumOp (1 / 20 : ℝ) exampleInitVec k - xStar‖ ^ 2 ≤
        (79 / 100 : ℝ) ^ k * ‖exampleInitVec - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ‖tsengSplitSeq (ofFun 0) example1SumOp (1 / 20 : ℝ) exampleInitVec k - xStar‖ ≤
        (Real.sqrt (79 / 100)) ^ k * ‖exampleInitVec - xStar‖) ∧
      Filter.Tendsto (tsengSplitSeq (ofFun 0) example1SumOp (1 / 20 : ℝ) exampleInitVec)
        Filter.atTop (nhds xStar) :=
  existsUnique_example1_classical_tseng_linear_convergence exampleInitVec

/-! ### 3. Examples 2 & 3: Stiff Diagonal Family ($M \ge 5$, $M = 100$, and $M = 10^{10}$) -/

/-- Set-valued sum identity `opAdd (ofFun (exampleStiffDiagOp M)) (ofFun exampleTrigOp) =
ofFun (exampleStiffSumOp M)`. -/
theorem opAdd_exampleStiffDiagOp_exampleTrigOp (M : ℝ) :
    opAdd (ofFun (exampleStiffDiagOp M)) (ofFun exampleTrigOp) = ofFun (exampleStiffSumOp M) := by
  rw [opAdd_ofFun]
  exact congrArg ofFun (funext fun x ↦ (exampleStiffSumOp_def M x).symm)

/-- **General stiff diagonal non-monotone Tseng convergence ($M \ge 5$, $\gamma = 2$)**:
`exampleTrigOp` is non-monotone, `exampleStiffSumOp M` is not strongly monotone for any $\mu > 0$,
and for every $x_0 \in \mathbb{R}^3$, Tseng's algorithm on
`(ofFun (exampleStiffDiagOp M), exampleTrigOp)` at $\gamma = 2$ satisfies $\|x_k - y_k\| \to 0$ and
converges in norm to the unique zero $x^\star \in (-1, 1)^3$ of `exampleStiffSumOp M`. -/
theorem existsUnique_stiffDiag_tseng_convergence {M : ℝ} (hM : 5 ≤ M) :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      (∀ μ : ℝ, 0 < μ → ¬ IsStronglyMonotoneOperator μ (exampleStiffSumOp M)) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun k ↦ ‖tsengSplitSeq (ofFun (exampleStiffDiagOp M)) exampleTrigOp 2 x₀ k -
          tsengSplitMidSeq (ofFun (exampleStiffDiagOp M)) exampleTrigOp 2 x₀ k‖) atTop (𝓝 0) ∧
        ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp M xStar = 0 ∧
          (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
          Tendsto (tsengSplitSeq (ofFun (exampleStiffDiagOp M)) exampleTrigOp 2 x₀)
            atTop (𝓝 xStar) ∧
          Tendsto (tsengSplitMidSeq (ofFun (exampleStiffDiagOp M)) exampleTrigOp 2 x₀)
            atTop (𝓝 xStar) := by
  have hM_nn : 0 ≤ M := by linarith
  have hAB : IsMaximalMonotone (opAdd (ofFun (exampleStiffDiagOp M)) (ofFun exampleTrigOp)) := by
    rw [opAdd_exampleStiffDiagOp_exampleTrigOp]; exact isMaximalMonotone_ofFun_exampleStiffSumOp hM
  have hS : (zeroSet (opAdd (ofFun (exampleStiffDiagOp M)) (ofFun exampleTrigOp))).Nonempty :=
    let ⟨xStar, hxStar, _⟩ := existsUnique_exampleStiffSumOp_eq_zero hM
    ⟨xStar, by rwa [opAdd_exampleStiffDiagOp_exampleTrigOp, mem_zeroSet_ofFun_iff]⟩
  have hstep : (2 : ℝ) ^ 2 * ((1 / 5 : NNReal) : ℝ) ^ 2 ≤ 1 - (21 / 25 : ℝ) := by norm_num
  refine ⟨not_isMonotoneOperator_exampleTrigOp,
    fun μ hμ ↦ not_isStronglyMonotoneOperator_exampleStiffSumOp hμ, fun x₀ ↦ ?_⟩
  have hdisp := tendsto_norm_tsengSplitSeq_sub_tsengSplitMidSeq_zero lipschitzWith_exampleTrigOp
    (existsUnique_resolvent_exampleStiffDiagOp hM_nn two_pos) hAB hS two_pos (by norm_num) hstep x₀
  obtain ⟨xStar, ⟨hxStar, hx_tend, hy_tend⟩, -⟩ :=
    exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional lipschitzWith_exampleTrigOp
      (existsUnique_resolvent_exampleStiffDiagOp hM_nn two_pos) hAB hS two_pos (by norm_num)
      hstep x₀
  rw [opAdd_exampleStiffDiagOp_exampleTrigOp, mem_zeroSet_ofFun_iff] at hxStar
  exact ⟨hdisp, xStar,
    ⟨hxStar, abs_ofLp_lt_one_of_exampleStiffSumOp_eq_zero hM hxStar, hx_tend, hy_tend⟩,
    fun z hz ↦ (existsUnique_exampleStiffSumOp_eq_zero hM).unique hz.1 hxStar⟩

/-- **Stiff classical step-size bottleneck**: for $M > 0$, any Lipschitz constant $L$ of
`exampleStiffSumOp M`, and $\gamma > 0, \varepsilon > 0$ with $\gamma^2 L^2 \le 1 - \varepsilon$,
the step size satisfies $\gamma < \frac{1}{M}$. -/
theorem exampleStiffSumOp_classical_step_lt_inv {M : ℝ} (hM : 0 < M) {L : NNReal}
    (hlip : LipschitzWith L (exampleStiffSumOp M)) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) : γ < 1 / M := by
  have hM_le_L : M ≤ (L : ℝ) := by
    by_contra! hlt; exact not_lipschitzWith_exampleStiffSumOp_of_lt hlt hlip
  have hprod_sq : (γ * M) ^ 2 < 1 :=
    calc (γ * M) ^ 2 = γ ^ 2 * M ^ 2 := mul_pow _ _ 2
      _ ≤ γ ^ 2 * (L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hM_le_L 2) (sq_nonneg γ)
      _ ≤ 1 - ε := hstep
      _ < 1 := by linarith
  have hprod_pos : 0 < γ * M := mul_pos hγ hM
  exact (lt_div_iff₀ hM).mpr (by nlinarith)

/-- **General stiff classical splitting convergence**: for $M \ge 5$ and $\gamma > 0, \varepsilon >
0$ satisfying $\gamma^2 (M + \frac{1}{5})^2 \le 1 - \varepsilon$, Tseng's algorithm on
`(ofFun 0, exampleStiffSumOp M)` converges in norm to the unique zero $x^\star \in (-1, 1)^3$ of
`exampleStiffSumOp M` with $\|x_k - y_k\| \to 0$. -/
theorem existsUnique_stiffDiag_classical_tseng_convergence {M γ ε : ℝ} (hM : 5 ≤ M)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (M + 1 / 5) ^ 2 ≤ 1 - ε)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k ↦ ‖tsengSplitSeq (ofFun 0) (exampleStiffSumOp M) γ x₀ k -
        tsengSplitMidSeq (ofFun 0) (exampleStiffSumOp M) γ x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp M xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun 0) (exampleStiffSumOp M) γ x₀) atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun 0) (exampleStiffSumOp M) γ x₀) atTop (𝓝 xStar) := by
  let Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) := ofFun 0
  have hAB : IsMaximalMonotone (opAdd Z (ofFun (exampleStiffSumOp M))) := by
    rw [opAdd_ofFun_zero_left]; exact isMaximalMonotone_ofFun_exampleStiffSumOp hM
  have hS : (zeroSet (opAdd Z (ofFun (exampleStiffSumOp M)))).Nonempty :=
    let ⟨xStar, hxStar, _⟩ := existsUnique_exampleStiffSumOp_eq_zero hM
    ⟨xStar, by rwa [opAdd_ofFun_zero_left, mem_zeroSet_ofFun_iff]⟩
  have hB_lip := lipschitzWith_exampleStiffSumOp hM
  have hdisp := tendsto_norm_tsengSplitSeq_sub_tsengSplitMidSeq_zero hB_lip
    (existsUnique_resolvent_ofFun_zero γ) hAB hS hγ hε hstep x₀
  obtain ⟨xStar, ⟨hxStar, hx_tend, hy_tend⟩, -⟩ :=
    exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional hB_lip
      (existsUnique_resolvent_ofFun_zero γ) hAB hS hγ hε hstep x₀
  rw [opAdd_ofFun_zero_left, mem_zeroSet_ofFun_iff] at hxStar
  exact ⟨hdisp, xStar,
    ⟨hxStar, abs_ofLp_lt_one_of_exampleStiffSumOp_eq_zero hM hxStar, hx_tend, hy_tend⟩,
    fun z hz ↦ (existsUnique_exampleStiffSumOp_eq_zero hM).unique hz.1 hxStar⟩

/-- **Example 2 non-monotone Tseng convergence ($M = 100$, $\gamma = 2$)**: `exampleTrigOp` is
non-monotone, `exampleStiffSumOp 100` lacks strong monotonicity, and Tseng's algorithm on
`(ofFun (exampleStiffDiagOp 100), exampleTrigOp)` at $\gamma = 2$ converges in norm to the unique
zero $x^\star \in (-1, 1)^3$ of `exampleStiffSumOp 100` with $\|x_k - y_k\| \to 0$. -/
theorem existsUnique_example2_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      (∀ μ : ℝ, 0 < μ → ¬ IsStronglyMonotoneOperator μ (exampleStiffSumOp 100)) ∧
      Tendsto (fun k ↦ ‖tsengSplitSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 x₀ k -
        tsengSplitMidSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp 100 xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 x₀)
          atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 x₀)
          atTop (𝓝 xStar) := by
  obtain ⟨hB, hnsm, hall⟩ := existsUnique_stiffDiag_tseng_convergence (M := 100) (by norm_num)
  exact ⟨hB, hnsm, (hall x₀).1, (hall x₀).2⟩

/-- Specialization of `existsUnique_example2_tseng_convergence` to `exampleInitVec`. -/
theorem example2_tseng_initVec_convergence :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      (∀ μ : ℝ, 0 < μ → ¬ IsStronglyMonotoneOperator μ (exampleStiffSumOp 100)) ∧
      Tendsto (fun k ↦
          ‖tsengSplitSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 exampleInitVec k -
            tsengSplitMidSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 exampleInitVec k‖)
        atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp 100 xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 exampleInitVec)
          atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun (exampleStiffDiagOp 100)) exampleTrigOp 2 exampleInitVec)
          atTop (𝓝 xStar) :=
  existsUnique_example2_tseng_convergence exampleInitVec

/-- **Example 2 classical step-size bottleneck**: any step size $\gamma > 0$ satisfying
$\gamma^2 L^2 \le 1 - \varepsilon$ ($\varepsilon > 0$) for a Lipschitz constant $L$ of
`exampleStiffSumOp 100` obeys $\gamma < \frac{1}{100}$. -/
theorem example2_classical_step_lt {L : NNReal}
    (hlip : LipschitzWith L (exampleStiffSumOp 100)) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) : γ < 1 / 100 :=
  exampleStiffSumOp_classical_step_lt_inv (by norm_num) hlip hγ hε hstep

/-- **Example 2 classical splitting convergence ($\gamma = \frac{8}{1000}$)**: Tseng's algorithm on
`(ofFun 0, exampleStiffSumOp 100)` at $\gamma = \frac{8}{1000}$ converges in norm to the unique zero
$x^\star \in (-1, 1)^3$ of `exampleStiffSumOp 100`. -/
theorem existsUnique_example2_classical_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k ↦ ‖tsengSplitSeq (ofFun 0) (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀ k -
        tsengSplitMidSeq (ofFun 0) (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp 100 xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun 0) (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀)
          atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun 0) (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀)
          atTop (𝓝 xStar) :=
  existsUnique_stiffDiag_classical_tseng_convergence (ε := 139624 / 390625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x₀

/-- **Example 3 non-monotone Tseng convergence ($M = 10^{10}$, $\gamma = 2$)**: `exampleTrigOp` is
non-monotone, `exampleStiffSumOp ((10 : ℝ) ^ 10)` lacks strong monotonicity, and Tseng's algorithm
on `(ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10)), exampleTrigOp)` at $\gamma = 2$ converges in norm
to the unique zero $x^\star \in (-1, 1)^3$ of `exampleStiffSumOp ((10 : ℝ) ^ 10)`. -/
theorem existsUnique_example3_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      (∀ μ : ℝ, 0 < μ → ¬ IsStronglyMonotoneOperator μ (exampleStiffSumOp ((10 : ℝ) ^ 10))) ∧
      Tendsto (fun k ↦
          ‖tsengSplitSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2 x₀ k -
            tsengSplitMidSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2 x₀ k‖)
        atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp ((10 : ℝ) ^ 10) xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2 x₀)
          atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2 x₀)
          atTop (𝓝 xStar) := by
  obtain ⟨hB, hnsm, hall⟩ :=
    existsUnique_stiffDiag_tseng_convergence (M := (10 : ℝ) ^ 10) (by norm_num)
  exact ⟨hB, hnsm, (hall x₀).1, (hall x₀).2⟩

/-- Specialization of `existsUnique_example3_tseng_convergence` to `exampleInitVec`. -/
theorem example3_tseng_initVec_convergence :
    ¬ IsMonotoneOperator exampleTrigOp ∧
      (∀ μ : ℝ, 0 < μ → ¬ IsStronglyMonotoneOperator μ (exampleStiffSumOp ((10 : ℝ) ^ 10))) ∧
      Tendsto (fun k ↦
          ‖tsengSplitSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2
              exampleInitVec k -
            tsengSplitMidSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2
              exampleInitVec k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp ((10 : ℝ) ^ 10) xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2
            exampleInitVec) atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun (exampleStiffDiagOp ((10 : ℝ) ^ 10))) exampleTrigOp 2
            exampleInitVec) atTop (𝓝 xStar) :=
  existsUnique_example3_tseng_convergence exampleInitVec

/-- **Example 3 classical step-size bottleneck**: any step size $\gamma > 0$ satisfying
$\gamma^2 L^2 \le 1 - \varepsilon$ ($\varepsilon > 0$) for a Lipschitz constant $L$ of
`exampleStiffSumOp ((10 : ℝ) ^ 10)` obeys $\gamma < \frac{1}{10^{10}}$. -/
theorem example3_classical_step_lt {L : NNReal}
    (hlip : LipschitzWith L (exampleStiffSumOp ((10 : ℝ) ^ 10))) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) : γ < 1 / (10 : ℝ) ^ 10 :=
  exampleStiffSumOp_classical_step_lt_inv (by norm_num) hlip hγ hε hstep

/-- **Example 3 classical splitting convergence ($\gamma = 10^{-11}$)**: Tseng's algorithm on
`(ofFun 0, exampleStiffSumOp ((10 : ℝ) ^ 10))` at $\gamma = \frac{1}{10^{11}}$ converges in norm to
the unique zero $x^\star \in (-1, 1)^3$ of `exampleStiffSumOp ((10 : ℝ) ^ 10)`. -/
theorem existsUnique_example3_classical_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k ↦
        ‖tsengSplitSeq (ofFun 0) (exampleStiffSumOp ((10 : ℝ) ^ 10)) (1 / (10 : ℝ) ^ 11) x₀ k -
          tsengSplitMidSeq (ofFun 0) (exampleStiffSumOp ((10 : ℝ) ^ 10))
            (1 / (10 : ℝ) ^ 11) x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp ((10 : ℝ) ^ 10) xStar = 0 ∧
        (∀ i : Fin 3, |xStar.ofLp i| < 1) ∧
        Tendsto (tsengSplitSeq (ofFun 0) (exampleStiffSumOp ((10 : ℝ) ^ 10))
          (1 / (10 : ℝ) ^ 11) x₀) atTop (𝓝 xStar) ∧
        Tendsto (tsengSplitMidSeq (ofFun 0) (exampleStiffSumOp ((10 : ℝ) ^ 10))
          (1 / (10 : ℝ) ^ 11) x₀) atTop (𝓝 xStar) :=
  existsUnique_stiffDiag_classical_tseng_convergence (ε := 24 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x₀

/-! ### 4. Example 4: Set-Valued Variational Inclusion $0 \in N_C(x) + A x + B(x)$ on $[-1, 1]^3$ -/

/-- The compact coordinate cube $C = [-1, 1]^3$ on `EuclideanSpace ℝ (Fin 3)`. -/
def unitCube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1}
/-- Definitional formula for `unitCube3`. -/
theorem unitCube3_def :
    unitCube3 = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_unitCube3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCube3 ↔ ∀ i : Fin 3, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The coordinate cube `unitCube3` is nonempty. -/
theorem nonempty_unitCube3 : unitCube3.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- The coordinate cube `unitCube3` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_unitCube3 : IsClosed unitCube3 := by
  have heq : unitCube3 =
      ⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | x.ofLp i ∈ Set.Icc (-1 : ℝ) 1} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- The coordinate cube `unitCube3` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_unitCube3 : Convex ℝ unitCube3 := fun x hx y hy a b ha hb hab i ↦ by
  simp only [PiLp.add_apply, PiLp.smul_apply]
  exact convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- At every strictly interior point $x \in (-1, 1)^3$, the convex normal cone of `unitCube3`
reduces to `{0}`. -/
theorem convexNormalCone_unitCube3_eq_singleton_zero_of_abs_lt_one
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x.ofLp i| < 1) :
    VariationalAnalysis.convexNormalCone unitCube3 x = {0} := by
  have hx_mem : x ∈ unitCube3 := fun i ↦ abs_le.mp (hx i).le
  ext v
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hv0 ↦ by subst hv0; exact ⟨hx_mem, fun _ _ ↦ by simp⟩⟩
  ext i
  rw [PiLp.zero_apply]
  classical
  have hlt := abs_lt.mp (hx i)
  let yPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Function.update x.ofLp i 1)
  let yNeg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Function.update x.ofLp i (-1))
  have hyPos : yPos ∈ unitCube3 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [yPos]
    · simp [yPos, hj, hx_mem j]
  have hyNeg : yNeg ∈ unitCube3 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [yNeg]
    · simp [yNeg, hj, hx_mem j]
  have hinner : ∀ t : ℝ,
      ⟪v, WithLp.toLp 2 (Function.update x.ofLp i t) - x⟫_ℝ = v.ofLp i * (t - x.ofLp i) := by
    intro t
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h1 : v.ofLp i * (1 - x.ofLp i) ≤ 0 := by simpa only [yPos, hinner 1] using hv yPos hyPos
  have h2 : v.ofLp i * (-1 - x.ofLp i) ≤ 0 := by simpa only [yNeg, hinner (-1)] using hv yNeg hyNeg
  nlinarith [hlt.1, hlt.2]

/-- For every $\gamma > 0$, `resolvent (VariationalAnalysis.convexNormalCone unitCube3) γ` coincides
with `Metric.nearestPointProj unitCube3`. -/
theorem resolvent_convexNormalCone_unitCube3 {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    resolvent (VariationalAnalysis.convexNormalCone unitCube3) γ x =
      Metric.nearestPointProj unitCube3 x :=
  resolvent_convexNormalCone_eq_nearestPointProj nonempty_unitCube3 isClosed_unitCube3
    convex_unitCube3 hγ x

/-- Diagonal matrix $A = \mathrm{diag}\bigl(\frac{1}{5}, 5, 100\bigr)$ of Example 4. -/
noncomputable def example4Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 / 5 : ℝ), 5, 100]
/-- Definitional formula for `example4Matrix`. -/
theorem example4Matrix_def : example4Matrix = Matrix.diagonal ![(1 / 5 : ℝ), 5, 100] := rfl

/-- Action of `Matrix.toEuclideanLin example4Matrix` agrees with `exampleStiffDiagOp 100`. -/
@[simp, grind =] theorem toEuclideanLin_example4Matrix (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin example4Matrix x = exampleStiffDiagOp 100 x := by
  ext i; fin_cases i <;> simp [example4Matrix_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- The diagonal matrix `example4Matrix` is positive semidefinite. -/
theorem posSemidef_example4Matrix : example4Matrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian]; ext i j
    by_cases hij : i = j <;>
      simp [example4Matrix_def, Matrix.conjTranspose_apply, hij, Ne.symm]
  · simp only [example4Matrix_def, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
      Pi.star_apply, star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![1 / 5, 5, 100] : Fin 3 → ℝ) 2 = 100 := rfl
    rw [h2]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Multi-valued operator $A_1 = N_C + A$ on `EuclideanSpace ℝ (Fin 3)` for Example 4. -/
noncomputable def example4SetOp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) :=
  opAdd (VariationalAnalysis.convexNormalCone unitCube3) (ofFun (exampleStiffDiagOp 100))
/-- Definitional formula for `example4SetOp`. -/
theorem example4SetOp_def :
    example4SetOp =
      opAdd (VariationalAnalysis.convexNormalCone unitCube3) (ofFun (exampleStiffDiagOp 100)) := rfl

@[simp, grind =] theorem mem_example4SetOp_iff {x w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ example4SetOp x ↔
      w - exampleStiffDiagOp 100 x ∈ VariationalAnalysis.convexNormalCone unitCube3 x := by
  rw [example4SetOp_def, mem_opAdd_iff]; simp only [mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, hv, huw⟩ ↦ by
      have heq : u = w - exampleStiffDiagOp 100 x := by rw [← huw, hv]; abel
      rwa [← heq],
    fun h ↦ ⟨w - exampleStiffDiagOp 100 x, h, exampleStiffDiagOp 100 x, rfl, sub_add_cancel _ _⟩⟩

private lemma example4SetOp_eq_opAdd_toEuclideanLin :
    example4SetOp = opAdd (VariationalAnalysis.convexNormalCone unitCube3)
      (ofFun (Matrix.toEuclideanLin example4Matrix)) := by
  rw [example4SetOp_def]; congr 2; funext x; exact (toEuclideanLin_example4Matrix x).symm

/-- At $x = (1, 0, 0)^T \in [-1, 1]^3$, both $(\frac{1}{5}, 0, 0)^T$ and $(\frac{6}{5}, 0, 0)^T$
belong to `example4SetOp x`. -/
theorem mem_example4SetOp_boundary_pair :
    WithLp.toLp 2 ![(1 / 5 : ℝ), 0, 0] ∈ example4SetOp (WithLp.toLp 2 ![1, 0, 0]) ∧
      WithLp.toLp 2 ![(6 / 5 : ℝ), 0, 0] ∈ example4SetOp (WithLp.toLp 2 ![1, 0, 0]) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx_mem : x ∈ unitCube3 := fun i ↦ by fin_cases i <;> simp [x]
  refine ⟨?_, ?_⟩
  · rw [mem_example4SetOp_iff]
    have hsub : WithLp.toLp 2 ![(1 / 5 : ℝ), 0, 0] - exampleStiffDiagOp 100 x = 0 := by
      ext i; fin_cases i <;> simp [x]
    rw [hsub]; exact VariationalAnalysis.zero_mem_convexNormalCone hx_mem
  · rw [mem_example4SetOp_iff, VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hx_mem, fun y hy ↦ ?_⟩
    rw [euclidean3_inner_eq]
    have hy0 : y.ofLp 0 ≤ 1 := (hy 0).2
    simp only [PiLp.sub_apply, exampleStiffDiagOp_ofLp_zero, exampleStiffDiagOp_ofLp_one,
      exampleStiffDiagOp_ofLp_two]
    change ((6 / 5 : ℝ) - 1 / 5 * 1) * (y.ofLp 0 - 1) +
      (0 - 5 * 0) * (y.ofLp 1 - 0) + (0 - 100 * 0) * (y.ofLp 2 - 0) ≤ 0
    linarith

/-- `example4SetOp` is genuinely multi-valued: there exist $x \in [-1, 1]^3$ and $u \neq v$ with
$u, v \in \mathrm{example4SetOp}(x)$. -/
theorem exists_ne_mem_example4SetOp :
    ∃ x u v : EuclideanSpace ℝ (Fin 3),
      x ∈ unitCube3 ∧ u ≠ v ∧ u ∈ example4SetOp x ∧ v ∈ example4SetOp x := by
  refine ⟨WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![(1 / 5 : ℝ), 0, 0],
    WithLp.toLp 2 ![(6 / 5 : ℝ), 0, 0], fun i ↦ by fin_cases i <;> simp, ?_,
    mem_example4SetOp_boundary_pair.1, mem_example4SetOp_boundary_pair.2⟩
  intro heq; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) heq; norm_num at h0

/-- `example4SetOp` is not at most single-valued on `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isAtMostSingleValued_example4SetOp : ¬ IsAtMostSingleValued example4SetOp := by
  rw [isAtMostSingleValued_iff]; intro hsingle
  obtain ⟨x, u, v, -, hne, hu, hv⟩ := exists_ne_mem_example4SetOp
  exact hne (hsingle x hu hv)

/-- Diagonal factor $F = \mathrm{diag}\bigl(\sqrt{\frac{7}{5}}, \sqrt{11}, \sqrt{201}\bigr)$
satisfying $I + 2 A = F^T F$ for `A = example4Matrix`. -/
noncomputable def example4FactorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Real.sqrt (7 / 5), Real.sqrt 11, Real.sqrt 201]
/-- Definitional formula for `example4FactorMatrix`. -/
theorem example4FactorMatrix_def :
    example4FactorMatrix = Matrix.diagonal ![Real.sqrt (7 / 5), Real.sqrt 11, Real.sqrt 201] := rfl
@[simp, grind =]
theorem example4FactorMatrix_zero_zero : example4FactorMatrix 0 0 = Real.sqrt (7 / 5) := rfl
@[simp, grind =]
theorem example4FactorMatrix_one_one : example4FactorMatrix 1 1 = Real.sqrt 11 := rfl
@[simp, grind =]
theorem example4FactorMatrix_two_two : example4FactorMatrix 2 2 = Real.sqrt 201 := rfl

/-- The diagonal factor matrix `example4FactorMatrix` has invertible determinant. -/
theorem isUnit_det_example4FactorMatrix : IsUnit example4FactorMatrix.det := by
  rw [example4FactorMatrix_def, Matrix.det_diagonal, Fin.prod_univ_three, isUnit_iff_ne_zero]
  exact (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num)))
    (Real.sqrt_pos.mpr (by norm_num))).ne'

/-- Matrix factorization identity $I + 2 A = F^T F$ for `A = example4Matrix` and
`F = example4FactorMatrix`. -/
theorem one_add_two_smul_example4Matrix :
    1 + (2 : ℝ) • example4Matrix = example4FactorMatrix.transpose * example4FactorMatrix := by
  rw [example4Matrix_def, example4FactorMatrix_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i
    · simp only [Fin.zero_eta, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Matrix.cons_val_zero]
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    · simp only [Fin.mk_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    · simp only [Fin.reduceFinMk, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      change (1 : ℝ) + 2 * 100 = Real.sqrt 201 * Real.sqrt 201
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-- The set-valued operator `example4SetOp` ($N_C + A$) is maximally monotone. -/
theorem isMaximalMonotone_example4SetOp : IsMaximalMonotone example4SetOp := by
  rw [example4SetOp_eq_opAdd_toEuclideanLin]
  exact isMaximalMonotone_convexNormalCone_add_posSemidef nonempty_unitCube3 isClosed_unitCube3
    convex_unitCube3 posSemidef_example4Matrix

/-- For every $\gamma > 0$ and $z \in \mathbb{R}^3$, `setResolvent example4SetOp γ z` has a unique
element. -/
theorem existsUnique_resolvent_example4SetOp {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ∃! y : EuclideanSpace ℝ (Fin 3), y ∈ setResolvent example4SetOp γ z := by
  rw [isMaximalMonotone_example4SetOp.setResolvent_eq_singleton_resolvent hγ z]
  exact ⟨resolvent example4SetOp γ z, rfl, fun _ hy ↦ hy⟩

/-- **Closed-form resolvent of $N_C + A$ at $\gamma = 2$**: `resolvent example4SetOp 2 x` is given
explicitly via `example4FactorMatrix` and metric projection onto $F(C)$. -/
theorem resolvent_example4SetOp_two (x : EuclideanSpace ℝ (Fin 3)) :
    resolvent example4SetOp 2 x =
      Matrix.toEuclideanLin example4FactorMatrix.transpose⁻¹.transpose
        (Metric.nearestPointProj (Matrix.toEuclideanLin example4FactorMatrix '' unitCube3)
          (Matrix.toEuclideanLin example4FactorMatrix.transpose⁻¹ x)) := by
  rw [example4SetOp_eq_opAdd_toEuclideanLin]
  exact resolvent_convexNormalCone_add_posSemidef nonempty_unitCube3 isClosed_unitCube3
    convex_unitCube3 posSemidef_example4Matrix two_pos isUnit_det_example4FactorMatrix
    one_add_two_smul_example4Matrix x

private lemma abs_sin_lt_abs_of_ne_zero {t : ℝ} (ht : t ≠ 0) : |Real.sin t| < |t| := by
  have hu_pos : 0 < |t| := abs_pos.mpr ht
  have habs_sin : |Real.sin t| = |Real.sin (|t|)| := by
    rcases abs_cases t with ⟨hpos, -⟩ | ⟨hneg, -⟩ <;> [rw [hpos]; rw [hneg, Real.sin_neg, abs_neg]]
  rw [habs_sin]
  rcases le_or_gt (|t|) 1 with hle1 | hgt1
  · have hsin_pos : 0 < Real.sin (|t|) := by
      have hlb := Real.sin_gt_sub_cube hu_pos
      have hcube : (|t|) ^ 3 ≤ |t| := by nlinarith [sq_nonneg (|t|)]
      linarith
    rw [abs_of_pos hsin_pos]; exact Real.sin_lt hu_pos
  · exact (Real.abs_sin_le_one (|t|)).trans_lt hgt1

private lemma abs_sin_sub_sin_lt_of_ne {a b : ℝ} (hab : a ≠ b) :
    |Real.sin a - Real.sin b| < |a - b| := by
  have hdiff : Real.sin a - Real.sin b = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) := by
    have h1 := Real.sin_add ((a + b) / 2) ((a - b) / 2)
    have h2 := Real.sin_sub ((a + b) / 2) ((a - b) / 2)
    rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at h1
    rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at h2
    linarith
  have hsin_lt := abs_sin_lt_abs_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero)
  rw [hdiff, abs_mul, abs_mul, Nat.abs_ofNat]
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * |Real.sin ((a - b) / 2)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((a + b) / 2)) (by positivity)
    _ < 2 * |(a - b) / 2| := by linarith
    _ = |a - b| := by rw [abs_div, Nat.abs_ofNat]; ring

/-- **Strict monotonicity of `exampleStiffSumOp M` ($M \ge 5$)**: for $x \neq y$ in
`EuclideanSpace ℝ (Fin 3)`, $0 < \langle (A_M + B)(x) - (A_M + B)(y),\, x - y \rangle$. -/
theorem strictMono_inner_exampleStiffSumOp {M : ℝ} (hM : 5 ≤ M)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    0 < ⟪exampleStiffSumOp M x - exampleStiffSumOp M y, x - y⟫_ℝ := by
  set d0 : ℝ := x.ofLp 0 - y.ofLp 0 with hd0_def
  set d1 : ℝ := x.ofLp 1 - y.ofLp 1 with hd1_def
  set d2 : ℝ := x.ofLp 2 - y.ofLp 2 with hd2_def
  have hc2 : -(|d1| * |d2|) ≤ (Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)) * d1 := by
    have h := mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le (x.ofLp 2) (y.ofLp 2))
      (abs_nonneg d1)
    rw [← abs_mul, ← hd2_def, mul_comm (|d2|)] at h; exact neg_le_of_abs_le h
  have hc1 : -(|d1| * |d2|) ≤ (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) * d2 := by
    have h := mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le (x.ofLp 1) (y.ofLp 1))
      (abs_nonneg d2)
    rw [← abs_mul, ← hd1_def] at h; exact neg_le_of_abs_le h
  have hM_sq : 5 * (|d2|) ^ 2 ≤ M * d2 ^ 2 := by
    rw [sq_abs]; exact mul_le_mul_of_nonneg_right hM (sq_nonneg d2)
  have hid12 : 5 * d1 ^ 2 + 5 * (|d2|) ^ 2 - (3 / 10 : ℝ) * (|d1| * |d2|) =
      5 * (|d1| - (3 / 100 : ℝ) * |d2|) ^ 2 + (9991 / 2000 : ℝ) * (|d2|) ^ 2 := by
    rw [← sq_abs d1]; ring
  rw [euclidean3_inner_eq]
  simp only [PiLp.sub_apply, exampleStiffSumOp_ofLp_zero, exampleStiffSumOp_ofLp_one,
    exampleStiffSumOp_ofLp_two]
  have hlin0 : ((1 / 5 : ℝ) * x.ofLp 0 - (1 / 5 : ℝ) * y.ofLp 0) * d0 = (1 / 5 : ℝ) * d0 ^ 2 := by
    rw [hd0_def]; ring
  have hlin1 : (5 * x.ofLp 1 - 5 * y.ofLp 1) * d1 = 5 * d1 ^ 2 := by rw [hd1_def]; ring
  have hlin2 : (M * x.ofLp 2 - M * y.ofLp 2) * d2 = M * d2 ^ 2 := by rw [hd2_def]; ring
  by_cases hd0 : d0 = 0
  · have hd12_ne : d1 ≠ 0 ∨ d2 ≠ 0 := by
      by_contra! hall0; apply hxy; ext i; fin_cases i
      · exact sub_eq_zero.mp hd0
      · exact sub_eq_zero.mp hall0.1
      · exact sub_eq_zero.mp hall0.2
    have hq_pos : 0 < 5 * (|d1| - (3 / 100 : ℝ) * |d2|) ^ 2 + (9991 / 2000 : ℝ) * (|d2|) ^ 2 := by
      rcases eq_or_ne d2 0 with hd2_zero | hd2_ne
      · have hd1_pos : 0 < (|d1|) ^ 2 :=
          sq_pos_of_pos (abs_pos.mpr (hd12_ne.resolve_right (not_not.mpr hd2_zero)))
        simp only [hd2_zero, abs_zero, mul_zero, sub_zero, zero_pow two_ne_zero, add_zero]; linarith
      · have hd2_pos : 0 < (|d2|) ^ 2 := sq_pos_of_pos (abs_pos.mpr hd2_ne)
        have hsq_nn : 0 ≤ 5 * (|d1| - (3 / 100 : ℝ) * |d2|) ^ 2 := by positivity
        linarith
    rw [sub_eq_zero.mp hd0]; simp only [sub_self, mul_zero, zero_add]; linarith
  · have hx0_ne : x.ofLp 0 ≠ y.ofLp 0 := fun h ↦ hd0 (sub_eq_zero.mpr h)
    have hsin_lt := mul_lt_mul_of_pos_right (abs_sin_sub_sin_lt_of_ne hx0_ne) (abs_pos.mpr hd0)
    rw [← abs_mul, ← hd0_def, ← pow_two, sq_abs] at hsin_lt
    have hs0_gt : -(d0 ^ 2) < (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) * d0 :=
      (abs_lt.mp hsin_lt).1
    have hq_nn : 0 ≤ 5 * (|d1| - (3 / 100 : ℝ) * |d2|) ^ 2 + (9991 / 2000 : ℝ) * (|d2|) ^ 2 := by
      positivity
    linarith

/-- Set-valued strict monotonicity of `ofFun (exampleStiffSumOp M)` for $M \ge 5$. -/
theorem isSetStrictlyMonotone_ofFun_exampleStiffSumOp {M : ℝ} (hM : 5 ≤ M) :
    IsSetStrictlyMonotone (ofFun (exampleStiffSumOp M)) := by
  rw [isSetStrictlyMonotone_iff]; intro x y u v hu hv hxy
  rw [mem_ofFun_iff] at hu hv; subst hu hv; rw [real_inner_comm]
  exact strictMono_inner_exampleStiffSumOp hM hxy

/-- Associativity bridge equating $(N_C + A) + B$ and $N_C + (A + B)$ in Example 4. -/
theorem opAdd_example4SetOp_exampleTrigOp :
    opAdd example4SetOp (ofFun exampleTrigOp) =
      opAdd (VariationalAnalysis.convexNormalCone unitCube3) (ofFun (exampleStiffSumOp 100)) := by
  rw [example4SetOp_def, opAdd_assoc, opAdd_exampleStiffDiagOp_exampleTrigOp]

/-- Maximal monotonicity of the total inclusion operator $N_C + A + B$ of Example 4. -/
theorem isMaximalMonotone_example4TotalOp :
    IsMaximalMonotone (opAdd example4SetOp (ofFun exampleTrigOp)) := by
  rw [opAdd_example4SetOp_exampleTrigOp]
  exact IsMaximalMonotone.add_ofFun_of_lipschitzWith
    (isMaximalMonotone_convexNormalCone nonempty_unitCube3 isClosed_unitCube3 convex_unitCube3)
    (isMonotoneOperator_exampleStiffSumOp (by norm_num))
    (lipschitzWith_exampleStiffSumOp (by norm_num))

/-- **Characterization of zeros of $N_C + A + B$**: $0 \in (N_C + A + B)(x)$ holds if and only if
`exampleStiffSumOp 100 x = 0`. -/
theorem mem_zeroSet_example4TotalOp_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ zeroSet (opAdd example4SetOp (ofFun exampleTrigOp)) ↔ exampleStiffSumOp 100 x = 0 := by
  rw [opAdd_example4SetOp_exampleTrigOp, mem_zeroSet_iff, mem_opAdd_iff]
  simp only [mem_ofFun_iff]
  constructor
  · rintro ⟨u, hu, _, rfl, huv⟩
    have hu_eq : u = -exampleStiffSumOp 100 x := eq_neg_of_add_eq_zero_left huv
    rw [hu_eq, VariationalAnalysis.mem_convexNormalCone_iff] at hu
    obtain ⟨xStar, hxStar, -⟩ := existsUnique_exampleStiffSumOp_eq_zero (M := 100) (by norm_num)
    have hxStar_lt := abs_ofLp_lt_one_of_exampleStiffSumOp_eq_zero (M := 100) (by norm_num) hxStar
    have hineq := hu.2 xStar (fun i ↦ abs_le.mp (hxStar_lt i).le)
    have hinner_le :
        ⟪exampleStiffSumOp 100 x - exampleStiffSumOp 100 xStar, x - xStar⟫_ℝ ≤ 0 := by
      rw [hxStar, sub_zero]
      have hneg : ⟪-exampleStiffSumOp 100 x, xStar - x⟫_ℝ =
          ⟪exampleStiffSumOp 100 x, x - xStar⟫_ℝ := by
        rw [inner_neg_left, show xStar - x = -(x - xStar) by abel, inner_neg_right, neg_neg]
      linarith
    have hxxStar : x = xStar := by_contra fun hne ↦
      not_lt_of_ge hinner_le (strictMono_inner_exampleStiffSumOp (M := 100) (by norm_num) hne)
    rw [hxxStar, hxStar]
  · intro hx
    have hx_lt := abs_ofLp_lt_one_of_exampleStiffSumOp_eq_zero (M := 100) (by norm_num) hx
    have hcone := convexNormalCone_unitCube3_eq_singleton_zero_of_abs_lt_one hx_lt
    exact ⟨0, by rw [hcone]; rfl, exampleStiffSumOp 100 x, rfl, by simp [hx]⟩

/-- The variational inclusion $0 \in (N_C + A + B)(x)$ of Example 4 admits a unique solution. -/
theorem existsUnique_mem_zeroSet_example4TotalOp :
    ∃! xStar : EuclideanSpace ℝ (Fin 3),
      xStar ∈ zeroSet (opAdd example4SetOp (ofFun exampleTrigOp)) := by
  simp_rw [mem_zeroSet_example4TotalOp_iff]
  exact existsUnique_exampleStiffSumOp_eq_zero (M := 100) (by norm_num)

/-- **Example 4 non-monotone Tseng convergence ($\gamma = 2$)**: for
`(example4SetOp, exampleTrigOp)` at $\gamma = 2$, `exampleTrigOp` is non-monotone, `example4SetOp`
is genuinely multi-valued, $\|x_k - y_k\| \to 0$, and both `tsengSplitSeq` and `tsengSplitMidSeq`
converge in norm and weakly to the unique zero $x^\star$ of $N_C + A + B$. -/
theorem existsUnique_example4_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsMonotoneOperator exampleTrigOp ∧ ¬ IsAtMostSingleValued example4SetOp ∧
      Tendsto (fun k ↦ ‖tsengSplitSeq example4SetOp exampleTrigOp 2 x₀ k -
        tsengSplitMidSeq example4SetOp exampleTrigOp 2 x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3),
        xStar ∈ zeroSet (opAdd example4SetOp (ofFun exampleTrigOp)) ∧
          exampleStiffSumOp 100 xStar = 0 ∧
          Tendsto (tsengSplitSeq example4SetOp exampleTrigOp 2 x₀) atTop (𝓝 xStar) ∧
          Tendsto (tsengSplitMidSeq example4SetOp exampleTrigOp 2 x₀) atTop (𝓝 xStar) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ _ (tsengSplitSeq example4SetOp exampleTrigOp 2 x₀ k))
            atTop (𝓝 (toWeakSpace ℝ _ xStar)) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ _ (tsengSplitMidSeq example4SetOp exampleTrigOp 2 x₀ k))
            atTop (𝓝 (toWeakSpace ℝ _ xStar)) := by
  have hS := existsUnique_mem_zeroSet_example4TotalOp.exists
  have hstep : (2 : ℝ) ^ 2 * ((1 / 5 : NNReal) : ℝ) ^ 2 ≤ 1 - (21 / 25 : ℝ) := by norm_num
  obtain ⟨hdisp, xWeak, ⟨hxWeak_mem, hweak_x, hweak_y⟩, -⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq lipschitzWith_exampleTrigOp
      (existsUnique_resolvent_example4SetOp two_pos) isMaximalMonotone_example4TotalOp hS two_pos
      (by norm_num) hstep x₀
  obtain ⟨xStar, ⟨hxStar_mem, hnorm_x, hnorm_y⟩, -⟩ :=
    exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional lipschitzWith_exampleTrigOp
      (existsUnique_resolvent_example4SetOp two_pos) isMaximalMonotone_example4TotalOp hS two_pos
      (by norm_num) hstep x₀
  have hEq : xWeak = xStar :=
    existsUnique_mem_zeroSet_example4TotalOp.unique hxWeak_mem hxStar_mem
  subst hEq
  exact ⟨not_isMonotoneOperator_exampleTrigOp, not_isAtMostSingleValued_example4SetOp, hdisp,
    xWeak, ⟨hxWeak_mem, mem_zeroSet_example4TotalOp_iff.mp hxWeak_mem, hnorm_x, hnorm_y,
      hweak_x, hweak_y⟩,
    fun z hz ↦ existsUnique_mem_zeroSet_example4TotalOp.unique hz.1 hxWeak_mem⟩

/-- Specialization of `existsUnique_example4_tseng_convergence` to `exampleInitVec`. -/
theorem example4_tseng_initVec_convergence :
    ¬ IsMonotoneOperator exampleTrigOp ∧ ¬ IsAtMostSingleValued example4SetOp ∧
      Tendsto (fun k ↦ ‖tsengSplitSeq example4SetOp exampleTrigOp 2 exampleInitVec k -
        tsengSplitMidSeq example4SetOp exampleTrigOp 2 exampleInitVec k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3),
        xStar ∈ zeroSet (opAdd example4SetOp (ofFun exampleTrigOp)) ∧
          exampleStiffSumOp 100 xStar = 0 ∧
          Tendsto (tsengSplitSeq example4SetOp exampleTrigOp 2 exampleInitVec) atTop (𝓝 xStar) ∧
          Tendsto (tsengSplitMidSeq example4SetOp exampleTrigOp 2 exampleInitVec) atTop (𝓝 xStar) ∧
          Tendsto
            (fun k ↦ toWeakSpace ℝ _ (tsengSplitSeq example4SetOp exampleTrigOp 2 exampleInitVec k))
            atTop (𝓝 (toWeakSpace ℝ _ xStar)) ∧
          Tendsto (fun k ↦
              toWeakSpace ℝ _ (tsengSplitMidSeq example4SetOp exampleTrigOp 2 exampleInitVec k))
            atTop (𝓝 (toWeakSpace ℝ _ xStar)) :=
  existsUnique_example4_tseng_convergence exampleInitVec

/-- **Example 4 classical step-size bottleneck**: for the second decomposition
`(VariationalAnalysis.convexNormalCone unitCube3, exampleStiffSumOp 100)`, any step size $\gamma >
0$ satisfying $\gamma^2 L^2 \le 1 - \varepsilon$ ($\varepsilon > 0$) for a Lipschitz constant $L$ of
`exampleStiffSumOp 100` obeys $\gamma < \frac{1}{100}$. -/
theorem example4_classical_step_lt {L : NNReal}
    (hlip : LipschitzWith L (exampleStiffSumOp 100)) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) : γ < 1 / 100 :=
  example2_classical_step_lt hlip hγ hε hstep

/-- **Example 4 classical splitting convergence ($\gamma = \frac{8}{1000}$)**: Tseng's algorithm on
`(VariationalAnalysis.convexNormalCone unitCube3, exampleStiffSumOp 100)` at $\gamma =
\frac{8}{1000}$ satisfies $\|x_k - y_k\| \to 0$ and converges in norm and weakly to the same unique
zero $x^\star$ of $N_C + A + B$. -/
theorem existsUnique_example4_classical_tseng_convergence (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k ↦
        ‖tsengSplitSeq (VariationalAnalysis.convexNormalCone unitCube3) (exampleStiffSumOp 100)
            (8 / 1000 : ℝ) x₀ k -
          tsengSplitMidSeq (VariationalAnalysis.convexNormalCone unitCube3) (exampleStiffSumOp 100)
            (8 / 1000 : ℝ) x₀ k‖) atTop (𝓝 0) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3),
        xStar ∈ zeroSet (opAdd example4SetOp (ofFun exampleTrigOp)) ∧
          exampleStiffSumOp 100 xStar = 0 ∧
          Tendsto (tsengSplitSeq (VariationalAnalysis.convexNormalCone unitCube3)
            (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀) atTop (𝓝 xStar) ∧
          Tendsto (tsengSplitMidSeq (VariationalAnalysis.convexNormalCone unitCube3)
            (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀) atTop (𝓝 xStar) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ _
              (tsengSplitSeq (VariationalAnalysis.convexNormalCone unitCube3)
                (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀ k)) atTop (𝓝 (toWeakSpace ℝ _ xStar)) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ _
              (tsengSplitMidSeq (VariationalAnalysis.convexNormalCone unitCube3)
                (exampleStiffSumOp 100) (8 / 1000 : ℝ) x₀ k))
            atTop (𝓝 (toWeakSpace ℝ _ xStar)) := by
  have hMaxN := isMaximalMonotone_convexNormalCone nonempty_unitCube3 isClosed_unitCube3
    convex_unitCube3
  have hRes : ∀ z : EuclideanSpace ℝ (Fin 3), ∃! y : EuclideanSpace ℝ (Fin 3),
      y ∈ setResolvent (VariationalAnalysis.convexNormalCone unitCube3) (8 / 1000 : ℝ) z :=
    fun z ↦ by
      rw [hMaxN.setResolvent_eq_singleton_resolvent (by norm_num) z]
      exact ⟨resolvent (VariationalAnalysis.convexNormalCone unitCube3) (8 / 1000 : ℝ) z, rfl,
        fun _ hy ↦ hy⟩
  have hAB : IsMaximalMonotone
      (opAdd (VariationalAnalysis.convexNormalCone unitCube3) (ofFun (exampleStiffSumOp 100))) := by
    rw [← opAdd_example4SetOp_exampleTrigOp]; exact isMaximalMonotone_example4TotalOp
  have hS : (zeroSet (opAdd (VariationalAnalysis.convexNormalCone unitCube3)
      (ofFun (exampleStiffSumOp 100)))).Nonempty := by
    rw [← opAdd_example4SetOp_exampleTrigOp]; exact existsUnique_mem_zeroSet_example4TotalOp.exists
  have hB_lip := lipschitzWith_exampleStiffSumOp (M := 100) (by norm_num)
  have hstep : (8 / 1000 : ℝ) ^ 2 * ((100 : ℝ) + 1 / 5) ^ 2 ≤ 1 - (139624 / 390625 : ℝ) := by
    norm_num
  obtain ⟨hdisp, xWeak, ⟨hxWeak_mem, hweak_x, hweak_y⟩, -⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq hB_lip hRes hAB hS
      (by norm_num) (by norm_num) hstep x₀
  obtain ⟨xStar, ⟨hxStar_mem, hnorm_x, hnorm_y⟩, -⟩ :=
    exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional hB_lip hRes hAB hS
      (by norm_num) (by norm_num) hstep x₀
  rw [← opAdd_example4SetOp_exampleTrigOp] at hxWeak_mem hxStar_mem
  have hEq : xWeak = xStar :=
    existsUnique_mem_zeroSet_example4TotalOp.unique hxWeak_mem hxStar_mem
  subst hEq
  exact ⟨hdisp, xWeak, ⟨hxWeak_mem, mem_zeroSet_example4TotalOp_iff.mp hxWeak_mem, hnorm_x,
      hnorm_y, hweak_x, hweak_y⟩,
    fun z hz ↦ existsUnique_mem_zeroSet_example4TotalOp.unique hz.1 hxWeak_mem⟩

end Papers.arxiv_2609_29552
