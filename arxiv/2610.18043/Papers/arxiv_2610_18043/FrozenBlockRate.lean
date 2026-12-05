module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18043.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
import PaperLib.LinearAlgebra.Matrix.BlockCholesky
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight

/-!
# Frozen Active-Set Two-Block Rates and Centering-Sweep Invariance

Formalizes the frozen active-set two-block quadratic rate analysis (Proposition
`prp-frozen-block-rate`), frozen sweep intercept-step matrix interpolation, and centering-sweep
invariance from Section 3.3.4 and Supplement S1.1 of Johan Larsson and Frederik Fabricius-Bjerre,
*"How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate Descent"*
(`arXiv:2610.18043v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_18043.frozenBlockHessian`, `Papers.arxiv_2610_18043.frozenQuadratic`,
  `Papers.arxiv_2610_18043.collectiveCoupling`: the frozen positive-definite two-block Hessian
  $H$ on $\mathrm{Unit} \oplus A$, quadratic model $Q(a, \beta_A) = \frac{1}{2} e^\top H e$, and
  collective coupling $\kappa = (h_{A0}^\top H_{AA}^{-1} h_{A0}) / H_{00} \in [0, 1)$, together
  with Schur-complement positivity $H_{00}(1 - \kappa) > 0$ and block Schur-complement `PosDef`
  characterization (`posDef_frozenBlockHessian_iff`).
- `Papers.arxiv_2610_18043.activeBlockMinimizer`,
  `Papers.arxiv_2610_18043.newtonFrozenPass`,
  `Papers.arxiv_2610_18043.gradientFrozenPass`,
  `Papers.arxiv_2610_18043.newtonContraction`,
  `Papers.arxiv_2610_18043.gradientContraction`: conditional active-block minimization erasing
  incoming $\beta_A$ error, post-block intercept gradient $H_{00}(1 - \kappa) a$, one-pass linear
  operators, exact $k$-pass intercept contractions $r_{\mathrm{N}} = \kappa$ and
  $r_{\mathrm{G}} = 1 - q(1 - \kappa)$, minimal-polynomial annihilation $P \circ (P - r I) = 0$,
  and exact spectrum characterization `{0, r}` (`hasEigenvalue_newtonFrozenPass_iff`,
  `hasEigenvalue_gradientFrozenPass_iff`).
- `Papers.arxiv_2610_18043.newtonPassCount`,
  `Papers.arxiv_2610_18043.gradientPassCount`,
  `Papers.arxiv_2610_18043.tendsto_passCount_ratio`,
  `Papers.arxiv_2610_18043.tendsto_asymptotic_ratio_strong_coupling`,
  `Papers.arxiv_2610_18043.tendsto_asymptotic_ratio_weak_coupling`: guarded integer pass counts
  $T_{\mathrm{N}}(\varepsilon)$ and $T_{\mathrm{G}}(\varepsilon)$, their $\varepsilon \to 0^+$
  ratio limit $\log \kappa / \log(1 - q(1 - \kappa))$, strong-coupling limit $1/q = L_0 / H_{00}$
  as $\kappa \to 1^-$, weak-coupling divergence as $\kappa \to 0^+$ for $0 < q < 1$,
  fixed-$\varepsilon$ single-pass behavior for $\kappa \le \varepsilon$, decoupled one-pass solve
  at $\kappa = 0$, and strategy coincidence at $q = 1$.
- `Papers.arxiv_2610_18043.newtonInterceptStepMatrix`,
  `Papers.arxiv_2610_18043.gradientInterceptStepMatrix`,
  `Papers.arxiv_2610_18043.centeringSweepDesign`: frozen coordinate-sweep intercept matrices
  satisfying $E_{\mathrm{G}} = (1 - q) I + q E_{\mathrm{N}}$ and centering-sweep invariance
  (`eq-centering-sweep`).

## Source correspondence

- `main.tex`, Section `local-rate-interpretation`, Equation
  `eq-collective-coupling` (lines 1310–1336), and Supplement `sec-s-rate`, Proposition
  `prp-frozen-block-rate`, Equation `eq-frozen-block-rate`, and Equation `eq-centering-sweep`
  (lines 2462–2635) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators Matrix Topology
open Filter Real Set Finset

/-! ### 1. Frozen active-set two-block quadratic model and collective coupling $\kappa$ -/

section FrozenBlockDefs

variable {A : Type*}

/-- Symmetric two-block Hessian $H = \begin{bmatrix} H_{00} & h_{A0}^\top \\ h_{A0} & H_{AA}
\end{bmatrix}$ on $\mathrm{Unit} \oplus A$ for the frozen active-set quadratic model
(Supplement S1.1, lines 2475–2480). -/
def frozenBlockHessian (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ H00) (Matrix.replicateRow Unit hA0)
    (Matrix.replicateCol Unit hA0) HAA

theorem frozenBlockHessian_def (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    frozenBlockHessian H00 hA0 HAA =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ H00) (Matrix.replicateRow Unit hA0)
        (Matrix.replicateCol Unit hA0) HAA :=
  (rfl)

@[simp]
theorem frozenBlockHessian_inl_inl (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (u v : Unit) :
    frozenBlockHessian H00 hA0 HAA (Sum.inl u) (Sum.inl v) = H00 :=
  (rfl)

@[simp]
theorem frozenBlockHessian_inl_inr (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (u : Unit) (j : A) :
    frozenBlockHessian H00 hA0 HAA (Sum.inl u) (Sum.inr j) = hA0 j :=
  (rfl)

@[simp]
theorem frozenBlockHessian_inr_inl (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (j : A) (u : Unit) :
    frozenBlockHessian H00 hA0 HAA (Sum.inr j) (Sum.inl u) = hA0 j :=
  (rfl)

@[simp]
theorem frozenBlockHessian_inr_inr (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (j k : A) :
    frozenBlockHessian H00 hA0 HAA (Sum.inr j) (Sum.inr k) = HAA j k :=
  (rfl)

/-- Positive definiteness of the frozen two-block Hessian implies $H_{00} > 0$. -/
theorem pos_H00_of_posDef {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) : 0 < H00 := by
  have h11 : (Matrix.of fun _ _ : Unit ↦ H00).PosDef := hH.submatrix Sum.inl_injective
  have hne : (fun _ : Unit ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 ()
    norm_num at this
  have hpos := h11.dotProduct_mulVec_pos hne
  simpa [Matrix.mulVec, dotProduct] using hpos

/-- Positive definiteness of the frozen two-block Hessian implies $H_{AA}$ is positive definite. -/
theorem posDef_HAA_of_posDef {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) : HAA.PosDef :=
  hH.submatrix Sum.inr_injective

end FrozenBlockDefs

section FrozenQuadraticOnlyFintype

variable {A : Type*} [Fintype A]

/-- Frozen two-block quadratic objective $Q(a, \beta_A) = \frac{1}{2} e^\top H e$ where
$e = (a, \beta_A)$ denotes the intercept and active-coefficient error vector
(Supplement S1.1, lines 2474–2480). -/
noncomputable def frozenQuadratic (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Sum.elim (fun _ : Unit ↦ a) βA ⬝ᵥ
      (frozenBlockHessian H00 hA0 HAA *ᵥ Sum.elim (fun _ : Unit ↦ a) βA))

theorem frozenQuadratic_def (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    frozenQuadratic H00 hA0 HAA = fun a βA ↦
      (1 / 2 : ℝ) *
        (Sum.elim (fun _ : Unit ↦ a) βA ⬝ᵥ
          (frozenBlockHessian H00 hA0 HAA *ᵥ Sum.elim (fun _ : Unit ↦ a) βA)) :=
  (rfl)

@[simp]
theorem frozenQuadratic_apply (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) :
    frozenQuadratic H00 hA0 HAA a βA =
      (1 / 2 : ℝ) *
        (Sum.elim (fun _ : Unit ↦ a) βA ⬝ᵥ
          (frozenBlockHessian H00 hA0 HAA *ᵥ Sum.elim (fun _ : Unit ↦ a) βA)) :=
  (rfl)

private lemma mulVec_frozenBlockHessian (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) :
    frozenBlockHessian H00 hA0 HAA *ᵥ Sum.elim (fun _ : Unit ↦ a) βA =
      Sum.elim (fun _ : Unit ↦ H00 * a + hA0 ⬝ᵥ βA) (a • hA0 + HAA *ᵥ βA) := by
  ext (u | j)
  · simp [frozenBlockHessian_def, Matrix.mulVec, dotProduct, mul_comm]
  · simp [frozenBlockHessian_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Expanded scalar-block quadratic formula
$Q(a, \beta_A) = \frac{1}{2} H_{00} a^2 + a (h_{A0} \cdot \beta_A)
+ \frac{1}{2} \beta_A^\top H_{AA} \beta_A$. -/
theorem frozenQuadratic_eq (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) :
    frozenQuadratic H00 hA0 HAA a βA =
      (1 / 2 : ℝ) * H00 * a ^ 2 + a * (hA0 ⬝ᵥ βA) + (1 / 2 : ℝ) * (βA ⬝ᵥ (HAA *ᵥ βA)) := by
  rw [frozenQuadratic_apply, mulVec_frozenBlockHessian]
  have hsum :
      (Sum.elim (fun _ : Unit ↦ a) βA ⬝ᵥ
        Sum.elim (fun _ : Unit ↦ H00 * a + hA0 ⬝ᵥ βA) (a • hA0 + HAA *ᵥ βA)) =
        a * (H00 * a + hA0 ⬝ᵥ βA) + βA ⬝ᵥ (a • hA0 + HAA *ᵥ βA) := by
    simp [dotProduct]
  rw [hsum, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm βA hA0]
  ring

private lemma symm_mulVec_dotProduct {M : Matrix A A ℝ} (hM : M.IsHermitian) (x y : A → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  have hT : Mᵀ = M := hM.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hT]

end FrozenQuadraticOnlyFintype

section FrozenCoupling

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Collective coupling $\kappa = (h_{A0}^\top H_{AA}^{-1} h_{A0}) / H_{00}$ between the intercept
and the active coefficient block (Equation `eq-collective-coupling`, lines 1318–1320 and 2484). -/
noncomputable def collectiveCoupling (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) : ℝ :=
  (hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0)) / H00

theorem collectiveCoupling_def (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    collectiveCoupling H00 hA0 HAA = (hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0)) / H00 :=
  (rfl)

@[simp]
theorem collectiveCoupling_apply (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    collectiveCoupling H00 hA0 HAA = (hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0)) / H00 :=
  (rfl)

private lemma inv_mulVec_cancel {M : Matrix A A ℝ} (hM : M.PosDef) (x : A → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ x) = x := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- Schur-complement identity $H_{00} - h_{A0}^\top H_{AA}^{-1} h_{A0} = H_{00}(1 - \kappa)$
when $H_{00} \ne 0$ (Supplement S1.1, line 2488). -/
theorem schurComplement_eq_mul_one_sub_collectiveCoupling {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) = H00 * (1 - collectiveCoupling H00 hA0 HAA) := by
  rw [collectiveCoupling_apply]
  field_simp [h00]

/-- Strict positivity of the intercept Schur complement
$H_{00} - h_{A0}^\top H_{AA}^{-1} h_{A0} > 0$ under positive definiteness of the frozen two-block
Hessian, proved by evaluating the block quadratic form at $(1, -H_{AA}^{-1} h_{A0})$. -/
theorem schurComplement_pos_of_posDef {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) :
    0 < H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) := by
  have hAA : HAA.PosDef := posDef_HAA_of_posDef hH
  set v : Unit ⊕ A → ℝ := Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (-(HAA⁻¹ *ᵥ hA0))
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 (Sum.inl ())
    simp [v] at this
  have hpos : 0 < v ⬝ᵥ (frozenBlockHessian H00 hA0 HAA *ᵥ v) := by
    simpa using hH.dotProduct_mulVec_pos hv_ne
  have hquad :
      (1 / 2 : ℝ) * (v ⬝ᵥ (frozenBlockHessian H00 hA0 HAA *ᵥ v)) =
        (1 / 2 : ℝ) * (H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0)) := by
    change frozenQuadratic H00 hA0 HAA 1 (-(HAA⁻¹ *ᵥ hA0)) = _
    rw [frozenQuadratic_eq, Matrix.mulVec_neg, inv_mulVec_cancel hAA]
    simp only [one_pow, mul_one, one_mul, dotProduct_neg, neg_dotProduct, neg_neg,
      dotProduct_comm (HAA⁻¹ *ᵥ hA0) hA0]
    ring
  linarith

/-- Positivity of the profiled intercept curvature $H_{00}(1 - \kappa) > 0$ under block positive
definiteness (Supplement S1.1, lines 2488–2489). -/
theorem schurCurvature_pos_of_posDef {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) :
    0 < H00 * (1 - collectiveCoupling H00 hA0 HAA) := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  rw [← schurComplement_eq_mul_one_sub_collectiveCoupling h00.ne']
  exact schurComplement_pos_of_posDef hH

/-- Collective coupling satisfies $0 \le \kappa$ under positive definiteness. -/
theorem collectiveCoupling_nonneg {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) :
    0 ≤ collectiveCoupling H00 hA0 HAA := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  have hAA_inv : HAA⁻¹.PosDef := (posDef_HAA_of_posDef hH).inv
  have hnum : 0 ≤ hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) := by
    simpa using hAA_inv.posSemidef.dotProduct_mulVec_nonneg hA0
  exact div_nonneg hnum h00.le

/-- Collective coupling satisfies $\kappa < 1$ under positive definiteness. -/
theorem collectiveCoupling_lt_one {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) :
    collectiveCoupling H00 hA0 HAA < 1 := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  have hschur : 0 < H00 * (1 - collectiveCoupling H00 hA0 HAA) := schurCurvature_pos_of_posDef hH
  have h1 : 0 < 1 - collectiveCoupling H00 hA0 HAA := (mul_pos_iff_of_pos_left h00).mp hschur
  linarith

/-- Collective coupling lies in $[0, 1)$ when the frozen block Hessian is positive definite
(Equation `eq-collective-coupling`, lines 1318–1320 and 2484). -/
theorem collectiveCoupling_mem_Ico {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) :
    collectiveCoupling H00 hA0 HAA ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨collectiveCoupling_nonneg hH, collectiveCoupling_lt_one hH⟩

/-- Collective coupling vanishes if and only if the cross-Hessian block $h_{A0}$ vanishes. -/
theorem collectiveCoupling_eq_zero_iff {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) :
    collectiveCoupling H00 hA0 HAA = 0 ↔ hA0 = 0 := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  have hAA_inv : HAA⁻¹.PosDef := (posDef_HAA_of_posDef hH).inv
  rw [collectiveCoupling_apply, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · by_contra hne
      have hpos : 0 < hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) := by
        simpa using hAA_inv.dotProduct_mulVec_pos hne
      linarith
    · exact absurd hden h00.ne'
  · rintro rfl
    left
    simp

/-- Schur-complement characterization of positive definiteness for the frozen two-block Hessian
using `Matrix.posDef_fromBlocks_iff₂₂`: `frozenBlockHessian H00 hA0 HAA` is positive definite if
and only if $H_{AA}$ is positive definite and $H_{00} - h_{A0}^\top H_{AA}^{-1} h_{A0} > 0$. -/
theorem posDef_frozenBlockHessian_iff {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ} :
    (frozenBlockHessian H00 hA0 HAA).PosDef ↔
      HAA.PosDef ∧ 0 < H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) := by
  have hrep : (Matrix.replicateRow Unit hA0).conjTranspose = Matrix.replicateCol Unit hA0 := by
    ext i u
    simp [Matrix.conjTranspose_apply]
  have hblk : frozenBlockHessian H00 hA0 HAA =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ H00) (Matrix.replicateRow Unit hA0)
        (Matrix.replicateRow Unit hA0).conjTranspose HAA := by
    rw [frozenBlockHessian_def, hrep]
  have hschur_entry :
      ((Matrix.of fun _ _ : Unit ↦ H00) -
        Matrix.replicateRow Unit hA0 * HAA⁻¹ * (Matrix.replicateRow Unit hA0).conjTranspose)
          () () =
        H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) := by
    rw [hrep]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, dotProduct, Matrix.mulVec]
    have hsum :
        (∑ x : A, (∑ x_1 : A, hA0 x_1 * HAA⁻¹ x_1 x) * hA0 x) =
          ∑ i : A, hA0 i * ∑ j : A, HAA⁻¹ i j * hA0 j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
  have hunit_posDef :
      ((Matrix.of fun _ _ : Unit ↦ H00) - Matrix.replicateRow Unit hA0 * HAA⁻¹ *
          (Matrix.replicateRow Unit hA0).conjTranspose).PosDef ↔
        0 < H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0) := by
    set S : Matrix Unit Unit ℝ := (Matrix.of fun _ _ : Unit ↦ H00) -
      Matrix.replicateRow Unit hA0 * HAA⁻¹ * (Matrix.replicateRow Unit hA0).conjTranspose
    rw [← hschur_entry]
    constructor
    · intro hS
      have hne : (fun _ : Unit ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 ()
        norm_num at this
      simpa [Matrix.mulVec, dotProduct] using hS.dotProduct_mulVec_pos hne
    · intro hpos
      have hHerm : S.IsHermitian := by
        ext u v
        cases u; cases v
        simp [Matrix.conjTranspose_apply]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
      have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun u ↦ by cases u; exact h)
      have hquad : star x ⬝ᵥ (S *ᵥ x) = S () () * (x () * x ()) := by
        simp [Matrix.mulVec, dotProduct]
        ring
      rw [hquad]
      exact mul_pos hpos (mul_self_pos.mpr hx0)
  rw [hblk, Matrix.posDef_fromBlocks_iff₂₂, hunit_posDef]

/-- Equivalent coupling characterization of frozen block positive definiteness:
`frozenBlockHessian H00 hA0 HAA` is positive definite if and only if $H_{AA}$ is positive definite,
$H_{00} > 0$, and $\kappa < 1$. -/
theorem posDef_frozenBlockHessian_iff_collectiveCoupling {H00 : ℝ} {hA0 : A → ℝ}
    {HAA : Matrix A A ℝ} :
    (frozenBlockHessian H00 hA0 HAA).PosDef ↔
      HAA.PosDef ∧ 0 < H00 ∧ collectiveCoupling H00 hA0 HAA < 1 := by
  constructor
  · intro hH
    exact ⟨posDef_HAA_of_posDef hH, pos_H00_of_posDef hH, collectiveCoupling_lt_one hH⟩
  · rintro ⟨hAA, h00, hκ⟩
    refine posDef_frozenBlockHessian_iff.mpr ⟨hAA, ?_⟩
    rw [schurComplement_eq_mul_one_sub_collectiveCoupling h00.ne']
    exact mul_pos h00 (sub_pos.mpr hκ)

end FrozenCoupling

/-! ### 2. Conditional active-block solve, pass linear operators, and spectrum -/

section FrozenPassOperators

section ActiveBlockStep

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Conditional active-block minimizer $\beta_A^+(a) = -a (H_{AA}^{-1} h_{A0})$ of the frozen
two-block quadratic holding the intercept error $a$ fixed (Supplement S1.1, line 2520). -/
noncomputable def activeBlockMinimizer (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (a : ℝ) : A → ℝ :=
  -(a • (HAA⁻¹ *ᵥ hA0))

theorem activeBlockMinimizer_def (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    activeBlockMinimizer hA0 HAA = fun a ↦ -(a • (HAA⁻¹ *ᵥ hA0)) :=
  (rfl)

@[simp]
theorem activeBlockMinimizer_apply (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (a : ℝ) :
    activeBlockMinimizer hA0 HAA a = -(a • (HAA⁻¹ *ᵥ hA0)) :=
  (rfl)

/-- Quadratic completion identity around the conditional active-block minimizer:
$Q(a, \beta_A) - Q(a, \beta_A^+(a)) = \frac{1}{2} (\beta_A - \beta_A^+(a))^\top H_{AA}
(\beta_A - \beta_A^+(a))$. -/
theorem frozenQuadratic_sub_activeBlockMinimizer {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hAA : HAA.PosDef) (a : ℝ) (βA : A → ℝ) :
    frozenQuadratic H00 hA0 HAA a βA -
        frozenQuadratic H00 hA0 HAA a (activeBlockMinimizer hA0 HAA a) =
      (1 / 2 : ℝ) *
        ((βA - activeBlockMinimizer hA0 HAA a) ⬝ᵥ
          (HAA *ᵥ (βA - activeBlockMinimizer hA0 HAA a))) := by
  set βstar : A → ℝ := activeBlockMinimizer hA0 HAA a
  have hHbeta : HAA *ᵥ βstar = -(a • hA0) := by
    simp only [βstar, activeBlockMinimizer_apply, Matrix.mulVec_neg, Matrix.mulVec_smul,
      inv_mulVec_cancel hAA]
  rw [frozenQuadratic_eq, frozenQuadratic_eq]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  have hsym : βstar ⬝ᵥ (HAA *ᵥ βA) = βA ⬝ᵥ (HAA *ᵥ βstar) := by
    rw [symm_mulVec_dotProduct hAA.isHermitian, dotProduct_comm]
  rw [hsym, hHbeta]
  simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_comm βA hA0,
    dotProduct_comm βstar hA0]
  ring

/-- Exact active-block minimization: holding intercept error $a$ fixed, $\beta_A^+(a) =
-a (H_{AA}^{-1} h_{A0})$ is the unique global minimizer of $\beta_A \mapsto Q(a, \beta_A)$ over
$A \to \mathbb{R}$, independent of any incoming $\beta_A$ error (Proposition
`prp-frozen-block-rate`, lines 2499–2501 and 2519–2520). -/
theorem activeBlockMinimizer_unique_min {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) (a : ℝ) (βA : A → ℝ) :
    frozenQuadratic H00 hA0 HAA a (activeBlockMinimizer hA0 HAA a) ≤
        frozenQuadratic H00 hA0 HAA a βA ∧
      (frozenQuadratic H00 hA0 HAA a βA =
          frozenQuadratic H00 hA0 HAA a (activeBlockMinimizer hA0 HAA a) ↔
        βA = activeBlockMinimizer hA0 HAA a) := by
  have hAA : HAA.PosDef := posDef_HAA_of_posDef hH
  have hdiff := frozenQuadratic_sub_activeBlockMinimizer (H00 := H00) (hA0 := hA0) hAA a βA
  set d : A → ℝ := βA - activeBlockMinimizer hA0 HAA a
  constructor
  · have hnonneg : 0 ≤ d ⬝ᵥ (HAA *ᵥ d) := by
      simpa using hAA.posSemidef.dotProduct_mulVec_nonneg d
    linarith
  · constructor
    · intro heq
      by_contra hne
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < d ⬝ᵥ (HAA *ᵥ d) := by
        simpa using hAA.dotProduct_mulVec_pos hd_ne
      linarith
    · rintro rfl
      rfl

/-- Evaluated at $\beta_A = \beta_A^+(a)$, the frozen quadratic equals the profiled intercept
quadratic $\frac{1}{2} H_{00}(1 - \kappa) a^2$. -/
theorem frozenQuadratic_at_activeBlockMinimizer {H00 : ℝ} (h00 : H00 ≠ 0) (hA0 : A → ℝ)
    {HAA : Matrix A A ℝ} (hAA : HAA.PosDef) (a : ℝ) :
    frozenQuadratic H00 hA0 HAA a (activeBlockMinimizer hA0 HAA a) =
      (1 / 2 : ℝ) * H00 * (1 - collectiveCoupling H00 hA0 HAA) * a ^ 2 := by
  rw [frozenQuadratic_eq, activeBlockMinimizer_apply, Matrix.mulVec_neg, Matrix.mulVec_smul,
    inv_mulVec_cancel hAA]
  simp only [dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (HAA⁻¹ *ᵥ hA0) hA0]
  have hschur := schurComplement_eq_mul_one_sub_collectiveCoupling h00 hA0 HAA
  calc
    (1 / 2 : ℝ) * H00 * a ^ 2 + a * -(a * (hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0))) +
        (1 / 2 : ℝ) * -(a * -(a * (hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0))))
      = (1 / 2 : ℝ) * (H00 - hA0 ⬝ᵥ (HAA⁻¹ *ᵥ hA0)) * a ^ 2 := by ring
    _ = (1 / 2 : ℝ) * H00 * (1 - collectiveCoupling H00 hA0 HAA) * a ^ 2 := by
      rw [hschur]; ring

end ActiveBlockStep

section PostBlockGradient

variable {A : Type*} [Fintype A]

/-- Partial derivative of the frozen quadratic with respect to the intercept error $a$ holding
$\beta_A$ fixed: $\partial_0 Q(a, \beta_A) = H_{00} a + h_{A0} \cdot \beta_A$. -/
theorem hasDerivAt_frozenQuadratic_intercept (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) :
    HasDerivAt (fun a' : ℝ ↦ frozenQuadratic H00 hA0 HAA a' βA)
      (H00 * a + hA0 ⬝ᵥ βA) a := by
  have hfn : (fun a' : ℝ ↦ frozenQuadratic H00 hA0 HAA a' βA) =
      fun a' : ℝ ↦
        (1 / 2 : ℝ) * H00 * (a' * a') + a' * (hA0 ⬝ᵥ βA) +
          (1 / 2 : ℝ) * (βA ⬝ᵥ (HAA *ᵥ βA)) := by
    ext a'
    rw [frozenQuadratic_eq, sq]
  rw [hfn]
  have h1 : HasDerivAt (fun a' : ℝ ↦ (1 / 2 : ℝ) * H00 * (a' * a')) (H00 * a) a := by
    have hmul : HasDerivAt (fun a' : ℝ ↦ a' * a') (1 * a + a * 1) a :=
      (hasDerivAt_id a).mul (hasDerivAt_id a)
    have hcmul := hmul.const_mul ((1 / 2 : ℝ) * H00)
    have hval : (1 / 2 : ℝ) * H00 * (1 * a + a * 1) = H00 * a := by ring
    rwa [hval] at hcmul
  have h2 : HasDerivAt (fun a' : ℝ ↦ a' * (hA0 ⬝ᵥ βA)) (hA0 ⬝ᵥ βA) a := by
    simpa [one_mul] using (hasDerivAt_id a).mul_const (hA0 ⬝ᵥ βA)
  exact (h1.add h2).add_const _

theorem deriv_frozenQuadratic_intercept (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) :
    deriv (fun a' : ℝ ↦ frozenQuadratic H00 hA0 HAA a' βA) a = H00 * a + hA0 ⬝ᵥ βA :=
  (hasDerivAt_frozenQuadratic_intercept H00 hA0 HAA a βA).deriv

end PostBlockGradient

section PassContractions

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Post-block intercept gradient identity: after setting $\beta_A^+ = -a (H_{AA}^{-1} h_{A0})$,
the intercept partial derivative of $Q$ at $(a, \beta_A^+)$ equals $H_{00}(1 - \kappa) a$
(Supplement S1.1, lines 2520–2521). -/
theorem hasDerivAt_frozenQuadratic_after_activeBlock {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (a : ℝ) :
    HasDerivAt (fun a' : ℝ ↦ frozenQuadratic H00 hA0 HAA a' (activeBlockMinimizer hA0 HAA a))
      (H00 * (1 - collectiveCoupling H00 hA0 HAA) * a) a := by
  have hd := hasDerivAt_frozenQuadratic_intercept H00 hA0 HAA a (activeBlockMinimizer hA0 HAA a)
  have hval : H00 * a + hA0 ⬝ᵥ activeBlockMinimizer hA0 HAA a =
      H00 * (1 - collectiveCoupling H00 hA0 HAA) * a := by
    rw [activeBlockMinimizer_apply, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      collectiveCoupling_apply]
    field_simp [h00]
    ring
  rwa [hval] at hd

theorem deriv_frozenQuadratic_after_activeBlock {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (a : ℝ) :
    deriv (fun a' : ℝ ↦ frozenQuadratic H00 hA0 HAA a' (activeBlockMinimizer hA0 HAA a)) a =
      H00 * (1 - collectiveCoupling H00 hA0 HAA) * a :=
  (hasDerivAt_frozenQuadratic_after_activeBlock h00 hA0 HAA a).deriv

/-- Newton intercept contraction factor $r_{\mathrm{N}} = \kappa$ on the frozen two-block
quadratic (Proposition `prp-frozen-block-rate`, line 2498). -/
def newtonContraction (κ : ℝ) : ℝ := κ

theorem newtonContraction_def : newtonContraction = fun κ ↦ κ := (rfl)

@[simp]
theorem newtonContraction_apply (κ : ℝ) : newtonContraction κ = κ := (rfl)

/-- Gradient-strategy intercept contraction factor $r_{\mathrm{G}} = 1 - q(1 - \kappa)$ where
$q = H_{00} / L_0 \in (0, 1]$ (Proposition `prp-frozen-block-rate`, line 2498). -/
def gradientContraction (q κ : ℝ) : ℝ := 1 - q * (1 - κ)

theorem gradientContraction_def : gradientContraction = fun q κ ↦ 1 - q * (1 - κ) := (rfl)

@[simp]
theorem gradientContraction_apply (q κ : ℝ) : gradientContraction q κ = 1 - q * (1 - κ) := (rfl)

/-- Range $0 \le r_{\mathrm{G}} < 1$ when $q \in (0, 1]$ and $\kappa \in [0, 1)$. -/
theorem gradientContraction_mem_Ico {q κ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    gradientContraction q κ ∈ Set.Ico (0 : ℝ) 1 := by
  rw [gradientContraction_apply]
  refine ⟨?_, ?_⟩
  · nlinarith
  · have hpos : 0 < q * (1 - κ) := mul_pos hq0 (sub_pos.mpr hκ1)
    linarith

/-- Strict positivity $0 < r_{\mathrm{G}}$ whenever either $\kappa > 0$ (for $q \le 1$) or
$q < 1$ (for $0 \le \kappa < 1$). -/
theorem gradientContraction_pos_of_pos_coupling {q κ : ℝ} (hq1 : q ≤ 1) (hκ0 : 0 < κ)
    (hκ1 : κ < 1) : 0 < gradientContraction q κ := by
  rw [gradientContraction_apply]
  nlinarith

theorem gradientContraction_pos_of_lt_one {q κ : ℝ} (hq1 : q < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    0 < gradientContraction q κ := by
  rw [gradientContraction_apply]
  nlinarith

/-- Full two-block pass linear operator on $\mathbb{R} \times (A \to \mathbb{R})$ parameterized by
intercept inverse step-size curvature $M_0 > 0$: first sets $\beta_A^+ = -a (H_{AA}^{-1} h_{A0})$,
then updates $a^+ = a - M_0^{-1} \partial_0 Q(a, \beta_A^+)$. -/
noncomputable def frozenTwoBlockPass (H00 M0 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (ℝ × (A → ℝ)) →ₗ[ℝ] (ℝ × (A → ℝ)) where
  toFun s :=
    let βplus := activeBlockMinimizer hA0 HAA s.1
    let g0 := H00 * s.1 + hA0 ⬝ᵥ βplus
    (s.1 - g0 / M0, βplus)
  map_add' x y := by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [activeBlockMinimizer_apply, add_smul, dotProduct_add]
      ring
    · dsimp [activeBlockMinimizer]
      ring
  map_smul' c x := by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [activeBlockMinimizer_apply, mul_smul, dotProduct_smul, smul_eq_mul]
      ring
    · dsimp [activeBlockMinimizer]
      ring

/-- Newton frozen two-block pass linear operator ($M_0 = H_{00}$): minimizes over the active
coefficient block $\beta_A^+ = -a (H_{AA}^{-1} h_{A0})$ and then takes a full Newton intercept step
$a^+ = a - H_{00}^{-1} \partial_0 Q(a, \beta_A^+)$ (Proposition `prp-frozen-block-rate`,
lines 2494–2498). -/
noncomputable def newtonFrozenPass (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (ℝ × (A → ℝ)) →ₗ[ℝ] (ℝ × (A → ℝ)) :=
  frozenTwoBlockPass H00 H00 hA0 HAA

theorem newtonFrozenPass_def (H00 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    newtonFrozenPass H00 hA0 HAA = frozenTwoBlockPass H00 H00 hA0 HAA :=
  (rfl)

/-- Gradient-strategy frozen two-block pass linear operator ($M_0 = L_0$): minimizes over the
active coefficient block $\beta_A^+ = -a (H_{AA}^{-1} h_{A0})$ and then takes a gradient-strategy
intercept step $a^+ = a - L_0^{-1} \partial_0 Q(a, \beta_A^+)$ (Proposition `prp-frozen-block-rate`,
lines 2494–2498). -/
noncomputable def gradientFrozenPass (H00 L0 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (ℝ × (A → ℝ)) →ₗ[ℝ] (ℝ × (A → ℝ)) :=
  frozenTwoBlockPass H00 L0 hA0 HAA

theorem gradientFrozenPass_def (H00 L0 : ℝ) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    gradientFrozenPass H00 L0 hA0 HAA = frozenTwoBlockPass H00 L0 hA0 HAA :=
  (rfl)

/-- Exact formula for one Newton frozen pass: incoming coefficient error $\beta_A$ is erased to
$\beta_A^+(a)$ and the intercept error contracts by $\kappa$ (`a⁺ = κ a`, Proposition
`prp-frozen-block-rate`, lines 2496–2501 and 2521–2522). -/
theorem newtonFrozenPass_apply {H00 : ℝ} (h00 : H00 ≠ 0) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (a : ℝ) (βA : A → ℝ) :
    newtonFrozenPass H00 hA0 HAA (a, βA) =
      (newtonContraction (collectiveCoupling H00 hA0 HAA) * a,
        activeBlockMinimizer hA0 HAA a) := by
  rw [newtonFrozenPass_def]
  change (a - (H00 * a + hA0 ⬝ᵥ activeBlockMinimizer hA0 HAA a) / H00,
    activeBlockMinimizer hA0 HAA a) = _
  ext
  · rw [activeBlockMinimizer_apply, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      newtonContraction_apply, collectiveCoupling_apply]
    field_simp [h00]
    ring
  · rfl

/-- Exact formula for one gradient-strategy frozen pass: incoming coefficient error $\beta_A$ is
erased to $\beta_A^+(a)$ and the intercept error contracts by $1 - (H_{00} / L_0)(1 - \kappa)$
(Proposition `prp-frozen-block-rate`, lines 2496–2501 and 2522–2523). -/
theorem gradientFrozenPass_apply {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (a : ℝ) (βA : A → ℝ) :
    gradientFrozenPass H00 L0 hA0 HAA (a, βA) =
      (gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA) * a,
        activeBlockMinimizer hA0 HAA a) := by
  rw [gradientFrozenPass_def]
  change (a - (H00 * a + hA0 ⬝ᵥ activeBlockMinimizer hA0 HAA a) / L0,
    activeBlockMinimizer hA0 HAA a) = _
  ext
  · rw [activeBlockMinimizer_apply, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      gradientContraction_apply, collectiveCoupling_apply]
    field_simp [h00, hL0]
    ring
  · rfl

private lemma frozenTwoBlockPass_eq_rankOne {H00 M0 : ℝ} (h00 : H00 ≠ 0) (hM0 : M0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (s : ℝ × (A → ℝ)) :
    frozenTwoBlockPass H00 M0 hA0 HAA s =
      (gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA) * s.1,
        activeBlockMinimizer hA0 HAA s.1) := by
  simpa [gradientFrozenPass_def] using gradientFrozenPass_apply h00 hM0 hA0 HAA s.1 s.2

private lemma frozenTwoBlockPass_pow_succ {H00 M0 : ℝ} (h00 : H00 ≠ 0) (hM0 : M0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (k : ℕ) (s : ℝ × (A → ℝ)) :
    ((frozenTwoBlockPass H00 M0 hA0 HAA) ^ (k + 1)) s =
      ((gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA)) ^ (k + 1) * s.1,
        activeBlockMinimizer hA0 HAA
          ((gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA)) ^ k * s.1)) := by
  induction k with
  | zero =>
    simp [frozenTwoBlockPass_eq_rankOne h00 hM0]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, frozenTwoBlockPass_eq_rankOne h00 hM0]
    simp [pow_succ']
    ring

/-- Iterate formula after $k$ Newton frozen passes: the intercept error equals
$r_{\mathrm{N}}^k a_0 = \kappa^k a_0$ for every $k \in \mathbb{N}$, independent of incoming
$\beta_{A,0}$. -/
theorem newtonFrozenPass_pow_fst {H00 : ℝ} (h00 : H00 ≠ 0) (hA0 : A → ℝ) (HAA : Matrix A A ℝ)
    (k : ℕ) (a0 : ℝ) (β0 : A → ℝ) :
    (((newtonFrozenPass H00 hA0 HAA) ^ k) (a0, β0)).1 =
      (newtonContraction (collectiveCoupling H00 hA0 HAA)) ^ k * a0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [newtonFrozenPass_def, frozenTwoBlockPass_pow_succ h00 h00]
    have hr : gradientContraction (H00 / H00) (collectiveCoupling H00 hA0 HAA) =
        newtonContraction (collectiveCoupling H00 hA0 HAA) := by
      rw [gradientContraction_apply, newtonContraction_apply, div_self h00]
      ring
    rw [hr]

/-- Iterate formula after $k$ gradient-strategy frozen passes: the intercept error equals
$r_{\mathrm{G}}^k a_0 = (1 - (H_{00}/L_0)(1 - \kappa))^k a_0$ for every $k \in \mathbb{N}$,
independent of incoming $\beta_{A,0}$. -/
theorem gradientFrozenPass_pow_fst {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (k : ℕ) (a0 : ℝ) (β0 : A → ℝ) :
    (((gradientFrozenPass H00 L0 hA0 HAA) ^ k) (a0, β0)).1 =
      (gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA)) ^ k * a0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [gradientFrozenPass_def, frozenTwoBlockPass_pow_succ h00 hL0]

private lemma frozenTwoBlockPass_comp_sub_smul_id {H00 M0 : ℝ} (h00 : H00 ≠ 0) (hM0 : M0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (frozenTwoBlockPass H00 M0 hA0 HAA).comp
        (frozenTwoBlockPass H00 M0 hA0 HAA -
          gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA) • LinearMap.id) = 0 := by
  refine LinearMap.ext fun ⟨a, βA⟩ ↦ ?_
  have h1 : ((frozenTwoBlockPass H00 M0 hA0 HAA -
      gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA) • LinearMap.id :
        (ℝ × (A → ℝ)) →ₗ[ℝ] (ℝ × (A → ℝ)))) (a, βA) =
      (0, activeBlockMinimizer hA0 HAA a -
        gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA) • βA) := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      frozenTwoBlockPass_eq_rankOne h00 hM0]
    ext <;> simp
  rw [LinearMap.comp_apply, h1, frozenTwoBlockPass_eq_rankOne h00 hM0]
  simp [activeBlockMinimizer_apply]

private lemma sub_smul_id_comp_frozenTwoBlockPass {H00 M0 : ℝ} (h00 : H00 ≠ 0) (hM0 : M0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (frozenTwoBlockPass H00 M0 hA0 HAA -
        gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA) • LinearMap.id).comp
      (frozenTwoBlockPass H00 M0 hA0 HAA) = 0 := by
  refine LinearMap.ext fun ⟨a, βA⟩ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    frozenTwoBlockPass_eq_rankOne h00 hM0, frozenTwoBlockPass_eq_rankOne h00 hM0]
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · dsimp
    ring
  · dsimp [activeBlockMinimizer]
    ring

/-- Polynomial annihilation $P \circ (P - r_{\mathrm{N}} I) = 0$ and $(P - r_{\mathrm{N}} I) \circ P
= 0$ for the Newton frozen pass operator, reflecting exact active-block erasure. -/
theorem newtonFrozenPass_comp_sub_smul_id {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (newtonFrozenPass H00 hA0 HAA).comp
        (newtonFrozenPass H00 hA0 HAA -
          newtonContraction (collectiveCoupling H00 hA0 HAA) • LinearMap.id) = 0 := by
  have hr : gradientContraction (H00 / H00) (collectiveCoupling H00 hA0 HAA) =
      newtonContraction (collectiveCoupling H00 hA0 HAA) := by
    rw [gradientContraction_apply, newtonContraction_apply, div_self h00]; ring
  rw [newtonFrozenPass_def, ← hr]
  exact frozenTwoBlockPass_comp_sub_smul_id h00 h00 hA0 HAA

theorem sub_smul_id_comp_newtonFrozenPass {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (newtonFrozenPass H00 hA0 HAA -
        newtonContraction (collectiveCoupling H00 hA0 HAA) • LinearMap.id).comp
      (newtonFrozenPass H00 hA0 HAA) = 0 := by
  have hr : gradientContraction (H00 / H00) (collectiveCoupling H00 hA0 HAA) =
      newtonContraction (collectiveCoupling H00 hA0 HAA) := by
    rw [gradientContraction_apply, newtonContraction_apply, div_self h00]; ring
  rw [newtonFrozenPass_def, ← hr]
  exact sub_smul_id_comp_frozenTwoBlockPass h00 h00 hA0 HAA

/-- Polynomial annihilation $P \circ (P - r_{\mathrm{G}} I) = 0$ and $(P - r_{\mathrm{G}} I) \circ P
= 0$ for the gradient-strategy frozen pass operator. -/
theorem gradientFrozenPass_comp_sub_smul_id {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (gradientFrozenPass H00 L0 hA0 HAA).comp
        (gradientFrozenPass H00 L0 hA0 HAA -
          gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA) • LinearMap.id) = 0 :=
  frozenTwoBlockPass_comp_sub_smul_id h00 hL0 hA0 HAA

theorem sub_smul_id_comp_gradientFrozenPass {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    (gradientFrozenPass H00 L0 hA0 HAA -
        gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA) • LinearMap.id).comp
      (gradientFrozenPass H00 L0 hA0 HAA) = 0 :=
  sub_smul_id_comp_frozenTwoBlockPass h00 hL0 hA0 HAA

private lemma minpoly_dvd_X_mul_X_sub_C {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Module.End ℝ V} {r : ℝ}
    (hP : P.comp (P - r • LinearMap.id) = 0) :
    minpoly ℝ P ∣ Polynomial.X * (Polynomial.X - Polynomial.C r) := by
  refine minpoly.dvd ℝ P ?_
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]
  exact hP

private lemma eq_zero_or_eq_of_hasEigenvalue {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Module.End ℝ V} {r μ : ℝ}
    (hP : P.comp (P - r • LinearMap.id) = 0) (hμ : Module.End.HasEigenvalue P μ) :
    μ = 0 ∨ μ = r := by
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hzero : (P.comp (P - r • LinearMap.id)) v = 0 := by
    rw [hP]; rfl
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, hv_mem, smul_smul] at hzero
  have hscalar : (μ * μ - r * μ) • v = 0 := by
    simpa [sub_smul, mul_comm] using hzero
  rcases smul_eq_zero.mp hscalar with hscal | hvv
  · have hprod : μ * (μ - r) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | hr
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hr)
  · exact absurd hvv hv_ne

/-- Minimal polynomial of `newtonFrozenPass` divides $X(X - r_{\mathrm{N}})$, and every nonzero
eigenvalue equals $r_{\mathrm{N}} = \kappa$ (Proposition `prp-frozen-block-rate`,
lines 2499–2501). -/
theorem minpoly_newtonFrozenPass_dvd {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    minpoly ℝ (newtonFrozenPass H00 hA0 HAA) ∣
      Polynomial.X *
        (Polynomial.X - Polynomial.C (newtonContraction (collectiveCoupling H00 hA0 HAA))) :=
  minpoly_dvd_X_mul_X_sub_C (newtonFrozenPass_comp_sub_smul_id h00 hA0 HAA)

theorem eigenvalue_newtonFrozenPass_eq {H00 : ℝ} (h00 : H00 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (newtonFrozenPass H00 hA0 HAA) μ) (hμ0 : μ ≠ 0) :
    μ = newtonContraction (collectiveCoupling H00 hA0 HAA) :=
  (eq_zero_or_eq_of_hasEigenvalue (newtonFrozenPass_comp_sub_smul_id h00 hA0 HAA) hμ).resolve_left
    hμ0

/-- Minimal polynomial of `gradientFrozenPass` divides $X(X - r_{\mathrm{G}})$, and every nonzero
eigenvalue equals $r_{\mathrm{G}} = 1 - (H_{00}/L_0)(1 - \kappa)$ (Proposition
`prp-frozen-block-rate`, lines 2499–2501). -/
theorem minpoly_gradientFrozenPass_dvd {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    minpoly ℝ (gradientFrozenPass H00 L0 hA0 HAA) ∣
      Polynomial.X *
        (Polynomial.X -
          Polynomial.C (gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA))) :=
  minpoly_dvd_X_mul_X_sub_C (gradientFrozenPass_comp_sub_smul_id h00 hL0 hA0 HAA)

theorem eigenvalue_gradientFrozenPass_eq {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (gradientFrozenPass H00 L0 hA0 HAA) μ) (hμ0 : μ ≠ 0) :
    μ = gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA) :=
  (eq_zero_or_eq_of_hasEigenvalue
    (gradientFrozenPass_comp_sub_smul_id h00 hL0 hA0 HAA) hμ).resolve_left hμ0

/-- Whenever the active set $A$ is nonempty, $0$ is an eigenvalue of `frozenTwoBlockPass`
because conditional active-block minimization erases any incoming coefficient error $(0, \beta_A)$
in one pass (Proposition `prp-frozen-block-rate`, lines 2499–2501). -/
theorem hasEigenvalue_zero_frozenTwoBlockPass [Nonempty A] (H00 M0 : ℝ) (hA0 : A → ℝ)
    (HAA : Matrix A A ℝ) :
    Module.End.HasEigenvalue (frozenTwoBlockPass H00 M0 hA0 HAA) 0 := by
  obtain ⟨j₀⟩ := ‹Nonempty A›
  let v : ℝ × (A → ℝ) := (0, Pi.single j₀ (1 : ℝ))
  have hv_ne : v ≠ 0 := by
    intro h0
    have h2 : Pi.single (M := fun _ : A ↦ ℝ) j₀ (1 : ℝ) j₀ = 0 := congrFun (congrArg Prod.snd h0) j₀
    simp at h2
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
  rw [zero_smul]
  ext
  · simp [frozenTwoBlockPass, activeBlockMinimizer_apply, v]
  · simp [frozenTwoBlockPass, activeBlockMinimizer_apply, v]

private lemma hasEigenvalue_contraction_frozenTwoBlockPass {H00 M0 : ℝ} (h00 : H00 ≠ 0)
    (hM0 : M0 ≠ 0) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    Module.End.HasEigenvalue (frozenTwoBlockPass H00 M0 hA0 HAA)
      (gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA)) := by
  set r : ℝ := gradientContraction (H00 / M0) (collectiveCoupling H00 hA0 HAA)
  by_cases hr : r = 0
  · rw [hr]
    by_cases hne : Nonempty A
    · exact hasEigenvalue_zero_frozenTwoBlockPass H00 M0 hA0 HAA
    · rw [not_nonempty_iff] at hne
      let v : ℝ × (A → ℝ) := (1, 0)
      have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
      rw [zero_smul, frozenTwoBlockPass_eq_rankOne h00 hM0]
      change (r * 1, activeBlockMinimizer hA0 HAA 1) = (0, 0)
      rw [hr, zero_mul]
      exact Prod.ext rfl (Subsingleton.elim _ _)
  · let v : ℝ × (A → ℝ) := (r, activeBlockMinimizer hA0 HAA 1)
    have hv_ne : v ≠ 0 := fun h0 ↦ hr (congrArg Prod.fst h0)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    rw [frozenTwoBlockPass_eq_rankOne h00 hM0]
    refine Prod.ext rfl ?_
    ext j
    simp [activeBlockMinimizer_apply, v, mul_comm]

/-- Non-vacuous eigenvalue existence for `newtonFrozenPass`: the Newton contraction factor
$r_{\mathrm{N}} = \kappa$ is always an eigenvalue of `newtonFrozenPass H00 hA0 HAA`. -/
theorem hasEigenvalue_newtonFrozenPass {H00 : ℝ} (h00 : H00 ≠ 0) (hA0 : A → ℝ)
    (HAA : Matrix A A ℝ) :
    Module.End.HasEigenvalue (newtonFrozenPass H00 hA0 HAA)
      (newtonContraction (collectiveCoupling H00 hA0 HAA)) := by
  have hr : gradientContraction (H00 / H00) (collectiveCoupling H00 hA0 HAA) =
      newtonContraction (collectiveCoupling H00 hA0 HAA) := by
    rw [gradientContraction_apply, newtonContraction_apply, div_self h00]; ring
  rw [newtonFrozenPass_def, ← hr]
  exact hasEigenvalue_contraction_frozenTwoBlockPass h00 h00 hA0 HAA

/-- Non-vacuous eigenvalue existence for `gradientFrozenPass`: the gradient contraction factor
$r_{\mathrm{G}} = 1 - (H_{00}/L_0)(1 - \kappa)$ is always an eigenvalue of
`gradientFrozenPass H00 L0 hA0 HAA`. -/
theorem hasEigenvalue_gradientFrozenPass {H00 L0 : ℝ} (h00 : H00 ≠ 0) (hL0 : L0 ≠ 0)
    (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    Module.End.HasEigenvalue (gradientFrozenPass H00 L0 hA0 HAA)
      (gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA)) := by
  rw [gradientFrozenPass_def]
  exact hasEigenvalue_contraction_frozenTwoBlockPass h00 hL0 hA0 HAA

/-- Exact spectrum characterization of `newtonFrozenPass` on nonempty $A$: $\mu$ is an eigenvalue
if and only if $\mu = 0$ or $\mu = r_{\mathrm{N}} = \kappa$ (Proposition `prp-frozen-block-rate`,
lines 2499–2501). -/
theorem hasEigenvalue_newtonFrozenPass_iff [Nonempty A] {H00 : ℝ} (h00 : H00 ≠ 0) (hA0 : A → ℝ)
    (HAA : Matrix A A ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (newtonFrozenPass H00 hA0 HAA) μ ↔
      μ = 0 ∨ μ = newtonContraction (collectiveCoupling H00 hA0 HAA) := by
  constructor
  · intro hμ
    exact eq_zero_or_eq_of_hasEigenvalue (newtonFrozenPass_comp_sub_smul_id h00 hA0 HAA) hμ
  · rintro (rfl | rfl)
    · rw [newtonFrozenPass_def]
      exact hasEigenvalue_zero_frozenTwoBlockPass H00 H00 hA0 HAA
    · exact hasEigenvalue_newtonFrozenPass h00 hA0 HAA

/-- Exact spectrum characterization of `gradientFrozenPass` on nonempty $A$: $\mu$ is an eigenvalue
if and only if $\mu = 0$ or $\mu = r_{\mathrm{G}} = 1 - (H_{00}/L_0)(1 - \kappa)$ (Proposition
`prp-frozen-block-rate`, lines 2499–2501). -/
theorem hasEigenvalue_gradientFrozenPass_iff [Nonempty A] {H00 L0 : ℝ} (h00 : H00 ≠ 0)
    (hL0 : L0 ≠ 0) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (gradientFrozenPass H00 L0 hA0 HAA) μ ↔
      μ = 0 ∨ μ = gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA) := by
  constructor
  · intro hμ
    exact eq_zero_or_eq_of_hasEigenvalue (gradientFrozenPass_comp_sub_smul_id h00 hL0 hA0 HAA) hμ
  · rintro (rfl | rfl)
    · rw [gradientFrozenPass_def]
      exact hasEigenvalue_zero_frozenTwoBlockPass H00 L0 hA0 HAA
    · exact hasEigenvalue_gradientFrozenPass h00 hL0 hA0 HAA

/-- Decoupled quadratic ($\kappa = 0$): Newton solves the entire two-block quadratic to $(0, 0)$ in
one pass from any initial error $(a_0, \beta_0)$ (Proposition `prp-frozen-block-rate`,
lines 2513–2514). -/
theorem newtonFrozenPass_eq_zero_of_decoupled {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef)
    (hκ : collectiveCoupling H00 hA0 HAA = 0) (a0 : ℝ) (β0 : A → ℝ) :
    newtonFrozenPass H00 hA0 HAA (a0, β0) = (0, 0) := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  have hhA0 : hA0 = 0 := (collectiveCoupling_eq_zero_iff hH).mp hκ
  rw [newtonFrozenPass_apply h00.ne', hκ, newtonContraction_apply, zero_mul, hhA0,
    activeBlockMinimizer_apply]
  simp

/-- Tight Lipschitz bound ($q = 1$, i.e. $L_0 = H_{00}$): the gradient-strategy and Newton frozen
pass operators coincide identically for every collective coupling $\kappa$ (Proposition
`prp-frozen-block-rate`, lines 2514–2515). -/
theorem gradientFrozenPass_eq_newtonFrozenPass_of_eq (H00 : ℝ) (hA0 : A → ℝ)
    (HAA : Matrix A A ℝ) :
    gradientFrozenPass H00 H00 hA0 HAA = newtonFrozenPass H00 hA0 HAA :=
  (rfl)

theorem gradientFrozenPass_eq_newtonFrozenPass_of_ratio_one {H00 L0 : ℝ} (hL0 : L0 ≠ 0)
    (hq : H00 / L0 = 1) (hA0 : A → ℝ) (HAA : Matrix A A ℝ) :
    gradientFrozenPass H00 L0 hA0 HAA = newtonFrozenPass H00 hA0 HAA := by
  have hEq : H00 = L0 := (div_eq_one_iff_eq hL0).mp hq
  subst hEq
  rfl

end PassContractions

end FrozenPassOperators

end Papers.arxiv_2610_18043
