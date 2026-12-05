module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leticia Becher, "A Data-Constrained
   Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine
   Complex", arXiv:2603.15580 (v1), https://arxiv.org/abs/2603.15580. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2603_15580.CalibrationMisfit
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gauss–Newton Quadratic Surrogates, BFGS Curvature, and Trust-Region Subproblems

This module formalizes the affine residual surrogate, Gauss–Newton quadratic local model,
Levenberg–Marquardt positive-definite regularization, primal BFGS secant and curvature-preservation
properties, Euclidean ball and coordinatewise box trust-region subproblems, first-order projected
gradient / normal-cone criticality conditions, and Paranaguá Estuarine Complex (PEC) box bounds on
`EuclideanSpace ℝ (Fin n)`. All proofs rely solely on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.15580».linearResidualModel`,
  `Papers.«arxiv-2603.15580».dfolsQuadModel`, `Papers.«arxiv-2603.15580».dfolsQuadConst`,
  `Papers.«arxiv-2603.15580».dfolsQuadGrad`, `Papers.«arxiv-2603.15580».dfolsQuadHess`:
  affine residual surrogate `FBar + JBar s`, Gauss–Newton quadratic local model
  `‖rk + Jk s‖² = f_k + g_k^T s + (1/2) s^T H_k s`, and bridge to `Optimization.trQuadModel`.
* `Papers.«arxiv-2603.15580».posSemidef_dfolsQuadHess`,
  `Papers.«arxiv-2603.15580».posDef_dfolsQuadHess_iff`,
  `Papers.«arxiv-2603.15580».posDef_regularizedGaussNewton`,
  `Papers.«arxiv-2603.15580».continuous_dfolsQuadModel`,
  `Papers.«arxiv-2603.15580».convexOn_dfolsQuadModel`,
  `Papers.«arxiv-2603.15580».strictConvexOn_dfolsQuadModel`,
  `Papers.«arxiv-2603.15580».bfgs_hessian_box_properties`:
  positive semidefiniteness and full-column-rank positive definiteness of `2 Jk^T Jk`,
  Levenberg–Marquardt regularization `Jk^T Jk + λ I`, continuity, global convexity and strict
  convexity, and primal BFGS rank-two secant and hereditary positive-definiteness properties.
* `Papers.«arxiv-2603.15580».ballTrustRegion`,
  `Papers.«arxiv-2603.15580».exists_isConstrainedGlobalMinimizer_ballTrustRegion`,
  `Papers.«arxiv-2603.15580».existsUnique_isConstrainedGlobalMinimizer_ballTrustRegion`:
  Euclidean ball trust region `{s | ‖s‖ ≤ Δ}`, compactness, global attainment, and Moré–Sorensen
  uniqueness under full column rank.
* `Papers.«arxiv-2603.15580».boxTrustRegion`,
  `Papers.«arxiv-2603.15580».convex_boxTrustRegion`,
  `Papers.«arxiv-2603.15580».exists_isConstrainedGlobalMinimizer_boxTrustRegion`,
  `Papers.«arxiv-2603.15580».existsUnique_isConstrainedGlobalMinimizer_boxTrustRegion`,
  `Papers.«arxiv-2603.15580».isConstrainedLocalMinimizer_boxTrustRegion_criticality`,
  `Papers.«arxiv-2603.15580».halfOpenBox_trustRegion_counterexample`:
  coordinatewise product box trust region `∏_i [Δl_i, Δu_i]` via `Optimization.productSet`,
  global attainment and uniqueness, first-order projected-gradient / variational-inequality /
  normal-cone criticality, and a half-open strict-upper-bound non-attainment counterexample.
* `Papers.«arxiv-2603.15580».pecTwoParamFeasibleBox`,
  `Papers.«arxiv-2603.15580».pecTwoParamFeasibleBox_cases_mem`,
  `Papers.«arxiv-2603.15580».boxTrustRegion_unique_minimizer_witness`:
  two-parameter PEC calibration box `[0, 2.5] × [0, 1]`, membership of all five benchmark
  parameter pairs, and a concrete full-column-rank unique-minimizer witness.

## Source correspondence

* `chapterOptimization.tex` §3.4.3–3.4.4, Eqs. (3.18), (3.25)–(3.34) (`linearproperty01`,
  `quadproperty01`, `trSubproblem`, `searchboundstr`) and Box 3.2 (`box:hessian`), lines 238–613,
  together with `chapterCalibratingEstuary.tex` §5.2 Eqs. (5.1)–(5.2) and `apendice.tex` §A.4
  (`algDFOLS`, lines 65–86) in `arXiv:2603.15580v1`.

## Formalization notes

* In `chapterOptimization.tex` Eq. (3.34) (`searchboundstr`, line 610), the upper box bound is
  printed with strict `<` despite lines 602 and 612 defining $\Gamma^k = \prod_i
  [\Delta_{\ell i}^k, \Delta_{u i}^k]$ as closed intervals; `boxTrustRegion` uses closed bounds,
  and `halfOpenBox_trustRegion_counterexample` shows that replacing the upper bound with `<`
  destroys compactness and global minimizer attainment.
-/

public section

namespace Papers.arxiv_2603_15580

open scoped Matrix InnerProductSpace

/-! ### Affine residual surrogate and Gauss–Newton quadratic model
(`chapterOptimization.tex` Box 3.2, §3.4.3–3.4.4, `apendice.tex` §A.4) -/

/-- Affine local residual surrogate `s ↦ FBar + JBar.toEuclideanLin s` on Euclidean `n`-space. -/
noncomputable def linearResidualModel {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  FBar + JBar.toEuclideanLin s

/-- Unapplied definitional equality for `linearResidualModel`. -/
theorem linearResidualModel_def {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) :
    linearResidualModel FBar JBar = fun s ↦ FBar + JBar.toEuclideanLin s := by rfl

/-- Evaluation of `linearResidualModel` at a parameter step `s`. -/
@[simp] theorem linearResidualModel_apply {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    linearResidualModel FBar JBar s = FBar + JBar.toEuclideanLin s := by rfl

/-- At the zero step, `linearResidualModel FBar JBar 0` equals the intercept `FBar`. -/
theorem linearResidualModel_zero {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) : linearResidualModel FBar JBar 0 = FBar := by simp

/-- Coordinate vector representation of `linearResidualModel FBar JBar s`. -/
theorem linearResidualModel_ofLp {m n : ℕ} (FBar : EuclideanSpace ℝ (Fin m))
    (JBar : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    (linearResidualModel FBar JBar s).ofLp = FBar.ofLp + JBar *ᵥ s.ofLp := by ext i; simp

/-- Quadratic Gauss–Newton misfit surrogate defined via `leastSquaresMisfit` of
`linearResidualModel`. -/
noncomputable def dfolsQuadModel {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  leastSquaresMisfit (linearResidualModel rk Jk) s

/-- Unapplied definitional equality for `dfolsQuadModel`. -/
theorem dfolsQuadModel_def {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) :
    dfolsQuadModel rk Jk = leastSquaresMisfit (linearResidualModel rk Jk) := by rfl

/-- Bridge expressing `dfolsQuadModel` via `leastSquaresMisfit` and `linearResidualModel`. -/
theorem dfolsQuadModel_eq_leastSquaresMisfit {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    dfolsQuadModel rk Jk s = leastSquaresMisfit (linearResidualModel rk Jk) s := by rfl

/-- Evaluation of `dfolsQuadModel` at step `s`. -/
@[simp] theorem dfolsQuadModel_apply {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    dfolsQuadModel rk Jk s = ‖rk + Jk.toEuclideanLin s‖ ^ 2 := by
  rw [dfolsQuadModel_eq_leastSquaresMisfit, leastSquaresMisfit_apply, linearResidualModel_apply]

/-- Constant term `f_k = r_k^T r_k` of the quadratic Gauss–Newton surrogate. -/
def dfolsQuadConst {m : ℕ} (rk : EuclideanSpace ℝ (Fin m)) : ℝ := rk.ofLp ⬝ᵥ rk.ofLp

/-- Unapplied definitional equality for `dfolsQuadConst`. -/
theorem dfolsQuadConst_def {m : ℕ} :
    dfolsQuadConst (m := m) = fun rk ↦ rk.ofLp ⬝ᵥ rk.ofLp := by rfl

/-- Evaluation of `dfolsQuadConst` at `rk`. -/
@[simp] theorem dfolsQuadConst_apply {m : ℕ} (rk : EuclideanSpace ℝ (Fin m)) :
    dfolsQuadConst rk = rk.ofLp ⬝ᵥ rk.ofLp := by rfl

/-- Gradient surrogate `g_k = 2 J_k^T r_k` of the quadratic Gauss–Newton model. -/
def dfolsQuadGrad {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ) :
    Fin n → ℝ := (2 : ℝ) • (Jkᵀ *ᵥ rk.ofLp)

/-- Unapplied definitional equality for `dfolsQuadGrad`. -/
theorem dfolsQuadGrad_def {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) : dfolsQuadGrad rk Jk = (2 : ℝ) • (Jkᵀ *ᵥ rk.ofLp) := by rfl

/-- Coordinate evaluation of `dfolsQuadGrad`. -/
@[simp] theorem dfolsQuadGrad_apply {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    dfolsQuadGrad rk Jk j = 2 * ∑ k : Fin m, Jk k j * rk.ofLp k := by
  simp [dfolsQuadGrad_def, Matrix.mulVec, dotProduct]

/-- Gauss–Newton Hessian surrogate `H_k = 2 J_k^T J_k` of the quadratic misfit model. -/
def dfolsQuadHess {m n : ℕ} (Jk : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • (Jkᵀ * Jk)

/-- Unapplied definitional equality for `dfolsQuadHess`. -/
theorem dfolsQuadHess_def {m n : ℕ} (Jk : Matrix (Fin m) (Fin n) ℝ) :
    dfolsQuadHess Jk = (2 : ℝ) • (Jkᵀ * Jk) := by rfl

/-- Entrywise evaluation of `dfolsQuadHess`. -/
@[simp] theorem dfolsQuadHess_apply {m n : ℕ} (Jk : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    dfolsQuadHess Jk i j = 2 * ∑ k : Fin m, Jk k i * Jk k j := by
  simp [dfolsQuadHess_def, Matrix.mul_apply]

/-- Second-order Taylor expansion `f_k + g_k^T s + (1/2) s^T H_k s` of `dfolsQuadModel`. -/
theorem dfolsQuadModel_eq_quad {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    dfolsQuadModel rk Jk s = dfolsQuadConst rk + dfolsQuadGrad rk Jk ⬝ᵥ s.ofLp +
      (1 / 2 : ℝ) * (s.ofLp ⬝ᵥ (dfolsQuadHess Jk *ᵥ s.ofLp)) := by
  have hnorm : ‖rk + Jk.toEuclideanLin s‖ ^ 2 =
      (rk.ofLp + Jk *ᵥ s.ofLp) ⬝ᵥ (rk.ofLp + Jk *ᵥ s.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; simp [sq]
  rw [dfolsQuadModel_apply, hnorm, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (Jk *ᵥ s.ofLp) rk.ofLp, dfolsQuadConst_apply, dfolsQuadGrad_def,
    dfolsQuadHess_def, smul_dotProduct, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec s.ofLp (Jkᵀ) (Jk *ᵥ s.ofLp),
    Matrix.vecMul_transpose, Matrix.dotProduct_mulVec rk.ofLp Jk s.ofLp,
    ← Matrix.mulVec_transpose]
  ring

/-- Bridge expressing `dfolsQuadModel` as `dfolsQuadConst rk` plus `Optimization.trQuadModel`. -/
theorem dfolsQuadModel_eq_add_trQuadModel {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    dfolsQuadModel rk Jk s = dfolsQuadConst rk +
      Optimization.trQuadModel (dfolsQuadHess Jk) (dfolsQuadGrad rk Jk) s.ofLp := by
  rw [dfolsQuadModel_eq_quad, Optimization.trQuadModel_def, add_assoc]

/-! ### Curvature, regularization, convexity, and BFGS properties -/

private lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  cases nonempty_fintype β
  have hHerm : (Aᵀ * A).IsHermitian := by ext i j; simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ v) i)

private lemma posDef_transpose_mul_self_iff_mulVec_injective {α β : Type*} [Fintype α]
    [Fintype β] (A : Matrix α β ℝ) : (Aᵀ * A).PosDef ↔ Function.Injective A.mulVec := by
  have hHerm : (Aᵀ * A).IsHermitian := (posSemidef_transpose_mul_self A).isHermitian
  refine ⟨fun hPD u v huv ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne
    have hpos := hPD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hzero : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj (by rw [h0, Matrix.mulVec_zero]))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hAv
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg ((A *ᵥ v) k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The Gauss–Newton Hessian `dfolsQuadHess Jk = 2 Jk^T Jk` is positive semidefinite. -/
theorem posSemidef_dfolsQuadHess {m n : ℕ} (Jk : Matrix (Fin m) (Fin n) ℝ) :
    (dfolsQuadHess Jk).PosSemidef := by
  rw [dfolsQuadHess_def]; exact (posSemidef_transpose_mul_self Jk).smul (by norm_num)

/-- `dfolsQuadHess Jk` is positive definite iff `Jk` has full column rank `n`. -/
theorem posDef_dfolsQuadHess_iff {m n : ℕ} (Jk : Matrix (Fin m) (Fin n) ℝ) :
    (dfolsQuadHess Jk).PosDef ↔ Jk.rank = n := by
  have hrank : Jk.rank = n ↔ Function.Injective Jk.mulVec := by
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective (B := Jk))
  rw [dfolsQuadHess_def, hrank, ← posDef_transpose_mul_self_iff_mulVec_injective]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by norm_num)⟩
  simpa [smul_smul] using h.smul (show (0 : ℝ) < 1 / 2 by norm_num)

/-- Levenberg–Marquardt / Tikhonov regularization `Jk^T Jk + λ I` is strictly positive definite
for every `λ > 0`, even when `Jk` is rank-deficient. -/
theorem posDef_regularizedGaussNewton {m n : ℕ} (Jk : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Jkᵀ * Jk + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [← PaperLib.Optimization.lmMatrix_def]
  exact PaperLib.Optimization.lmMatrix_posDef Jk hlam

/-- `dfolsQuadModel rk Jk` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_dfolsQuadModel {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) : Continuous (dfolsQuadModel rk Jk) := by
  have heq : dfolsQuadModel rk Jk = fun s ↦ ‖rk + Jk.toEuclideanLin s‖ ^ 2 := by
    ext s; exact dfolsQuadModel_apply rk Jk s
  rw [heq]
  exact (continuous_const.add Jk.toEuclideanLin.continuous_of_finiteDimensional).norm.pow 2

/-- `dfolsQuadModel rk Jk` is convex on the entire parameter step space. -/
theorem convexOn_dfolsQuadModel {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) : ConvexOn ℝ Set.univ (dfolsQuadModel rk Jk) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dfolsQuadModel_apply, smul_eq_mul]
  have haff : rk + Jk.toEuclideanLin (a • x + b • y) =
      a • (rk + Jk.toEuclideanLin x) + b • (rk + Jk.toEuclideanLin y) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, ← add_assoc]
    have hrk : rk = a • rk + b • rk := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hrk]
    abel
  rw [haff]
  set u := rk + Jk.toEuclideanLin x
  set v := rk + Jk.toEuclideanLin y
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hjensen : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
      a * b * (‖u‖ - ‖v‖) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u‖ - ‖v‖))]

/-- When `Jk` has full column rank `n`, `dfolsQuadModel rk Jk` is strictly convex on
`EuclideanSpace ℝ (Fin n)`. -/
theorem strictConvexOn_dfolsQuadModel {m n : ℕ} (rk : EuclideanSpace ℝ (Fin m))
    (Jk : Matrix (Fin m) (Fin n) ℝ) (hrank : Jk.rank = n) :
    StrictConvexOn ℝ Set.univ (dfolsQuadModel rk Jk) := by
  have hinj_mul : Function.Injective Jk.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
    exact hrank
  have hinj_lin : Function.Injective Jk.toEuclideanLin := fun x y hxy ↦ by
    have hmul : Jk *ᵥ x.ofLp = Jk *ᵥ y.ofLp := by
      ext i
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hxy
    have hof := hinj_mul hmul
    ext j
    exact congrFun hof j
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [dfolsQuadModel_apply, smul_eq_mul]
  have haff : rk + Jk.toEuclideanLin (a • x + b • y) =
      a • (rk + Jk.toEuclideanLin x) + b • (rk + Jk.toEuclideanLin y) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, ← add_assoc]
    have hrk : rk = a • rk + b • rk := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hrk]
    abel
  rw [haff]
  set u := rk + Jk.toEuclideanLin x
  set v := rk + Jk.toEuclideanLin y
  have huv : u ≠ v := fun h ↦ hxy (hinj_lin (add_left_cancel h))
  have hpos : 0 < a * b * ‖u - v‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)))
  have hsum : ‖a • u + b • v‖ ^ 2 =
      (a * ‖u‖) ^ 2 + 2 * (a * (b * Inner.inner ℝ u v)) + (b * ‖v‖) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
  have hdiff : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * Inner.inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hb' : b = 1 - a := by linarith
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [hsum, hdiff, hb']
    ring
  linarith

/-- Primal BFGS Hessian update properties: rank-two formula, secant equation `B_{k+1} s_k = y_k`,
symmetry, and hereditary positive definiteness under curvature positivity `y_k^T s_k > 0`. -/
theorem bfgs_hessian_box_properties {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s y : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    Optimization.bfgsUpdate B s y =
        B - (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) +
          (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y ∧
      Optimization.bfgsUpdate B s y *ᵥ s = y ∧
      (Optimization.bfgsUpdate B s y).IsSymm ∧
      (Optimization.bfgsUpdate B s y).PosDef := by
  have hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0 := by
    have hpos := hB.dotProduct_mulVec_pos hs
    rw [star_trivial] at hpos; exact hpos.ne'
  exact ⟨Optimization.bfgsUpdate_def B s y, Optimization.bfgsUpdate_mulVec hsBs hys.ne',
    Optimization.isSymm_bfgsUpdate hB.isHermitian.isSymm s y,
    Optimization.posDef_bfgsUpdate hB hs hys⟩

/-! ### Euclidean ball trust-region subproblems -/

/-- Euclidean ball trust region `{s | ‖s‖ ≤ Δ}` of radius `Δ`. -/
def ballTrustRegion {n : ℕ} (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {s : EuclideanSpace ℝ (Fin n) | ‖s‖ ≤ Δ}

/-- Unapplied definitional equality for `ballTrustRegion`. -/
theorem ballTrustRegion_def {n : ℕ} (Δ : ℝ) :
    ballTrustRegion (n := n) Δ = {s : EuclideanSpace ℝ (Fin n) | ‖s‖ ≤ Δ} := by rfl

/-- Membership in `ballTrustRegion Δ` holds iff `‖s‖ ≤ Δ`. -/
@[simp] theorem mem_ballTrustRegion_iff {n : ℕ} {Δ : ℝ} {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ ballTrustRegion Δ ↔ ‖s‖ ≤ Δ := by rfl

/-- `ballTrustRegion Δ` coincides with the closed metric ball centered at `0` of radius `Δ`. -/
theorem ballTrustRegion_eq_closedBall {n : ℕ} (Δ : ℝ) :
    ballTrustRegion (n := n) Δ = Metric.closedBall 0 Δ := by ext s; simp [dist_zero_right]

/-- `ballTrustRegion Δ` is nonempty whenever `0 ≤ Δ`. -/
theorem nonempty_ballTrustRegion {n : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (ballTrustRegion (n := n) Δ).Nonempty := ⟨0, by simp [hΔ]⟩

/-- `ballTrustRegion Δ` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_ballTrustRegion {n : ℕ} (Δ : ℝ) :
    IsCompact (ballTrustRegion (n := n) Δ) := by
  rw [ballTrustRegion_eq_closedBall]; exact isCompact_closedBall 0 Δ

/-- Global attainment of a constrained minimizer for `dfolsQuadModel rk Jk` over
`ballTrustRegion Δ` whenever `0 ≤ Δ`. -/
theorem exists_isConstrainedGlobalMinimizer_ballTrustRegion {m n : ℕ}
    (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ sBar : EuclideanSpace ℝ (Fin n),
      IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) (ballTrustRegion Δ) sBar :=
  exists_isConstrainedGlobalMinimizer_of_isCompact (isCompact_ballTrustRegion Δ)
    (nonempty_ballTrustRegion hΔ) (continuous_dfolsQuadModel rk Jk).continuousOn

/-- When `Jk` has full column rank `n` and `0 < Δ`, the ball trust-region subproblem for
`dfolsQuadModel rk Jk` admits a unique constrained global minimizer. -/
theorem existsUnique_isConstrainedGlobalMinimizer_ballTrustRegion {m n : ℕ}
    (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ)
    (hrank : Jk.rank = n) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃! sBar : EuclideanSpace ℝ (Fin n),
      IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) (ballTrustRegion Δ) sBar := by
  have hPD : (dfolsQuadHess Jk).PosDef := (posDef_dfolsQuadHess_iff Jk).mpr hrank
  obtain ⟨z, ⟨hz_norm, hz_min⟩, hz_uniq⟩ :=
    Optimization.existsUnique_isMinOn_trQuadModel hPD (dfolsQuadGrad rk Jk) hΔ
  refine ⟨WithLp.toLp 2 z, ?_, fun s hs ↦ ?_⟩
  · refine isConstrainedGlobalMinimizer_iff.mpr ⟨hz_norm, fun w hw ↦ ?_⟩
    rw [dfolsQuadModel_eq_add_trQuadModel, dfolsQuadModel_eq_add_trQuadModel]
    exact add_le_add_right (hz_min (show ‖WithLp.toLp 2 w.ofLp‖ ≤ Δ from hw)) (dfolsQuadConst rk)
  · dsimp only at hs; rw [isConstrainedGlobalMinimizer_iff] at hs
    have hs_eq : s.ofLp = z := hz_uniq s.ofLp ⟨hs.1, fun w hw ↦ by
      have hle := hs.2 (WithLp.toLp 2 w) hw
      rw [dfolsQuadModel_eq_add_trQuadModel, dfolsQuadModel_eq_add_trQuadModel] at hle
      exact le_of_add_le_add_left hle⟩
    ext i; exact congrFun hs_eq i

/-! ### Coordinatewise box trust-region subproblems and first-order criticality -/

/-- Coordinatewise closed box trust region `∏_i [Δl_i, Δu_i]` in `EuclideanSpace ℝ (Fin n)`
constructed via `Optimization.productSet`. -/
def boxTrustRegion {n : ℕ} (Δl Δu : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.productSet (fun i : Fin n ↦ Set.Icc (Δl i) (Δu i))

/-- Unapplied definitional equality for `boxTrustRegion`. -/
theorem boxTrustRegion_def {n : ℕ} (Δl Δu : Fin n → ℝ) :
    boxTrustRegion Δl Δu =
      Optimization.productSet (fun i : Fin n ↦ Set.Icc (Δl i) (Δu i)) := by rfl

/-- Membership in `boxTrustRegion Δl Δu` holds iff each coordinate lies in `[Δl i, Δu i]`. -/
@[simp] theorem mem_boxTrustRegion_iff {n : ℕ} {Δl Δu : Fin n → ℝ}
    {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ boxTrustRegion Δl Δu ↔ ∀ i : Fin n, Δl i ≤ s.ofLp i ∧ s.ofLp i ≤ Δu i := Iff.rfl

/-- `boxTrustRegion Δl Δu` is nonempty whenever `Δl i ≤ Δu i` for all `i`. -/
theorem nonempty_boxTrustRegion {n : ℕ} {Δl Δu : Fin n → ℝ} (hΔ : ∀ i : Fin n, Δl i ≤ Δu i) :
    (boxTrustRegion Δl Δu).Nonempty :=
  Optimization.nonempty_productSet_iff.mpr fun i ↦ ⟨Δl i, le_rfl, hΔ i⟩

/-- `boxTrustRegion Δl Δu` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_boxTrustRegion {n : ℕ} (Δl Δu : Fin n → ℝ) :
    IsClosed (boxTrustRegion Δl Δu) :=
  Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

/-- `boxTrustRegion Δl Δu` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_boxTrustRegion {n : ℕ} (Δl Δu : Fin n → ℝ) :
    Convex ℝ (boxTrustRegion Δl Δu) :=
  Optimization.convex_productSet fun i ↦ convex_Icc (Δl i) (Δu i)

/-- `boxTrustRegion Δl Δu` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_boxTrustRegion {n : ℕ} (Δl Δu : Fin n → ℝ) :
    IsCompact (boxTrustRegion Δl Δu) := by
  let R : ℝ := Real.sqrt (∑ i : Fin n, (max |Δl i| |Δu i|) ^ 2)
  have hsub : boxTrustRegion Δl Δu ⊆ Metric.closedBall 0 R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
    have hbd : |s.ofLp i| ≤ max |Δl i| |Δu i| :=
      abs_le.mpr ⟨by linarith [(hs i).1, neg_abs_le (Δl i), le_max_left |Δl i| |Δu i|],
        by linarith [(hs i).2, le_abs_self (Δu i), le_max_right |Δl i| |Δu i|]⟩
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  exact (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_boxTrustRegion Δl Δu) hsub

/-- Global attainment of a constrained minimizer for `dfolsQuadModel rk Jk` on `boxTrustRegion`
whenever `Δl i ≤ Δu i` for all `i : Fin n`. -/
theorem exists_isConstrainedGlobalMinimizer_boxTrustRegion {m n : ℕ}
    (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ)
    {Δl Δu : Fin n → ℝ} (hΔ : ∀ i : Fin n, Δl i ≤ Δu i) :
    ∃ sBar : EuclideanSpace ℝ (Fin n),
      IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) (boxTrustRegion Δl Δu) sBar :=
  exists_isConstrainedGlobalMinimizer_of_isCompact (isCompact_boxTrustRegion Δl Δu)
    (nonempty_boxTrustRegion hΔ) (continuous_dfolsQuadModel rk Jk).continuousOn

/-- Strict-bounds specialization (`Δl i < Δu i`) of global minimizer attainment on
`boxTrustRegion Δl Δu`. -/
theorem exists_isConstrainedGlobalMinimizer_boxTrustRegion_of_lt {m n : ℕ}
    (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ)
    {Δl Δu : Fin n → ℝ} (hΔ : ∀ i : Fin n, Δl i < Δu i) :
    ∃ sBar : EuclideanSpace ℝ (Fin n),
      IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) (boxTrustRegion Δl Δu) sBar :=
  exists_isConstrainedGlobalMinimizer_boxTrustRegion rk Jk fun i ↦ (hΔ i).le

/-- When `Jk` has full column rank `n` and `Δl i ≤ Δu i` for all `i : Fin n`, the box
trust-region subproblem for `dfolsQuadModel rk Jk` admits a unique constrained global minimizer. -/
theorem existsUnique_isConstrainedGlobalMinimizer_boxTrustRegion {m n : ℕ}
    (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ)
    (hrank : Jk.rank = n) {Δl Δu : Fin n → ℝ} (hΔ : ∀ i : Fin n, Δl i ≤ Δu i) :
    ∃! sBar : EuclideanSpace ℝ (Fin n),
      IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) (boxTrustRegion Δl Δu) sBar := by
  obtain ⟨sBar, hsBar⟩ := exists_isConstrainedGlobalMinimizer_boxTrustRegion rk Jk hΔ
  refine ⟨sBar, hsBar, fun s hs ↦ ?_⟩
  by_contra hne
  rw [isConstrainedGlobalMinimizer_iff] at hsBar hs
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • sBar
  have hmid_mem : mid ∈ boxTrustRegion Δl Δu := by
    rw [mem_boxTrustRegion_iff]
    intro i
    have hsi := (mem_boxTrustRegion_iff.mp hs.1) i
    have hsBari := (mem_boxTrustRegion_iff.mp hsBar.1) i
    simp only [mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> linarith
  have hstrict : dfolsQuadModel rk Jk mid <
      (1 / 2 : ℝ) * dfolsQuadModel rk Jk s + (1 / 2 : ℝ) * dfolsQuadModel rk Jk sBar := by
    have hsc := (strictConvexOn_dfolsQuadModel rk Jk hrank).2
      (Set.mem_univ s) (Set.mem_univ sBar) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simpa only [mid, smul_eq_mul] using hsc
  have hle1 : dfolsQuadModel rk Jk s ≤ dfolsQuadModel rk Jk mid := hs.2 mid hmid_mem
  have hle2 : dfolsQuadModel rk Jk sBar ≤ dfolsQuadModel rk Jk mid := hsBar.2 mid hmid_mem
  linarith

/-- First-order projected-gradient, variational-inequality, and normal-cone criticality
characterization for any constrained local minimizer `sBar` of `dfolsQuadModel rk Jk` over
`boxTrustRegion Δl Δu`. -/
theorem isConstrainedLocalMinimizer_boxTrustRegion_criticality {m n : ℕ}
    (rk : EuclideanSpace ℝ (Fin m)) (Jk : Matrix (Fin m) (Fin n) ℝ)
    {Δl Δu : Fin n → ℝ} {sBar : EuclideanSpace ℝ (Fin n)}
    (hs : IsConstrainedLocalMinimizer (dfolsQuadModel rk Jk) (boxTrustRegion Δl Δu) sBar) :
    let g : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (dfolsQuadGrad rk Jk + dfolsQuadHess Jk *ᵥ sBar.ofLp)
    Optimization.metricProj (boxTrustRegion Δl Δu) (sBar - g) = sBar ∧
      (∀ y ∈ boxTrustRegion Δl Δu, 0 ≤ ⟪g, y - sBar⟫_ℝ) ∧
      -g ∈ Optimization.normalCone (boxTrustRegion Δl Δu) sBar ∧
      Optimization.projectedGradient (boxTrustRegion Δl Δu) g sBar = 0 := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (dfolsQuadGrad rk Jk + dfolsQuadHess Jk *ᵥ sBar.ofLp)
  rcases isConstrainedLocalMinimizer_iff.mp hs with ⟨hs_mem, ε, hε, hmin⟩
  have hvi : ∀ y ∈ boxTrustRegion Δl Δu, 0 ≤ ⟪g, y - sBar⟫_ℝ := by
    intro y hy
    by_cases hy_eq : y = sBar
    · subst hy_eq; simp
    · by_contra hneg
      push Not at hneg
      set d : EuclideanSpace ℝ (Fin n) := y - sBar
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_eq)
      set q : ℝ := (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (dfolsQuadHess Jk *ᵥ d.ofLp))
      have hq_nonneg : 0 ≤ q := mul_nonneg (by norm_num)
        ((posSemidef_dfolsQuadHess Jk).dotProduct_mulVec_nonneg d.ofLp)
      set t₁ : ℝ := min 1 (ε / (2 * ‖d‖))
      set t₂ : ℝ := (-⟪g, d⟫_ℝ) / (2 * (q + 1))
      set t : ℝ := min t₁ t₂
      have ht₁_pos : 0 < t₁ := lt_min one_pos (div_pos hε (mul_pos two_pos hd_pos))
      have ht₂_pos : 0 < t₂ := div_pos (neg_pos.mpr hneg) (mul_pos two_pos (by linarith))
      have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
      have ht_le_one : t ≤ 1 := (min_le_left t₁ t₂).trans (min_le_left 1 _)
      have ht_le_eps : t ≤ ε / (2 * ‖d‖) := (min_le_left t₁ t₂).trans (min_le_right 1 _)
      have ht_le_t₂ : t ≤ t₂ := min_le_right t₁ t₂
      let w : EuclideanSpace ℝ (Fin n) := sBar + t • d
      have hw_box : w ∈ boxTrustRegion Δl Δu := by
        have hw_comb : w = (1 - t) • sBar + t • y := by
          simp only [w, d, sub_smul, one_smul, smul_sub]; abel
        rw [hw_comb]
        exact convex_boxTrustRegion Δl Δu hs_mem hy (sub_nonneg.mpr ht_le_one) ht_pos.le
          (sub_add_cancel 1 t)
      have hw_ball : w ∈ Metric.ball sBar ε := by
        rw [Metric.mem_ball, dist_eq_norm, show w - sBar = t • d by simp [w],
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hmul_le : t * ‖d‖ ≤ (ε / (2 * ‖d‖)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right ht_le_eps hd_pos.le
        have hhalf : (ε / (2 * ‖d‖)) * ‖d‖ = ε / 2 := by
          field_simp [hd_pos.ne']
        linarith
      have hquad_le : 0 ≤ dfolsQuadModel rk Jk w - dfolsQuadModel rk Jk sBar :=
        sub_nonneg.mpr (hmin w ⟨hw_ball, hw_box⟩)
      have hquad_eq : dfolsQuadModel rk Jk w - dfolsQuadModel rk Jk sBar =
          t * ⟪g, d⟫_ℝ + q * t ^ 2 := by
        rw [dfolsQuadModel_eq_add_trQuadModel, dfolsQuadModel_eq_add_trQuadModel,
          add_sub_add_left_eq_sub,
          Optimization.trQuadModel_sub_eq_of_isHermitian (posSemidef_dfolsQuadHess Jk).isHermitian]
        have hw_sub : w.ofLp - sBar.ofLp = t • d.ofLp := by
          ext i; simp [w]
        have hinner : ⟪g, d⟫_ℝ =
          (dfolsQuadHess Jk *ᵥ sBar.ofLp + dfolsQuadGrad rk Jk) ⬝ᵥ d.ofLp := by
          rw [PiLp.inner_apply, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [g, RCLike.inner_apply, conj_trivial, Pi.add_apply]
          ring
        rw [hw_sub, hinner, dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [q]; ring
      have hqt_le : q * t ≤ (-⟪g, d⟫_ℝ) / 2 := by
        have h1 : q * t ≤ (q + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        have h2 : (q + 1) * t ≤ (q + 1) * t₂ :=
          mul_le_mul_of_nonneg_left ht_le_t₂ (by linarith)
        have h3 : (q + 1) * t₂ = (-⟪g, d⟫_ℝ) / 2 := by
          dsimp only [t₂]; field_simp [(show (q + 1) ≠ 0 by linarith)]
        linarith
      have hneg_prod : t * ⟪g, d⟫_ℝ + q * t ^ 2 < 0 := by
        have hfac : t * ⟪g, d⟫_ℝ + q * t ^ 2 = t * (⟪g, d⟫_ℝ + q * t) := by ring
        rw [hfac]
        exact mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith
  have htfae := Optimization.criticality_tfae
    (isClosed_boxTrustRegion Δl Δu) (convex_boxTrustRegion Δl Δu) hs_mem g
  exact ⟨(htfae.out 1 2).mpr hvi, hvi, (htfae.out 3 2).mpr hvi, (htfae.out 4 2).mpr hvi⟩

/-- Counterexample witnessing that replacing the closed upper bound `s_i ≤ Δu_i` of
`boxTrustRegion` with the strict upper inequality `s_i < Δu_i` yields a strictly smaller
half-open box on which `dfolsQuadModel` need not attain a global minimum. -/
theorem halfOpenBox_trustRegion_counterexample :
    let Δl : Fin 1 → ℝ := ![0]
    let Δu : Fin 1 → ℝ := ![1]
    let halfOpen : Set (EuclideanSpace ℝ (Fin 1)) :=
      {s | ∀ i : Fin 1, Δl i ≤ s.ofLp i ∧ s.ofLp i < Δu i}
    let rk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    let Jk : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    (∀ i : Fin 1, Δl i < Δu i) ∧
      boxTrustRegion Δl Δu ≠ halfOpen ∧
      ¬ ∃ sBar, IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) halfOpen sBar := by
  refine ⟨fun i ↦ by fin_cases i; norm_num, ?_, ?_⟩
  · intro hEq
    have hmem : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
        boxTrustRegion ![0] ![1] := fun i ↦ by fin_cases i; simp
    rw [hEq] at hmem
    have hlt := (hmem 0).2
    norm_num at hlt
  · rintro ⟨sBar, hsBar⟩
    rw [isConstrainedGlobalMinimizer_iff] at hsBar
    rcases hsBar with ⟨hsMem, hsMin⟩
    have hs0 : 0 ≤ sBar.ofLp 0 := (hsMem 0).1
    have hs1 : sBar.ofLp 0 < 1 := (hsMem 0).2
    let mid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(sBar.ofLp 0 + 1) / 2]
    have hmid : mid ∈ {s : EuclideanSpace ℝ (Fin 1) |
        ∀ i : Fin 1, (![0] : Fin 1 → ℝ) i ≤ s.ofLp i ∧ s.ofLp i < (![1] : Fin 1 → ℝ) i} := by
      intro i; fin_cases i; constructor <;> simp [mid] <;> linarith
    have hle := hsMin mid hmid
    have hquad : ∀ s : EuclideanSpace ℝ (Fin 1),
        dfolsQuadModel (WithLp.toLp 2 ![-2]) (Matrix.of ![![1]]) s = (s.ofLp 0 - 2) ^ 2 := by
      intro s
      rw [dfolsQuadModel_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
      ring
    rw [hquad sBar, hquad mid] at hle
    have hmid_val : mid.ofLp 0 = (sBar.ofLp 0 + 1) / 2 := rfl
    rw [hmid_val] at hle
    nlinarith

/-! ### PEC two-parameter feasible box and non-degenerate uniqueness witness
(`chapterCalibratingEstuary.tex` §5.2 Eqs. (5.1)–(5.2)) -/

/-- Two-parameter calibration feasible box `[0, max 2.5 1.5] × [0, 1]` for the Paranaguá Estuarine
Complex (PEC) model (`chapterCalibratingEstuary.tex` §5.2 Eqs. (5.1)–(5.2)). -/
def pecTwoParamFeasibleBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxTrustRegion ![0, 0] ![max (2.5 : ℝ) 1.5, 1]

/-- Unapplied definitional equality for `pecTwoParamFeasibleBox`. -/
theorem pecTwoParamFeasibleBox_def :
    pecTwoParamFeasibleBox = boxTrustRegion ![0, 0] ![max (2.5 : ℝ) 1.5, 1] := by rfl

/-- Membership characterization for `pecTwoParamFeasibleBox`. -/
@[simp] theorem mem_pecTwoParamFeasibleBox_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ pecTwoParamFeasibleBox ↔
      (0 : ℝ) ≤ s.ofLp 0 ∧ s.ofLp 0 ≤ max (2.5 : ℝ) 1.5 ∧ (0 : ℝ) ≤ s.ofLp 1 ∧ s.ofLp 1 ≤ 1 := by
  rw [pecTwoParamFeasibleBox_def, mem_boxTrustRegion_iff, Fin.forall_fin_two]
  simp [and_assoc]

/-- The upper corner `(2.5, 1)` and all five PEC two-parameter benchmark pairs `(1.0, 0.05)`,
`(1.4, 0.05)`, `(1.4, 0.3)`, `(2.0, 0.05)`, and `(2.0, 0.3)` belong to `pecTwoParamFeasibleBox`. -/
theorem pecTwoParamFeasibleBox_cases_mem :
    (WithLp.toLp 2 ![(2.5 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ pecTwoParamFeasibleBox ∧
      (WithLp.toLp 2 ![(1.0 : ℝ), 0.05] : EuclideanSpace ℝ (Fin 2)) ∈ pecTwoParamFeasibleBox ∧
      (WithLp.toLp 2 ![(1.4 : ℝ), 0.05] : EuclideanSpace ℝ (Fin 2)) ∈ pecTwoParamFeasibleBox ∧
      (WithLp.toLp 2 ![(1.4 : ℝ), 0.3] : EuclideanSpace ℝ (Fin 2)) ∈ pecTwoParamFeasibleBox ∧
      (WithLp.toLp 2 ![(2.0 : ℝ), 0.05] : EuclideanSpace ℝ (Fin 2)) ∈ pecTwoParamFeasibleBox ∧
      (WithLp.toLp 2 ![(2.0 : ℝ), 0.3] : EuclideanSpace ℝ (Fin 2)) ∈ pecTwoParamFeasibleBox := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [mem_pecTwoParamFeasibleBox_iff]; norm_num)

/-- Concrete non-degenerate 2D witness (`rk ≠ 0`, `Jk.rank = 2`, `Δl < Δu`) instantiating unique
constrained global minimizer attainment on `boxTrustRegion`. -/
theorem boxTrustRegion_unique_minimizer_witness :
    let rk : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-1 : ℝ), -2, 0]
    let Jk : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let Δl : Fin 2 → ℝ := ![0, 0]
    let Δu : Fin 2 → ℝ := ![2.5, 1]
    rk ≠ 0 ∧ Jk.rank = 2 ∧ (∀ i : Fin 2, Δl i < Δu i) ∧
      ∃! sBar : EuclideanSpace ℝ (Fin 2),
        IsConstrainedGlobalMinimizer (dfolsQuadModel rk Jk) (boxTrustRegion Δl Δu) sBar := by
  intro rk Jk Δl Δu
  have hrk : rk ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    norm_num [rk] at h0
  have hrank : Jk.rank = 2 := by
    have hcard : Jk.rank = Fintype.card (Fin 2) :=
      (Matrix.rank_eq_card_iff_mulVec_injective (B := Jk)).mpr fun x y hxy ↦ by
        have h0 := congrFun hxy 0
        have h1 := congrFun hxy 1
        simp only [Jk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
          add_zero, zero_add] at h0 h1
        ext i; fin_cases i <;> assumption
    simpa only [Fintype.card_fin] using hcard
  have hΔ : ∀ i : Fin 2, Δl i < Δu i := fun i ↦ by fin_cases i <;> norm_num [Δl, Δu]
  exact ⟨hrk, hrank, hΔ,
    existsUnique_isConstrainedGlobalMinimizer_boxTrustRegion rk Jk hrank fun i ↦ (hΔ i).le⟩

end Papers.arxiv_2603_15580
