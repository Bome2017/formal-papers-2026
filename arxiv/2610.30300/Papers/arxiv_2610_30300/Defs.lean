module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.SubdifferentialFlow
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2610_30300.AppendixBackground

import PaperLib.Analysis.GradientFlow.EVIGeneration.Converse
import PaperLib.Optimization.NonlinearProgramming.PolyhedralUnion
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Problem Setup, Optimality Conditions, Minimal Selection Principle, and the Slow System

Formalization of the quadratic-programming problem setup, polyhedral subdifferential and KKT
optimality conditions, the minimal selection principle, Moreau's tangent/normal cone decomposition,
and trajectory uniqueness for the slow projected dynamical system from Section 1 and Section 2.1–2.3
of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms
for linear and convex quadratic programs via exactly solvable differential inclusions"*
(`arXiv:2610.30300`).

## Main declarations

- Matrix rows and feasible polyhedron: `rowVec`, `qpPolyhedron`, `isConvexPolyhedron_qpPolyhedron`,
  `isClosed_qpPolyhedron`, `convex_qpPolyhedron`.
- Objective, gradient, and potential: `quadFun`, `quadGrad`, `hasGradientAt_quadFun`,
  `hasFDerivAt_quadFun`, `isSymm_toEuclideanLin`, `isSymm_of_posSemidef`,
  `toEuclideanLin_eq_zero_iff_inner_eq_zero`, `qpPotential`, `inGamma0_qpPotential`.
- Cones, subdifferential, KKT optimality, and attainment: `equicorrelationSet`,
  `mem_normalCone_qpPolyhedron_iff`, `mem_bouligandTangentCone_qpPolyhedron_iff`,
  `subdifferential_qpPotential_eq_add_normalCone`, `mem_subdifferential_qpPotential_iff`,
  `IsQPOptimal`, `isQPOptimal_iff_zero_mem_subdifferential`, `isQPOptimal_iff_exists_isQPKKT`,
  `existsUnique_isQPOptimal_of_posDef`, `exists_isQPOptimal_iff_no_recession_ray`.
- Slow trajectory, Moreau projected dynamical system, and uniqueness: `slowSolution`,
  `slowDirection`, `slowNormal`, `moreau_decomp_qp`, `slowDirection_eq_zero_iff_isQPOptimal`,
  `thm_msp`, `eq_slowSolution_of_piece_subdiff`, `eq_slowSolution_of_Icc_subdiff`,
  `eq_slowSolution_of_Ici_subdiff`, `exists_inGamma0_subdifferential_strict_nonmonotone_extension`.

## Source correspondence

Read against `sections/{1_introduction,2_preliminaries}.tex`
(`arXiv:2610.30300`, Section 2 lines 1–120) and `sections/A_appendix_definitions.tex`:
- `\label{eq:intro_main_problem}`, `\label{subsec:char_di}`: `rowVec`,
  `qpPolyhedron`, `quadFun`, `quadGrad`, `qpPotential`, `inGamma0_qpPotential`.
- `\label{eq:subdiff_V}` and Section 2.1 optimality/attainment: `equicorrelationSet`,
  `mem_normalCone_qpPolyhedron_iff`, `mem_bouligandTangentCone_qpPolyhedron_iff`,
  `subdifferential_qpPotential_eq_add_normalCone`, `mem_subdifferential_qpPotential_iff`,
  `IsQPOptimal`, `isQPOptimal_iff_zero_mem_subdifferential`, `isQPOptimal_iff_exists_isQPKKT`,
  `isQPOptimal_iff_exists_multiplier`, `existsUnique_isQPOptimal_of_posDef`,
  `exists_isQPOptimal_iff_no_recession_ray`.
- `\label{eq:intro_di}`, `\label{eq:moreau_decomp}`: `slowSolution`, `slowDirection`,
  `slowNormal`, `moreau_decomp_cone_qp`, `moreau_decomp_qp`,
  `slowDirection_eq_zero_iff_isQPOptimal`, `thm_msp`, `eq_slowSolution_of_piece_subdiff`,
  `eq_slowSolution_of_Icc_subdiff`, `eq_slowSolution_of_Ici_subdiff`.
- `\label{def:mmm}`: `exists_inGamma0_subdifferential_strict_nonmonotone_extension`.

## Formalization Notes

Statement discrepancy noted against `sections/A_appendix_definitions.tex` (`arXiv:2610.30300`):
- In `\label{def:mmm}` (line 70), maximality of a monotone mapping `F` omits "monotone" on
  extensions; `exists_inGamma0_subdifferential_strict_nonmonotone_extension` shows `G _ = Set.univ`
  strictly extends the maximal monotone subdifferential of `(1 / 2) ‖x‖²` on `ℝ¹`.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators Matrix NNReal Pointwise RealInnerProductSpace Topology

section Polyhedron
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- The `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` in `EuclideanSpace ℝ (Fin n)`. -/
def rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)
theorem rowVec_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i = WithLp.toLp 2 (A i) := by rfl
@[simp, grind =] theorem ofLp_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec A i).ofLp = A i := by rfl
@[simp, grind =] theorem inner_rowVec_left (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪rowVec A i, x⟫_ℝ = (A *ᵥ x.ofLp) i := by
  rw [rowVec_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
@[simp, grind =] theorem inner_rowVec_right (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪x, rowVec A i⟫_ℝ = (A *ᵥ x.ofLp) i := by
  rw [real_inner_comm, inner_rowVec_left]
@[simp, grind =] theorem toEuclideanLin_apply_coord (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by rfl
theorem inner_transpose_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪Aᵀ.toEuclideanLin p, x⟫_ℝ = ⟪p, A.toEuclideanLin x⟫_ℝ := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hadj, LinearMap.adjoint_inner_left]

/-- Expansion of `Aᵀ.toEuclideanLin (WithLp.toLp 2 p)` as a linear combination of `rowVec A i`. -/
theorem transpose_toEuclideanLin_toLp (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) :
    Aᵀ.toEuclideanLin (WithLp.toLp 2 p) = ∑ i : Fin m, p i • rowVec A i := by
  apply WithLp.ofLp_injective 2; ext j; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The feasible polyhedron `C = {x ∈ ℝⁿ : A x ≤ b}` of the linear/quadratic program. -/
def qpPolyhedron (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i}
theorem qpPolyhedron_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    qpPolyhedron A b = {x | ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i} := by rfl
@[simp, grind =] theorem mem_qpPolyhedron_iff :
    x ∈ qpPolyhedron A b ↔ ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i := by rfl
theorem mem_qpPolyhedron_iff_inner :
    x ∈ qpPolyhedron A b ↔ ∀ i : Fin m, ⟪rowVec A i, x⟫_ℝ ≤ b i := by simp
theorem mem_qpPolyhedron_iff_isQPFeasible :
    x ∈ qpPolyhedron A b ↔ Optimization.IsQPFeasible A b x.ofLp := by
  rw [mem_qpPolyhedron_iff, Optimization.isQPFeasible_iff]

/-- `qpPolyhedron A b` is a closed convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_qpPolyhedron (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (qpPolyhedron A b) := by
  have heq : qpPolyhedron A b = {x | ∀ i : Fin m, ⟪rowVec A i, x⟫_ℝ ≤ b i} := by
    ext y; exact mem_qpPolyhedron_iff_inner
  rw [heq]; exact TauCeti.isConvexPolyhedron_halfspaceInter (rowVec A) b
theorem isClosed_qpPolyhedron (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (qpPolyhedron A b) :=
  (isClosed_and_convex_of_isConvexPolyhedron (isConvexPolyhedron_qpPolyhedron A b)).1
theorem convex_qpPolyhedron (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (qpPolyhedron A b) :=
  (isClosed_and_convex_of_isConvexPolyhedron (isConvexPolyhedron_qpPolyhedron A b)).2

end Polyhedron

section ObjectiveAndPotential
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x y d : EuclideanSpace ℝ (Fin n)}

/-- Quadratic objective `f(x) = (1 / 2) ⟪x, Q x⟫_ℝ + ⟪c, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
def quadFun (Q : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ
theorem quadFun_def (Q : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadFun Q c x = (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ := by rfl
@[simp] theorem quadFun_zero (Q : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    quadFun Q c 0 = 0 := by simp [quadFun_def]

/-- Identification of `quadFun Q c x` with `Optimization.qpObj Q c.ofLp x.ofLp`. -/
theorem quadFun_eq_qpObj (Q : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadFun Q c x = Optimization.qpObj Q c.ofLp x.ofLp := by
  rw [quadFun_def, Optimization.qpObj_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, toEuclideanLin_apply_coord,
    dotProduct_comm (Q *ᵥ x.ofLp) x.ofLp, dotProduct_comm x.ofLp c.ofLp, add_comm]

/-- Affine gradient map `∇f(x) = Q x + c` of `quadFun Q c` for symmetric `Q`. -/
def quadGrad (Q : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := Q.toEuclideanLin x + c
theorem quadGrad_def (Q : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadGrad Q c x = Q.toEuclideanLin x + c := by rfl
@[simp, grind =] theorem ofLp_quadGrad (Q : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : (quadGrad Q c x).ofLp = Q *ᵥ x.ofLp + c.ofLp := by rfl
theorem quadGrad_add (Q : Matrix (Fin n) (Fin n) ℝ) (c x d : EuclideanSpace ℝ (Fin n)) :
    quadGrad Q c (x + d) = quadGrad Q c x + Q.toEuclideanLin d := by
  rw [quadGrad_def, quadGrad_def, map_add]; abel
theorem quadGrad_add_smul (Q : Matrix (Fin n) (Fin n) ℝ) (c x d : EuclideanSpace ℝ (Fin n))
    (t : ℝ) : quadGrad Q c (x + t • d) = quadGrad Q c x + t • Q.toEuclideanLin d := by
  rw [quadGrad_add, map_smul]
theorem quadGrad_sub (Q : Matrix (Fin n) (Fin n) ℝ) (c x y : EuclideanSpace ℝ (Fin n)) :
    quadGrad Q c x - quadGrad Q c y = Q.toEuclideanLin (x - y) := by
  rw [quadGrad_def, quadGrad_def, map_sub]; abel
theorem isSymm_toEuclideanLin (hQ : Q.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Q.toEuclideanLin y⟫_ℝ = ⟪Q.toEuclideanLin x, y⟫_ℝ := by
  rw [← inner_transpose_toEuclideanLin Q x y, hQ.eq]

/-- Exact second-order Taylor expansion of `quadFun Q c` for symmetric `Q`. -/
theorem quadFun_add (hQ : Q.IsSymm) (c x d : EuclideanSpace ℝ (Fin n)) :
    quadFun Q c (x + d) =
      quadFun Q c x + ⟪quadGrad Q c x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by
  have h1 := isSymm_toEuclideanLin hQ x d
  have h2 : ⟪d, Q.toEuclideanLin x⟫_ℝ = ⟪Q.toEuclideanLin x, d⟫_ℝ := real_inner_comm _ _
  rw [quadFun_def, quadFun_def, quadGrad_def, map_add, inner_add_left, inner_add_right,
    inner_add_right, inner_add_right, inner_add_left, h1, h2]; ring

/-- Exact second-order expansion of `quadFun Q c (x + t • d)` along a ray for symmetric `Q`. -/
theorem quadFun_add_smul (hQ : Q.IsSymm) (c x d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    quadFun Q c (x + t • d) =
      quadFun Q c x + t * ⟪quadGrad Q c x, d⟫_ℝ + (t ^ 2 / 2) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by
  rw [quadFun_add hQ c x (t • d), map_smul, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

/-- Fréchet derivative of `quadFun Q c` at `x` for symmetric `Q`. -/
theorem hasFDerivAt_quadFun (hQ : Q.IsSymm) (c x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quadFun Q c)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (quadGrad Q c x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h ↦ quadFun Q c (x + h) - quadFun Q c x -
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (quadGrad Q c x) h) =
      fun h ↦ (1 / 2 : ℝ) * ⟪h, Q.toEuclideanLin h⟫_ℝ := by
    ext h; rw [quadFun_add hQ c x h, InnerProductSpace.toDual_apply_apply]; ring
  rw [hrem]; set L := Q.toEuclideanLin.toContinuousLinearMap
  have ho : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ 2) =o[𝓝 0] fun h ↦ h :=
    Asymptotics.isLittleO_iff.mpr fun ε hε ↦ by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hε] with h hh
      rw [mem_ball_zero_iff] at hh; rw [Real.norm_eq_abs, abs_sq, sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  refine (Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖L‖)
    (Eventually.of_forall fun h ↦ ?_)).trans_isLittleO ho
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_sq]
  have hle : |⟪h, Q.toEuclideanLin h⟫_ℝ| ≤ ‖L‖ * ‖h‖ ^ 2 :=
    (abs_real_inner_le_norm h (L h)).trans
      (by simpa [sq, mul_assoc, mul_left_comm] using
        mul_le_mul_of_nonneg_left (L.le_opNorm h) (norm_nonneg h))
  linarith

/-- Euclidean gradient of `quadFun Q c` at `x` equals `quadGrad Q c x` when `Q` is symmetric. -/
theorem hasGradientAt_quadFun (hQ : Q.IsSymm) (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadFun Q c) (quadGrad Q c x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadFun hQ c x)

theorem isSymm_of_posSemidef (hQ : Q.PosSemidef) : Q.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hQ.1
theorem isSymm_toEuclideanLin_of_posSemidef (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Q.toEuclideanLin y⟫_ℝ = ⟪Q.toEuclideanLin x, y⟫_ℝ :=
  isSymm_toEuclideanLin (isSymm_of_posSemidef hQ) x y
theorem inner_toEuclideanLin_nonneg (hQ : Q.PosSemidef) (d : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪d, Q.toEuclideanLin d⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_apply_coord,
    dotProduct_comm]
  exact hQ.dotProduct_mulVec_nonneg d.ofLp

/-- For positive semidefinite `Q`, `Q d = 0` holds if and only if `⟪d, Q d⟫_ℝ = 0`. -/
theorem toEuclideanLin_eq_zero_iff_inner_eq_zero (hQ : Q.PosSemidef)
    (d : EuclideanSpace ℝ (Fin n)) :
    Q.toEuclideanLin d = 0 ↔ ⟪d, Q.toEuclideanLin d⟫_ℝ = 0 := by
  refine ⟨fun h ↦ by simp [h], fun hzero ↦ ?_⟩
  set w := Q.toEuclideanLin d; by_contra hw
  have hwn : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  set a : ℝ := ⟪w, Q.toEuclideanLin w⟫_ℝ
  have ha : 0 ≤ a := inner_toEuclideanLin_nonneg hQ w
  let t : ℝ := -‖w‖ ^ 2 / (a + 1)
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hwn) (by linarith)
  have hnonneg := inner_toEuclideanLin_nonneg hQ (d + t • w)
  have hdw : ⟪w, Q.toEuclideanLin d⟫_ℝ = ‖w‖ ^ 2 := by dsimp [w]; rw [real_inner_self_eq_norm_sq]
  have hwd : ⟪d, Q.toEuclideanLin w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [isSymm_toEuclideanLin_of_posSemidef hQ d w, real_inner_comm, hdw]
  have hexp : ⟪d + t • w, Q.toEuclideanLin (d + t • w)⟫_ℝ = 2 * t * ‖w‖ ^ 2 + t ^ 2 * a := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hzero]
    simp only [conj_trivial, hdw, hwd, a]; ring
  have hta : t * a = -t - ‖w‖ ^ 2 := by
    have h1 : t * (a + 1) = -‖w‖ ^ 2 := div_mul_cancel₀ (-‖w‖ ^ 2) (by linarith)
    linarith
  rw [hexp, show t ^ 2 * a = t * (t * a) by ring, hta] at hnonneg; nlinarith [sq_nonneg t]

theorem convexOn_quadFun_of_posSemidef (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (quadFun Q c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcombo := Optimization.qpObj_combo_eq (isSymm_of_posSemidef hQ) c.ofLp x.ofLp y.ofLp hab
  have hprod := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ha) hb)
    (hQ.dotProduct_mulVec_nonneg (x.ofLp - y.ofLp))
  simp only [star_trivial] at hprod
  simp only [quadFun_eq_qpObj, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul]; linarith

/-- Extended-real objective `V(x) = f(x) + χ_C(x)` of the convex quadratic program. -/
def qpPotential (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (quadFun Q c x : EReal) + Optimization.erealIndicator (qpPolyhedron A b) x
theorem qpPotential_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    qpPotential Q A b c x =
      (quadFun Q c x : EReal) + Optimization.erealIndicator (qpPolyhedron A b) x := by rfl
@[simp, grind =] theorem qpPotential_of_mem (c : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ qpPolyhedron A b) : qpPotential Q A b c x = (quadFun Q c x : EReal) := by
  simp [qpPotential_def, hx]
@[simp, grind =] theorem qpPotential_of_notMem (c : EuclideanSpace ℝ (Fin n))
    (hx : x ∉ qpPolyhedron A b) : qpPotential Q A b c x = ⊤ := by simp [qpPotential_def, hx]
@[simp] theorem qpPotential_ne_bot (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    qpPotential Q A b c x ≠ ⊥ := by by_cases hx : x ∈ qpPolyhedron A b <;> simp [hx]
@[simp, grind =] theorem qpPotential_ne_top_iff :
    qpPotential Q A b c x ≠ ⊤ ↔ x ∈ qpPolyhedron A b := by
  by_cases hx : x ∈ qpPolyhedron A b <;> simp [hx]
@[simp] theorem effDom_qpPotential (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    effDom (qpPotential Q A b c) = qpPolyhedron A b := by
  ext y; rw [mem_effDom_iff_ne_top, qpPotential_ne_top_iff]

private lemma inGamma0_coe_quadFun (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.InGamma0 (fun z ↦ (quadFun Q c z : EReal)) := by
  have hconv := convexOn_quadFun_of_posSemidef hQ c
  exact VariationalAnalysis.inGamma0_iff.mpr ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (EReal.continuous_coe_iff.mpr hconv.locallyLipschitz.continuous).lowerSemicontinuous,
    by simpa using TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv⟩

private lemma ri_inter_qp_nonempty (c : EuclideanSpace ℝ (Fin n))
    (hfeas : (qpPolyhedron A b).Nonempty) :
    (intrinsicInterior ℝ (effDom (fun z ↦ (quadFun Q c z : EReal))) ∩
      intrinsicInterior ℝ (effDom (Optimization.erealIndicator (qpPolyhedron A b)))).Nonempty := by
  obtain ⟨u, hu⟩ := Set.Nonempty.intrinsicInterior (convex_qpPolyhedron A b) hfeas
  have hd₁ : effDom (fun z ↦ (quadFun Q c z : EReal)) = Set.univ := by ext z; simp
  have hd₂ : effDom (Optimization.erealIndicator (qpPolyhedron A b)) = qpPolyhedron A b := by
    ext z; by_cases hz : z ∈ qpPolyhedron A b <;> simp [hz]
  rw [hd₁, hd₂, TauCeti.intrinsicInterior_univ]; exact ⟨u, trivial, hu⟩

/-- When `Q` is positive semidefinite and `qpPolyhedron A b` is nonempty, `qpPotential Q A b c`
belongs to `Γ₀(ℝⁿ)`. -/
theorem inGamma0_qpPotential (c : EuclideanSpace ℝ (Fin n)) (hQ : Q.PosSemidef)
    (hfeas : (qpPolyhedron A b).Nonempty) :
    VariationalAnalysis.InGamma0 (qpPotential Q A b c) :=
  inGamma0_add_of_ri_inter_nonempty (inGamma0_coe_quadFun hQ c)
    (inGamma0_erealIndicator_iff.mpr ⟨hfeas, isClosed_qpPolyhedron A b, convex_qpPolyhedron A b⟩)
    (ri_inter_qp_nonempty c hfeas)

end ObjectiveAndPotential

section SubdifferentialAndOptimality
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x s d g xSol : EuclideanSpace ℝ (Fin n)}

/-- The equicorrelation set `E(x) = {i ∈ [m] : [A x]_i = b_i}` of constraints active at `x`. -/
def equicorrelationSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ (A *ᵥ x.ofLp) i = b i)
theorem equicorrelationSet_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    equicorrelationSet A b x = Finset.univ.filter (fun i ↦ (A *ᵥ x.ofLp) i = b i) := by rfl
@[simp, grind =] theorem mem_equicorrelationSet_iff {i : Fin m} :
    i ∈ equicorrelationSet A b x ↔ (A *ᵥ x.ofLp) i = b i := by simp [equicorrelationSet_def]
theorem lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet (hx : x ∈ qpPolyhedron A b)
    {i : Fin m} (hi : i ∉ equicorrelationSet A b x) : (A *ᵥ x.ofLp) i < b i :=
  lt_of_le_of_ne (hx i) (by simpa using hi)

/-- Explicit generator representation of `Optimization.normalCone (qpPolyhedron A b) x`
at `x ∈ C`. -/
theorem mem_normalCone_qpPolyhedron_iff (hx : x ∈ qpPolyhedron A b) :
    s ∈ Optimization.normalCone (qpPolyhedron A b) x ↔
      ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i ∉ equicorrelationSet A b x, p i = 0) ∧
        s = Aᵀ.toEuclideanLin (WithLp.toLp 2 p) := by
  rw [mem_normalCone_iff_of_mem hx]
  refine ⟨fun hs ↦ ?_, fun ⟨p, hp0, hpsupp, hs⟩ y hy ↦ ?_⟩
  · obtain ⟨p, hp0, hplt, hsum⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero (rowVec A) b
      (mem_qpPolyhedron_iff_inner.mp hx) (fun y hy ↦ hs y (mem_qpPolyhedron_iff_inner.mpr hy))
    exact ⟨p, hp0, fun i hi ↦ hplt i
      (by simpa using lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx hi),
      hsum.trans (transpose_toEuclideanLin_toLp A p).symm⟩
  · rw [hs, inner_transpose_toEuclideanLin]
    change ∑ i : Fin m, (A *ᵥ (y - x).ofLp) i * p i ≤ 0
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : i ∈ equicorrelationSet A b x
    · have hsub : (A *ᵥ (y - x).ofLp) i ≤ 0 := by
        rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, mem_equicorrelationSet_iff.mp hi]
        linarith [hy i]
      exact mul_nonpos_of_nonpos_of_nonneg hsub (hp0 i)
    · simp [hpsupp i hi]

/-- Explicit linear-inequality description of `Optimization.bouligandTangentCone` on `C`. -/
theorem mem_bouligandTangentCone_qpPolyhedron_iff (hx : x ∈ qpPolyhedron A b) :
    d ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) x ↔
      ∀ i ∈ equicorrelationSet A b x, (A *ᵥ d.ofLp) i ≤ 0 := by
  classical
  rw [mem_bouligandTangentCone_iff_forall_normalCone (convex_qpPolyhedron A b) hx]
  refine ⟨fun hd i hi ↦ ?_, fun hd s hs ↦ ?_⟩
  · let p : Fin m → ℝ := Pi.single i 1
    have hs : Aᵀ.toEuclideanLin (WithLp.toLp 2 p) ∈ Optimization.normalCone (qpPolyhedron A b) x :=
      (mem_normalCone_qpPolyhedron_iff hx).mpr
        ⟨p, fun j ↦ by simp only [p, Pi.single_apply]; split_ifs <;> positivity,
          fun j hj ↦ Pi.single_eq_of_ne (fun hji : j = i ↦ hj (hji ▸ hi)) 1, rfl⟩
    have hle := hd _ hs
    rw [transpose_toEuclideanLin_toLp, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [p, Pi.single_eq_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)] at hle
    simpa [p] using hle
  · obtain ⟨p, hp0, hpsupp, rfl⟩ := (mem_normalCone_qpPolyhedron_iff hx).mp hs
    rw [transpose_toEuclideanLin_toLp, sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, inner_rowVec_left]
    by_cases hi : i ∈ equicorrelationSet A b x
    · exact mul_nonpos_of_nonneg_of_nonpos (hp0 i) (hd i hi)
    · simp [hpsupp i hi]

/-- Subdifferential sum formula `∂V(x) = {∇f(x)} + N_C(x)` at `x ∈ C` for SPSD `Q`. -/
theorem subdifferential_qpPotential_eq_add_normalCone (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (hx : x ∈ qpPolyhedron A b) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) x =
      {quadGrad Q c x} + Optimization.normalCone (qpPolyhedron A b) x := by
  have hgrad := hasGradientAt_quadFun (isSymm_of_posSemidef hQ) c x
  have hsub₁ : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (quadFun Q c z : EReal)) x = {quadGrad Q c x} := by
    rw [subdifferential_coe_eq_singleton_gradient (convexOn_quadFun_of_posSemidef hQ c)
      hgrad.differentiableAt, hgrad.gradient]
  change TauCeti.subdifferential (innerₗ _)
      ((fun z ↦ (quadFun Q c z : EReal)) + Optimization.erealIndicator (qpPolyhedron A b)) x = _
  rw [subdifferential_add_eq_of_ri_inter_nonempty (inGamma0_coe_quadFun hQ c)
      (inGamma0_erealIndicator_iff.mpr
        ⟨⟨x, hx⟩, isClosed_qpPolyhedron A b, convex_qpPolyhedron A b⟩)
      (ri_inter_qp_nonempty c ⟨x, hx⟩) ⟨by simp, by simp [hx]⟩,
    hsub₁, subdifferential_erealIndicator_eq_normalCone]

/-- Explicit multiplier representation `∂V(x) = {∇f(x) + Aᵀ p : p ≥ 0, p_{E(x)ᶜ} = 0}` for SPSD `Q`
at `x ∈ qpPolyhedron A b`. -/
theorem mem_subdifferential_qpPotential_iff (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) x ↔
      ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i ∉ equicorrelationSet A b x, p i = 0) ∧
        g = quadGrad Q c x + Aᵀ.toEuclideanLin (WithLp.toLp 2 p) := by
  rw [subdifferential_qpPotential_eq_add_normalCone hQ c hx, Set.singleton_add, Set.mem_image]
  refine ⟨fun ⟨s, hs, hgs⟩ ↦ ?_, fun ⟨p, hp0, hpsupp, hg⟩ ↦ ?_⟩
  · obtain ⟨p, hp0, hpsupp, rfl⟩ := (mem_normalCone_qpPolyhedron_iff hx).mp hs
    exact ⟨p, hp0, hpsupp, hgs.symm⟩
  · exact ⟨_, (mem_normalCone_qpPolyhedron_iff hx).mpr ⟨p, hp0, hpsupp, rfl⟩, hg.symm⟩

theorem subdifferential_qpPotential_nonempty (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ qpPolyhedron A b) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (qpPotential Q A b c) x).Nonempty :=
  ⟨quadGrad Q c x, (mem_subdifferential_qpPotential_iff hQ hx).mpr
    ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp⟩⟩

/-- Primal optimality of `xSol` for `min_{x ∈ ℝⁿ} {f(x) : A x ≤ b}`. -/
def IsQPOptimal (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c xSol : EuclideanSpace ℝ (Fin n)) : Prop :=
  xSol ∈ qpPolyhedron A b ∧ ∀ y ∈ qpPolyhedron A b, quadFun Q c xSol ≤ quadFun Q c y
theorem isQPOptimal_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c xSol : EuclideanSpace ℝ (Fin n)) :
    IsQPOptimal Q A b c xSol =
      (xSol ∈ qpPolyhedron A b ∧ ∀ y ∈ qpPolyhedron A b, quadFun Q c xSol ≤ quadFun Q c y) := by
  rfl
@[simp, grind =] theorem isQPOptimal_iff :
    IsQPOptimal Q A b c xSol ↔
      xSol ∈ qpPolyhedron A b ∧ ∀ y ∈ qpPolyhedron A b, quadFun Q c xSol ≤ quadFun Q c y := by
  rfl

/-- Equivalence between `IsQPOptimal` and `Optimization.IsQPPrimalOpt` on coordinates. -/
theorem isQPOptimal_iff_isQPPrimalOpt :
    IsQPOptimal Q A b c xSol ↔ Optimization.IsQPPrimalOpt Q c.ofLp A b xSol.ofLp := by
  rw [isQPOptimal_iff, Optimization.isQPPrimalOpt_iff, mem_qpPolyhedron_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [quadFun_eq_qpObj] using h (WithLp.toLp 2 q) (mem_qpPolyhedron_iff_isQPFeasible.mpr hq)
  · simpa [quadFun_eq_qpObj] using h y.ofLp (mem_qpPolyhedron_iff_isQPFeasible.mp hy)

theorem isQPOptimal_iff_forall_qpPotential_le :
    IsQPOptimal Q A b c xSol ↔
      xSol ∈ qpPolyhedron A b ∧ ∀ y : EuclideanSpace ℝ (Fin n),
        qpPotential Q A b c xSol ≤ qpPotential Q A b c y := by
  rw [isQPOptimal_iff]
  refine and_congr_right fun hx ↦ ⟨fun h y ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hy : y ∈ qpPolyhedron A b <;> simp [hx, hy, h y]
  · exact EReal.coe_le_coe_iff.mp (by simpa [hx, hy] using h y)

theorem forall_qpPotential_le_iff_isQPOptimal (hfeas : (qpPolyhedron A b).Nonempty) :
    (∀ y : EuclideanSpace ℝ (Fin n), qpPotential Q A b c xSol ≤ qpPotential Q A b c y) ↔
      IsQPOptimal Q A b c xSol := by
  rw [isQPOptimal_iff_forall_qpPotential_le]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  obtain ⟨y₀, hy₀⟩ := hfeas; by_contra hx
  have hle := h y₀; rw [qpPotential_of_notMem c hx, qpPotential_of_mem c hy₀] at hle
  exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- Fermat optimality condition `0 ∈ ∂V(xSol)` for SPSD `Q`. -/
theorem isQPOptimal_iff_zero_mem_subdifferential (hQ : Q.PosSemidef) :
    IsQPOptimal Q A b c xSol ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) xSol := by
  by_cases hfeas : (qpPolyhedron A b).Nonempty
  · rw [← forall_qpPotential_le_iff_isQPOptimal hfeas,
      TauCeti.zero_mem_subdifferential_iff_forall_le _
        (MonotoneOperator.isProper_of_inGamma0 (inGamma0_qpPotential c hQ hfeas))]
  · rw [Set.not_nonempty_iff_eq_empty] at hfeas
    have hnot : xSol ∉ qpPolyhedron A b := by simp [hfeas]
    exact ⟨fun h ↦ absurd h.1 hnot, fun h ↦
      absurd (qpPotential_ne_top_iff.mp (TauCeti.ne_top_of_mem_subdifferential _ h)) hnot⟩

/-- Equivalence between primal optimality and `Optimization.IsQPKKT` for SPSD `Q`. -/
theorem isQPOptimal_iff_exists_isQPKKT (hQ : Q.PosSemidef) :
    IsQPOptimal Q A b c xSol ↔
      ∃ pSol : Fin m → ℝ, Optimization.IsQPKKT Q c.ofLp A b xSol.ofLp pSol := by
  rw [isQPOptimal_iff_isQPPrimalOpt, Optimization.isQPPrimalOpt_iff_exists_isQPKKT hQ]

/-- Active-set KKT characterization of primal optimality for SPSD `Q`. -/
theorem isQPOptimal_iff_exists_multiplier (hQ : Q.PosSemidef) :
    IsQPOptimal Q A b c xSol ↔
      xSol ∈ qpPolyhedron A b ∧
        ∃ pSol : Fin m → ℝ, (∀ i, 0 ≤ pSol i) ∧
          (∀ i ∉ equicorrelationSet A b xSol, pSol i = 0) ∧
          quadGrad Q c xSol + Aᵀ.toEuclideanLin (WithLp.toLp 2 pSol) = 0 := by
  rw [isQPOptimal_iff_zero_mem_subdifferential hQ]
  by_cases hx : xSol ∈ qpPolyhedron A b
  · rw [mem_subdifferential_qpPotential_iff hQ hx]
    simp [hx, eq_comm (a := (0 : EuclideanSpace ℝ (Fin n)))]
  · exact ⟨fun h ↦ False.elim (hx (qpPotential_ne_top_iff.mp
      (TauCeti.ne_top_of_mem_subdifferential _ h))), fun h ↦ False.elim (hx h.1)⟩

/-- Unique optimal solution when `Q` is positive definite and `qpPolyhedron A b` is nonempty. -/
theorem existsUnique_isQPOptimal_of_posDef (hQ : Q.PosDef) (c : EuclideanSpace ℝ (Fin n))
    (hfeas : (qpPolyhedron A b).Nonempty) :
    ∃! xSol : EuclideanSpace ℝ (Fin n), IsQPOptimal Q A b c xSol := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨pSol, hpSol, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef hQ c.ofLp A b
    ⟨x₀.ofLp, mem_qpPolyhedron_iff_isQPFeasible.mp hx₀⟩
  exact ⟨WithLp.toLp 2 pSol, isQPOptimal_iff_isQPPrimalOpt.mpr hpSol, fun y hy ↦
    WithLp.ofLp_injective 2 (huniq y.ofLp (isQPOptimal_iff_isQPPrimalOpt.mp hy))⟩

/-- Frank–Wolfe attainment equivalence on a nonempty feasible polyhedron `qpPolyhedron A b`. -/
theorem exists_isQPOptimal_iff_bddBelow (hfeas : (qpPolyhedron A b).Nonempty) :
    (∃ xSol, IsQPOptimal Q A b c xSol) ↔ BddBelow (quadFun Q c '' qpPolyhedron A b) := by
  refine ⟨fun ⟨xSol, hxSol⟩ ↦ ⟨quadFun Q c xSol, ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hxSol.2 y hy
  · obtain ⟨x₀, hx₀⟩ := hfeas
    have hbdd_qp : BddBelow (Optimization.qpObj Q c.ofLp '' Optimization.qpFeasibleSet A b) := by
      refine ⟨M, ?_⟩; rintro _ ⟨q, hq, rfl⟩
      simpa [quadFun_eq_qpObj] using hM
        ⟨WithLp.toLp 2 q, mem_qpPolyhedron_iff_isQPFeasible.mpr hq, rfl⟩
    obtain ⟨pSol, hpSol⟩ := Optimization.exists_isQPPrimalOpt_of_bddBelow Q c.ofLp A b
      ⟨x₀.ofLp, mem_qpPolyhedron_iff_isQPFeasible.mp hx₀⟩ hbdd_qp
    exact ⟨WithLp.toLp 2 pSol, isQPOptimal_iff_isQPPrimalOpt.mpr hpSol⟩

/-- Frank–Wolfe / Eaves recession-ray characterization of attainment for SPSD `Q` on a nonempty
feasible polyhedron: an optimal solution exists if and only if there is no recession direction `d`
satisfying `A d ≤ 0`, `Q d = 0`, and `⟪c, d⟫_ℝ < 0`. -/
theorem exists_isQPOptimal_iff_no_recession_ray (hQ : Q.PosSemidef)
    (hfeas : (qpPolyhedron A b).Nonempty) :
    (∃ xSol, IsQPOptimal Q A b c xSol) ↔
      ¬ ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin m, (A *ᵥ d.ofLp) i ≤ 0) ∧ Q.toEuclideanLin d = 0 ∧ ⟪c, d⟫_ℝ < 0 := by
  rw [exists_isQPOptimal_iff_bddBelow hfeas]
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    ((1 / 2 : ℝ) • innerₗ (EuclideanSpace ℝ (Fin n))).compl₂ Q.toEuclideanLin
  let ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (innerₗ (EuclideanSpace ℝ (Fin n))).flip c
  have hfun : quadFun Q c = fun z ↦ B z z + ℓ z + 0 := by
    ext z; simp [B, ℓ, quadFun_def, innerₗ_apply_apply]
  rw [hfun, Optimization.bddBelow_quad_iff_forall_ray_of_isConvexPolyhedron
    (isConvexPolyhedron_qpPolyhedron A b) B ℓ 0]
  refine ⟨fun hray ⟨d, hAd, hQd, hcd⟩ ↦ ?_, fun hno x hx d hray_feas ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hfeas
    have hray_feas : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ qpPolyhedron A b := fun t ht i ↦ by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hx₀ i, mul_nonpos_of_nonneg_of_nonpos ht (hAd i)]
    obtain ⟨M, hM⟩ := hray x₀ hx₀ d hray_feas
    have hQx₀d : ⟪Q.toEuclideanLin x₀, d⟫_ℝ = 0 := by
      rw [← isSymm_toEuclideanLin_of_posSemidef hQ x₀ d, hQd, inner_zero_right]
    set t₁ : ℝ := max 1 ((quadFun Q c x₀ - M + 1) / (-⟪c, d⟫_ℝ))
    have hle : M ≤ B (x₀ + t₁ • d) (x₀ + t₁ • d) + ℓ (x₀ + t₁ • d) + 0 :=
      hM ⟨t₁, le_trans zero_le_one (le_max_left _ _), rfl⟩
    rw [← congrFun hfun (x₀ + t₁ • d), quadFun_add_smul (isSymm_of_posSemidef hQ) c x₀ d t₁,
      quadGrad_def, inner_add_left, hQx₀d, hQd, inner_zero_right] at hle
    have hmul : quadFun Q c x₀ - M + 1 ≤ t₁ * (-⟪c, d⟫_ℝ) := by
      have hm := mul_le_mul_of_nonneg_right
        (le_max_right 1 ((quadFun Q c x₀ - M + 1) / (-⟪c, d⟫_ℝ))) (neg_pos.mpr hcd).le
      rwa [div_mul_cancel₀ _ (neg_pos.mpr hcd).ne'] at hm
    linarith
  · rw [Optimization.bddBelow_quad_ray_iff]
    have hBd : B d d = (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by simp [B, innerₗ_apply_apply]
    rcases (inner_toEuclideanLin_nonneg hQ d).eq_or_lt with hzero | hpos
    · right
      have hQd : Q.toEuclideanLin d = 0 :=
        (toEuclideanLin_eq_zero_iff_inner_eq_zero hQ d).mpr hzero.symm
      have hAd : ∀ i : Fin m, (A *ᵥ d.ofLp) i ≤ 0 := fun i ↦ by
        by_contra hgt; push Not at hgt
        set t : ℝ := (b i - (A *ᵥ x.ofLp) i + 1) / (A *ᵥ d.ofLp) i
        have hfeas_t := hray_feas t (div_nonneg (by linarith [hx i]) hgt.le) i
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hgt.ne'] at hfeas_t
        linarith
      have hcd : 0 ≤ ⟪c, d⟫_ℝ := not_lt.mp fun hlt ↦ hno ⟨d, hAd, hQd, hlt⟩
      have hcross : B x d + B d x + ℓ d = ⟪c, d⟫_ℝ := by
        simp only [B, ℓ, LinearMap.compl₂_apply, LinearMap.smul_apply, innerₗ_apply_apply,
          LinearMap.flip_apply, smul_eq_mul, isSymm_toEuclideanLin_of_posSemidef hQ d x, hQd,
          inner_zero_left, inner_zero_right, real_inner_comm d c]; ring
      exact ⟨by simp [hBd, ← hzero], by linarith⟩
    · left; rw [hBd]; linarith

end SubdifferentialAndOptimality

section SlowSystem
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x x₀ : EuclideanSpace ℝ (Fin n)}

/-- Global solution `x(τ)` of `-x'(τ) ∈ ∂V(x(τ))` starting at `x₀`, via `TauCeti.eviFlow`. -/
def slowSolution (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.eviFlow 0 (qpPotential Q A b c) τ.toNNReal x₀
theorem slowSolution_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    slowSolution Q A b c x₀ τ = TauCeti.eviFlow 0 (qpPotential Q A b c) τ.toNNReal x₀ := by rfl
@[simp] theorem slowSolution_zero (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) :
    slowSolution Q A b c x₀ 0 = x₀ := by simp [slowSolution_def]

/-- Projected steepest-descent direction `d(x) = proj_{T_C(x)}(-∇f(x))` of the slow system. -/
def slowDirection (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (Optimization.bouligandTangentCone (qpPolyhedron A b) x) (-quadGrad Q c x)
theorem slowDirection_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    slowDirection Q A b c x =
      Optimization.metricProj (Optimization.bouligandTangentCone (qpPolyhedron A b) x)
        (-quadGrad Q c x) := by rfl

/-- Normal component `n(x) = proj_{N_C(x)}(-∇f(x))` of the negative gradient at `x`. -/
def slowNormal (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (Optimization.normalCone (qpPolyhedron A b) x) (-quadGrad Q c x)
theorem slowNormal_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    slowNormal Q A b c x =
      Optimization.metricProj (Optimization.normalCone (qpPolyhedron A b) x)
        (-quadGrad Q c x) := by rfl

/-- Moreau orthogonal cone decomposition `z = proj_{N_C(x)}(z) + proj_{T_C(x)}(z)` at `x ∈ C`. -/
theorem moreau_decomp_cone_qp (hx : x ∈ qpPolyhedron A b) (z : EuclideanSpace ℝ (Fin n)) :
    let nProj := Optimization.metricProj (Optimization.normalCone (qpPolyhedron A b) x) z
    let tProj := Optimization.metricProj (Optimization.bouligandTangentCone (qpPolyhedron A b) x) z
    z = nProj + tProj ∧ ⟪nProj, tProj⟫_ℝ = 0 ∧
      nProj ∈ Optimization.normalCone (qpPolyhedron A b) x ∧
      tProj ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) x := by
  intro nProj tProj
  have hpol := Optimization.polarCone_normalCone_eq_bouligandTangentCone
    (convex_qpPolyhedron A b) hx
  have hm := (Optimization.moreau_decomp_metricProj_iff
    ⟨0, Optimization.zero_mem_normalCone hx⟩
    (Optimization.isClosed_normalCone (qpPolyhedron A b) x)
    (Optimization.convex_normalCone (qpPolyhedron A b) x)
    (fun _ hr _ hu ↦ Optimization.smul_mem_normalCone hr hu)).mp
    ⟨rfl, congrArg (Optimization.metricProj · z) hpol.symm⟩
  exact ⟨hm.2.2.2, hm.2.2.1, hm.1, hpol ▸ hm.2.1⟩

/-- Moreau decomposition of `-∇f(x)` into `slowNormal` and `slowDirection` at `x ∈ qpPolyhedron A b`
together with identification of `slowDirection` with `-proj_{∂V(x)}(0)` and
`-minimalSubgradient 0 V x` when `Q` is positive semidefinite. -/
theorem moreau_decomp_qp (Q : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ qpPolyhedron A b) :
    -quadGrad Q c x = slowNormal Q A b c x + slowDirection Q A b c x ∧
      ⟪slowNormal Q A b c x, slowDirection Q A b c x⟫_ℝ = 0 ∧
      slowDirection Q A b c x ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) x ∧
      slowNormal Q A b c x ∈ Optimization.normalCone (qpPolyhedron A b) x ∧
      (Q.PosSemidef →
        -Optimization.metricProj
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) x)
            0 = slowDirection Q A b c x ∧
          slowDirection Q A b c x = -TauCeti.minimalSubgradient 0 (qpPotential Q A b c) x) := by
  have hm := moreau_decomp_cone_qp hx (-quadGrad Q c x)
  dsimp only at hm; rw [← slowNormal_def, ← slowDirection_def] at hm
  obtain ⟨hsum, horth, hn_mem, hd_mem⟩ := hm
  refine ⟨hsum, horth, hd_mem, hn_mem, fun hQ ↦ ?_⟩
  set S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) x
  have hS_ne : S.Nonempty := subdifferential_qpPotential_nonempty hQ c hx
  have hS_cl_cv := isClosed_and_convex_subdifferential (qpPotential Q A b c) x
  have hS_eq := subdifferential_qpPotential_eq_add_normalCone hQ c hx
  have hneg_d_mem : -slowDirection Q A b c x ∈ S := by
    rw [show S = _ from hS_eq, Set.singleton_add, Set.mem_image]
    refine ⟨slowNormal Q A b c x, hn_mem, ?_⟩
    calc quadGrad Q c x + slowNormal Q A b c x
        = quadGrad Q c x + (slowNormal Q A b c x + slowDirection Q A b c x) -
            slowDirection Q A b c x := by abel
      _ = -slowDirection Q A b c x := by rw [← hsum]; abel
  have hproj : -slowDirection Q A b c x = Optimization.metricProj S 0 := by
    rw [Optimization.eq_metricProj_iff hS_ne hS_cl_cv.1 hS_cl_cv.2]
    refine ⟨hneg_d_mem, fun g hg ↦ ?_⟩
    rw [show S = _ from hS_eq, Set.singleton_add, Set.mem_image] at hg
    obtain ⟨s, hs, rfl⟩ := hg
    have hgs : quadGrad Q c x + s - -slowDirection Q A b c x = s - slowNormal Q A b c x := by
      calc quadGrad Q c x + s - -slowDirection Q A b c x
          = s + (quadGrad Q c x + (slowNormal Q A b c x + slowDirection Q A b c x)) -
              slowNormal Q A b c x := by abel
        _ = s - slowNormal Q A b c x := by rw [← hsum]; abel
    rw [zero_sub, neg_neg, hgs, inner_sub_right,
      real_inner_comm (slowNormal Q A b c x) (slowDirection Q A b c x), horth, sub_zero,
      real_inner_comm]
    exact (mem_bouligandTangentCone_iff_forall_normalCone (convex_qpPolyhedron A b) hx).mp
      hd_mem s hs
  have h1 : -Optimization.metricProj S 0 = slowDirection Q A b c x := by rw [← hproj, neg_neg]
  exact ⟨h1, by rw [MonotoneOperator.minimalSubgradient_zero_eq_metricProj, h1]⟩

/-- Projected-gradient criticality: at `x ∈ qpPolyhedron A b` with SPSD `Q`,
`slowDirection Q A b c x = 0` if and only if `x` is optimal for the quadratic program. -/
theorem slowDirection_eq_zero_iff_isQPOptimal (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b) :
    slowDirection Q A b c x = 0 ↔ IsQPOptimal Q A b c x := by
  set S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) x
  have hS_ne : S.Nonempty := subdifferential_qpPotential_nonempty hQ c hx
  have hS_cl_cv := isClosed_and_convex_subdifferential (qpPotential Q A b c) x
  rw [← ((moreau_decomp_qp Q c hx).2.2.2.2 hQ).1, neg_eq_zero,
    isQPOptimal_iff_zero_mem_subdifferential hQ]
  refine ⟨fun h0 ↦ h0 ▸ Optimization.metricProj_mem hS_ne hS_cl_cv.1 hS_cl_cv.2 0, fun h0 ↦ ?_⟩
  exact ((Optimization.eq_metricProj_iff hS_ne hS_cl_cv.1 hS_cl_cv.2).mpr
    ⟨h0, fun _ _ ↦ by simp⟩).symm

private lemma mem_eviDomain_qpPotential (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) : x₀ ∈ TauCeti.eviDomain 0 (qpPotential Q A b c) := by
  have hV := inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩
  rw [TauCeti.eviDomain_zero_eq_closure_of_convex_epigraph
    (MonotoneOperator.isProper_of_inGamma0 hV) hV.convex_epigraph hV.lowerSemicontinuous]
  exact subset_closure (qpPotential_ne_top_iff.mpr hx₀)

theorem isEVISolution_slowSolution (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) :
    TauCeti.IsEVISolution 0 (qpPotential Q A b c) (slowSolution Q A b c x₀) :=
  TauCeti.isEVISolution_eviFlow (mem_eviDomain_qpPotential hQ c hx₀)
theorem isSubdifferentialGradientCurve_slowSolution (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    TauCeti.IsSubdifferentialGradientCurve 0 (qpPotential Q A b c) (slowSolution Q A b c x₀) :=
  (MonotoneOperator.isSubdifferentialGradientCurve_zero_iff_isEVISolution_of_inGamma0
    (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩)).mpr (isEVISolution_slowSolution hQ c hx₀)

theorem slowSolution_mem_qpPolyhedron (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {τ : ℝ} (hτ : 0 ≤ τ) :
    slowSolution Q A b c x₀ τ ∈ qpPolyhedron A b := by
  have hsub := TauCeti.eviDomain_subset_closure
    ((isEVISolution_slowSolution hQ c hx₀).apply_mem_eviDomain hτ)
  have hset : {z : EuclideanSpace ℝ (Fin n) | qpPotential Q A b c z ≠ ⊤} = qpPolyhedron A b := by
    ext z; exact qpPotential_ne_top_iff
  rwa [hset, (isClosed_qpPolyhedron A b).closure_eq] at hsub

theorem slowSolution_add (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    slowSolution Q A b c x₀ (τ₁ + τ₂) =
      slowSolution Q A b c (slowSolution Q A b c x₀ τ₁) τ₂ := by
  rw [slowSolution_def, slowSolution_def, slowSolution_def, Real.toNNReal_add hτ₁ hτ₂,
    add_comm τ₁.toNNReal τ₂.toNNReal,
    TauCeti.eviFlow_add (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩).lowerSemicontinuous]

theorem lipschitzOnWith_slowSolution (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) :
    LipschitzOnWith (Real.toNNReal ‖slowDirection Q A b c x₀‖)
      (slowSolution Q A b c x₀) (Ici 0) := by
  have hlip := MonotoneOperator.lipschitzOnWith_Ici_of_inGamma0
    (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩) (isEVISolution_slowSolution hQ c hx₀) le_rfl
    (by rw [slowSolution_zero]; exact subdifferential_qpPotential_nonempty hQ c hx₀)
  have hnorm : ‖TauCeti.minimalSubgradient 0 (qpPotential Q A b c) (slowSolution Q A b c x₀ 0)‖ =
      ‖slowDirection Q A b c x₀‖ := by
    rw [slowSolution_zero, ((moreau_decomp_qp Q c hx₀).2.2.2.2 hQ).2, norm_neg]
  rwa [hnorm] at hlip

theorem hasDerivWithinAt_slowSolution (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (slowSolution Q A b c x₀)
      (slowDirection Q A b c (slowSolution Q A b c x₀ τ)) (Ici τ) τ := by
  have hxτ := slowSolution_mem_qpPolyhedron hQ c hx₀ hτ
  have hd := MonotoneOperator.hasDerivWithinAt_Ici_of_inGamma0
    (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩) (isEVISolution_slowSolution hQ c hx₀) hτ
    (subdifferential_qpPotential_nonempty hQ c hxτ)
  rwa [← ((moreau_decomp_qp Q c hxτ).2.2.2.2 hQ).2] at hd

theorem derivWithin_slowSolution (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {τ : ℝ} (hτ : 0 ≤ τ) :
    derivWithin (slowSolution Q A b c x₀) (Ici τ) τ =
      slowDirection Q A b c (slowSolution Q A b c x₀ τ) :=
  (hasDerivWithinAt_slowSolution hQ c hx₀ hτ).derivWithin (uniqueDiffWithinAt_Ici τ)

theorem continuousWithinAt_slowDirection_slowSolution (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ qpPolyhedron A b) {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousWithinAt (fun s ↦ slowDirection Q A b c (slowSolution Q A b c x₀ s)) (Ici τ) τ := by
  have hxτ := slowSolution_mem_qpPolyhedron hQ c hx₀ hτ
  refine (MonotoneOperator.continuousWithinAt_neg_minimalSubgradient_Ici_of_inGamma0
    (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩) (isEVISolution_slowSolution hQ c hx₀) hτ
    (subdifferential_qpPotential_nonempty hQ c hxτ)).congr (fun s hs ↦ ?_)
    ((moreau_decomp_qp Q c hxτ).2.2.2.2 hQ).2
  exact ((moreau_decomp_qp Q c
    (slowSolution_mem_qpPolyhedron hQ c hx₀ (hτ.trans hs))).2.2.2.2 hQ).2

theorem antitoneOn_norm_slowDirection_slowSolution (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    AntitoneOn (fun s ↦ ‖slowDirection Q A b c (slowSolution Q A b c x₀ s)‖) (Ici 0) := by
  have hV := inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩
  have hant := MonotoneOperator.antitoneOn_norm_minimalSubgradient_Ici_of_isEVISolution
    (MonotoneOperator.isProper_of_inGamma0 hV) hV.lowerSemicontinuous hV.convex_epigraph
    (isEVISolution_slowSolution hQ c hx₀) le_rfl
    (by rw [slowSolution_zero]; exact subdifferential_qpPotential_nonempty hQ c hx₀)
  intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only
  rw [((moreau_decomp_qp Q c (slowSolution_mem_qpPolyhedron hQ c hx₀ hs₁)).2.2.2.2 hQ).2,
    ((moreau_decomp_qp Q c (slowSolution_mem_qpPolyhedron hQ c hx₀ hs₂)).2.2.2.2 hQ).2,
    norm_neg, norm_neg]
  exact hant hs₁ hs₂ hs₁₂

/-- Existence, uniqueness, regularity, asymptotic convergence, and minimal selection principle for
the subdifferential gradient inclusion `x'(τ) ∈ -∂V(x(τ))`, `x(0) = x₀ ∈ C` on `qpPolyhedron A b`
with SPSD `Q`. -/
theorem thm_msp (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    let x := slowSolution Q A b c x₀
    (TauCeti.IsSubdifferentialGradientCurve 0 (qpPotential Q A b c) x ∧
        x 0 = x₀ ∧ ∀ τ ≥ 0, x τ ∈ qpPolyhedron A b) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        TauCeti.IsSubdifferentialGradientCurve 0 (qpPotential Q A b c) y →
        y 0 = x₀ → EqOn y x (Ici 0)) ∧
      LipschitzOnWith (Real.toNNReal ‖slowDirection Q A b c x₀‖) x (Ici 0) ∧
      ((∀ τ ≥ 0, ContinuousWithinAt (fun s ↦ derivWithin x (Ici s) s) (Ici τ) τ) ∧
        AntitoneOn (fun τ ↦ ‖derivWithin x (Ici τ) τ‖) (Ici 0)) ∧
      ((∃ xMin, IsQPOptimal Q A b c xMin) →
        ∃ xSol, IsQPOptimal Q A b c xSol ∧
          Tendsto x atTop (𝓝 xSol) ∧
          Tendsto (fun τ ↦ qpPotential Q A b c (x τ)) atTop (𝓝 (qpPotential Q A b c xSol)) ∧
          qpPotential Q A b c xSol = ⨅ y : EuclideanSpace ℝ (Fin n), qpPotential Q A b c y) ∧
      (∀ τ ≥ 0, HasDerivWithinAt x
        (-Optimization.metricProj
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (qpPotential Q A b c) (x τ))
          0)
        (Ici τ) τ) := by
  intro x
  have hsub := isSubdifferentialGradientCurve_slowSolution hQ c hx₀
  have hx0 : x 0 = x₀ := slowSolution_zero Q A b c x₀
  refine ⟨⟨hsub, hx0, fun τ hτ ↦ slowSolution_mem_qpPolyhedron hQ c hx₀ hτ⟩,
    fun y hy hy0 ↦ MonotoneOperator.eqOn_of_isSubdifferentialGradientCurve hy hsub
      (hy0.trans hx0.symm),
    lipschitzOnWith_slowSolution hQ c hx₀,
    ⟨fun τ hτ ↦ (continuousWithinAt_slowDirection_slowSolution hQ c hx₀ hτ).congr
      (fun s hs ↦ derivWithin_slowSolution hQ c hx₀ (hτ.trans hs))
      (derivWithin_slowSolution hQ c hx₀ hτ), ?_⟩, fun ⟨xMin, hxMin⟩ ↦ ?_, fun τ hτ ↦ ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only [x]
    rw [derivWithin_slowSolution hQ c hx₀ hs₁, derivWithin_slowSolution hQ c hx₀ hs₂]
    exact antitoneOn_norm_slowDirection_slowSolution hQ c hx₀ hs₁ hs₂ hs₁₂
  · obtain ⟨xSol, hxSol_min, hlim_x, hlim_V⟩ :=
      MonotoneOperator.exists_tendsto_atTop_of_properSpace_of_inGamma0
        (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩) (isEVISolution_slowSolution hQ c hx₀)
        ⟨xMin, (isQPOptimal_iff_forall_qpPotential_le.mp hxMin).2⟩
    exact ⟨xSol, (forall_qpPotential_le_iff_isQPOptimal ⟨x₀, hx₀⟩).mp hxSol_min, hlim_x, hlim_V,
      le_antisymm (le_iInf hxSol_min) (iInf_le _ xSol)⟩
  · rw [((moreau_decomp_qp Q c (slowSolution_mem_qpPolyhedron hQ c hx₀ hτ)).2.2.2.2 hQ).1]
    exact hasDerivWithinAt_slowSolution hQ c hx₀ hτ

/-- Local right-derivative differential-inclusion uniqueness on `[0, T)`. -/
theorem eq_slowSolution_of_piece_right_subdiff (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {T : ℝ} (hT : 0 < T) {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn y (Ico 0 T)) (hy0 : y 0 = x₀)
    (hmem : ∀ τ ∈ Ioo 0 T, y τ ∈ qpPolyhedron A b)
    (hderiv : ∀ τ ∈ Ioo 0 T, ∃ v, HasDerivWithinAt y v (Ici τ) τ ∧
      -quadGrad Q c (y τ) - v ∈ Optimization.normalCone (qpPolyhedron A b) (y τ)) :
    ∀ τ ∈ Ico 0 T, y τ = slowSolution Q A b c x₀ τ := by
  set x := slowSolution Q A b c x₀
  have hmono := (isMaximalMonotone_subdifferential_of_inGamma0
    (inGamma0_qpPotential c hQ ⟨x₀, hx₀⟩)).1
  have hx_cont : ContinuousOn x (Ici 0) := (lipschitzOnWith_slowSolution hQ c hx₀).continuousOn
  let φ : ℝ → ℝ := (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) ∘ fun s ↦ x s - y s
  have hφ_cont : ContinuousOn φ (Ico 0 T) :=
    ((hx_cont.mono Ico_subset_Ici_self).sub hcont).norm.pow 2
  have hφ_deriv : ∀ τ ∈ Ioo 0 T, ∃ dφ ≤ 0, HasDerivWithinAt φ dφ (Ici τ) τ := fun τ hτ ↦ by
    obtain ⟨v, hv_deriv, hv_nc⟩ := hderiv τ hτ
    have hxτ_mem := slowSolution_mem_qpPolyhedron hQ c hx₀ hτ.1.le
    set dx := slowDirection Q A b c (x τ)
    have hsub_d : HasDerivWithinAt (fun s ↦ x s - y s) (dx - v) (Ici τ) τ :=
      (hasDerivWithinAt_slowSolution hQ c hx₀ hτ.1.le).sub hv_deriv
    have hφ_d := ((hasStrictFDerivAt_norm_sq (x τ - y τ)).hasFDerivAt).comp_hasDerivWithinAt
      τ hsub_d
    have hdx_sub : -dx ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (qpPotential Q A b c) (x τ) := by
      rw [subdifferential_qpPotential_eq_add_normalCone hQ c hxτ_mem, Set.singleton_add,
        Set.mem_image]
      refine ⟨slowNormal Q A b c (x τ), (moreau_decomp_qp Q c hxτ_mem).2.2.2.1, ?_⟩
      have hsum := (moreau_decomp_qp Q c hxτ_mem).1
      calc quadGrad Q c (x τ) + slowNormal Q A b c (x τ)
          = quadGrad Q c (x τ) + (slowNormal Q A b c (x τ) + dx) - dx := by abel
        _ = -dx := by dsimp [dx]; rw [← hsum]; abel
    have hv_sub : -v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (qpPotential Q A b c) (y τ) := by
      rw [subdifferential_qpPotential_eq_add_normalCone hQ c (hmem τ hτ), Set.singleton_add,
        Set.mem_image]
      exact ⟨-quadGrad Q c (y τ) - v, hv_nc, by abel⟩
    have hmon_ineq : 0 ≤ ⟪x τ - y τ, (-dx) - (-v)⟫_ℝ := hmono hdx_sub hv_sub
    have hinner_le : ⟪x τ - y τ, dx - v⟫_ℝ ≤ 0 := by
      rw [show (-dx) - (-v) = -(dx - v) by abel, inner_neg_right] at hmon_ineq; linarith
    refine ⟨((2 : ℕ) • innerSL ℝ (x τ - y τ)) (dx - v), ?_, hφ_d⟩
    simp only [two_smul, add_apply, innerSL_apply_apply]; linarith
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [x, hy0]
  have hle_eps : ∀ ε ∈ Ioo 0 t, φ t ≤ φ ε := fun ε hε ↦ by
    have hsub_Ico : Icc ε t ⊆ Ico 0 T := fun s hs ↦ ⟨hε.1.le.trans hs.1, hs.2.trans_lt ht.2⟩
    have hbd := image_le_of_deriv_right_le_deriv_boundary (f := φ)
      (f' := fun s ↦ derivWithin φ (Ici s) s) (a := ε) (b := t)
      (hφ_cont.mono hsub_Ico)
      (fun s hs ↦ by
        obtain ⟨dφ, _, hdφ⟩ := hφ_deriv s ⟨hε.1.trans_le hs.1, hs.2.trans ht.2⟩
        rwa [hdφ.derivWithin (uniqueDiffWithinAt_Ici s)])
      (B := fun _ ↦ φ ε) (B' := fun _ ↦ (0 : ℝ)) le_rfl continuousOn_const
      (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (φ ε))
      (fun s hs ↦ by
        obtain ⟨dφ, hdφ_le, hdφ⟩ := hφ_deriv s ⟨hε.1.trans_le hs.1, hs.2.trans ht.2⟩
        rwa [hdφ.derivWithin (uniqueDiffWithinAt_Ici s)])
      ⟨hε.2.le, le_rfl⟩
    simpa using hbd
  have hφ0 : φ 0 = 0 := by simp [φ, x, hy0]
  have hlim0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← hφ0]
    refine ((hφ_cont 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin ?_).tendsto
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with s hs1 hs2
    exact ⟨(mem_Ioi.mp hs1).le, mem_Iio.mp hs2⟩
  have hφt_le : φ t ≤ 0 := ge_of_tendsto hlim0 <| by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht_pos)] with ε hε1 hε2
    exact hle_eps ε ⟨mem_Ioi.mp hε1, mem_Iio.mp hε2⟩
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hφt_le (sq_nonneg ‖x t - y t‖))))).symm

/-- Local two-sided-derivative differential-inclusion uniqueness on `[0, T)`. -/
theorem eq_slowSolution_of_piece_subdiff (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {T : ℝ} (hT : 0 < T) {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn y (Ico 0 T)) (hy0 : y 0 = x₀)
    (hmem : ∀ τ ∈ Ioo 0 T, y τ ∈ qpPolyhedron A b)
    (hderiv : ∀ τ ∈ Ioo 0 T, ∃ v, HasDerivAt y v τ ∧
      -quadGrad Q c (y τ) - v ∈ Optimization.normalCone (qpPolyhedron A b) (y τ)) :
    ∀ τ ∈ Ico 0 T, y τ = slowSolution Q A b c x₀ τ :=
  eq_slowSolution_of_piece_right_subdiff hQ c hx₀ hT hcont hy0 hmem fun τ hτ ↦
    let ⟨v, hv, hnc⟩ := hderiv τ hτ; ⟨v, hv.hasDerivWithinAt, hnc⟩

/-- Closed-interval differential-inclusion uniqueness on `[0, T]`. -/
theorem eq_slowSolution_of_Icc_subdiff (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {T : ℝ} (hT : 0 < T) {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = x₀)
    (hmem : ∀ τ ∈ Ioo 0 T, y τ ∈ qpPolyhedron A b)
    (hderiv : ∀ τ ∈ Ioo 0 T, ∃ v, HasDerivWithinAt y v (Ici τ) τ ∧
      -quadGrad Q c (y τ) - v ∈ Optimization.normalCone (qpPolyhedron A b) (y τ)) :
    ∀ τ ∈ Icc 0 T, y τ = slowSolution Q A b c x₀ τ := by
  have hIco := eq_slowSolution_of_piece_right_subdiff hQ c hx₀ hT
    (hcont.mono Ico_subset_Icc_self) hy0 hmem hderiv
  intro τ hτ
  rcases hτ.2.eq_or_lt with hτT | hlt
  · subst hτT
    have hy_lim : Tendsto y (𝓝[<] τ) (𝓝 (y τ)) := by
      refine ((hcont τ ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin ?_).tendsto
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with s hs1 hs2
      exact ⟨(mem_Ioi.mp hs2).le, (mem_Iio.mp hs1).le⟩
    have hx_lim : Tendsto (slowSolution Q A b c x₀) (𝓝[<] τ)
        (𝓝 (slowSolution Q A b c x₀ τ)) := by
      refine (((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn τ hT.le).mono_of_mem_nhdsWithin
        ?_).tendsto
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with s hs; exact (mem_Ioi.mp hs).le
    have hev : y =ᶠ[𝓝[<] τ] slowSolution Q A b c x₀ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with s hs1 hs2
      exact hIco s ⟨(mem_Ioi.mp hs2).le, mem_Iio.mp hs1⟩
    exact tendsto_nhds_unique hy_lim (hx_lim.congr' hev.symm)
  · exact hIco τ ⟨hτ.1, hlt⟩

/-- Global `[0, ∞)` right-derivative differential-inclusion uniqueness for `slowSolution`. -/
theorem eq_slowSolution_of_Ici_subdiff (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n))
    (hx₀ : x₀ ∈ qpPolyhedron A b) {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn y (Ici 0)) (hy0 : y 0 = x₀) (hmem : ∀ τ > 0, y τ ∈ qpPolyhedron A b)
    (hderiv : ∀ τ > 0, ∃ v, HasDerivWithinAt y v (Ici τ) τ ∧
      -quadGrad Q c (y τ) - v ∈ Optimization.normalCone (qpPolyhedron A b) (y τ)) :
    ∀ τ ≥ 0, y τ = slowSolution Q A b c x₀ τ := fun τ hτ ↦
  eq_slowSolution_of_piece_right_subdiff hQ c hx₀ (by linarith : 0 < τ + 1)
    (hcont.mono Ico_subset_Ici_self) hy0 (fun s hs ↦ hmem s hs.1) (fun s hs ↦ hderiv s hs.1)
    τ ⟨hτ, by linarith⟩

/-- Counterexample to omitting "monotone" in the definition of maximal monotonicity: the quadratic
potential `f(x) = ((1 / 2) * ‖x‖² : EReal)` on `EuclideanSpace ℝ (Fin 1)` belongs to `Γ₀(ℝ¹)` and
has maximal monotone subdifferential `∂f`, yet `G _ := Set.univ` strictly extends `graph(∂f)`. -/
theorem exists_inGamma0_subdifferential_strict_nonmonotone_extension :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal)
      (G : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1))),
      VariationalAnalysis.InGamma0 f ∧
        MonotoneOperator.IsMaximalMonotone
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f) ∧
        MonotoneOperator.graph (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f) ⊂
          MonotoneOperator.graph G ∧
        ¬ MonotoneOperator.IsSetMonotone G := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hQ : Q.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one, fun z ↦ by simp [Q, dotProduct, mul_self_nonneg]⟩
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ (quadFun Q 0 z : EReal)
  have hf : VariationalAnalysis.InGamma0 f := inGamma0_coe_quadFun hQ 0
  have hmax := isMaximalMonotone_subdifferential_of_inGamma0 hf
  let G : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_ne : e ≠ 0 := fun h0 ↦ by
    simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  have hsub0 : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f 0 = {0} := by
    have hgrad := hasGradientAt_quadFun (isSymm_of_posSemidef hQ) 0 0
    rw [subdifferential_coe_eq_singleton_gradient (convexOn_quadFun_of_posSemidef hQ 0)
      hgrad.differentiableAt, hgrad.gradient]; simp [quadGrad_def]
  have hstrict : MonotoneOperator.graph
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f) ⊂
      MonotoneOperator.graph G := by
    refine ⟨fun _ _ ↦ by simp [MonotoneOperator.mem_graph_iff, G], fun hsup ↦ he_ne ?_⟩
    have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), e) ∈ MonotoneOperator.graph G := by
      simp [MonotoneOperator.mem_graph_iff, G]
    simpa [hsub0] using MonotoneOperator.mem_graph_iff.mp (hsup hmem)
  exact ⟨f, G, hf, hmax, hstrict, fun hG ↦
    (isMaximalMonotone_iff_no_strict_monotone_extension.mp hmax).2 G hG hstrict⟩

end SlowSystem

end Papers.arxiv_2610_30300
