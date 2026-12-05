module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2609_06088.Defs

import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Optimization.MonotoneOperator.PolyhedralErrorBound
import PaperLib.Optimization.VariationalAnalysis.PolyhedralUnion
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Preliminaries on Indefinite Quadratic Programs and Projected Dynamical Systems

Formalization of Section 2 of Nguyen Nang Thieu's *Dynamical Systems and Nonconvex Quadratic
Programs* (`arXiv:2609.06088`, 2026-09-05): first-order KKT necessity, affine variational inequality
equivalence, polyhedral connected-component decomposition and constancy of `iqpObj` on connected
components of the KKT set, the Luo--Tseng local projected-gradient error bound, global $C^1$
well-posedness, and Nagumo flow invariance of the feasible polyhedron.

## Main declarations

* `Papers.arxiv_2609_06088.hasGradientAt_iqpObj`: gradient `Q x + q` of `iqpObj Q q` for
  symmetric `Q`.
* `Papers.arxiv_2609_06088.mem_iqpKKTSet_of_isLocalMinOn`: local minima belong to `iqpKKTSet`.
* `Papers.arxiv_2609_06088.mem_iqpKKTSet_iff_isVariationalInequalitySol`: equivalence between
  `iqpKKTSet` and
  the affine variational inequality `VI(C, x ↦ Q x + q)`.
* `Papers.arxiv_2609_06088.isClosed_iqpKKTSet`, `Papers.arxiv_2609_06088.iqpKKTComponents`:
  finite polyhedral
  connected-component decomposition, positive separation, and componentwise objective constancy
  for `iqpKKTSet`.
* `Papers.arxiv_2609_06088.exists_errorBound_iqpKKTSet`: Luo--Tseng local projected-gradient
  error bound for
  `iqpKKTSet`.
* `Papers.arxiv_2609_06088.contDiff_iqpTrajectory`, `Papers.arxiv_2609_06088.global_sol_iqp`:
  global $C^1$ existence and
  uniqueness on `[0, ∞)`.
* `Papers.arxiv_2609_06088.iqpFeasible_flow_invariant`: positive invariance of `iqpFeasible A b`
  under the
  projected flow via Nagumo's viability theorem.
* `Papers.arxiv_2609_06088.exists_iqp_indefinite_prelim_witness`: intended-domain indefinite
  non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 2 (`Sect-2`):
  - Theorem 3.3 of Lee--Tam--Yen (local minimizers are KKT points):
    `Papers.arxiv_2609_06088.mem_iqpKKTSet_of_isLocalMinOn`.
  - `\eqref{AVI}`: `Papers.arxiv_2609_06088.mem_iqpKKTSet_iff_isVariationalInequalitySol`.
  - Lemma `\ref{lem:KKT_components}` (a)--(c): `Papers.arxiv_2609_06088.iqpKKTComponents`.
  - Lemma `\ref{lem:dist_kkt_set}`: `Papers.arxiv_2609_06088.exists_errorBound_iqpKKTSet`.
  - Theorem `\ref{global_sol_A}`: `Papers.arxiv_2609_06088.global_sol_iqp`.
  - Theorem `\ref{flow_invariant_A}`: `Papers.arxiv_2609_06088.iqpFeasible_flow_invariant`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section KKTAndAVI

variable {m n : ℕ}

private lemma inner_toEuclideanLin_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin u, v⟫_ℝ := by
  have h1 : ⟪u, Q.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) :=
    Matrix.inner_toEuclideanCLM Q u v
  have h2 : ⟪v, Q.toEuclideanLin u⟫_ℝ = v.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) :=
    Matrix.inner_toEuclideanCLM Q v u
  have h2' : ⟪Q.toEuclideanLin u, v⟫_ℝ = v.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) :=
    (real_inner_comm _ _).trans h2
  rw [h1, h2', dotProduct_comm v.ofLp, dotProduct_mulVec, ← mulVec_transpose, hQ.eq]

/-- Exact second-order increment of `Papers.arxiv_2609_06088.iqpObj` for symmetric `Q`. -/
lemma iqpObj_add_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q x h : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q (x + h) =
      iqpObj Q q x + ⟪Q.toEuclideanLin x + q, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, Q.toEuclideanLin h⟫_ℝ := by
  simp only [iqpObj_def, map_add, inner_add_left, inner_add_right]
  rw [inner_toEuclideanLin_symm hQ x h, real_inner_comm h (Q.toEuclideanLin x)]
  ring

/-- Exact symmetric average-gradient difference identity for `Papers.arxiv_2609_06088.iqpObj`
when `Q` is
symmetric: `f(y) - f(x) = (1/2) * (⟪Q x + q, y - x⟫ + ⟪Q y + q, y - x⟫)`. -/
lemma iqpObj_sub_eq_half_sum_inner {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q x y : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q y - iqpObj Q q x =
      (1 / 2 : ℝ) * (⟪Q.toEuclideanLin x + q, y - x⟫_ℝ + ⟪Q.toEuclideanLin y + q, y - x⟫_ℝ) := by
  have hsym : ⟪Q.toEuclideanLin x, y⟫_ℝ = ⟪Q.toEuclideanLin y, x⟫_ℝ :=
    (real_inner_comm _ _).trans (inner_toEuclideanLin_symm hQ y x)
  simp only [iqpObj_def, inner_add_left, inner_sub_right]
  rw [hsym, real_inner_comm (Q.toEuclideanLin x) x, real_inner_comm (Q.toEuclideanLin y) y]
  ring

/-- Gradient of `Papers.arxiv_2609_06088.iqpObj Q q` at `x` when `Q` is symmetric. -/
theorem hasGradientAt_iqpObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (iqpObj Q q) (Q.toEuclideanLin x + q) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (1 / 2 : ℝ) * ‖Q‖ + 1
  have hM_pos : 0 < M := by positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (div_pos hε hM_pos)) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < ε / M := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hrem : iqpObj Q q (x + h) - iqpObj Q q x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Q.toEuclideanLin x + q)) h =
      (1 / 2 : ℝ) * ⟪h, Q.toEuclideanLin h⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply, iqpObj_add_eq hQ q x h]
    ring
  have hQ_bd : ‖Q.toEuclideanLin h‖ ≤ ‖Q‖ * ‖h‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) Q]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm h
  have hcs : |⟪h, Q.toEuclideanLin h⟫_ℝ| ≤ ‖Q‖ * ‖h‖ ^ 2 := by
    calc |⟪h, Q.toEuclideanLin h⟫_ℝ|
        = ‖⟪h, Q.toEuclideanLin h⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h‖ * ‖Q.toEuclideanLin h‖ := norm_inner_le_norm h _
      _ ≤ ‖h‖ * (‖Q‖ * ‖h‖) := mul_le_mul_of_nonneg_left hQ_bd (norm_nonneg h)
      _ = ‖Q‖ * ‖h‖ ^ 2 := by ring
  change ‖iqpObj Q q (x + h) - iqpObj Q q x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Q.toEuclideanLin x + q)) h‖ ≤
      ε * ‖h‖
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |⟪h, Q.toEuclideanLin h⟫_ℝ|
      ≤ (1 / 2 : ℝ) * (‖Q‖ * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ M * ‖h‖ * ‖h‖ := by
        have : (1 / 2 : ℝ) * ‖Q‖ ≤ M := by simp [M]
        nlinarith [sq_nonneg ‖h‖]
    _ ≤ M * (ε / M) * ‖h‖ := by
        gcongr
    _ = ε * ‖h‖ := by
        rw [mul_div_cancel₀ _ hM_pos.ne']

/-- First-order KKT necessity: any local minimizer of `iqpObj Q q` on `iqpFeasible A b` belongs to
`iqpKKTSet Q q A b` when `Q` is symmetric. -/
theorem mem_iqpKKTSet_of_isLocalMinOn {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {q : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpFeasible A b)
    (hmin : IsLocalMinOn (iqpObj Q q) (iqpFeasible A b) x) :
    x ∈ iqpKKTSet Q q A b := by
  let a : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (A i)
  have ha_inner : ∀ (i : Fin m) (y : EuclideanSpace ℝ (Fin n)),
      ⟪a i, y⟫_ℝ = (A *ᵥ y.ofLp) i := fun i y ↦ by
    rw [PiLp.inner_apply]
    simp only [a, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hFeq : Set.univ ∩ {y : EuclideanSpace ℝ (Fin n) | ∀ i, b i - ⟪a i, y⟫_ℝ ≤ 0} =
      iqpFeasible A b := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq, sub_nonpos,
      ha_inner, mem_iqpFeasible_iff]
  have hx' : x ∈ Set.univ ∩ {y : EuclideanSpace ℝ (Fin n) | ∀ i, b i - ⟪a i, y⟫_ℝ ≤ 0} := by
    rwa [hFeq]
  have hmin' : IsLocalMinOn (iqpObj Q q)
      (Set.univ ∩ {y : EuclideanSpace ℝ (Fin n) | ∀ i, b i - ⟪a i, y⟫_ℝ ≤ 0}) x := by
    rwa [hFeq]
  obtain ⟨lam, hnonneg, hcomp, hvi, _⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub
      (X := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) TauCeti.isConvexPolyhedron_univ
      a b hx' hmin' (hasGradientAt_iqpObj hQ q x)
  let v : EuclideanSpace ℝ (Fin n) := Q.toEuclideanLin x + q - ∑ i : Fin m, lam i • a i
  have hv_nonpos : ⟪v, v⟫_ℝ ≤ 0 := by
    have h0 := hvi (x - v) (Set.mem_univ _)
    rw [show x - v - x = -v by abel, inner_neg_right, neg_nonneg] at h0
    exact h0
  have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by simpa [real_inner_self_eq_norm_sq] using hv_nonpos) (sq_nonneg _)))
  have hsum_A : (∑ i : Fin m, lam i • a i) = WithLp.toLp 2 (Aᵀ *ᵥ lam) := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [a, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨lam, ?_, hx, hnonneg, ?_⟩
  · simpa [v, hsum_A] using hv0
  · rw [dotProduct_sub_eq_zero_iff hx hnonneg]
    intro i
    have hci := hcomp i
    rw [ha_inner] at hci
    have hneg : lam i * ((A *ᵥ x.ofLp) i - b i) = -(lam i * (b i - (A *ᵥ x.ofLp) i)) := by ring
    rw [hneg, hci, neg_zero]

/-- Equivalence `\eqref{AVI}`: `x ∈ iqpKKTSet Q q A b` if and only if `x` solves the affine
variational inequality on `iqpFeasible A b` for `u ↦ Q u + q`. -/
theorem mem_iqpKKTSet_iff_isVariationalInequalitySol {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpKKTSet Q q A b ↔
      GameTheory.IsVariationalInequalitySol (iqpFeasible A b)
        (fun u ↦ Q.toEuclideanLin u + q) x := by
  have ha_inner : ∀ (v : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ⟪WithLp.toLp 2 (Aᵀ *ᵥ v), y⟫_ℝ = v ⬝ᵥ (A *ᵥ y.ofLp) := fun v y ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ j : Fin n, y.ofLp j * ∑ i : Fin m, A i j * v i
        = ∑ j : Fin n, ∑ i : Fin m, v i * (A i j * y.ofLp j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, ∑ j : Fin n, v i * (A i j * y.ofLp j) := Finset.sum_comm
      _ = ∑ i : Fin m, v i * ∑ j : Fin n, A i j * y.ofLp j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  constructor
  · rintro ⟨lam, hstat, hxC, hlam, hcomp⟩
    refine ⟨hxC, fun u huC ↦ ?_⟩
    dsimp only
    have hgrad : Q.toEuclideanLin x + q = WithLp.toLp 2 (Aᵀ *ᵥ lam) :=
      sub_eq_zero.mp hstat
    rw [hgrad, ha_inner]
    have hdiff : lam ⬝ᵥ (A *ᵥ (u - x).ofLp) =
        lam ⬝ᵥ (A *ᵥ u.ofLp - b) - lam ⬝ᵥ (A *ᵥ x.ofLp - b) := by
      simp only [WithLp.ofLp_sub, mulVec_sub, dotProduct_sub]
      ring
    rw [hdiff, hcomp, sub_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sub_nonneg.mpr (huC i))
  · rintro ⟨hxC, hvi⟩
    let a : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (-(A i))
    have ha_vec : ∀ (i : Fin m) (y : EuclideanSpace ℝ (Fin n)),
        ⟪a i, y⟫_ℝ = -(A *ᵥ y.ofLp) i := fun i y ↦ by
      rw [PiLp.inner_apply]
      simp only [a, RCLike.inner_apply, conj_trivial, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    have hp : ∀ i, ⟪a i, x⟫_ℝ ≤ -b i := fun i ↦ by
      rw [ha_vec]
      exact neg_le_neg (hxC i)
    have hv : ∀ y, (∀ i, ⟪a i, y⟫_ℝ ≤ -b i) →
        ⟪-(Q.toEuclideanLin x + q), y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
      have hyC : y ∈ iqpFeasible A b := fun i ↦ by
        have h := hy i
        rw [ha_vec, neg_le_neg_iff] at h
        exact h
      rw [inner_neg_left, neg_nonpos]
      exact hvi y hyC
    obtain ⟨lam, hlam, hcomp, hsum⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero a (fun i ↦ -b i) hp hv
    have hstat : Q.toEuclideanLin x + q = WithLp.toLp 2 (Aᵀ *ᵥ lam) := by
      have h1 : Q.toEuclideanLin x + q = -∑ i, lam i • a i := by
        simpa using congrArg Neg.neg hsum
      rw [h1]
      ext j
      rw [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [a, PiLp.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg,
        Finset.sum_neg_distrib, neg_neg, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    refine ⟨lam, sub_eq_zero.mpr hstat, hxC, hlam, ?_⟩
    rw [dotProduct_sub_eq_zero_iff hxC hlam]
    intro i
    rcases (hxC i).eq_or_lt with heq | hlt
    · simp [heq]
    · have hlt' : ⟪a i, x⟫_ℝ < -b i := by rw [ha_vec]; exact neg_lt_neg hlt
      simp [hcomp i hlt']

end KKTAndAVI

section ComponentsAndErrorBound

variable {m n : ℕ}

private def kktPiece (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ iqpFeasible A b ∧ (∀ i ∈ I, (A *ᵥ x.ofLp) i = b i) ∧
    Q.toEuclideanLin x + q ∈
      PointedCone.hull ℝ (Set.range (fun i : I ↦ WithLp.toLp 2 (A i.1)))}

private lemma isConvexPolyhedron_kktPiece (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) :
    TauCeti.IsConvexPolyhedron (kktPiece Q q A b I) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let C_I : PointedCone ℝ E :=
    PointedCone.hull ℝ (Set.range (fun i : I ↦ WithLp.toLp 2 (A i.1)))
  have hFG : C_I.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨F, hF⟩ := hFG.cone_dualFG
  have hC_eq : (C_I : Set E) = {v : E | ∀ φ : F, 0 ≤ φ.1 v} := by
    ext v
    change v ∈ C_I ↔ ∀ φ : F, 0 ≤ φ.1 v
    rw [← hF, PointedCone.mem_dual]
    simp [LinearMap.id_apply]
  let gF : F → (E →ᴬ[ℝ] ℝ) := fun φ ↦ -φ.1.toContinuousLinearMap.toContinuousAffineMap
  have hC_poly : TauCeti.IsConvexPolyhedron (C_I : Set E) := by
    convert TauCeti.isConvexPolyhedron_setOf_forall gF using 1
    rw [hC_eq]
    ext v
    simp [gF]
  let aff : E →ᴬ[ℝ] E :=
    Q.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap +
      ContinuousAffineMap.const ℝ E q
  have hpre_poly : TauCeti.IsConvexPolyhedron {x : E | Q.toEuclideanLin x + q ∈ C_I} :=
    hC_poly.preimage aff
  let gI : I ⊕ I → (E →ᴬ[ℝ] ℝ) := Sum.elim
    (fun i ↦ ((innerSL ℝ (WithLp.toLp 2 (A i.1))).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (b i.1)))
    (fun i ↦ (ContinuousAffineMap.const ℝ E (b i.1) -
      (innerSL ℝ (WithLp.toLp 2 (A i.1))).toContinuousAffineMap))
  have ha_inner : ∀ (i : Fin m) (x : E),
      ⟪WithLp.toLp 2 (A i), x⟫_ℝ = (A *ᵥ x.ofLp) i := fun i x ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hI_poly : TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ I, (A *ᵥ x.ofLp) i = b i} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall gI using 1
    ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, gI, Sum.elim_inl, Sum.elim_inr,
      ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      innerSL_apply_apply, ContinuousAffineMap.coe_const, Function.const_apply, ha_inner,
      sub_nonpos, Subtype.forall]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).le, fun i hi ↦ (h i hi).ge⟩,
      fun ⟨h₁, h₂⟩ i hi ↦ le_antisymm (h₁ i hi) (h₂ i hi)⟩
  have hpiece_eq : kktPiece Q q A b I =
      iqpFeasible A b ∩
        ({x : E | ∀ i ∈ I, (A *ᵥ x.ofLp) i = b i} ∩
          {x : E | Q.toEuclideanLin x + q ∈ C_I}) := by
    ext x
    rfl
  rw [hpiece_eq]
  exact (isConvexPolyhedron_iqpFeasible A b).inter (hI_poly.inter hpre_poly)

private lemma iqpKKTSet_eq_iUnion_kktPiece (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpKKTSet Q q A b = ⋃ I : Finset (Fin m), kktPiece Q q A b I := by
  ext x
  simp only [mem_iqpKKTSet_iff, Set.mem_iUnion, kktPiece, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨lam, hstat, hxC, hlam, hcomp⟩
    classical
    let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (A *ᵥ x.ofLp) i = b i
    refine ⟨I, hxC, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
    have hcomp' := (dotProduct_sub_eq_zero_iff hxC hlam).mp hcomp
    have hgrad : Q.toEuclideanLin x + q = WithLp.toLp 2 (Aᵀ *ᵥ lam) := sub_eq_zero.mp hstat
    let w : I → Nonneg ℝ := fun i ↦ ⟨lam i.1, hlam i.1⟩
    have hw_sum : ∑ i : I, (w i : ℝ) • WithLp.toLp 2 (A i.1) = Q.toEuclideanLin x + q := by
      rw [hgrad]
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [w, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      rw [Finset.sum_coe_sort I fun i ↦ lam i * A i j]
      rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_]
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · have hne : (A *ᵥ x.ofLp) i - b i ≠ 0 :=
          sub_ne_zero.mpr fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hlam0 : lam i = 0 := (mul_eq_zero.mp (hcomp' i)).resolve_right hne
        simp [hlam0]
    exact (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mpr ⟨w, hw_sum⟩
  · rintro ⟨I, hxC, hxI, hcone⟩
    obtain ⟨w, hw_sum⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hcone
    classical
    let lam : Fin m → ℝ := fun i ↦ if hi : i ∈ I then (w ⟨i, hi⟩ : ℝ) else 0
    have hlam : ∀ i, 0 ≤ lam i := fun i ↦ by
      dsimp [lam]; split_ifs with hi
      · exact (w ⟨i, hi⟩).2
      · exact le_rfl
    have hgrad : Q.toEuclideanLin x + q = WithLp.toLp 2 (Aᵀ *ᵥ lam) := by
      have hw_sum' : ∑ i : I, (w i : ℝ) • WithLp.toLp 2 (A i.1) = Q.toEuclideanLin x + q :=
        hw_sum
      rw [← hw_sum']
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ c : I, (w c : ℝ) * A c.1 j
          = ∑ c : I, lam c.1 * A c.1 j := Finset.sum_congr rfl fun c _ ↦ by simp [lam, c.2]
        _ = ∑ i ∈ I, lam i * A i j := Finset.sum_coe_sort I fun i ↦ lam i * A i j
        _ = ∑ i : Fin m, lam i * A i j :=
            Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [lam, hi]
        _ = ∑ i : Fin m, A i j * lam i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    refine ⟨lam, sub_eq_zero.mpr hgrad, hxC, hlam, ?_⟩
    rw [dotProduct_sub_eq_zero_iff hxC hlam]
    intro i
    by_cases hi : i ∈ I
    · simp [hxI i hi]
    · simp [lam, hi]

private lemma iqpObj_eq_on_kktPiece {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ kktPiece Q q A b I) (hy : y ∈ kktPiece Q q A b I) :
    iqpObj Q q x = iqpObj Q q y := by
  have hinner_zero : ∀ z ∈ kktPiece Q q A b I, ⟪Q.toEuclideanLin z + q, y - x⟫_ℝ = 0 := by
    intro z hz
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hz.2.2
    rw [← hw, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ⟪(w i : ℝ) • WithLp.toLp 2 (A i.1), y - x⟫_ℝ = 0
    rw [real_inner_smul_left]
    have hAi : ⟪WithLp.toLp 2 (A i.1), y - x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
      have hsum : ∑ j : Fin n, (y.ofLp j - x.ofLp j) * A i.1 j =
          (A *ᵥ y.ofLp) i.1 - (A *ᵥ x.ofLp) i.1 := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, hy.2.1 i.1 i.2, hx.2.1 i.1 i.2, sub_self]
    rw [hAi, mul_zero]
  have hdiff := iqpObj_sub_eq_half_sum_inner hQ q x y
  rw [hinner_zero x hx, hinner_zero y hy, add_zero, mul_zero] at hdiff
  linarith

/-- Connected-component decomposition of `iqpKKTSet Q q A b` (`lem:KKT_components` (a)--(c)):
the KKT set is a finite union of nonempty, closed, connected components `comps`, each a finite
union of convex polyhedra, pairwise separated by a uniform `δ > 0`, identifying with
`connectedComponentIn (iqpKKTSet Q q A b)`, and with `iqpObj Q q` constant on each component. -/
theorem iqpKKTComponents {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ comps : Finset (Set (EuclideanSpace ℝ (Fin n))),
      (∀ K ∈ comps, K.Nonempty ∧ IsClosed K ∧ IsConnected K) ∧
      (∀ K ∈ comps, ∃ sK : Finset (Set (EuclideanSpace ℝ (Fin n))),
        (∀ P ∈ sK, TauCeti.IsConvexPolyhedron P) ∧ K = ⋃ P ∈ sK, P) ∧
      (∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ → Disjoint K₁ K₂) ∧
      (⋃ K ∈ comps, K) = iqpKKTSet Q q A b ∧
      (∃ δ > 0, ∀ K₁ ∈ comps, ∀ K₂ ∈ comps, K₁ ≠ K₂ →
        ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y) ∧
      (∀ K ∈ comps, ∀ x ∈ K, connectedComponentIn (iqpKKTSet Q q A b) x = K) ∧
      (∀ K ∈ comps, ∀ x ∈ K, ∀ y ∈ K, iqpObj Q q x = iqpObj Q q y) := by
  classical
  let s : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
    Finset.univ.image (kktPiece Q q A b)
  have hs_poly : ∀ P ∈ s, TauCeti.IsConvexPolyhedron P := by
    intro P hP
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
    exact isConvexPolyhedron_kktPiece Q q A b I
  have hs_union : (⋃ P ∈ s, P) = iqpKKTSet Q q A b := by
    rw [iqpKKTSet_eq_iUnion_kktPiece]
    ext x
    simp [s]
  have hs_const : ∀ P ∈ s, ∀ x ∈ P, ∀ y ∈ P, iqpObj Q q x = iqpObj Q q y := by
    intro P hP x hx y hy
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
    exact iqpObj_eq_on_kktPiece hQ q A b I hx hy
  obtain ⟨comps, hprops, hpoly, hdisj, hunion, hsep, hcc⟩ :=
    Optimization.exists_polyhedral_connectedComponents s hs_poly
  refine ⟨comps, hprops, fun K hK ↦ ?_, hdisj, hunion.trans hs_union, hsep, fun K hK x hx ↦ ?_,
    fun K hK x hx y hy ↦ ?_⟩
  · obtain ⟨sK, hsK, rfl⟩ := hpoly K hK
    exact ⟨sK, fun P hP ↦ (hsK P hP).2, rfl⟩
  · simpa [hs_union] using hcc K hK x hx
  · have hx_cc : x ∈ connectedComponentIn (⋃ P ∈ s, P) x :=
      mem_connectedComponentIn (by
        rw [← hunion]
        exact Set.mem_biUnion hK hx)
    have hy_cc : y ∈ connectedComponentIn (⋃ P ∈ s, P) x := by
      have h := hcc K hK x hx
      rw [h]
      exact hy
    exact Optimization.eq_on_polyhedral_component_of_piecewise_const s hs_poly (iqpObj Q q)
      hs_const hx_cc hy_cc

/-- Closedness of the KKT set `iqpKKTSet Q q A b`. -/
theorem isClosed_iqpKKTSet (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (iqpKKTSet Q q A b) := by
  rw [iqpKKTSet_eq_iUnion_kktPiece]
  exact isClosed_iUnion_of_finite fun I ↦ (isConvexPolyhedron_kktPiece Q q A b I).isClosed

/-- Local projected-gradient error bound (`lem:dist_kkt_set`) for `iqpKKTSet Q q A b`. -/
theorem exists_errorBound_iqpKKTSet (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hne : (iqpKKTSet Q q A b).Nonempty) :
    ∃ ε > 0, ∃ ℓ > 0, ∀ x ∈ iqpFeasible A b,
      ‖iqpProj A b (hne.mono (iqpKKTSet_subset_iqpFeasible Q q A b))
        (x - ρ⁻¹ • (Q.toEuclideanLin x + q)) - x‖ < ε →
        Metric.infDist x (iqpKKTSet Q q A b) ≤
          ℓ * ‖iqpProj A b (hne.mono (iqpKKTSet_subset_iqpFeasible Q q A b))
            (x - ρ⁻¹ • (Q.toEuclideanLin x + q)) - x‖ := by
  let hC := hne.mono (iqpKKTSet_subset_iqpFeasible Q q A b)
  let T : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ q
  obtain ⟨ε, hε, ℓ, hℓ, hbd⟩ :=
    MonotoneOperator.exists_projGrad_errorBound_of_isConvexPolyhedron
      (isConvexPolyhedron_iqpFeasible A b) hC T hρ
  have hset : {z : EuclideanSpace ℝ (Fin n) |
      GameTheory.IsVariationalInequalitySol (iqpFeasible A b) (fun u ↦ T u) z} =
      iqpKKTSet Q q A b := by
    ext z
    exact (mem_iqpKKTSet_iff_isVariationalInequalitySol (Q := Q) (q := q) (A := A) (b := b)).symm
  refine ⟨ε, hε, ℓ, hℓ, fun x _ hx ↦ ?_⟩
  have h1 := hbd x hx
  rwa [hset] at h1

end ComponentsAndErrorBound

section WellPosednessAndInvariance

variable {m n : ℕ}

/-- Every `iqpTrajectory` is globally $C^1$ on `ℝ`. -/
theorem contDiff_iqpTrajectory (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (iqpTrajectory Q q A b hC η ρ x₀) := by
  rw [contDiff_one_iff_deriv]
  have hderiv : ∀ t : ℝ, HasDerivAt (iqpTrajectory Q q A b hC η ρ x₀)
      (iqpFlowField Q q A b hC η ρ (iqpTrajectory Q q A b hC η ρ x₀ t)) t :=
    hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hfun : deriv (iqpTrajectory Q q A b hC η ρ x₀) =
      fun t ↦ iqpFlowField Q q A b hC η ρ (iqpTrajectory Q q A b hC η ρ x₀ t) := by
    funext t
    exact (hderiv t).deriv
  rw [hfun]
  exact (lipschitzWith_iqpFlowField Q q A b hC η ρ).continuous.comp
    (continuous_iqpTrajectory Q q A b hC η ρ x₀)

/-- Global $C^1$ existence and uniqueness on $[0, \infty)$ for the projected dynamical system
(`global_sol_A`). -/
theorem global_sol_iqp (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 x (Set.Ici 0) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (iqpFlowField Q q A b hC η ρ (x t)) (Set.Ici 0) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn y (Set.Ici 0) → y 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (iqpFlowField Q q A b hC η ρ (y t)) (Set.Ici 0) t) →
        Set.EqOn y x (Set.Ici 0)) :=
  ⟨iqpTrajectory Q q A b hC η ρ x₀,
    (contDiff_iqpTrajectory Q q A b hC η ρ x₀).contDiffOn,
    iqpTrajectory_zero Q q A b hC η ρ x₀,
    fun t _ ↦ (hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ t).hasDerivWithinAt,
    fun _ hy_cont hy0 hy_deriv t ht ↦
      eq_iqpTrajectory_of_hasDerivWithinAt_Ici Q q A b hC η ρ x₀ hy_cont hy0 hy_deriv t ht⟩

/-- Forward flow invariance of `iqpFeasible A b` (`flow_invariant_A`) via Nagumo's viability
theorem: for `η > 0` and `x₀ ∈ iqpFeasible A b`, `iqpTrajectory ... x₀ t ∈ iqpFeasible A b` for
all `t ≥ 0`. -/
theorem iqpFeasible_flow_invariant (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η : ℝ} (hη : 0 < η) (ρ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b) :
    ∀ t ∈ Set.Ici (0 : ℝ), iqpTrajectory Q q A b hC η ρ x₀ t ∈ iqpFeasible A b := by
  intro t ht
  have htan : ∀ x ∈ iqpFeasible A b,
      iqpFlowField Q q A b hC η ρ x ∈ tangentConeAt ℝ≥0 (iqpFeasible A b) x := by
    intro x hx
    have hsub := ODE.sub_mem_tangentConeAt_of_convex (convex_iqpFeasible A b) hx
      (iqpProj_mem A b hC (x - ρ⁻¹ • (Q.toEuclideanLin x + q)))
    have hsmul := ODE.smul_mem_tangentConeAt hsub ⟨η⁻¹, inv_nonneg.mpr hη.le⟩
    exact hsmul
  exact ODE.nagumo_viability (isClosed_iqpFeasible A b)
    (lipschitzWith_iqpFlowField Q q A b hC η ρ) htan
    (by simpa [iqpTrajectory_zero] using hx₀)
    (fun s _ ↦ hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ s) t ⟨ht, le_rfl⟩

end WellPosednessAndInvariance

section Witnesses

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the indefinite diagonal
Hessian `diag(2, -2)` over the cone `{x | |x 1| ≤ x 0}`: feasible set and KKT set are nonempty,
`Q` is not positive semidefinite, and the trajectory starting at `(1, 0)` stays feasible for all
`t ≥ 0`. -/
theorem exists_iqp_indefinite_prelim_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then -2 else 0
    let q : EuclideanSpace ℝ (Fin 2) := 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 1
    let b : Fin 2 → ℝ := 0
    ∃ hC : (iqpFeasible A b).Nonempty,
      Q.IsSymm ∧ ¬ Q.PosSemidef ∧ (iqpKKTSet Q q A b).Nonempty ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          iqpTrajectory Q q A b hC 1 1 (WithLp.toLp 2 ![1, 0]) t ∈ iqpFeasible A b := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then -2 else 0
  let q : EuclideanSpace ℝ (Fin 2) := 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 1
  let b : Fin 2 → ℝ := 0
  have hx₀ : WithLp.toLp 2 ![1, 0] ∈ iqpFeasible A b := by
    intro i
    fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct]
  have hC : (iqpFeasible A b).Nonempty := ⟨WithLp.toLp 2 ![1, 0], hx₀⟩
  have hQ_symm : Q.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_not_psd : ¬ Q.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp [Q, dotProduct, Matrix.mulVec] at hnn
    norm_num at hnn
  have hkkt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ iqpKKTSet Q q A b :=
    ⟨0, by simp [q], fun i ↦ by fin_cases i <;> simp [A, b], fun _ ↦ le_rfl, by simp⟩
  exact ⟨hC, hQ_symm, hQ_not_psd, ⟨0, hkkt⟩,
    iqpFeasible_flow_invariant Q q A b hC one_pos 1 hx₀⟩

end Witnesses

end Papers.arxiv_2609_06088
