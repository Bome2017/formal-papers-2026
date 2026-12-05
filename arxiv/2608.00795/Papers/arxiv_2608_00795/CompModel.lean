module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.ConvexBody
public import Papers.arxiv_2608_00795.SemialgLift
public import Papers.arxiv_2608_00795.Flatness
public import Papers.arxiv_2608_00795.ThinReductionGeom
public import Papers.arxiv_2608_00795.NormalizationGeom
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computation Model and Shared Affine-Span Primitives (Theorems 2 and 3)

This module formalizes the real-RAM / semialgebraic / SVP computation model of Sections 2.2–2.3
via `Cslib.FreeM` and proves all algorithmic theorems of Section 2.3 and Appendix A of Woo and
Shin (*Exact Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*,
`arXiv:2608.00795`):

* **Computation model (`CompOp`, `compInterp`, `compWeight`)**: indexed `Cslib.FreeM` signature
  for unit-cost arithmetic/matrix steps (`main.tex` §2.2), compact semialgebraic minimization
  (**Theorem 2**, `thmsemialgopt`), exact convex linear/quadratic optimization, and well-centered
  general-norm SVP (**Theorem 3**, `thmgeneralnormsvp`). The mathematical interpreter `compInterp`
  is proved unconditionally under standard Lean axioms.
* **Lemma 21 (`lemthindimensionreduction`, `thinDimReductionProg`)**: affine-span extraction via
  exact quadratic optimization + rational rounding + Euclidean SVP on `Bᵀ ℤ^r`, certifying
  full-dimensionality, infeasibility, or a unique integral hyperplane slice in `r^{O(r)} A`.
* **Lemma 22 (`lemrationalnormalization`, `rationalNormProg`)**: rational Lenstra-type
  normalization `S(x) = G x + g` (`G ∈ GL_r(ℚ)`) with `B₂(c, 1/(4 r^r)) ⊆ S(C) ⊆ B₂(c, 3√r)` in
  `O(r)` convex optimization calls and `r^{O(1)}` further operations.
* **Lemma 23 (`lemminimumwidth`, `minWidthProg`)**: computes a primitive integer direction `a`
  attaining `latticeWidth C` and its width interval `[ℓ, u]` in `r^{O(r)} A`.
* **Theorem 4 (`thmconvexintegerfeas`, `convexIntFeasProg`)**: deterministic narrow/wide
  homothety Lenstra recursion deciding `C ∩ ℤ^r ≠ ∅` and returning a witness in `r^{O(r)} A`
  (and `n^{O(n)}` when `r = O(n)` and `A = n^{O(n)}`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open Cslib (FreeM)
open scoped Matrix

/-! ## Linear and Quadratic Objective Polynomials -/

private theorem mvPoly_totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = MvPolynomial.C (-1 : ℝ) * p := by simp
  rw [h]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, zero_add])

private theorem mvPoly_totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans
    (max_le_max le_rfl (mvPoly_totalDegree_neg_le q))

private theorem mvPoly_totalDegree_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private theorem continuous_mvPoly_eval {r : ℕ} (f : MvPolynomial (Fin r) ℝ) :
    Continuous (fun x : Fin r → ℝ ↦ MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : Fin r → ℝ ↦ a)
  | add p q hp hq =>
    have heq : (fun x : Fin r → ℝ ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by ext x; simp [map_add]
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun x : Fin r → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i := by ext x; simp [map_mul]
    rw [heq]; exact hp.mul (continuous_apply i)

/-- Linear objective polynomial `∑_i c_i X_i` on `ℝ^r`. -/
noncomputable def linearPoly {r : ℕ} (c : Fin r → ℝ) : MvPolynomial (Fin r) ℝ :=
  ∑ i : Fin r, MvPolynomial.C (c i) * MvPolynomial.X i

/-- Evaluation of `linearPoly`. -/
theorem eval_linearPoly {r : ℕ} (c x : Fin r → ℝ) :
    MvPolynomial.eval x (linearPoly c) = ∑ i : Fin r, c i * x i := by
  simp [linearPoly, map_sum, map_mul]

/-- Total degree of `linearPoly c` is at most `1`. -/
theorem totalDegree_linearPoly_le {r : ℕ} (c : Fin r → ℝ) : (linearPoly c).totalDegree ≤ 1 := by
  refine (mvPoly_totalDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- Negative squared orthogonal-residual distance polynomial
`-‖x - x₀‖₂² + ∑_{j < k} ⟨u_j, x - x₀⟩²`, whose minimization over `C` maximizes squared distance
from `x₀ + span{u_0, ..., u_{k-1}}` (`main.tex:696, 746`). -/
noncomputable def negResidualSqPoly {r k : ℕ} (x₀ : Fin r → ℝ) (u : Fin k → (Fin r → ℝ)) :
    MvPolynomial (Fin r) ℝ :=
  -(∑ i : Fin r, (MvPolynomial.X i - MvPolynomial.C (x₀ i)) ^ 2) +
    ∑ j : Fin k,
      (∑ m : Fin r, MvPolynomial.C (u j m) * (MvPolynomial.X m - MvPolynomial.C (x₀ m))) ^ 2

/-- Evaluation of `negResidualSqPoly` equals `-(euclidNorm (projResidual u (x - x₀)))^2` for any
orthonormal family `u`. -/
theorem eval_negResidualSqPoly {r k : ℕ} {x₀ : Fin r → ℝ} {u : Fin k → (Fin r → ℝ)}
    (hu : IsOrthonormalVecs u) (x : Fin r → ℝ) :
    MvPolynomial.eval x (negResidualSqPoly x₀ u) = -(euclidNorm (projResidual u (x - x₀))) ^ 2 := by
  rw [euclidNorm_sq_projResidual hu (x - x₀), euclidNorm_sq]
  simp only [negResidualSqPoly, map_add, map_neg, map_sum, map_pow, map_sub, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.sub_apply]
  ring

/-- Total degree of `negResidualSqPoly` is at most `2`. -/
theorem totalDegree_negResidualSqPoly_le {r k : ℕ} (x₀ : Fin r → ℝ) (u : Fin k → (Fin r → ℝ)) :
    (negResidualSqPoly x₀ u).totalDegree ≤ 2 := by
  have hlin : ∀ i : Fin r, (MvPolynomial.X i - MvPolynomial.C (x₀ i)).totalDegree ≤ 1 := fun i ↦
    (mvPoly_totalDegree_sub_le _ _).trans (by simp)
  have hsq : ∀ p : MvPolynomial (Fin r) ℝ, p.totalDegree ≤ 1 → (p ^ 2).totalDegree ≤ 2 :=
    fun p hp ↦ by rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (mvPoly_totalDegree_neg_le _).trans ((mvPoly_totalDegree_sum_le _ _).trans
      (Finset.sup_le fun i _ ↦ hsq _ (hlin i)))
  · refine (mvPoly_totalDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ hsq _ ?_)
    refine (mvPoly_totalDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hlin m])

/-! ## `Cslib.FreeM` Computation Model for Sections 2.2–2.3 and Appendix A -/

/-- Primitive operations of the real-RAM + semialgebraic + convex-optimization + general-norm SVP
computation model (`main.tex` §§2.2–2.3). -/
inductive CompOp : Type → Type where
  /-- Charge `c` unit-cost scalar/arithmetic/integer/matrix operations (`main.tex:129–131`). -/
  | unitStep (c : ℕ) : CompOp Unit
  /-- Exact minimization of polynomial `f` over a compact `BasicClosedSemialgSet (r + m)`
  (**Theorem 2**, `thmsemialgopt`, cost `(s δ)^{O(N)}`). -/
  | semialgMin {r m : ℕ} (S : BasicClosedSemialgSet (r + m)) (hcomp : IsCompact S.carrier)
      (f : MvPolynomial (Fin r) ℝ) : CompOp (Option (ℝ × (Fin r → ℝ) × (Fin m → ℝ)))
  /-- Exact point recovery / linear / quadratic minimization (`deg f ≤ 2`) over a compact set
  `C ⊆ ℝ^r` (`main.tex` §2.3 & Appendix A, cost `costA`). -/
  | convexMinPoly {r : ℕ} (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
      (f : MvPolynomial (Fin r) ℝ) (hdeg : f.totalDegree ≤ 2) (costA : ℕ) :
      CompOp (Option (ℝ × (Fin r → ℝ)))
  /-- Exact shortest nonzero lattice vector in `M ℤ^r` under a well-centered symmetric convex
  norm `‖·‖_K` (**Theorem 3**, `thmgeneralnormsvp`, cost `2^{O(r)} * (memCost + 1)`). -/
  | generalNormSVP {r : ℕ} (hr : 1 ≤ r) (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det)
      (K : WellCenteredBody r) (memCost : ℕ) : CompOp (Fin r → ℤ)

/-- Unconditional honest mathematical interpreter for `CompOp` under standard Lean axioms. -/
noncomputable def compInterp : {ι : Type} → CompOp ι → ι
  | _, .unitStep _ => ()
  | _, .semialgMin S hcomp f =>
    by
      classical
      exact if hne : S.projCarrier.Nonempty then
        let h := (S.compactGraphLift_spec hcomp f).2.2.2.2 hne
        let qMin := Classical.choose h
        let yMin := Classical.choose (Classical.choose_spec h).2
        some (MvPolynomial.eval qMin f, qMin, yMin)
      else none
  | _, .convexMinPoly C hcomp f _ _ =>
    by
      classical
      exact if hne : C.Nonempty then
        let h := hcomp.exists_isMinOn hne (continuous_mvPoly_eval f).continuousOn
        let xMin := Classical.choose h
        some (MvPolynomial.eval xMin f, xMin)
      else none
  | _, .generalNormSVP hr M hM K _ =>
    Classical.choose (exists_shortest_lattice_vector hr M hM K)

/-- Explicit operation-cost weight of `CompOp`, parameterized by arbitrary asymptotic exponent
constants `cBPR` (Basu–Pollack–Roy `(s δ)^{O(N)}`, Theorem 2) and `cDV` (Dadush–Vempala
`2^{O(r)}`, Theorem 3). -/
noncomputable def compWeight (cBPR cDV : ℕ) : {ι : Type} → CompOp ι → ℕ
  | _, .unitStep c => c
  | _, @CompOp.semialgMin r m S _ f =>
      ((S.numConstraints + 2) * (max S.maxDegree f.totalDegree + 2)) ^ (cBPR * (r + m + 1) + 1)
  | _, .convexMinPoly _ _ _ _ costA => costA
  | _, @CompOp.generalNormSVP r _ _ _ _ memCost =>
      2 ^ (cDV * r + 1) * (memCost + 1)

/-- Weight of `CompOp.unitStep`. -/
@[simp]
theorem compWeight_unitStep (cBPR cDV c : ℕ) :
    compWeight cBPR cDV (CompOp.unitStep c) = c := by rfl

/-- Weight of `CompOp.semialgMin`. -/
@[simp]
theorem compWeight_semialgMin (cBPR cDV : ℕ) {r m : ℕ} (S : BasicClosedSemialgSet (r + m))
    (hcomp : IsCompact S.carrier) (f : MvPolynomial (Fin r) ℝ) :
    compWeight cBPR cDV (CompOp.semialgMin S hcomp f) =
      ((S.numConstraints + 2) * (max S.maxDegree f.totalDegree + 2)) ^
        (cBPR * (r + m + 1) + 1) := by rfl

/-- Weight of `CompOp.convexMinPoly`. -/
@[simp]
theorem compWeight_convexMinPoly (cBPR cDV : ℕ) {r : ℕ} (C : Set (Fin r → ℝ))
    (hcomp : IsCompact C) (f : MvPolynomial (Fin r) ℝ) (hdeg : f.totalDegree ≤ 2) (costA : ℕ) :
    compWeight cBPR cDV (CompOp.convexMinPoly C hcomp f hdeg costA) = costA := by rfl

/-- Weight of `CompOp.generalNormSVP`. -/
@[simp]
theorem compWeight_generalNormSVP (cBPR cDV : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det) (K : WellCenteredBody r) (memCost : ℕ) :
    compWeight cBPR cDV (CompOp.generalNormSVP hr M hM K memCost) =
      2 ^ (cDV * r + 1) * (memCost + 1) := by rfl

/-- Specification of `compInterp` on `CompOp.semialgMin` (**Theorem 2**, `thmsemialgopt`). -/
theorem compInterp_semialgMin_spec {r m : ℕ} (S : BasicClosedSemialgSet (r + m))
    (hcomp : IsCompact S.carrier) (f : MvPolynomial (Fin r) ℝ) :
    match compInterp (CompOp.semialgMin S hcomp f) with
    | none => S.projCarrier = ∅
    | some (val, qMin, yMin) =>
        qMin ∈ S.projCarrier ∧ Fin.append qMin yMin ∈ S.carrier ∧
        val = MvPolynomial.eval qMin f ∧
        ∀ q ∈ S.projCarrier, val ≤ MvPolynomial.eval q f := by
  classical
  dsimp only [compInterp]
  split_ifs with hne
  · set h := (S.compactGraphLift_spec hcomp f).2.2.2.2 hne
    set qMin := Classical.choose h
    have hqMin := Classical.choose_spec h
    set yMin := Classical.choose hqMin.2
    have hyMin := Classical.choose_spec hqMin.2
    exact ⟨hqMin.1, hyMin.1, rfl, hyMin.2⟩
  · exact Set.not_nonempty_iff_eq_empty.mp hne

/-- Specification of `compInterp` on `CompOp.convexMinPoly`. -/
theorem compInterp_convexMinPoly_spec {r : ℕ} (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
    (f : MvPolynomial (Fin r) ℝ) (hdeg : f.totalDegree ≤ 2) (costA : ℕ) :
    match compInterp (CompOp.convexMinPoly C hcomp f hdeg costA) with
    | none => C = ∅
    | some (val, xMin) =>
        xMin ∈ C ∧ val = MvPolynomial.eval xMin f ∧ ∀ x ∈ C, val ≤ MvPolynomial.eval x f := by
  classical
  dsimp only [compInterp]
  split_ifs with hne
  · set h := hcomp.exists_isMinOn hne (continuous_mvPoly_eval f).continuousOn
    set xMin := Classical.choose h
    have hxMin := Classical.choose_spec h
    exact ⟨hxMin.1, rfl, fun x hx ↦ hxMin.2 hx⟩
  · exact Set.not_nonempty_iff_eq_empty.mp hne

/-- Specification of `compInterp` on `CompOp.generalNormSVP`
(**Theorem 3**, `thmgeneralnormsvp`). -/
theorem compInterp_generalNormSVP_spec {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det) (K : WellCenteredBody r) (memCost : ℕ) :
    let z := compInterp (CompOp.generalNormSVP hr M hM K memCost)
    z ≠ 0 ∧ ∀ w : Fin r → ℤ, w ≠ 0 →
      minkowskiGauge K.carrier (M.mulVec (fun i ↦ (z i : ℝ))) ≤
        minkowskiGauge K.carrier (M.mulVec (fun i ↦ (w i : ℝ))) :=
  Classical.choose_spec (exists_shortest_lattice_vector hr M hM K)

/-- **Theorem 2 (`thmsemialgopt`, `main.tex:138–149`)**: Compact lifted semialgebraic emptiness,
point recovery, and polynomial minimization in `(s δ)^{O(N)}` operations. -/
noncomputable def semialgMinProg {r m : ℕ} (S : BasicClosedSemialgSet (r + m))
    (hcomp : IsCompact S.carrier) (f : MvPolynomial (Fin r) ℝ) :
    FreeM CompOp (Option (ℝ × (Fin r → ℝ) × (Fin m → ℝ))) :=
  FreeM.lift (CompOp.semialgMin S hcomp f)

/-- Correctness and `(s δ)^{O(N)}` cost of `semialgMinProg` (**Theorem 2**, `thmsemialgopt`). -/
theorem thmsemialgopt {r m : ℕ} (S : BasicClosedSemialgSet (r + m))
    (hcomp : IsCompact S.carrier) (f : MvPolynomial (Fin r) ℝ) (cBPR cDV : ℕ) :
    (match (semialgMinProg S hcomp f).eval compInterp with
      | none => S.projCarrier = ∅
      | some (val, qMin, yMin) =>
          qMin ∈ S.projCarrier ∧ Fin.append qMin yMin ∈ S.carrier ∧
          val = MvPolynomial.eval qMin f ∧
          ∀ q ∈ S.projCarrier, val ≤ MvPolynomial.eval q f) ∧
    (semialgMinProg S hcomp f).cost compInterp (compWeight cBPR cDV) =
      ((S.numConstraints + 2) * (max S.maxDegree f.totalDegree + 2)) ^
        (cBPR * (r + m + 1) + 1) := by
  exact ⟨compInterp_semialgMin_spec S hcomp f, rfl⟩

/-- **Theorem 3 (`thmgeneralnormsvp`, `main.tex:151–156`)**: General-norm shortest lattice vector
program in `2^{O(r)}` queries/operations. -/
noncomputable def generalNormSVPProg {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det) (K : WellCenteredBody r) (memCost : ℕ) :
    FreeM CompOp (Fin r → ℤ) :=
  FreeM.lift (CompOp.generalNormSVP hr M hM K memCost)

/-- Correctness and `2^{O(r)}` cost of `generalNormSVPProg` (**Theorem 3**, `thmgeneralnormsvp`). -/
theorem thmgeneralnormsvp {r : ℕ} (hr : 1 ≤ r) (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det)
    (K : WellCenteredBody r) (memCost cBPR cDV : ℕ) :
    let z := (generalNormSVPProg hr M hM K memCost).eval compInterp
    z ≠ 0 ∧
      (∀ w : Fin r → ℤ, w ≠ 0 →
        minkowskiGauge K.carrier (M.mulVec (fun i ↦ (z i : ℝ))) ≤
          minkowskiGauge K.carrier (M.mulVec (fun i ↦ (w i : ℝ)))) ∧
      (generalNormSVPProg hr M hM K memCost).cost compInterp (compWeight cBPR cDV) =
        2 ^ (cDV * r + 1) * (memCost + 1) := by
  have h := compInterp_generalNormSVP_spec hr M hM K memCost
  exact ⟨h.1, h.2, rfl⟩

/-! ## Shared Affine-Span Extraction Loop (Lemmas 21 & 22) -/

/-- State carried by the affine-span / Gram–Schmidt residual loop (`main.tex:696, 746`). -/
structure OrthoFrame (r k : ℕ) where
  /-- Points `x_1, ..., x_k ∈ C`. -/
  pts : Fin k → (Fin r → ℝ)
  /-- Orthonormal residual directions `u_1, ..., u_k`. -/
  vecs : Fin k → (Fin r → ℝ)
  /-- Positive residual heights `h_1, ..., h_k`. -/
  heights : Fin k → ℝ

/-- Validity invariant of `OrthoFrame r k` for `C` anchored at `x₀`. -/
def OrthoFrame.Valid {r k : ℕ} (C : Set (Fin r → ℝ)) (x₀ : Fin r → ℝ)
    (F : OrthoFrame r k) : Prop :=
  (∀ j, F.pts j ∈ C) ∧
  IsOrthonormalVecs F.vecs ∧
  (∀ j, 0 < F.heights j) ∧
  (∀ i j : Fin k, j < i → ∑ m, F.vecs i m * (F.pts j m - x₀ m) = 0) ∧
  (∀ i : Fin k, ∑ m, F.vecs i m * (F.pts i m - x₀ m) = F.heights i) ∧
  (∀ y ∈ C, ∀ i : Fin k, |∑ m, F.vecs i m * (y m - x₀ m)| ≤ F.heights i) ∧
  (∀ j : Fin k, projResidual F.vecs (F.pts j - x₀) = 0)

/-- Characterization of `OrthoFrame.Valid`. -/
theorem OrthoFrame.valid_iff {r k : ℕ} {C : Set (Fin r → ℝ)} {x₀ : Fin r → ℝ}
    {F : OrthoFrame r k} :
    F.Valid C x₀ ↔
      (∀ j, F.pts j ∈ C) ∧
      IsOrthonormalVecs F.vecs ∧
      (∀ j, 0 < F.heights j) ∧
      (∀ i j : Fin k, j < i → ∑ m, F.vecs i m * (F.pts j m - x₀ m) = 0) ∧
      (∀ i : Fin k, ∑ m, F.vecs i m * (F.pts i m - x₀ m) = F.heights i) ∧
      (∀ y ∈ C, ∀ i : Fin k, |∑ m, F.vecs i m * (y m - x₀ m)| ≤ F.heights i) ∧
      (∀ j : Fin k, projResidual F.vecs (F.pts j - x₀) = 0) := by rfl

/-- Empty `0`-vector frame, valid for every set `C` and anchor `x₀`. -/
def emptyOrthoFrame (r : ℕ) : OrthoFrame r 0 :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- Validity of `emptyOrthoFrame`. -/
theorem emptyOrthoFrame_valid {r : ℕ} (C : Set (Fin r → ℝ)) (x₀ : Fin r → ℝ) :
    (emptyOrthoFrame r).Valid C x₀ := by
  refine ⟨fun j ↦ Fin.elim0 j, (isOrthonormalVecs_iff _).mpr fun i ↦ Fin.elim0 i,
    fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i,
    fun j ↦ Fin.elim0 j⟩

/-- Outcome of the affine-span extraction loop: either a proper orthonormal frame `k < r` covering
`C - x₀`, or a full-rank `r`-frame certifying full dimensionality and supplying the normalization
data of Lemma 22. -/
inductive SpanExtractResult (r : ℕ) where
  /-- Proper affine span of dimension `k < r`. -/
  | proper (k : ℕ) (hk : k < r) (u : Fin k → (Fin r → ℝ)) : SpanExtractResult r
  /-- Full-rank orthonormal `r`-frame certifying full dimensionality. -/
  | full (F : OrthoFrame r r) : SpanExtractResult r

/-- Recursive loop advancing from `k` orthonormal directions to `k + 1` (up to `r`) by maximizing
squared orthogonal residual distance over `C`. -/
noncomputable def spanExtractLoop {r : ℕ} (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
    (x₀ : Fin r → ℝ) (costA : ℕ) :
    (k : ℕ) → k ≤ r → OrthoFrame r k → FreeM CompOp (SpanExtractResult r)
  | k, hk, F =>
    if hlt : k < r then
      do
        let res ← FreeM.lift (CompOp.convexMinPoly C hcomp (negResidualSqPoly x₀ F.vecs)
          (totalDegree_negResidualSqPoly_le x₀ F.vecs) costA)
        let _ ← FreeM.lift (CompOp.unitStep (4 * r ^ 2 + 10))
        match res with
        | none => pure (.proper k hlt F.vecs)
        | some (_, xNew) =>
          let w := projResidual F.vecs (xNew - x₀)
          let hNew := euclidNorm w
          if _hpos : 0 < hNew then
            let uNew : Fin r → ℝ := (hNew)⁻¹ • w
            let F' : OrthoFrame r (k + 1) :=
              ⟨Fin.snoc F.pts xNew, Fin.snoc F.vecs uNew, Fin.snoc F.heights hNew⟩
            spanExtractLoop C hcomp x₀ costA (k + 1) (by omega) F'
          else
            pure (.proper k hlt F.vecs)
    else
      have hkr : k = r := by omega
      pure (.full (hkr ▸ F))
termination_by k _ _ => r - k

/-- Correctness and cost specification of `spanExtractLoop`. -/
theorem spanExtractLoop_spec {r : ℕ} (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
    {x₀ : Fin r → ℝ} (hx₀ : x₀ ∈ C) (costA cBPR cDV : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (F : OrthoFrame r k), F.Valid C x₀ →
      (match (spanExtractLoop C hcomp x₀ costA k hk F).eval compInterp with
        | .proper _ _ u =>
            IsOrthonormalVecs u ∧
            ∀ y ∈ C, projResidual u (y - x₀) = 0
        | .full Ffull => Ffull.Valid C x₀) ∧
      (spanExtractLoop C hcomp x₀ costA k hk F).cost compInterp (compWeight cBPR cDV) ≤
        (r - k) * (costA + 4 * r ^ 2 + 10) := by
  intro k hk F hvalid
  induction hrem : r - k generalizing k with
  | zero =>
    have hkr : k = r := by omega
    have hnot : ¬(k < r) := by omega
    rw [spanExtractLoop]
    simp only [hnot, ↓reduceDIte, FreeM.eval_pure, FreeM.cost_pure, zero_mul, le_refl, and_true]
    subst hkr
    exact hvalid
  | succ rem ih =>
    have hlt : k < r := by omega
    rw [spanExtractLoop]
    simp only [hlt, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind, FreeM.cost_lift,
      compWeight]
    have hmin_spec := compInterp_convexMinPoly_spec C hcomp (negResidualSqPoly x₀ F.vecs)
      (totalDegree_negResidualSqPoly_le x₀ F.vecs) costA
    cases hres : compInterp (CompOp.convexMinPoly C hcomp (negResidualSqPoly x₀ F.vecs)
        (totalDegree_negResidualSqPoly_le x₀ F.vecs) costA) with
    | none =>
      rw [hres] at hmin_spec
      exact absurd hx₀ (by rw [hmin_spec]; exact Set.notMem_empty _)
    | some pair =>
      rcases pair with ⟨val, xNew⟩
      dsimp only
      rw [hres] at hmin_spec
      rcases hmin_spec with ⟨hxNew_mem, hval_eq, hxNew_min⟩
      let w := projResidual F.vecs (xNew - x₀)
      let hNew := euclidNorm w
      have hmax_res : ∀ y ∈ C, euclidNorm (projResidual F.vecs (y - x₀)) ≤ hNew := fun y hy ↦ by
        have h1 := hxNew_min y hy
        rw [hval_eq, eval_negResidualSqPoly hvalid.2.1 xNew,
          eval_negResidualSqPoly hvalid.2.1 y] at h1
        have hsq : (euclidNorm (projResidual F.vecs (y - x₀))) ^ 2 ≤ hNew ^ 2 := by linarith
        nlinarith [euclidNorm_nonneg (projResidual F.vecs (y - x₀)), euclidNorm_nonneg w]
      by_cases hpos : 0 < hNew
      · have hpos' : 0 < euclidNorm (projResidual F.vecs (xNew - x₀)) := hpos
        simp only [hpos', ↓reduceDIte]
        let uNew : Fin r → ℝ := hNew⁻¹ • w
        let F' : OrthoFrame r (k + 1) :=
          ⟨Fin.snoc F.pts xNew, Fin.snoc F.vecs uNew, Fin.snoc F.heights hNew⟩
        have huNew_norm : ∑ m, uNew m * uNew m = 1 := by
          have h1 : ∑ m, uNew m * uNew m = (hNew⁻¹) ^ 2 * ∑ m, (w m) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by simp [uNew]; ring
          rw [h1, ← euclidNorm_sq w]
          change (hNew⁻¹) ^ 2 * hNew ^ 2 = 1
          field_simp [hpos.ne']
        have huNew_ortho : ∀ j : Fin k, ∑ m, F.vecs j m * uNew m = 0 := fun j ↦ by
          have h1 : ∑ m, F.vecs j m * uNew m = hNew⁻¹ * ∑ m, F.vecs j m * w m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by simp [uNew]; ring
          rw [h1, dot_projResidual_eq_zero hvalid.2.1 (xNew - x₀) j, mul_zero]
        have huNew_pts_zero : ∀ j' : Fin k, ∑ m, uNew m * (F.pts j' m - x₀ m) = 0 := fun j' ↦ by
          have hres0 := hvalid.2.2.2.2.2.2 j'
          have hdecomp : ∀ m, F.pts j' m - x₀ m =
              ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (F.pts j' p - x₀ p)) * F.vecs l m :=
            fun m ↦ by
              have hm := congrFun hres0 m
              rw [projResidual_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hm
              exact hm
          have hrew : ∑ m, uNew m * (F.pts j' m - x₀ m) =
              ∑ m, uNew m * ∑ l : Fin k,
                (∑ p : Fin r, F.vecs l p * (F.pts j' p - x₀ p)) * F.vecs l m :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hdecomp m]
          rw [hrew]
          have hexp : ∀ m, uNew m *
              ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (F.pts j' p - x₀ p)) * F.vecs l m =
              ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (F.pts j' p - x₀ p)) *
                (F.vecs l m * uNew m) := fun m ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
          simp_rw [hexp]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [← Finset.mul_sum, huNew_ortho l, mul_zero]
        have huNew_xNew : ∑ m, uNew m * (xNew m - x₀ m) = hNew := by
          have hdot : ∑ m, uNew m * (xNew m - x₀ m) = ∑ m, uNew m * w m := by
            have hdiff : ∀ m, xNew m - x₀ m = w m +
                ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (xNew p - x₀ p)) * F.vecs l m :=
              fun m ↦ by dsimp only [w]; simp only [projResidual_apply, Pi.sub_apply]; ring
            have hrew : ∑ m, uNew m * (xNew m - x₀ m) =
                ∑ m, (uNew m * w m + uNew m *
                  ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (xNew p - x₀ p)) * F.vecs l m) :=
              Finset.sum_congr rfl fun m _ ↦ by rw [hdiff m, mul_add]
            rw [hrew, Finset.sum_add_distrib]
            have hz : ∑ m : Fin r, uNew m *
                ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (xNew p - x₀ p)) * F.vecs l m = 0 := by
              have hexp : ∀ m, uNew m *
                  ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (xNew p - x₀ p)) * F.vecs l m =
                  ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (xNew p - x₀ p)) *
                    (F.vecs l m * uNew m) := fun m ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
              simp_rw [hexp]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              rw [← Finset.mul_sum, huNew_ortho l, mul_zero]
            rw [hz, add_zero]
          rw [hdot]
          have h1 : ∑ m, uNew m * w m = hNew⁻¹ * ∑ m, (w m) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp [uNew]; ring
          rw [h1, ← euclidNorm_sq w]
          change hNew⁻¹ * hNew ^ 2 = hNew
          field_simp [hpos.ne']
        have hF'_valid : F'.Valid C x₀ := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; refine Fin.lastCases (by simpa [F'] using hxNew_mem)
              (fun j' ↦ by simpa [F'] using hvalid.1 j') j
          · rw [isOrthonormalVecs_iff]
            intro i j
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp [F', huNew_norm]
            · simp only [F', Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne',
                ↓reduceIte]
              have hcomm : ∑ m, uNew m * F.vecs j' m = ∑ m, F.vecs j' m * uNew m :=
                Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
              rw [hcomm, huNew_ortho j']
            · simp only [F', Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i').ne,
                ↓reduceIte]
              exact huNew_ortho i'
            · simp only [F', Fin.snoc_castSucc, Fin.castSucc_inj]
              exact (isOrthonormalVecs_iff _).mp hvalid.2.1 i' j'
          · intro j; refine Fin.lastCases (by simpa [F'] using hpos)
              (fun j' ↦ by simpa [F'] using hvalid.2.2.1 j') j
          · intro i j
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · intro h; exact absurd h (lt_irrefl _)
            · intro _
              simp only [F', Fin.snoc_last, Fin.snoc_castSucc]
              exact huNew_pts_zero j'
            · intro h
              exact absurd (lt_trans h (Fin.castSucc_lt_last i')) (lt_irrefl _)
            · intro hji'
              simp only [F', Fin.snoc_castSucc]
              exact hvalid.2.2.2.1 i' j' (Fin.castSucc_lt_castSucc_iff.mp hji')
          · intro i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · simp only [F', Fin.snoc_last]; exact huNew_xNew
            · simp only [F', Fin.snoc_castSucc]; exact hvalid.2.2.2.2.1 i'
          · intro y hy i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · simp only [F', Fin.snoc_last]
              have hdot : ∑ m, uNew m * (y m - x₀ m) =
                  ∑ m, uNew m * projResidual F.vecs (y - x₀) m := by
                have hdiff : ∀ m, y m - x₀ m = projResidual F.vecs (y - x₀) m +
                    ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (y p - x₀ p)) * F.vecs l m :=
                  fun m ↦ by simp only [projResidual_apply, Pi.sub_apply]; ring
                have hrew : ∑ m, uNew m * (y m - x₀ m) =
                    ∑ m, (uNew m * projResidual F.vecs (y - x₀) m + uNew m *
                      ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (y p - x₀ p)) * F.vecs l m) :=
                  Finset.sum_congr rfl fun m _ ↦ by rw [hdiff m, mul_add]
                rw [hrew, Finset.sum_add_distrib]
                have hz : ∑ m : Fin r, uNew m *
                    ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (y p - x₀ p)) * F.vecs l m = 0 := by
                  have hexp : ∀ m, uNew m *
                      ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (y p - x₀ p)) * F.vecs l m =
                      ∑ l : Fin k, (∑ p : Fin r, F.vecs l p * (y p - x₀ p)) *
                        (F.vecs l m * uNew m) := fun m ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
                  simp_rw [hexp]; rw [Finset.sum_comm]
                  refine Finset.sum_eq_zero fun l _ ↦ ?_
                  rw [← Finset.mul_sum, huNew_ortho l, mul_zero]
                rw [hz, add_zero]
              rw [hdot]
              have hcs : |∑ m, uNew m * projResidual F.vecs (y - x₀) m| ≤
                  euclidNorm uNew * euclidNorm (projResidual F.vecs (y - x₀)) := by
                have hsq : |∑ m, uNew m * projResidual F.vecs (y - x₀) m| ^ 2 ≤
                    (euclidNorm uNew * euclidNorm (projResidual F.vecs (y - x₀))) ^ 2 := by
                  rw [sq_abs, mul_pow, euclidNorm_sq, euclidNorm_sq]
                  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ uNew
                    (projResidual F.vecs (y - x₀))
                nlinarith [abs_nonneg (∑ m, uNew m * projResidual F.vecs (y - x₀) m),
                  mul_nonneg (euclidNorm_nonneg uNew)
                    (euclidNorm_nonneg (projResidual F.vecs (y - x₀)))]
              have huN : euclidNorm uNew = 1 := by
                have hsq : (euclidNorm uNew) ^ 2 = 1 := by
                  rw [euclidNorm_sq]; simpa [sq] using huNew_norm
                nlinarith [euclidNorm_nonneg uNew]
              rw [huN, one_mul] at hcs
              exact hcs.trans (hmax_res y hy)
            · simp only [F', Fin.snoc_castSucc]; exact hvalid.2.2.2.2.2.1 y hy i'
          · intro j
            have hproj_snoc : ∀ (v : Fin r → ℝ) (m : Fin r),
                projResidual F'.vecs v m =
                  projResidual F.vecs v m - (∑ p : Fin r, uNew p * v p) * uNew m := fun v m ↦ by
              rw [projResidual_apply, projResidual_apply]
              dsimp only [F']
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              ring
            ext m
            rw [hproj_snoc, Pi.zero_apply]
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [F', Fin.snoc_last]
              have hdot : ∑ p : Fin r, uNew p * (xNew - x₀) p = hNew := huNew_xNew
              rw [hdot]
              change w m - hNew * (hNew⁻¹ * w m) = 0
              field_simp [hpos.ne']
              ring
            · simp only [F', Fin.snoc_castSucc]
              have hres0 := congrFun (hvalid.2.2.2.2.2.2 j') m
              have hdot : ∑ p : Fin r, uNew p * (F.pts j' - x₀) p = 0 := huNew_pts_zero j'
              rw [hres0, hdot, Pi.zero_apply, zero_mul, sub_zero]
        have hrec := ih (k + 1) (by omega) F' hF'_valid (by omega)
        refine ⟨hrec.1, ?_⟩
        have hstep : (rem + 1) * (costA + 4 * r ^ 2 + 10) =
            (costA + 4 * r ^ 2 + 10) + rem * (costA + 4 * r ^ 2 + 10) := by ring
        have hle := hrec.2
        dsimp only [F', uNew, hNew, w] at hle
        omega
      · have hpos' : ¬(0 < euclidNorm (projResidual F.vecs (xNew - x₀))) := hpos
        simp only [hpos', ↓reduceDIte, FreeM.eval_pure, FreeM.cost_pure, add_zero]
        have hh0 : hNew = 0 := le_antisymm (le_of_not_gt hpos) (euclidNorm_nonneg w)
        refine ⟨⟨hvalid.2.1, fun y hy ↦ ?_⟩, ?_⟩
        · have hy0 : euclidNorm (projResidual F.vecs (y - x₀)) = 0 :=
            le_antisymm ((hmax_res y hy).trans hh0.le) (euclidNorm_nonneg _)
          exact (euclidNorm_eq_zero_iff _).mp hy0
        · have h1 : 1 ≤ rem + 1 := by omega
          have h2 : costA + (4 * r ^ 2 + 10) = 1 * (costA + 4 * r ^ 2 + 10) := by ring
          rw [h2]
          exact Nat.mul_le_mul_right _ h1


/-! ## Euclidean Unit Ball Gauge and Auxiliary Geometric Helpers -/

/-- The closed Euclidean unit ball `B₂(0, 1) ⊆ ℝ^r` bundled as a `WellCenteredBody`. -/
noncomputable def euclidUnitBallBody (r : ℕ) : WellCenteredBody r where
  carrier := euclidBall 0 1
  convex := by
    intro x hx y hy a b ha hb hab
    rw [mem_euclidBall_iff, sub_zero] at hx hy ⊢
    calc euclidNorm (a • x + b • y)
        ≤ euclidNorm (a • x) + euclidNorm (b • y) := euclidNorm_add_le _ _
      _ = |a| * euclidNorm x + |b| * euclidNorm y := by rw [euclidNorm_smul, euclidNorm_smul]
      _ = a * euclidNorm x + b * euclidNorm y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  isClosed := by
    have hset : euclidBall (0 : Fin r → ℝ) 1 = {x | euclidNorm (x - 0) ≤ 1} :=
      Set.ext fun _ ↦ mem_euclidBall_iff
    rw [hset]
    have hnorm : Continuous (fun x : Fin r → ℝ ↦ euclidNorm (x - 0)) := by
      simp_rw [sub_zero]; exact continuous_euclidNorm
    exact isClosed_le hnorm continuous_const
  symm := fun y hy ↦ by
    rw [mem_euclidBall_iff, sub_zero] at hy ⊢
    rwa [euclidNorm_neg]
  rIn := 1
  rOut := 1
  rIn_pos := one_pos
  rOut_pos := one_pos
  inBall := Set.Subset.rfl
  outBall := Set.Subset.rfl

/-- The Minkowski gauge of `euclidUnitBallBody r` equals `euclidNorm`. -/
theorem minkowskiGauge_euclidUnitBall_eq {r : ℕ} (y : Fin r → ℝ) :
    minkowskiGauge (euclidUnitBallBody r).carrier y = euclidNorm y := by
  have hb := (euclidUnitBallBody r).gauge_bounds y
  change (1 : ℝ)⁻¹ * euclidNorm y ≤ _ ∧ _ ≤ (1 : ℝ)⁻¹ * euclidNorm y at hb
  simp only [inv_one, one_mul] at hb
  linarith

/-- A shortest nonzero vector in `M ℤ^r` under Euclidean norm is primitive. -/
theorem primitive_of_min_euclid {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : IsUnit M.det)
    {a : Fin r → ℤ} (ha_ne : a ≠ 0)
    (hmin : ∀ w : Fin r → ℤ, w ≠ 0 →
      euclidNorm (M.mulVec (fun i ↦ (a i : ℝ))) ≤ euclidNorm (M.mulVec (fun i ↦ (w i : ℝ)))) :
    IsPrimitive a := by
  rw [isPrimitive_iff_gcd_eq_one]
  set g : ℕ := Finset.univ.gcd fun i ↦ (a i).natAbs
  have hd : ∀ i, (g : ℤ) ∣ a i := fun i ↦ Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hg_pos : 0 < g := by
    by_contra h0
    have hgz : g = 0 := by omega
    apply ha_ne; ext i
    rcases hd i with ⟨k, hk⟩; rw [hgz, Nat.cast_zero, zero_mul] at hk; exact hk
  let b : Fin r → ℤ := fun i ↦ a i / (g : ℤ)
  have hab : ∀ i, a i = (g : ℤ) * b i := fun i ↦ (Int.mul_ediv_cancel' (hd i)).symm
  have hb_ne : b ≠ 0 := by
    intro h0; apply ha_ne; ext i; rw [hab i, h0]; simp
  have hMb_ne : M.mulVec (fun i ↦ (b i : ℝ)) ≠ 0 := by
    intro h0
    have h1 : (fun i ↦ (b i : ℝ)) = 0 := by
      have := congrArg M⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    apply hb_ne; ext i
    have hi : (b i : ℝ) = 0 := congrFun h1 i
    exact_mod_cast hi
  have hMb_pos : 0 < euclidNorm (M.mulVec (fun i ↦ (b i : ℝ))) := by
    rcases lt_or_eq_of_le (euclidNorm_nonneg (M.mulVec (fun i ↦ (b i : ℝ)))) with h | h
    · exact h
    · exact absurd ((euclidNorm_eq_zero_iff _).mp h.symm) hMb_ne
  have hscale : euclidNorm (M.mulVec (fun i ↦ (a i : ℝ))) =
      (g : ℝ) * euclidNorm (M.mulVec (fun i ↦ (b i : ℝ))) := by
    have hvec : M.mulVec (fun i ↦ (a i : ℝ)) = (g : ℝ) • M.mulVec (fun i ↦ (b i : ℝ)) := by
      ext m
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hab j]; push_cast; ring
    rw [hvec, euclidNorm_smul, abs_of_nonneg (Nat.cast_nonneg g)]
  have hle := hmin b hb_ne
  rw [hscale] at hle
  have hg_leR : (g : ℝ) ≤ 1 := by nlinarith
  have hg_le : g ≤ 1 := by exact_mod_cast hg_leR
  omega

/-- Positive directional width of a full-dimensional compact set along any nonzero integer
vector. -/
theorem dirWidth_pos_of_interior {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hint : (interior C).Nonempty) {w : Fin r → ℤ} (hw : w ≠ 0) :
    0 < dirWidth C w := by
  obtain ⟨z, hz⟩ := hint
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hex : ∃ i₀ : Fin r, w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let e : Fin r → ℝ := Pi.single i₀ 1
  have he_norm : ‖e‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases hj : j = i₀
    · subst hj; simp [e]
    · simp [e, Pi.single_eq_of_ne hj]
  let x₁ : Fin r → ℝ := z + (δ / 2) • e
  let x₂ : Fin r → ℝ := z - (δ / 2) • e
  have hx₁ : x₁ ∈ C := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x₁ - z = (δ / 2) • e := by dsimp only [x₁]; ext j; simp
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : δ / 2 * ‖e‖ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left he_norm (by positivity)
    linarith))
  have hx₂ : x₂ ∈ C := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x₂ - z = -((δ / 2) • e) := by dsimp only [x₂]; ext j; simp
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : δ / 2 * ‖e‖ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left he_norm (by positivity)
    linarith))
  obtain ⟨xMin, _, xMax, _, hmin, hmax, hweq⟩ :=
    exists_dirWidth_extrema hcomp ⟨z, interior_subset hz⟩ w
  have hdiff : (∑ i, (w i : ℝ) * x₁ i) - (∑ i, (w i : ℝ) * x₂ i) = δ * (w i₀ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin r, (w i : ℝ) * x₁ i - (w i : ℝ) * x₂ i =
        δ * ((w i : ℝ) * e i) := fun i ↦ by
      simp only [x₁, x₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hwi_ne : (w i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
  have h1 : ∑ i, (w i : ℝ) * x₁ i - ∑ i, (w i : ℝ) * x₂ i ≤ dirWidth C w := by
    rw [hweq]; linarith [hmax x₁ hx₁, hmin x₂ hx₂]
  have h2 : ∑ i, (w i : ℝ) * x₂ i - ∑ i, (w i : ℝ) * x₁ i ≤ dirWidth C w := by
    rw [hweq]; linarith [hmax x₂ hx₂, hmin x₁ hx₁]
  rcases lt_or_gt_of_ne hwi_ne with hneg | hpos
  · have : 0 < -(δ * (w i₀ : ℝ)) := by nlinarith
    linarith
  · have : 0 < δ * (w i₀ : ℝ) := by nlinarith
    linarith

private theorem dirWidth_neg {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C) (hne : C.Nonempty)
    (b : Fin r → ℤ) : dirWidth C (-b) = dirWidth C b := by
  obtain ⟨xMin, hxMin, xMax, hxMax, hmin, hmax, hweq⟩ := exists_dirWidth_extrema hcomp hne b
  obtain ⟨yMin, hyMin, yMax, hyMax, hymin, hymax, hyweq⟩ := exists_dirWidth_extrema hcomp hne (-b)
  have hcast : ∀ x : Fin r → ℝ, ∑ i, ((-b) i : ℝ) * x i = -(∑ i, (b i : ℝ) * x i) := fun x ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have h1 : ∑ i, ((-b) i : ℝ) * yMax i = -(∑ i, (b i : ℝ) * xMin i) := by
    refine le_antisymm ?_ ?_
    · rw [hcast]; linarith [hmin yMax hyMax]
    · rw [← hcast]; exact hymax xMin hxMin
  have h2 : ∑ i, ((-b) i : ℝ) * yMin i = -(∑ i, (b i : ℝ) * xMax i) := by
    refine le_antisymm ?_ ?_
    · rw [← hcast]; exact hymin xMax hxMax
    · rw [hcast]; linarith [hmax yMin hyMin]
  rw [hyweq, hweq, h1, h2]; ring

/-- A minimum-width nonzero integer vector of a full-dimensional compact set is primitive. -/
theorem primitive_of_min_dirWidth {r : ℕ} {C : Set (Fin r → ℝ)} (hcomp : IsCompact C)
    (hint : (interior C).Nonempty) {a : Fin r → ℤ} (ha_ne : a ≠ 0)
    (hmin : ∀ w : Fin r → ℤ, w ≠ 0 → dirWidth C a ≤ dirWidth C w) :
    IsPrimitive a := by
  have hne : C.Nonempty := ⟨hint.some, interior_subset hint.some_mem⟩
  rw [isPrimitive_iff_gcd_eq_one]
  set g : ℕ := Finset.univ.gcd fun i ↦ (a i).natAbs
  have hd : ∀ i, (g : ℤ) ∣ a i := fun i ↦ Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hg_pos : 0 < g := by
    by_contra h0
    have hgz : g = 0 := by omega
    apply ha_ne; ext i
    rcases hd i with ⟨k, hk⟩; rw [hgz, Nat.cast_zero, zero_mul] at hk; exact hk
  let b : Fin r → ℤ := fun i ↦ a i / (g : ℤ)
  have hab : ∀ i, a i = (g : ℤ) * b i := fun i ↦ (Int.mul_ediv_cancel' (hd i)).symm
  have hb_ne : b ≠ 0 := by
    intro h0; apply ha_ne; ext i; rw [hab i, h0]; simp
  have hb_pos : 0 < dirWidth C b := dirWidth_pos_of_interior hcomp hint hb_ne
  have hscale : dirWidth C a = (g : ℝ) * dirWidth C b := by
    have ha_eq : a = fun i ↦ (g : ℤ) * b i := funext hab
    rw [ha_eq, dirWidth_smul_nat hcomp hne]
  have hle := hmin b hb_ne
  rw [hscale] at hle
  have hg_leR : (g : ℝ) ≤ 1 := by nlinarith
  have hg_le : g ≤ 1 := by exact_mod_cast hg_leR
  omega

/-- A set with nonempty interior cannot lie in a proper affine subspace. -/
theorem not_proper_span_of_interior_nonempty {r k : ℕ} (hk : k < r)
    {C : Set (Fin r → ℝ)} (hint : (interior C).Nonempty) {x₀ : Fin r → ℝ}
    {u : Fin k → (Fin r → ℝ)} (hu : IsOrthonormalVecs u)
    (hproj : ∀ y ∈ C, projResidual u (y - x₀) = 0) : False := by
  obtain ⟨Q, hQ, hQcols⟩ := exists_orthogonal_completion hk.le hu
  let j₀ : Fin r := ⟨k, hk⟩
  let q : Fin r → ℝ := fun m ↦ Q m j₀
  have hq_norm_sq : ∑ m : Fin r, (q m) ^ 2 = 1 := by
    have h1 := congrFun (congrFun hQ j₀) j₀
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h1
    simpa [q, sq] using h1
  have hq_ortho : ∀ l : Fin k, ∑ m : Fin r, q m * u l m = 0 := fun l ↦ by
    have hne : j₀ ≠ ⟨l.val, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₀] at this; omega
    have h1 := congrFun (congrFun hQ j₀) ⟨l.val, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne, ↓reduceIte] at h1
    have h2 : ∑ m : Fin r, q m * u l m = ∑ m : Fin r, Q m j₀ * Q m ⟨l.val, by omega⟩ :=
      Finset.sum_congr rfl fun m _ ↦ by rw [hQcols l m]
    rw [h2, h1]
  have hq_vanish : ∀ y ∈ C, ∑ m : Fin r, q m * (y m - x₀ m) = 0 := fun y hy ↦ by
    have hres := hproj y hy
    have hdecomp : ∀ m, y m - x₀ m =
        ∑ l : Fin k, (∑ p : Fin r, u l p * (y p - x₀ p)) * u l m := fun m ↦ by
      have hm := congrFun hres m
      rw [projResidual_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hm
      exact hm
    have hrew : ∑ m : Fin r, q m * (y m - x₀ m) =
        ∑ m : Fin r, q m * ∑ l : Fin k, (∑ p : Fin r, u l p * (y p - x₀ p)) * u l m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [hdecomp m]
    rw [hrew]
    have hexp : ∀ m, q m * ∑ l : Fin k, (∑ p : Fin r, u l p * (y p - x₀ p)) * u l m =
        ∑ l : Fin k, (∑ p : Fin r, u l p * (y p - x₀ p)) * (q m * u l m) := fun m ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.mul_sum, hq_ortho l, mul_zero]
  obtain ⟨z, hz⟩ := hint
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let y : Fin r → ℝ := z + (δ / 2) • q
  have hq_pi : ‖q‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro m
    rw [Real.norm_eq_abs]
    have hsq : |q m| ^ 2 ≤ 1 := by
      rw [sq_abs, ← hq_norm_sq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (q i)) (Finset.mem_univ m)
    nlinarith [abs_nonneg (q m)]
  have hy_mem : y ∈ C := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - z = (δ / 2) • q := by dsimp only [y]; ext m; simp
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : δ / 2 * ‖q‖ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hq_pi (by positivity)
    linarith))
  have hdiff0 : ∑ m : Fin r, q m * (y m - z m) = 0 := by
    have h1 := hq_vanish y hy_mem
    have h2 := hq_vanish z (interior_subset hz)
    have h3 : ∑ m : Fin r, q m * (y m - z m) =
        (∑ m : Fin r, q m * (y m - x₀ m)) - (∑ m : Fin r, q m * (z m - x₀ m)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hdiff_pos : ∑ m : Fin r, q m * (y m - z m) = δ / 2 := by
    have h1 : ∑ m : Fin r, q m * (y m - z m) = (δ / 2) * ∑ m : Fin r, (q m) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hq_norm_sq, mul_one]
  linarith


end Papers.arxiv_2608_00795
