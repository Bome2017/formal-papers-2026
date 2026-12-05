module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2610_17127.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme

/-!
# Standard Simplex Oracle Obstruction for Variational Inequality Gap Accuracy

This module formalizes the classical sparsity lower bound on the standard probability simplex
$K_d = \mathrm{conv}\{e_1, \dots, e_d\} \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
barycenter $u_d = d^{-1}(1, \dots, 1)$ and identity-shift operator $\Phi_d(x) = x - u_d$, showing
that any method initialized at a vertex of $K_d$ that outputs a convex combination of that starting
vertex and $t$ vertices returned by a vertex-returning linear minimization oracle obeys explicit
squared-distance, dual-gap, Frank--Wolfe-gap, and oracle-call lower bounds under standard Lean
axioms (`arXiv:2610.17127`).

## Main declarations

- `Papers.arxiv_2610_17127.simplexBasisVec`, `Papers.arxiv_2610_17127.simplexPolytope`,
  `Papers.arxiv_2610_17127.simplexCenter`, `Papers.arxiv_2610_17127.simplexOperator`:
  canonical standard basis vectors $e_i$, standard simplex $K_d$, barycenter $u_d$, and shifted
  identity operator $\Phi_d(x) = x - u_d$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2610_17127.isPolytope_simplexPolytope`,
  `Papers.arxiv_2610_17127.mem_simplexPolytope_iff`,
  `Papers.arxiv_2610_17127.extremePoints_simplexPolytope`,
  `Papers.arxiv_2610_17127.viSolutionSet_simplexOperator`,
  `Papers.arxiv_2610_17127.lipschitzWith_one_simplexOperator`,
  `Papers.arxiv_2610_17127.isStronglyMonotoneOperatorOn_simplexOperator`,
  `Papers.arxiv_2610_17127.diam_simplexPolytope`: geometric, regularity, monotonicity, solution
  uniqueness, and diameter properties of $(K_d, \Phi_d)$.
- `Papers.arxiv_2610_17127.dualGap_simplexOperator`: exact dual (Minty) gap identity
  $G(y) = \frac{1}{4}\|y - u_d\|^2$ on $K_d$.
- `Papers.arxiv_2610_17127.simplex_sq_dist_lower_bound`,
  `Papers.arxiv_2610_17127.simplex_gap_lower_bounds`,
  `Papers.arxiv_2610_17127.simplex_lmo_calls_lower_bound`,
  `Papers.arxiv_2610_17127.simplex_oracle_obstruction`: sparsity lower bounds on squared distance
  to $u_d$, dual and Frank--Wolfe gaps, and required vertex-LMO calls.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `prop:simplex-oracle` (L1401–1437),
  `\eqref{eq:simplex-distance-lower}` (L1415–1416), and `\eqref{eq:simplex-gap-lower}`
  (L1417–1419).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Finset Function Metric Set
open scoped InnerProductSpace NNReal

/-! ### Standard Simplex Instance Definitions and Coordinate API -/

/-- The `i`-th standard basis vector $e_i$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexBasisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `simplexBasisVec`. -/
theorem simplexBasisVec_def (d : ℕ) (i : Fin d) :
    simplexBasisVec d i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinate evaluation of `simplexBasisVec d i` at `j`. -/
@[simp, grind =]
theorem simplexBasisVec_apply (d : ℕ) (i j : Fin d) :
    simplexBasisVec d i j = if j = i then 1 else 0 := by
  simp [simplexBasisVec_def, PiLp.single_apply]

/-- The standard probability simplex $K_d = \mathrm{conv}\{e_1, \dots, e_d\}$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range (simplexBasisVec d))

/-- Definitional unfolding of `simplexPolytope`. -/
theorem simplexPolytope_def (d : ℕ) :
    simplexPolytope d = convexHull ℝ (Set.range (simplexBasisVec d)) := by rfl

/-- The barycenter $u_d = d^{-1}(1, \dots, 1)$ of the standard simplex in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ (d : ℝ)⁻¹)

/-- Definitional unfolding of `simplexCenter`. -/
theorem simplexCenter_def (d : ℕ) :
    simplexCenter d = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ (d : ℝ)⁻¹) := by rfl

/-- Coordinate evaluation of `simplexCenter d` at `i`. -/
@[simp, grind =]
theorem simplexCenter_apply (d : ℕ) (i : Fin d) :
    simplexCenter d i = (d : ℝ)⁻¹ := by rfl

/-- The shifted identity operator $\Phi_d(x) = x - u_d$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexOperator (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - simplexCenter d

/-- Definitional unfolding of `simplexOperator`. -/
theorem simplexOperator_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexOperator d x = x - simplexCenter d := by rfl

/-- Coordinate evaluation of `simplexOperator d x` at `i`. -/
@[simp, grind =]
theorem simplexOperator_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplexOperator d x i = x i - (d : ℝ)⁻¹ := by rfl

/-- The shifted identity operator vanishes at `simplexCenter d`. -/
@[simp]
theorem simplexOperator_simplexCenter (d : ℕ) :
    simplexOperator d (simplexCenter d) = 0 :=
  sub_self _

private lemma euclidean_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma euclidean_inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-! ### Geometric, Variational, and Metric Properties of the Standard Simplex Instance -/

/-- Representation of `simplexPolytope d` as the convex hull of the `Finset` of standard basis
vectors. -/
theorem simplexPolytope_eq_convexHull_finset (d : ℕ) :
    simplexPolytope d =
      convexHull ℝ ((Finset.univ.image (simplexBasisVec d) :
        Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
  simp [simplexPolytope_def]

/-- The standard simplex `simplexPolytope d` is a convex polytope. -/
theorem isPolytope_simplexPolytope (d : ℕ) : Convex.IsPolytope (simplexPolytope d) := by
  rw [simplexPolytope_eq_convexHull_finset]
  exact Convex.isPolytope_convexHull_finset _

/-- Convexity of the standard simplex `simplexPolytope d`. -/
theorem convex_simplexPolytope (d : ℕ) : Convex ℝ (simplexPolytope d) :=
  (isPolytope_simplexPolytope d).convex

/-- Compactness of the standard simplex `simplexPolytope d`. -/
theorem isCompact_simplexPolytope (d : ℕ) : IsCompact (simplexPolytope d) :=
  isCompact_of_isPolytope (isPolytope_simplexPolytope d)

/-- Every standard basis vector belongs to `simplexPolytope d`. -/
theorem simplexBasisVec_mem_simplexPolytope (d : ℕ) (i : Fin d) :
    simplexBasisVec d i ∈ simplexPolytope d :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- For $d \ge 1$, the standard simplex `simplexPolytope d` is nonempty. -/
theorem simplexPolytope_nonempty {d : ℕ} (hd : 1 ≤ d) : (simplexPolytope d).Nonempty :=
  ⟨simplexBasisVec d ⟨0, hd⟩, simplexBasisVec_mem_simplexPolytope d ⟨0, hd⟩⟩

/-- Coordinate characterization of membership in the standard simplex `simplexPolytope d`:
a vector belongs to $K_d$ if and only if its coordinates are nonnegative and sum to $1$. -/
theorem mem_simplexPolytope_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexPolytope d ↔ (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1 := by
  constructor
  · intro hx
    have hsub : Set.range (simplexBasisVec d) ⊆
        {z : EuclideanSpace ℝ (Fin d) | (∀ i : Fin d, 0 ≤ z i) ∧ ∑ i : Fin d, z i = 1} := by
      rintro _ ⟨i, rfl⟩
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [simplexBasisVec_apply]
        split_ifs <;> norm_num
      · simp [simplexBasisVec_apply]
    have hconv : Convex ℝ
        {z : EuclideanSpace ℝ (Fin d) | (∀ i : Fin d, 0 ≤ z i) ∧ ∑ i : Fin d, z i = 1} := by
      intro u ⟨hu0, hus⟩ v ⟨hv0, hvs⟩ a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu0 i)) (mul_nonneg hb (hv0 i)), ?_⟩
      calc ∑ i : Fin d, (a • u + b • v) i
          = ∑ i : Fin d, (a * u i + b * v i) := rfl
        _ = a * ∑ i : Fin d, u i + b * ∑ i : Fin d, v i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by rw [hus, hvs, mul_one, mul_one, hab]
    exact convexHull_min hsub hconv hx
  · rintro ⟨hx0, hxs⟩
    have hmem : Finset.univ.centerMass x (simplexBasisVec d) ∈ simplexPolytope d := by
      rw [simplexPolytope_def]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hx0 i)
        (by rw [hxs]; exact zero_lt_one) (fun i _ ↦ ⟨i, rfl⟩)
    have heq : Finset.univ.centerMass x (simplexBasisVec d) = x := by
      rw [Finset.centerMass_eq_of_sum_1 Finset.univ (simplexBasisVec d) hxs]
      ext j
      have hcoord : (∑ i : Fin d, x i • simplexBasisVec d i) j =
          ∑ i : Fin d, x i * simplexBasisVec d i j := by
        change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (∑ i : Fin d, x i • simplexBasisVec d i)) j = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [hcoord]
      simp [simplexBasisVec_apply]
    rwa [heq] at hmem

private lemma pos_of_mem_simplexPolytope {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ simplexPolytope d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h := (mem_simplexPolytope_iff.mp hx).2
    simp at h
  · exact hd

/-- For $d \ge 1$, the barycenter `simplexCenter d` belongs to `simplexPolytope d`. -/
theorem simplexCenter_mem_simplexPolytope {d : ℕ} (hd : 1 ≤ d) :
    simplexCenter d ∈ simplexPolytope d := by
  rw [mem_simplexPolytope_iff]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun i ↦ by rw [simplexCenter_apply]; positivity, ?_⟩
  simp [hd0]

/-- The extreme points of `simplexPolytope d` are precisely the standard basis vectors. -/
theorem extremePoints_simplexPolytope (d : ℕ) :
    (simplexPolytope d).extremePoints ℝ = Set.range (simplexBasisVec d) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨simplexBasisVec_mem_simplexPolytope d i, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  obtain ⟨hx₁_nonneg, hx₁_sum⟩ := mem_simplexPolytope_iff.mp hx₁
  obtain ⟨hx₂_nonneg, _⟩ := mem_simplexPolytope_iff.mp hx₂
  have hx₁_zero : ∀ j : Fin d, j ≠ i → x₁ j = 0 := by
    intro j hj
    have hcj : (a • x₁ + b • x₂) j = simplexBasisVec d i j := congr_arg (fun v ↦ v j) hcomb
    change a * x₁ j + b * x₂ j = simplexBasisVec d i j at hcj
    rw [simplexBasisVec_apply, ite_eq_right_iff.mpr fun h ↦ (hj h).elim] at hcj
    have hax : 0 ≤ a * x₁ j := mul_nonneg ha.le (hx₁_nonneg j)
    have hbx : 0 ≤ b * x₂ j := mul_nonneg hb.le (hx₂_nonneg j)
    have ha0 : a * x₁ j = 0 := by linarith
    exact (mul_eq_zero.mp ha0).resolve_left ha.ne'
  have hx₁_i : x₁ i = 1 := by
    have hsum : ∑ j : Fin d, x₁ j = x₁ i :=
      Finset.sum_eq_single i (fun j _ hj ↦ hx₁_zero j hj) (fun hi ↦ False.elim (hi (mem_univ i)))
    linarith
  ext j
  rw [simplexBasisVec_apply]
  split_ifs with hj
  · subst hj
    exact hx₁_i
  · exact hx₁_zero j hj

/-- The shifted identity operator `simplexOperator d` is globally $1$-Lipschitz. -/
theorem lipschitzWith_one_simplexOperator (d : ℕ) : LipschitzWith 1 (simplexOperator d) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp [simplexOperator_def, dist_eq_norm]

/-- The shifted identity operator `simplexOperator d` is $C^1$ near `simplexPolytope d`. -/
theorem isContDiffNear_simplexOperator (d : ℕ) :
    IsContDiffNear (simplexPolytope d) (simplexOperator d) :=
  isContDiffNear_iff.mpr
    ⟨Set.univ, isOpen_univ, subset_univ _, (contDiff_id.sub contDiff_const).contDiffOn⟩

/-- The shifted identity operator `simplexOperator d` is $1$-strongly monotone on
`simplexPolytope d`. -/
theorem isStronglyMonotoneOperatorOn_simplexOperator (d : ℕ) :
    GameTheory.IsStronglyMonotoneOperatorOn (simplexPolytope d) 1 (simplexOperator d) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  have hdiff : simplexOperator d x - simplexOperator d y = x - y := by
    simp [simplexOperator_def]
  rw [hdiff, real_inner_self_eq_norm_sq, one_mul]

/-- For $d \ge 1$, the barycenter `simplexCenter d` solves the variational inequality
$\mathrm{VI}(K_d, \Phi_d)$. -/
theorem isVariationalInequalitySol_simplexCenter {d : ℕ} (hd : 1 ≤ d) :
    GameTheory.IsVariationalInequalitySol (simplexPolytope d) (simplexOperator d)
      (simplexCenter d) := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨simplexCenter_mem_simplexPolytope hd, fun y _ ↦ ?_⟩
  simp

/-- For $d \ge 1$, `simplexCenter d` is the unique solution of $\mathrm{VI}(K_d, \Phi_d)$. -/
theorem viSolutionSet_simplexOperator {d : ℕ} (hd : 1 ≤ d) :
    viSolutionSet (simplexPolytope d) (simplexOperator d) = {simplexCenter d} := by
  ext x
  rw [mem_viSolutionSet_iff, mem_singleton_iff]
  constructor
  · intro hx
    exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      ((isStronglyMonotoneOperatorOn_simplexOperator d).isStrictlyMonotoneOperatorOn zero_lt_one)
      hx (isVariationalInequalitySol_simplexCenter hd)
  · rintro rfl
    exact isVariationalInequalitySol_simplexCenter hd

/-- For $d \ge 2$, the Euclidean diameter of the standard simplex `simplexPolytope d` is
$\sqrt{2}$. -/
theorem diam_simplexPolytope {d : ℕ} (hd : 2 ≤ d) :
    Metric.diam (simplexPolytope d) = Real.sqrt 2 := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ ?_
    obtain ⟨hx0, hxs⟩ := mem_simplexPolytope_iff.mp hx
    obtain ⟨hy0, hys⟩ := mem_simplexPolytope_iff.mp hy
    have hsq : ‖x - y‖ ^ 2 ≤ 2 := by
      rw [euclidean_norm_sq]
      have hle : ∀ i : Fin d, ((x - y) i) ^ 2 ≤ x i + y i := by
        intro i
        have hxi1 : x i ≤ 1 := by
          rw [← hxs]
          exact Finset.single_le_sum (fun j _ ↦ hx0 j) (mem_univ i)
        have hyi1 : y i ≤ 1 := by
          rw [← hys]
          exact Finset.single_le_sum (fun j _ ↦ hy0 j) (mem_univ i)
        have hxi_sq : (x i) ^ 2 ≤ x i := by nlinarith [hx0 i]
        have hyi_sq : (y i) ^ 2 ≤ y i := by nlinarith [hy0 i]
        have hxy_nonneg : 0 ≤ x i * y i := mul_nonneg (hx0 i) (hy0 i)
        change (x i - y i) ^ 2 ≤ x i + y i
        nlinarith
      calc ∑ i : Fin d, ((x - y) i) ^ 2
          ≤ ∑ i : Fin d, (x i + y i) := Finset.sum_le_sum fun i _ ↦ hle i
        _ = ∑ i : Fin d, x i + ∑ i : Fin d, y i := Finset.sum_add_distrib
        _ = 2 := by rw [hxs, hys]; norm_num
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hsq
  · let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
    have hn0 : ‖simplexBasisVec d i₀‖ = 1 := horth.1 i₀
    have hn1 : ‖simplexBasisVec d i₁‖ = 1 := horth.1 i₁
    have hinner : ⟪simplexBasisVec d i₀, simplexBasisVec d i₁⟫_ℝ = 0 := horth.2 hne
    have hnorm_sq : ‖simplexBasisVec d i₀ - simplexBasisVec d i₁‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hn0, hn1, hinner]
      norm_num
    have hdist : dist (simplexBasisVec d i₀) (simplexBasisVec d i₁) = Real.sqrt 2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isCompact_simplexPolytope d).isBounded
      (simplexBasisVec_mem_simplexPolytope d i₀) (simplexBasisVec_mem_simplexPolytope d i₁)

/-! ### Exact Dual (Minty) Gap Formula on the Standard Simplex -/

/-- Exact dual (Minty) gap identity on the standard simplex: for every $y \in K_d$,
$G(y) = \frac{1}{4}\|y - u_d\|^2$. -/
theorem dualGap_simplexOperator {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ simplexPolytope d) :
    dualGap (simplexPolytope d) (simplexOperator d) y =
      (1 / 4 : ℝ) * ‖y - simplexCenter d‖ ^ 2 := by
  have hd : 1 ≤ d := pos_of_mem_simplexPolytope hy
  have hcomp := isCompact_simplexPolytope d
  have hcont : ContinuousOn (simplexOperator d) (simplexPolytope d) :=
    (lipschitzWith_one_simplexOperator d).continuous.continuousOn
  let u := simplexCenter d
  let m : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • y + (2 : ℝ)⁻¹ • u
  have hm_mem : m ∈ simplexPolytope d :=
    convex_simplexPolytope d hy (simplexCenter_mem_simplexPolytope hd)
      (by norm_num) (by norm_num) (by norm_num)
  have hident : ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪simplexOperator d z, y - z⟫_ℝ =
        (1 / 4 : ℝ) * ‖y - u‖ ^ 2 - ‖z - m‖ ^ 2 := by
    intro z
    let a : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (y - u)
    let b : EuclideanSpace ℝ (Fin d) := z - m
    have hz1 : simplexOperator d z = a + b := by
      rw [simplexOperator_def]
      dsimp only [a, b, m, u]
      ext i
      change z i - simplexCenter d i =
        (2 : ℝ)⁻¹ * (y i - simplexCenter d i) +
          (z i - ((2 : ℝ)⁻¹ * y i + (2 : ℝ)⁻¹ * simplexCenter d i))
      ring
    have hz2 : y - z = a - b := by
      dsimp only [a, b, m, u]
      ext i
      change y i - z i =
        (2 : ℝ)⁻¹ * (y i - simplexCenter d i) -
          (z i - ((2 : ℝ)⁻¹ * y i + (2 : ℝ)⁻¹ * simplexCenter d i))
      ring
    have ha_sq : ‖a‖ ^ 2 = (1 / 4 : ℝ) * ‖y - u‖ ^ 2 := by
      dsimp only [a]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), mul_pow]
      ring
    rw [hz1, hz2, inner_add_left, inner_sub_right a a b, inner_sub_right b a b,
      real_inner_comm b a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha_sq]
    ring
  apply le_antisymm
  · refine (dualGap_le_iff hcomp ⟨y, hy⟩ hcont).mpr fun z hz ↦ ?_
    rw [hident z]
    linarith [sq_nonneg ‖z - m‖]
  · have hle := le_dualGap hcomp hcont y hm_mem
    rw [hident m, sub_self, norm_zero] at hle
    linarith

/-! ### Sparsity Obstruction and Vertex-LMO Call Lower Bounds -/

private lemma mem_simplexPolytope_of_convexHull_extremePoints {d t : ℕ}
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : v₀ ∈ (simplexPolytope d).extremePoints ℝ)
    {v : Fin t → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j, v j ∈ (simplexPolytope d).extremePoints ℝ)
    {y_t : EuclideanSpace ℝ (Fin d)} (hy : y_t ∈ convexHull ℝ (insert v₀ (Set.range v))) :
    y_t ∈ simplexPolytope d := by
  refine convexHull_min ?_ (convex_simplexPolytope d) hy
  rintro x (rfl | ⟨j, rfl⟩)
  · exact extremePoints_subset hv₀
  · exact extremePoints_subset (hv j)

private lemma norm_sub_simplexCenter_sq {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ simplexPolytope d) :
    ‖y - simplexCenter d‖ ^ 2 = ‖y‖ ^ 2 - 1 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_simplexPolytope hy).ne'
  obtain ⟨_, hys⟩ := mem_simplexPolytope_iff.mp hy
  have hinner : ⟪y, simplexCenter d⟫_ℝ = 1 / (d : ℝ) := by
    rw [euclidean_inner_eq_sum]
    calc ∑ i : Fin d, y i * simplexCenter d i
        = (∑ i : Fin d, y i) * (d : ℝ)⁻¹ := by
            simp_rw [simplexCenter_apply, ← Finset.sum_mul]
      _ = 1 / (d : ℝ) := by rw [hys, one_mul, one_div]
  have hcenter_sq : ‖simplexCenter d‖ ^ 2 = 1 / (d : ℝ) := by
    rw [euclidean_norm_sq]
    simp only [simplexCenter_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hd0]
  rw [norm_sub_sq_real, hinner, hcenter_sq]
  ring

/-- Sparsity lower bound on squared Euclidean distance to the simplex barycenter: any point $y_t$
in the convex hull of a starting vertex $v_0$ of $K_d$ and $t$ vertices returned by a vertex-LMO
satisfies $\|y_t - u_d\|^2 \ge \frac{1}{t + 1} - \frac{1}{d}$. -/
theorem simplex_sq_dist_lower_bound {d t : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : v₀ ∈ (simplexPolytope d).extremePoints ℝ) {v : Fin t → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j, v j ∈ (simplexPolytope d).extremePoints ℝ) {y_t : EuclideanSpace ℝ (Fin d)}
    (hy : y_t ∈ convexHull ℝ (insert v₀ (Set.range v))) :
    1 / ((t : ℝ) + 1) - 1 / (d : ℝ) ≤ ‖y_t - simplexCenter d‖ ^ 2 := by
  have hy_mem : y_t ∈ simplexPolytope d :=
    mem_simplexPolytope_of_convexHull_extremePoints hv₀ hv hy
  obtain ⟨_, hys⟩ := mem_simplexPolytope_iff.mp hy_mem
  rw [extremePoints_simplexPolytope] at hv₀
  obtain ⟨i₀, hi₀⟩ := hv₀
  have hv_range : ∀ j, ∃ idx : Fin d, simplexBasisVec d idx = v j := by
    intro j
    have hj := hv j
    rwa [extremePoints_simplexPolytope] at hj
  choose idx hidx using hv_range
  let S : Finset (Fin d) := insert i₀ (Finset.univ.image idx)
  have hcard : S.card ≤ t + 1 := by
    calc S.card
        ≤ (Finset.univ.image idx).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin t)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = t + 1 := by simp
  have hsupp_sub : insert v₀ (Set.range v) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, i ∉ S → x i = 0} := by
    rintro x (rfl | ⟨j, rfl⟩)
    · intro i hi
      rw [← hi₀, simplexBasisVec_apply]
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hi (heq ▸ Finset.mem_insert_self i₀ _))
    · intro i hi
      rw [← hidx j, simplexBasisVec_apply]
      exact ite_eq_right_iff.mpr fun heq ↦
        False.elim (hi (heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (mem_univ j))))
  have hsupp_conv : Convex ℝ
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, i ∉ S → x i = 0} := by
    intro x hx y hy' a b _ _ _ i hi
    change a * x i + b * y i = 0
    rw [hx i hi, hy' i hi, mul_zero, mul_zero, add_zero]
  have hyS : ∀ i : Fin d, i ∉ S → y_t i = 0 := convexHull_min hsupp_sub hsupp_conv hy
  have hsum_S : ∑ i ∈ S, y_t i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ hyS i hi), hys]
  have hcs : (1 : ℝ) ≤ (S.card : ℝ) * ∑ i ∈ S, (y_t i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i ↦ y_t i)
    rwa [hsum_S, one_pow] at h
  have hsum_sq_le : ∑ i ∈ S, (y_t i) ^ 2 ≤ ‖y_t‖ ^ 2 := by
    rw [euclidean_norm_sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (y_t i)
  have hnorm_bound : (1 : ℝ) ≤ ((t : ℝ) + 1) * ‖y_t‖ ^ 2 := by
    have hcard_real : (S.card : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hcard
    calc (1 : ℝ)
        ≤ (S.card : ℝ) * ∑ i ∈ S, (y_t i) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * ‖y_t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg S.card)
      _ ≤ ((t : ℝ) + 1) * ‖y_t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_real (sq_nonneg ‖y_t‖)
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hinv_le : 1 / ((t : ℝ) + 1) ≤ ‖y_t‖ ^ 2 :=
    (div_le_iff₀ ht_pos).mpr (by linarith)
  rw [norm_sub_simplexCenter_sq hy_mem]
  linarith

/-- Sparsity lower bounds on the dual (Minty) gap and Frank--Wolfe gap on `simplexPolytope d`:
for any point $y_t$ in the convex hull of $v_0$ and $t$ vertices of $K_d$,
$\frac{1}{4}\left(\frac{1}{t + 1} - \frac{1}{d}\right) \le G(y_t) = \frac{1}{4}\|y_t - u_d\|^2
\le V(y_t)$. -/
theorem simplex_gap_lower_bounds {d t : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : v₀ ∈ (simplexPolytope d).extremePoints ℝ) {v : Fin t → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j, v j ∈ (simplexPolytope d).extremePoints ℝ) {y_t : EuclideanSpace ℝ (Fin d)}
    (hy : y_t ∈ convexHull ℝ (insert v₀ (Set.range v))) :
    (1 / 4 : ℝ) * (1 / ((t : ℝ) + 1) - 1 / (d : ℝ)) ≤
        dualGap (simplexPolytope d) (simplexOperator d) y_t ∧
      dualGap (simplexPolytope d) (simplexOperator d) y_t =
        (1 / 4 : ℝ) * ‖y_t - simplexCenter d‖ ^ 2 ∧
      dualGap (simplexPolytope d) (simplexOperator d) y_t ≤
        fwGap (simplexPolytope d) (simplexOperator d) y_t := by
  have hy_mem : y_t ∈ simplexPolytope d :=
    mem_simplexPolytope_of_convexHull_extremePoints hv₀ hv hy
  have hdual_eq := dualGap_simplexOperator hy_mem
  have hdist := simplex_sq_dist_lower_bound hv₀ hv hy
  have hdual_le_fw := dualGap_le_fwGap (isCompact_simplexPolytope d) ⟨y_t, hy_mem⟩
    (lipschitzWith_one_simplexOperator d).continuous.continuousOn
    ((isStronglyMonotoneOperatorOn_simplexOperator d).isMonotoneOperatorOn zero_le_one) hy_mem
  refine ⟨?_, hdual_eq, hdual_le_fw⟩
  rw [hdual_eq]
  linarith

/-- Lower bounds on vertex-LMO calls required to achieve tolerance $\varepsilon$ in either the dual
gap or the Frank--Wolfe gap on `simplexPolytope d`: necessarily
$t + 1 \ge (4\varepsilon + 1 / d)^{-1}$, and when $\varepsilon > 0$ and $d \ge \varepsilon^{-1}$,
$t \ge (5\varepsilon)^{-1} - 1$. -/
theorem simplex_lmo_calls_lower_bound {d t : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : v₀ ∈ (simplexPolytope d).extremePoints ℝ) {v : Fin t → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j, v j ∈ (simplexPolytope d).extremePoints ℝ) {y_t : EuclideanSpace ℝ (Fin d)}
    (hy : y_t ∈ convexHull ℝ (insert v₀ (Set.range v))) {ε : ℝ}
    (hgap : dualGap (simplexPolytope d) (simplexOperator d) y_t ≤ ε ∨
      fwGap (simplexPolytope d) (simplexOperator d) y_t ≤ ε) :
    (4 * ε + 1 / (d : ℝ))⁻¹ ≤ (t : ℝ) + 1 ∧
      (0 < ε → ε⁻¹ ≤ (d : ℝ) → (5 * ε)⁻¹ - 1 ≤ (t : ℝ)) := by
  have hy_mem : y_t ∈ simplexPolytope d :=
    mem_simplexPolytope_of_convexHull_extremePoints hv₀ hv hy
  obtain ⟨hlow, hdual_eq, hdual_le_fw⟩ := simplex_gap_lower_bounds hv₀ hv hy
  have hdual_le_ε : dualGap (simplexPolytope d) (simplexOperator d) y_t ≤ ε := by
    rcases hgap with h | h
    · exact h
    · exact hdual_le_fw.trans h
  have hε_nonneg : 0 ≤ ε := by
    have hdual_nonneg : 0 ≤ dualGap (simplexPolytope d) (simplexOperator d) y_t := by
      rw [hdual_eq]
      positivity
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (pos_of_mem_simplexPolytope hy_mem)
  have hdenom_pos : 0 < 4 * ε + 1 / (d : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hrec_le : ((t : ℝ) + 1)⁻¹ ≤ 4 * ε + 1 / (d : ℝ) := by
    rw [← one_div]
    linarith
  have hcalls1 : (4 * ε + 1 / (d : ℝ))⁻¹ ≤ (t : ℝ) + 1 :=
    (inv_le_comm₀ hdenom_pos ht_pos).mpr hrec_le
  refine ⟨hcalls1, fun hε hdε ↦ ?_⟩
  have hd_inv_le : 1 / (d : ℝ) ≤ ε := by
    rw [one_div]
    exact (inv_le_comm₀ hd_pos hε).mpr hdε
  have h5_le : (5 * ε)⁻¹ ≤ (4 * ε + 1 / (d : ℝ))⁻¹ :=
    inv_anti₀ hdenom_pos (by linarith)
  linarith

/-- Standard simplex sparsity obstruction for variational inequality gap accuracy ($d \ge 2$):
for $K_d = \mathrm{conv}\{e_1, \dots, e_d\} \subset \mathbb{R}^d$, $u_d = d^{-1}(1, \dots, 1)$,
and $\Phi_d(x) = x - u_d$, the unique VI solution is $u_d$, $\Phi_d$ is $1$-Lipschitz and
$1$-strongly monotone on $K_d$, $\mathrm{diam}(K_d) = \sqrt{2}$, and any point $y_t$ in the convex
hull of an initial vertex $v_0$ and $t$ vertices returned by a vertex-LMO obeys the squared
distance lower bound $\|y_t - u_d\|^2 \ge \frac{1}{t + 1} - \frac{1}{d}$, the exact dual gap
formula and gap bounds $V(y_t) \ge G(y_t) = \frac{1}{4}\|y_t - u_d\|^2 \ge
\frac{1}{4}\left(\frac{1}{t + 1} - \frac{1}{d}\right)$, and the vertex-LMO call lower bounds
$t + 1 \ge (4\varepsilon + 1 / d)^{-1}$ and (for $\varepsilon > 0$, $d \ge \varepsilon^{-1}$)
$t \ge (5\varepsilon)^{-1} - 1$. -/
theorem simplex_oracle_obstruction {d : ℕ} (hd : 2 ≤ d) :
    viSolutionSet (simplexPolytope d) (simplexOperator d) = {simplexCenter d} ∧
      LipschitzWith 1 (simplexOperator d) ∧
      GameTheory.IsStronglyMonotoneOperatorOn (simplexPolytope d) 1 (simplexOperator d) ∧
      Metric.diam (simplexPolytope d) = Real.sqrt 2 ∧
      ∀ (t : ℕ) (v₀ : EuclideanSpace ℝ (Fin d)),
        v₀ ∈ (simplexPolytope d).extremePoints ℝ →
        ∀ (v : Fin t → EuclideanSpace ℝ (Fin d)),
          (∀ j, v j ∈ (simplexPolytope d).extremePoints ℝ) →
          ∀ y_t ∈ convexHull ℝ (insert v₀ (Set.range v)),
            1 / ((t : ℝ) + 1) - 1 / (d : ℝ) ≤ ‖y_t - simplexCenter d‖ ^ 2 ∧
              (1 / 4 : ℝ) * (1 / ((t : ℝ) + 1) - 1 / (d : ℝ)) ≤
                dualGap (simplexPolytope d) (simplexOperator d) y_t ∧
              dualGap (simplexPolytope d) (simplexOperator d) y_t =
                (1 / 4 : ℝ) * ‖y_t - simplexCenter d‖ ^ 2 ∧
              dualGap (simplexPolytope d) (simplexOperator d) y_t ≤
                fwGap (simplexPolytope d) (simplexOperator d) y_t ∧
              ∀ ε : ℝ,
                (dualGap (simplexPolytope d) (simplexOperator d) y_t ≤ ε ∨
                  fwGap (simplexPolytope d) (simplexOperator d) y_t ≤ ε) →
                (4 * ε + 1 / (d : ℝ))⁻¹ ≤ (t : ℝ) + 1 ∧
                  (0 < ε → ε⁻¹ ≤ (d : ℝ) → (5 * ε)⁻¹ - 1 ≤ (t : ℝ)) := by
  refine ⟨viSolutionSet_simplexOperator (by omega), lipschitzWith_one_simplexOperator d,
    isStronglyMonotoneOperatorOn_simplexOperator d, diam_simplexPolytope hd,
    fun t v₀ hv₀ v hv y_t hy ↦ ?_⟩
  obtain ⟨hg1, hg2, hg3⟩ := simplex_gap_lower_bounds hv₀ hv hy
  exact ⟨simplex_sq_dist_lower_bound hv₀ hv hy, hg1, hg2, hg3,
    fun _ hgap ↦ simplex_lmo_calls_lower_bound hv₀ hv hy hgap⟩

end Papers.arxiv_2610_17127
