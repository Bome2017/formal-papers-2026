module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2603_06771.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octant Clamping Distance and Geometric Box–Kernel Predicates

This module formalizes the geometric properties underlying Sections 3.2, 3.3, and 5.1 of
`arXiv:2603.06771` (`main.tex`):

- **Section 3.3 (`main.tex:391-400`)**: The clamped point `γ = clampToBox B p` belongs to
  `closedBox B`, uniquely minimizes the Euclidean distance `‖p - q‖` over `q ∈ closedBox B`,
  satisfies `boxDist B p = Metric.infDist p (closedBox B)`, vanishes iff `p ∈ closedBox B`,
  lies on `frontier (closedBox B)` whenever `p ∉ openBox B`, and is monotone non-decreasing
  under octant subdivision (`subOctant`).
- **Section 5.1 (`main.tex:548-558`)**: Exact closed-form `O(1)` characterizations
  `boxContainedInKernel` and `boxIntersectsKernel` proving equivalence with
  `closedBox B ⊆ kernelRegion k c r` (Step 1a direct range insertion) and
  `(closedBox B ∩ kernelRegion k c r).Nonempty` (Steps 1b–1c branch pruning/recursion) across all
  four `L₂`/`L∞` kernels (`Sphere`, `Circle`, `Cube`, `Square`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_06771

/-! ### 1. Clamping Closest-Point Optimality and Boundary Theorem (Section 3.3) -/

/-- The clamped point `clampToBox B p` always lies in `closedBox B` (`main.tex:391-398`). -/
theorem clampToBox_mem_closedBox (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    clampToBox B p ∈ closedBox B := by
  rw [mem_closedBox_iff]
  intro i
  rw [clampToBox_apply]
  have hlt := (B.lower_lt_upper i).le
  exact ⟨le_min (le_max_right _ _) hlt, min_le_right _ _⟩

/-- If `p ∈ closedBox B`, clamping leaves `p` unchanged (`main.tex:400`). -/
theorem clampToBox_eq_self_of_mem_closedBox {B : BoxIntegral.Box (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBox B) :
    clampToBox B p = p := by
  ext i
  rw [clampToBox_apply]
  have hpi := (mem_closedBox_iff.mp hp) i
  rw [max_eq_left hpi.1, min_eq_left hpi.2]

/-- If `p ∈ closedBox B`, then `boxDist B p = 0` (`main.tex:400`). -/
theorem boxDist_eq_zero_of_mem_closedBox {B : BoxIntegral.Box (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBox B) :
    boxDist B p = 0 := by
  rw [boxDist_eq_norm, clampToBox_eq_self_of_mem_closedBox hp, sub_self, norm_zero]

/-- Characterization of zero octant distance: `boxDist B p = 0 ↔ p ∈ closedBox B`. -/
theorem boxDist_eq_zero_iff {B : BoxIntegral.Box (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    boxDist B p = 0 ↔ p ∈ closedBox B := by
  constructor
  · intro h
    rw [boxDist_eq_norm] at h
    have heq : p = clampToBox B p := sub_eq_zero.mp (norm_eq_zero.mp h)
    rw [heq]
    exact clampToBox_mem_closedBox B p
  · exact boxDist_eq_zero_of_mem_closedBox

/-- Coordinate-wise optimality of clamping: for every `q ∈ closedBox B` and every coordinate `i`,
`|p_i - γ_i| ≤ |p_i - q_i|`. -/
theorem abs_sub_clampToBox_le (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ closedBox B) (i : Fin 3) :
    |p i - clampToBox B p i| ≤ |p i - q i| := by
  rw [clampToBox_apply]
  have hlt := (B.lower_lt_upper i).le
  have hqi := (mem_closedBox_iff.mp hq) i
  by_cases hlo : p i < B.lower i
  · rw [max_eq_right hlo.le, min_eq_left hlt,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · push Not at hlo
    by_cases hhi : B.upper i < p i
    · rw [max_eq_left hlo, min_eq_right hhi.le,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hhi
      rw [max_eq_left hlo, min_eq_left hhi, sub_self, abs_zero]
      exact abs_nonneg _

/-- Coordinate-wise strictness: equality `|p_i - γ_i| = |p_i - q_i|` for `q ∈ closedBox B`
forces `q_i = γ_i`. -/
private theorem eq_clampToBox_of_abs_eq (B : BoxIntegral.Box (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ closedBox B)
    (i : Fin 3) (heq : |p i - clampToBox B p i| = |p i - q i|) :
    q i = clampToBox B p i := by
  rw [clampToBox_apply] at heq ⊢
  have hlt := (B.lower_lt_upper i).le
  have hqi := (mem_closedBox_iff.mp hq) i
  by_cases hlo : p i < B.lower i
  · rw [max_eq_right hlo.le, min_eq_left hlt] at heq ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at heq
    linarith
  · push Not at hlo
    by_cases hhi : B.upper i < p i
    · rw [max_eq_left hlo, min_eq_right hhi.le] at heq ⊢
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at heq
      linarith
    · push Not at hhi
      rw [max_eq_left hlo, min_eq_left hhi] at heq ⊢
      rw [sub_self, abs_zero] at heq
      have h0 : p i - q i = 0 := abs_eq_zero.mp heq.symm
      linarith

/-- Squared octant distance lower-bounds squared Euclidean distance to every point in the
closed octant (`main.tex:381,391-400`). -/
theorem boxSqDist_le_dist_sq_of_mem_closedBox {B : BoxIntegral.Box (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ closedBox B) :
    boxSqDist B p ≤ ‖p - q‖ ^ 2 := by
  rw [boxSqDist_eq_sum, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have habs := abs_sub_clampToBox_le B p hq i
  rw [PiLp.sub_apply]
  nlinarith [sq_abs (p i - clampToBox B p i), sq_abs (p i - q i),
    abs_nonneg (p i - clampToBox B p i), abs_nonneg (p i - q i)]

/-- Octant distance `boxDist B p` lower-bounds Euclidean distance `‖p - q‖` to every point
`q ∈ closedBox B` (`main.tex:391-400`). -/
theorem boxDist_le_dist_of_mem_closedBox {B : BoxIntegral.Box (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ closedBox B) :
    boxDist B p ≤ ‖p - q‖ := by
  have hsq : boxDist B p ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [← boxSqDist_eq_sq]
    exact boxSqDist_le_dist_sq_of_mem_closedBox hq
  nlinarith [boxDist_nonneg B p, norm_nonneg (p - q)]

/-- Uniqueness of the closest point: `clampToBox B p` is the unique minimizer of Euclidean
distance to `p` in `closedBox B` (`main.tex:391-400`). -/
theorem clampToBox_unique_minimizer {B : BoxIntegral.Box (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ closedBox B)
    (hmin : ‖p - q‖ = boxDist B p) :
    q = clampToBox B p := by
  have hsum : ∑ i : Fin 3, (p i - clampToBox B p i) ^ 2 = ∑ i : Fin 3, (p i - q i) ^ 2 := by
    rw [← boxSqDist_eq_sum, boxSqDist_eq_sq, ← hmin, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      (p i - clampToBox B p i) ^ 2 ≤ (p i - q i) ^ 2 := fun i _ ↦ by
    have habs := abs_sub_clampToBox_le B p hq i
    nlinarith [sq_abs (p i - clampToBox B p i), sq_abs (p i - q i),
      abs_nonneg (p i - clampToBox B p i), abs_nonneg (p i - q i)]
  have hcoord : ∀ i : Fin 3, (p i - clampToBox B p i) ^ 2 = (p i - q i) ^ 2 := fun i ↦
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
  ext i
  have habs : |p i - clampToBox B p i| = |p i - q i| := by
    have h := hcoord i
    nlinarith [sq_abs (p i - clampToBox B p i), sq_abs (p i - q i),
      abs_nonneg (p i - clampToBox B p i), abs_nonneg (p i - q i)]
  exact eq_clampToBox_of_abs_eq B p hq i habs

/-- Exact identification with Mathlib's `Metric.infDist`: the clamping formula computes the
exact point-to-set Euclidean distance `Metric.infDist p (closedBox B)` (`main.tex:400`). -/
theorem boxDist_eq_infDist (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    boxDist B p = Metric.infDist p (closedBox B) := by
  apply le_antisymm
  · rw [Metric.le_infDist ⟨clampToBox B p, clampToBox_mem_closedBox B p⟩]
    intro q hq
    rw [dist_eq_norm]
    exact boxDist_le_dist_of_mem_closedBox hq
  · rw [boxDist_eq_norm, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (clampToBox_mem_closedBox B p)

/-- If `p ∉ openBox B`, then `clampToBox B p` touches at least one bounding face of `B`
(`main.tex:400`). -/
theorem clampToBox_on_boundary_of_not_mem_openBox {B : BoxIntegral.Box (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ openBox B) :
    ∃ i : Fin 3, clampToBox B p i = B.lower i ∨ clampToBox B p i = B.upper i := by
  rw [mem_openBox_iff] at hp
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  refine ⟨i, ?_⟩
  rw [clampToBox_apply]
  have hlt := (B.lower_lt_upper i).le
  by_cases hlo : p i ≤ B.lower i
  · left
    rw [max_eq_right hlo, min_eq_left hlt]
  · push Not at hlo
    have hhi : B.upper i ≤ p i := hi hlo
    right
    rw [max_eq_left hlo.le, min_eq_right hhi]

/-- If `p ∉ openBox B`, then `clampToBox B p` lies on the topological boundary
`frontier (closedBox B)` — a face, edge, or vertex of the octant (`main.tex:400`). -/
theorem clampToBox_mem_frontier_of_not_mem_openBox {B : BoxIntegral.Box (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ openBox B) :
    clampToBox B p ∈ frontier (closedBox B) := by
  refine ⟨subset_closure (clampToBox_mem_closedBox B p), ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  obtain ⟨i, hi | hi⟩ := clampToBox_on_boundary_of_not_mem_openBox hp
  · let q : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (Function.update (WithLp.ofLp (clampToBox B p)) i (B.lower i - ε / 2))
    have hq_ball : q ∈ Metric.ball (clampToBox B p) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - clampToBox B p‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm : ∀ j : Fin 3,
            (q j - clampToBox B p j) ^ 2 = if j = i then (ε / 2) ^ 2 else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj
            have hqj : q j = B.lower j - ε / 2 := by simp [q]
            simp only [↓reduceIte, hqj, hi]
            ring
          · have hqj : q j = clampToBox B p j := by simp [q, hj]
            simp only [hj, ↓reduceIte, hqj, sub_self, zero_pow (by decide : 2 ≠ 0)]
        simp only [PiLp.sub_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      nlinarith [norm_nonneg (q - clampToBox B p)]
    have hq_box : B.lower i ≤ q i := (mem_closedBox_iff.mp (hball hq_ball) i).1
    have hqi : q i = B.lower i - ε / 2 := by simp [q]
    linarith
  · let q : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (Function.update (WithLp.ofLp (clampToBox B p)) i (B.upper i + ε / 2))
    have hq_ball : q ∈ Metric.ball (clampToBox B p) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - clampToBox B p‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm : ∀ j : Fin 3,
            (q j - clampToBox B p j) ^ 2 = if j = i then (ε / 2) ^ 2 else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj
            have hqj : q j = B.upper j + ε / 2 := by simp [q]
            simp only [↓reduceIte, hqj, hi]
            ring
          · have hqj : q j = clampToBox B p j := by simp [q, hj]
            simp only [hj, ↓reduceIte, hqj, sub_self, zero_pow (by decide : 2 ≠ 0)]
        simp only [PiLp.sub_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      nlinarith [norm_nonneg (q - clampToBox B p)]
    have hq_box : q i ≤ B.upper i := (mem_closedBox_iff.mp (hball hq_ball) i).2
    have hqi : q i = B.upper i + ε / 2 := by simp [q]
    linarith

/-- Octant distance is antitone with respect to box inclusion: smaller boxes are at least as
far from `p` as enclosing boxes. -/
theorem boxDist_mono_subset {B₁ B₂ : BoxIntegral.Box (Fin 3)}
    (hsub : closedBox B₁ ⊆ closedBox B₂) (p : EuclideanSpace ℝ (Fin 3)) :
    boxDist B₂ p ≤ boxDist B₁ p := by
  rw [boxDist_eq_norm B₁ p]
  exact boxDist_le_dist_of_mem_closedBox (hsub (clampToBox_mem_closedBox B₁ p))

/-- Octant distance never decreases when descending to a child sub-octant (`main.tex:381-400`). -/
theorem boxDist_le_subOctant (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8)
    (p : EuclideanSpace ℝ (Fin 3)) :
    boxDist B p ≤ boxDist (subOctant B oct) p :=
  boxDist_mono_subset (closedBox_subOctant_subset B oct) p

/-- Squared octant distance never decreases when descending to a child sub-octant. -/
theorem boxSqDist_le_subOctant (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8)
    (p : EuclideanSpace ℝ (Fin 3)) :
    boxSqDist B p ≤ boxSqDist (subOctant B oct) p := by
  have h := boxDist_le_subOctant B oct p
  rw [boxSqDist_eq_sq, boxSqDist_eq_sq]
  nlinarith [boxDist_nonneg B p, boxDist_nonneg (subOctant B oct) p]

/-! ### 2. Closed-Form Containment and Intersection Criteria (Section 5.1, Steps 1a–1c) -/

/-- Maximum coordinatewise distance from `c_i` to the interval `[B.lower i, B.upper i]`. -/
def coordFarthestDist (B : BoxIntegral.Box (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : ℝ :=
  max |B.lower i - c i| |B.upper i - c i|

/-- Nonnegativity of `coordFarthestDist`. -/
theorem coordFarthestDist_nonneg (B : BoxIntegral.Box (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : 0 ≤ coordFarthestDist B c i :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Every point `q ∈ closedBox B` has coordinatewise distance to `c` bounded by
`coordFarthestDist B c i`. -/
theorem abs_sub_le_coordFarthestDist {B : BoxIntegral.Box (Fin 3)}
    (c : EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ closedBox B)
    (i : Fin 3) :
    |q i - c i| ≤ coordFarthestDist B c i := by
  have hqi := (mem_closedBox_iff.mp hq) i
  rw [coordFarthestDist, abs_le]
  constructor
  · have h1 : -|B.lower i - c i| ≤ B.lower i - c i := neg_abs_le _
    have h2 : |B.lower i - c i| ≤ max |B.lower i - c i| |B.upper i - c i| := le_max_left _ _
    linarith
  · have h1 : B.upper i - c i ≤ |B.upper i - c i| := le_abs_self _
    have h2 : |B.upper i - c i| ≤ max |B.lower i - c i| |B.upper i - c i| := le_max_right _ _
    linarith

/-- The corner of `closedBox B` maximizing coordinatewise distance from `c`. -/
noncomputable def farCorner (B : BoxIntegral.Box (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := by
  classical
  exact WithLp.toLp 2
    (fun i ↦ if |B.lower i - c i| ≤ |B.upper i - c i| then B.upper i else B.lower i)

/-- The farthest corner `farCorner B c` lies in `closedBox B`. -/
theorem farCorner_mem_closedBox (B : BoxIntegral.Box (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    farCorner B c ∈ closedBox B := by
  rw [mem_closedBox_iff]
  intro i
  classical
  have hlt := (B.lower_lt_upper i).le
  simp only [farCorner]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Coordinatewise distance from `farCorner B c` to `c` attains `coordFarthestDist B c i`. -/
theorem abs_farCorner_sub (B : BoxIntegral.Box (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    |farCorner B c i - c i| = coordFarthestDist B c i := by
  classical
  simp only [farCorner, coordFarthestDist]
  by_cases h : |B.lower i - c i| ≤ |B.upper i - c i|
  · simp only [h, ↓reduceIte, max_eq_right h]
  · push Not at h
    simp only [not_le.mpr h, ↓reduceIte, max_eq_left h.le]

/-- Closed-form `O(1)` octant containment predicate (`O ⊆ 𝒩`) for all four `L₂`/`L∞` search
kernels (`main.tex:550,558`). -/
def boxContainedInKernel (k : KernelKind) (B : BoxIntegral.Box (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Prop :=
  match k with
  | .sphere => 0 < r ∧ ∑ i : Fin 3, coordFarthestDist B c i ^ 2 < r ^ 2
  | .circle => 0 < r ∧ coordFarthestDist B c 0 ^ 2 + coordFarthestDist B c 1 ^ 2 < r ^ 2
  | .cube => 0 < r ∧ ∀ i : Fin 3, coordFarthestDist B c i < r
  | .square => 0 < r ∧ coordFarthestDist B c 0 < r ∧ coordFarthestDist B c 1 < r

/-- Closed-form `O(1)` octant intersection predicate (`O ∩ 𝒩 ≠ ∅`) for all four `L₂`/`L∞`
search kernels (`main.tex:551-552,558`). -/
def boxIntersectsKernel (k : KernelKind) (B : BoxIntegral.Box (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Prop :=
  match k with
  | .sphere => boxDist B c < r
  | .circle => ‖xyProj (c - clampToBox B c)‖ < r
  | .cube => ‖WithLp.ofLp (c - clampToBox B c)‖ < r
  | .square => ‖WithLp.ofLp (xyProj (c - clampToBox B c))‖ < r

/-- Exact equivalence for Step 1a (`main.tex:550,558`): the closed-form predicate
`boxContainedInKernel k B c r` holds iff `closedBox B ⊆ kernelRegion k c r`. -/
theorem boxContainedInKernel_iff (k : KernelKind) (B : BoxIntegral.Box (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    boxContainedInKernel k B c r ↔ closedBox B ⊆ kernelRegion k c r := by
  cases k with
  | sphere =>
    constructor
    · rintro ⟨hr, hsum⟩ q hq
      rw [mem_kernelRegion_iff, kernelPredicate_sphere]
      have hsq : ‖q - c‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin 3, (q i - c i) ^ 2
            ≤ ∑ i : Fin 3, coordFarthestDist B c i ^ 2 := by
              apply Finset.sum_le_sum
              intro i _
              have habs := abs_sub_le_coordFarthestDist c hq i
              nlinarith [sq_abs (q i - c i), abs_nonneg (q i - c i),
                coordFarthestDist_nonneg B c i]
          _ < r ^ 2 := hsum
      nlinarith [norm_nonneg (q - c)]
    · intro hsub
      have hfar : ‖farCorner B c - c‖ < r :=
        (kernelPredicate_sphere c r _).mp
          (mem_kernelRegion_iff.mp (hsub (farCorner_mem_closedBox B c)))
      have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hfar
      refine ⟨hr, ?_⟩
      have hsq : ‖farCorner B c - c‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (farCorner B c - c)]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      have heq : ∑ i : Fin 3, coordFarthestDist B c i ^ 2 =
          ∑ i : Fin 3, (farCorner B c i - c i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← abs_farCorner_sub B c i, sq_abs]
      simpa [heq] using hsq
  | circle =>
    constructor
    · rintro ⟨hr, hsum⟩ q hq
      rw [mem_kernelRegion_iff, kernelPredicate_circle]
      have h0 := abs_sub_le_coordFarthestDist c hq 0
      have h1 := abs_sub_le_coordFarthestDist c hq 1
      have hsq : ‖xyProj (q - c)‖ ^ 2 < r ^ 2 := by
        rw [norm_xyProj_sq, PiLp.sub_apply, PiLp.sub_apply]
        nlinarith [sq_abs (q 0 - c 0), sq_abs (q 1 - c 1), abs_nonneg (q 0 - c 0),
          abs_nonneg (q 1 - c 1), coordFarthestDist_nonneg B c 0, coordFarthestDist_nonneg B c 1]
      nlinarith [norm_nonneg (xyProj (q - c))]
    · intro hsub
      have hfar : ‖xyProj (farCorner B c - c)‖ < r :=
        (kernelPredicate_circle c r _).mp
          (mem_kernelRegion_iff.mp (hsub (farCorner_mem_closedBox B c)))
      have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hfar
      refine ⟨hr, ?_⟩
      have hsq : ‖xyProj (farCorner B c - c)‖ ^ 2 < r ^ 2 := by
        nlinarith [norm_nonneg (xyProj (farCorner B c - c))]
      rw [norm_xyProj_sq, PiLp.sub_apply, PiLp.sub_apply] at hsq
      rw [← abs_farCorner_sub B c 0, ← abs_farCorner_sub B c 1, sq_abs, sq_abs]
      exact hsq
  | cube =>
    constructor
    · rintro ⟨hr, hall⟩ q hq
      rw [mem_kernelRegion_iff, kernelPredicate_cube, norm_ofLp_lt_iff]
      refine ⟨hr, fun i ↦ ?_⟩
      rw [PiLp.sub_apply]
      exact lt_of_le_of_lt (abs_sub_le_coordFarthestDist c hq i) (hall i)
    · intro hsub
      have hfar : ‖WithLp.ofLp (farCorner B c - c)‖ < r :=
        (kernelPredicate_cube c r _).mp
          (mem_kernelRegion_iff.mp (hsub (farCorner_mem_closedBox B c)))
      rw [norm_ofLp_lt_iff] at hfar
      refine ⟨hfar.1, fun i ↦ ?_⟩
      rw [← abs_farCorner_sub B c i]
      exact hfar.2 i
  | square =>
    constructor
    · rintro ⟨hr, h0, h1⟩ q hq
      rw [mem_kernelRegion_iff, kernelPredicate_square, norm_ofLp_lt_iff]
      refine ⟨hr, fun i ↦ ?_⟩
      fin_cases i
      · dsimp only
        rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, xyProj_apply_zero, PiLp.sub_apply]
        exact lt_of_le_of_lt (abs_sub_le_coordFarthestDist c hq 0) h0
      · dsimp only
        rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, xyProj_apply_one, PiLp.sub_apply]
        exact lt_of_le_of_lt (abs_sub_le_coordFarthestDist c hq 1) h1
      · dsimp only
        rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, xyProj_apply_two, abs_zero]
        exact hr
    · intro hsub
      have hfar : ‖WithLp.ofLp (xyProj (farCorner B c - c))‖ < r :=
        (kernelPredicate_square c r _).mp
          (mem_kernelRegion_iff.mp (hsub (farCorner_mem_closedBox B c)))
      rw [norm_ofLp_lt_iff] at hfar
      refine ⟨hfar.1, ?_, ?_⟩
      · rw [← abs_farCorner_sub B c 0]
        simpa [xyProj_apply_zero] using hfar.2 0
      · rw [← abs_farCorner_sub B c 1]
        simpa [xyProj_apply_one] using hfar.2 1

/-- Exact equivalence for Steps 1b–1c (`main.tex:551-552,558`): the closed-form predicate
`boxIntersectsKernel k B c r` holds iff `(closedBox B ∩ kernelRegion k c r).Nonempty`. -/
theorem boxIntersectsKernel_iff (k : KernelKind) (B : BoxIntegral.Box (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    boxIntersectsKernel k B c r ↔ (closedBox B ∩ kernelRegion k c r).Nonempty := by
  have hneg : ∀ v : EuclideanSpace ℝ (Fin 3), xyProj (-v) = -xyProj v := by
    intro v
    ext i
    fin_cases i <;> simp [xyProj_apply]
  cases k with
  | sphere =>
    constructor
    · intro h
      refine ⟨clampToBox B c, clampToBox_mem_closedBox B c, ?_⟩
      rw [mem_kernelRegion_iff, kernelPredicate_sphere, norm_sub_rev]
      rw [boxIntersectsKernel, boxDist_eq_norm] at h
      exact h
    · rintro ⟨q, hq, hqk⟩
      rw [mem_kernelRegion_iff, kernelPredicate_sphere, norm_sub_rev] at hqk
      exact lt_of_le_of_lt (boxDist_le_dist_of_mem_closedBox hq) hqk
  | circle =>
    constructor
    · intro h
      refine ⟨clampToBox B c, clampToBox_mem_closedBox B c, ?_⟩
      rw [mem_kernelRegion_iff, kernelPredicate_circle]
      have heq : clampToBox B c - c = -(c - clampToBox B c) := by abel
      rw [heq, hneg, norm_neg]
      exact h
    · rintro ⟨q, hq, hqk⟩
      rw [mem_kernelRegion_iff, kernelPredicate_circle] at hqk
      have h0 := abs_sub_clampToBox_le B c hq 0
      have h1 := abs_sub_clampToBox_le B c hq 1
      have hle : ‖xyProj (c - clampToBox B c)‖ ≤ ‖xyProj (q - c)‖ := by
        have hsq : ‖xyProj (c - clampToBox B c)‖ ^ 2 ≤ ‖xyProj (q - c)‖ ^ 2 := by
          rw [norm_xyProj_sq, norm_xyProj_sq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
            PiLp.sub_apply]
          have ha0 : |c 0 - q 0| = |q 0 - c 0| := abs_sub_comm _ _
          have ha1 : |c 1 - q 1| = |q 1 - c 1| := abs_sub_comm _ _
          nlinarith [sq_abs (c 0 - clampToBox B c 0), sq_abs (c 1 - clampToBox B c 1),
            sq_abs (q 0 - c 0), sq_abs (q 1 - c 1), abs_nonneg (c 0 - clampToBox B c 0),
            abs_nonneg (c 1 - clampToBox B c 1), abs_nonneg (q 0 - c 0), abs_nonneg (q 1 - c 1)]
        nlinarith [norm_nonneg (xyProj (c - clampToBox B c)), norm_nonneg (xyProj (q - c))]
      exact lt_of_le_of_lt hle hqk
  | cube =>
    constructor
    · intro h
      refine ⟨clampToBox B c, clampToBox_mem_closedBox B c, ?_⟩
      rw [mem_kernelRegion_iff, kernelPredicate_cube]
      have heq : WithLp.ofLp (clampToBox B c - c) = -WithLp.ofLp (c - clampToBox B c) := by
        ext i; simp
      rw [heq, norm_neg]
      exact h
    · rintro ⟨q, hq, hqk⟩
      rw [mem_kernelRegion_iff, kernelPredicate_cube, norm_ofLp_lt_iff] at hqk
      rw [boxIntersectsKernel, norm_ofLp_lt_iff]
      refine ⟨hqk.1, fun i ↦ ?_⟩
      rw [PiLp.sub_apply]
      have hle := abs_sub_clampToBox_le B c hq i
      rw [abs_sub_comm (c i) (q i)] at hle
      exact lt_of_le_of_lt hle (hqk.2 i)
  | square =>
    constructor
    · intro h
      refine ⟨clampToBox B c, clampToBox_mem_closedBox B c, ?_⟩
      rw [mem_kernelRegion_iff, kernelPredicate_square]
      have heq : WithLp.ofLp (xyProj (clampToBox B c - c)) =
          -WithLp.ofLp (xyProj (c - clampToBox B c)) := by
        ext i; fin_cases i <;> simp [xyProj_apply]
      rw [heq, norm_neg]
      exact h
    · rintro ⟨q, hq, hqk⟩
      rw [mem_kernelRegion_iff, kernelPredicate_square, norm_ofLp_lt_iff] at hqk
      rw [boxIntersectsKernel, norm_ofLp_lt_iff]
      refine ⟨hqk.1, fun i ↦ ?_⟩
      fin_cases i
      · dsimp only
        rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, xyProj_apply_zero, PiLp.sub_apply]
        have hle := abs_sub_clampToBox_le B c hq 0
        rw [abs_sub_comm (c 0) (q 0)] at hle
        exact lt_of_le_of_lt hle (by simpa [xyProj_apply_zero] using hqk.2 0)
      · dsimp only
        rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, xyProj_apply_one, PiLp.sub_apply]
        have hle := abs_sub_clampToBox_le B c hq 1
        rw [abs_sub_comm (c 1) (q 1)] at hle
        exact lt_of_le_of_lt hle (by simpa [xyProj_apply_one] using hqk.2 1)
      · dsimp only
        rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, xyProj_apply_two, abs_zero]
        exact hqk.1

/-- Negated intersection criterion for Step 1b pruning (`main.tex:551`): `¬ boxIntersectsKernel`
holds iff `closedBox B` is disjoint from `kernelRegion k c r`. -/
theorem not_boxIntersectsKernel_iff_disjoint (k : KernelKind) (B : BoxIntegral.Box (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    ¬ boxIntersectsKernel k B c r ↔ Disjoint (closedBox B) (kernelRegion k c r) := by
  rw [boxIntersectsKernel_iff, Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-- Containment implies intersection for any non-degenerate octant box `B`. -/
theorem boxIntersectsKernel_of_boxContainedInKernel {k : KernelKind}
    {B : BoxIntegral.Box (Fin 3)} {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (h : boxContainedInKernel k B c r) :
    boxIntersectsKernel k B c r := by
  rw [boxIntersectsKernel_iff]
  have hsub := (boxContainedInKernel_iff k B c r).mp h
  exact ⟨clampToBox B c, clampToBox_mem_closedBox B c, hsub (clampToBox_mem_closedBox B c)⟩

end Papers.arxiv_2603_06771

end
