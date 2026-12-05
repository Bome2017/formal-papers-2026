module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, "Characterization of
   bichromatic maximum-sum matchings of points and matching equilibrium", arXiv:2607.10070,
   https://arxiv.org/abs/2607.10070. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Core Definitions for Bichromatic Max-Sum Matchings and Matching Equilibrium

Core definitions and basic API lemmas for the formalization of Oscar Chacón-Rivera's
`arXiv:2607.10070`, covering admissible planar semimetrics, squared Euclidean distance,
bichromatic matchings and their total weights, max-sum, $2$-local max-sum, and balanced
(equilibrium) matchings, distance-difference regions $H(a_i, a_j)$, $h(a_i, a_j)$, and strips
$S(a_i, a_j)$, directed red cycles with their gains and induced cycle permutations, distance
matrices, distance-difference functions $\Phi_{ik}$ and $\Psi_{j\ell}$, and difference spans.

## Main declarations

- `IsPlaneSemimetric`, `HasPathConnectedLevelSets`, `IsAdmissiblePlaneSemimetric`: planar
  semimetric axioms, path-connectedness of distance-difference level sets, and admissible
  continuous semimetrics.
- `sqDist`, `continuous_sqDist`, `isPlaneSemimetric_sqDist`, `isPlaneSemimetric_dist`,
  `continuous_dist_uncurry`: squared Euclidean distance, continuity, and semimetric instances.
- `matchingWeight`, `IsMaxSumMatching`, `IsTwoLocalMaxSum`, `IsBalancedMatching`: total
  matching weight, global and $2$-local max-sum optimality, and matching equilibrium.
- `HSet`, `hSet`, `SSet`, `mem_SSet_of_isTwoLocalMaxSum_left`,
  `mem_SSet_of_isTwoLocalMaxSum_right`, `nonempty_SSet_of_isTwoLocalMaxSum`: distance-difference
  half-spaces/regions and strips, together with the $2$-local nonemptiness property.
- `cycleNext`, `cycleGain`, `cyclePerm`, `matchingWeight_cyclePerm_sub`: cyclic successor on
  `Fin m`, directed red cycle gains, and the weight change along an induced cycle permutation.
- `distMatrix`, `redDiffFun`, `blueDiffFun`, `diffSpan`: $n \times n$ distance matrix,
  distance-difference functions, and vector-difference span.

## Source correspondence

- `main.tex`: Section `\label{sec:bichromatic}`,
  Subsections `\label{subsec:bic-1}` and `\label{subsec:bic-2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10070

/-! ### Planar Semimetrics and Squared Euclidean Distance -/

/-- A function `d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ` is a planar
semimetric if it is nonnegative, vanishes on the diagonal, and is symmetric. -/
def IsPlaneSemimetric (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x)

theorem isPlaneSemimetric_def (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPlaneSemimetric d =
      ((∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x)) := by rfl

theorem isPlaneSemimetric_iff {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPlaneSemimetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) := by rfl

theorem IsPlaneSemimetric.nonneg {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsPlaneSemimetric d) (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ d x y := by
  exact (isPlaneSemimetric_iff.mp hd).1 x y

theorem IsPlaneSemimetric.self {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsPlaneSemimetric d) (x : EuclideanSpace ℝ (Fin 2)) : d x x = 0 := by
  exact (isPlaneSemimetric_iff.mp hd).2.1 x

theorem IsPlaneSemimetric.symm {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsPlaneSemimetric d) (x y : EuclideanSpace ℝ (Fin 2)) : d x y = d y x := by
  exact (isPlaneSemimetric_iff.mp hd).2.2 x y

/-- Every distance-difference level set `{z | d p z - d q z = t}` for distinct `p ≠ q` has
any two of its points joined by a path inside the level set. -/
def HasPathConnectedLevelSets
    (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q → ∀ t : ℝ,
    ∀ x ∈ {z | d p z - d q z = t}, ∀ y ∈ {z | d p z - d q z = t},
      JoinedIn {z | d p z - d q z = t} x y

theorem hasPathConnectedLevelSets_def
    (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasPathConnectedLevelSets d =
      (∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q → ∀ t : ℝ,
        ∀ x ∈ {z | d p z - d q z = t}, ∀ y ∈ {z | d p z - d q z = t},
          JoinedIn {z | d p z - d q z = t} x y) := by rfl

/-- `HasPathConnectedLevelSets d` is equivalent to every nonempty level set
`{z | d p z - d q z = t}` (`p ≠ q`) being path-connected (`IsPathConnected`). -/
theorem hasPathConnectedLevelSets_iff_isPathConnected
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ} :
    HasPathConnectedLevelSets d ↔
      ∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q → ∀ t : ℝ,
        {z | d p z - d q z = t}.Nonempty → IsPathConnected {z | d p z - d q z = t} := by
  constructor
  · intro h p q hpq t ⟨x, hx⟩
    exact ⟨x, hx, fun y hy ↦ h p q hpq t x hx y hy⟩
  · intro h p q hpq t x hx y hy
    exact (h p q hpq t ⟨x, hx⟩).joinedIn x hx y hy

theorem HasPathConnectedLevelSets.joinedIn
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : HasPathConnectedLevelSets d) {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    {t : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ {z | d p z - d q z = t})
    (hy : y ∈ {z | d p z - d q z = t}) : JoinedIn {z | d p z - d q z = t} x y := by
  exact hd p q hpq t x hx y hy

/-- An admissible planar semimetric is a continuous planar semimetric whose distance-difference
level sets for distinct foci are path-connected. -/
def IsAdmissiblePlaneSemimetric
    (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  Continuous (Function.uncurry d) ∧ IsPlaneSemimetric d ∧ HasPathConnectedLevelSets d

theorem isAdmissiblePlaneSemimetric_def
    (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsAdmissiblePlaneSemimetric d =
      (Continuous (Function.uncurry d) ∧ IsPlaneSemimetric d ∧
        HasPathConnectedLevelSets d) := by rfl

theorem isAdmissiblePlaneSemimetric_iff
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsAdmissiblePlaneSemimetric d ↔
      Continuous (Function.uncurry d) ∧ IsPlaneSemimetric d ∧
        HasPathConnectedLevelSets d := by rfl

theorem IsAdmissiblePlaneSemimetric.continuous
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsAdmissiblePlaneSemimetric d) : Continuous (Function.uncurry d) := by
  exact (isAdmissiblePlaneSemimetric_iff.mp hd).1

theorem IsAdmissiblePlaneSemimetric.isPlaneSemimetric
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsAdmissiblePlaneSemimetric d) : IsPlaneSemimetric d := by
  exact (isAdmissiblePlaneSemimetric_iff.mp hd).2.1

theorem IsAdmissiblePlaneSemimetric.hasPathConnectedLevelSets
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : IsAdmissiblePlaneSemimetric d) : HasPathConnectedLevelSets d := by
  exact (isAdmissiblePlaneSemimetric_iff.mp hd).2.2

/-- The squared Euclidean distance `dist p q ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sqDist (p q : EuclideanSpace ℝ (Fin 2)) : ℝ := dist p q ^ 2

theorem sqDist_def (p q : EuclideanSpace ℝ (Fin 2)) : sqDist p q = dist p q ^ 2 := by rfl

/-- Squared Euclidean distance expressed as the squared norm of the difference. -/
theorem sqDist_eq_norm_sq (p q : EuclideanSpace ℝ (Fin 2)) : sqDist p q = ‖p - q‖ ^ 2 := by
  rw [sqDist_def, dist_eq_norm]

@[simp] theorem sqDist_self (p : EuclideanSpace ℝ (Fin 2)) : sqDist p p = 0 := by
  simp [sqDist_def]

/-- Squared Euclidean distance is nonnegative. -/
theorem sqDist_nonneg (p q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ sqDist p q := by
  rw [sqDist_def]
  positivity

/-- Squared Euclidean distance is symmetric. -/
theorem sqDist_comm (p q : EuclideanSpace ℝ (Fin 2)) : sqDist p q = sqDist q p := by
  rw [sqDist_def, sqDist_def, dist_comm]

/-- Squared Euclidean distance is continuous on the product plane. -/
theorem continuous_sqDist : Continuous (Function.uncurry sqDist) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    dist p.1 p.2 ^ 2)
  exact continuous_dist.pow 2

/-- Squared Euclidean distance is a planar semimetric. -/
theorem isPlaneSemimetric_sqDist : IsPlaneSemimetric sqDist := by
  exact isPlaneSemimetric_iff.mpr ⟨sqDist_nonneg, fun p ↦ sqDist_self p, sqDist_comm⟩

/-- Euclidean distance is a planar semimetric. -/
theorem isPlaneSemimetric_dist :
    IsPlaneSemimetric (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) := by
  exact isPlaneSemimetric_iff.mpr ⟨fun _ _ ↦ dist_nonneg, dist_self, dist_comm⟩

/-- Euclidean distance is continuous on the product plane. -/
theorem continuous_dist_uncurry :
    Continuous (Function.uncurry
      (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  exact continuous_dist

/-! ### Matchings, Weights, Max-Sum, and Equilibrium -/

/-- Total weight of the matching `i ↦ (a i, b (σ i))` under weight function `d`. -/
def matchingWeight {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, d (a i) (b (σ i))

theorem matchingWeight_def {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) (σ : Equiv.Perm (Fin n)) :
    matchingWeight d a b σ = ∑ i : Fin n, d (a i) (b (σ i)) := by rfl

@[simp] theorem matchingWeight_one {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) : matchingWeight d a b 1 = ∑ i : Fin n, d (a i) (b i) := by rfl

/-- The identity matching `i ↦ (a i, b i)` is max-sum if every permutation matching has weight
at most `matchingWeight d a b 1`. -/
def IsMaxSumMatching {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    Prop :=
  ∀ σ : Equiv.Perm (Fin n), matchingWeight d a b σ ≤ matchingWeight d a b 1

theorem isMaxSumMatching_def {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) :
    IsMaxSumMatching d a b =
      (∀ σ : Equiv.Perm (Fin n), matchingWeight d a b σ ≤ matchingWeight d a b 1) := by rfl

theorem isMaxSumMatching_iff {α β : Type*} {n : ℕ} {d : α → β → ℝ} {a : Fin n → α}
    {b : Fin n → β} :
    IsMaxSumMatching d a b ↔
      ∀ σ : Equiv.Perm (Fin n), matchingWeight d a b σ ≤ matchingWeight d a b 1 := by rfl

/-- The identity matching `i ↦ (a i, b i)` is $2$-local max-sum if swapping any two blue
endpoints does not increase the weight of those two pairs. -/
def IsTwoLocalMaxSum {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    Prop :=
  ∀ i j : Fin n, d (a i) (b j) + d (a j) (b i) ≤ d (a i) (b i) + d (a j) (b j)

theorem isTwoLocalMaxSum_def {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) :
    IsTwoLocalMaxSum d a b =
      (∀ i j : Fin n, d (a i) (b j) + d (a j) (b i) ≤ d (a i) (b i) + d (a j) (b j)) := by rfl

theorem isTwoLocalMaxSum_iff {α β : Type*} {n : ℕ} {d : α → β → ℝ} {a : Fin n → α}
    {b : Fin n → β} :
    IsTwoLocalMaxSum d a b ↔
      ∀ i j : Fin n, d (a i) (b j) + d (a j) (b i) ≤ d (a i) (b i) + d (a j) (b j) := by rfl

/-- Every max-sum matching is $2$-local max-sum. -/
theorem IsMaxSumMatching.isTwoLocalMaxSum {α β : Type*} {n : ℕ} {d : α → β → ℝ}
    {a : Fin n → α} {b : Fin n → β} (hM : IsMaxSumMatching d a b) :
    IsTwoLocalMaxSum d a b := by
  rw [isTwoLocalMaxSum_iff]
  intro i j
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · have hswap : matchingWeight d a b (Equiv.swap i j) ≤ matchingWeight d a b 1 :=
      (isMaxSumMatching_iff.mp hM) (Equiv.swap i j)
    rw [matchingWeight_def, matchingWeight_one] at hswap
    have hL : ∑ k : Fin n, d (a k) (b (Equiv.swap i j k)) =
        d (a i) (b j) + (d (a j) (b i) +
          ∑ k ∈ (Finset.univ.erase i).erase j, d (a k) (b k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hR : ∑ k : Fin n, d (a k) (b k) =
        d (a i) (b i) + (d (a j) (b j) +
          ∑ k ∈ (Finset.univ.erase i).erase j, d (a k) (b k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    linarith

/-- A matching is balanced (in equilibrium) if every permutation matching has the same total
weight as the identity matching. -/
def IsBalancedMatching {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    Prop :=
  ∀ σ : Equiv.Perm (Fin n), matchingWeight d a b σ = matchingWeight d a b 1

theorem isBalancedMatching_def {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) :
    IsBalancedMatching d a b =
      (∀ σ : Equiv.Perm (Fin n), matchingWeight d a b σ = matchingWeight d a b 1) := by rfl

theorem isBalancedMatching_iff {α β : Type*} {n : ℕ} {d : α → β → ℝ} {a : Fin n → α}
    {b : Fin n → β} :
    IsBalancedMatching d a b ↔
      ∀ σ : Equiv.Perm (Fin n), matchingWeight d a b σ = matchingWeight d a b 1 := by rfl

/-- Every balanced matching is max-sum. -/
theorem IsBalancedMatching.isMaxSumMatching {α β : Type*} {n : ℕ} {d : α → β → ℝ}
    {a : Fin n → α} {b : Fin n → β} (hM : IsBalancedMatching d a b) :
    IsMaxSumMatching d a b := by
  exact isMaxSumMatching_iff.mpr fun σ ↦ ((isBalancedMatching_iff.mp hM) σ).le

/-- A matching is balanced if and only if all permutation matchings have equal total weight. -/
theorem isBalancedMatching_iff_forall_eq {α β : Type*} {n : ℕ} {d : α → β → ℝ}
    {a : Fin n → α} {b : Fin n → β} :
    IsBalancedMatching d a b ↔
      ∀ σ τ : Equiv.Perm (Fin n), matchingWeight d a b σ = matchingWeight d a b τ := by
  rw [isBalancedMatching_iff]
  exact ⟨fun h σ τ ↦ (h σ).trans (h τ).symm, fun h σ ↦ h σ 1⟩

/-! ### `H`-Sets, `h`-Sets, and Strips -/

/-- The distance-difference region `H(a_i, a_j)` of points `x` for which `{(a_i, x), (a_j, b_j)}`
is max-sum. -/
def HSet {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) : Set X :=
  {x : X | d (a i) (b j) - d (a j) (b j) ≤ d (a i) x - d (a j) x}

theorem HSet_def {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) :
    HSet d a b i j = {x : X | d (a i) (b j) - d (a j) (b j) ≤ d (a i) x - d (a j) x} := by rfl

@[simp] theorem mem_HSet_iff {X : Type*} {n : ℕ} {d : X → X → ℝ} {a b : Fin n → X}
    {i j : Fin n} {x : X} :
    x ∈ HSet d a b i j ↔ d (a i) (b j) - d (a j) (b j) ≤ d (a i) x - d (a j) x := by rfl

/-- The complementary distance-difference region `h(a_i, a_j) = H(a_j, a_i)`. -/
def hSet {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) : Set X :=
  HSet d a b j i

theorem hSet_eq_HSet_swap {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) :
    hSet d a b i j = HSet d a b j i := by rfl

theorem hSet_def {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) :
    hSet d a b i j = {x : X | d (a i) x - d (a j) x ≤ d (a i) (b i) - d (a j) (b i)} := by
  ext x
  change x ∈ hSet d a b i j ↔ d (a i) x - d (a j) x ≤ d (a i) (b i) - d (a j) (b i)
  rw [hSet_eq_HSet_swap, mem_HSet_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp] theorem mem_hSet_iff {X : Type*} {n : ℕ} {d : X → X → ℝ} {a b : Fin n → X}
    {i j : Fin n} {x : X} :
    x ∈ hSet d a b i j ↔ d (a i) x - d (a j) x ≤ d (a i) (b i) - d (a j) (b i) := by
  rw [hSet_def]; rfl

/-- The strip `S(a_i, a_j) = H(a_i, a_j) ∩ h(a_i, a_j)`. -/
def SSet {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) : Set X :=
  HSet d a b i j ∩ hSet d a b i j

theorem SSet_def {X : Type*} {n : ℕ} (d : X → X → ℝ) (a b : Fin n → X) (i j : Fin n) :
    SSet d a b i j = HSet d a b i j ∩ hSet d a b i j := by rfl

@[simp] theorem mem_SSet_iff {X : Type*} {n : ℕ} {d : X → X → ℝ} {a b : Fin n → X}
    {i j : Fin n} {x : X} :
    x ∈ SSet d a b i j ↔
      d (a i) (b j) - d (a j) (b j) ≤ d (a i) x - d (a j) x ∧
        d (a i) x - d (a j) x ≤ d (a i) (b i) - d (a j) (b i) := by
  rw [SSet_def, Set.mem_inter_iff, mem_HSet_iff, mem_hSet_iff]

/-- Under $2$-local max-sum optimality, `b i` lies in `SSet d a b i j`. -/
theorem mem_SSet_of_isTwoLocalMaxSum_left {X : Type*} {n : ℕ} {d : X → X → ℝ}
    {a b : Fin n → X} (hM : IsTwoLocalMaxSum d a b) (i j : Fin n) :
    b i ∈ SSet d a b i j := by
  rw [mem_SSet_iff]
  have hij := (isTwoLocalMaxSum_iff.mp hM) i j
  exact ⟨by linarith, le_rfl⟩

/-- Under $2$-local max-sum optimality, `b j` lies in `SSet d a b i j`. -/
theorem mem_SSet_of_isTwoLocalMaxSum_right {X : Type*} {n : ℕ} {d : X → X → ℝ}
    {a b : Fin n → X} (hM : IsTwoLocalMaxSum d a b) (i j : Fin n) :
    b j ∈ SSet d a b i j := by
  rw [mem_SSet_iff]
  have hij := (isTwoLocalMaxSum_iff.mp hM) i j
  exact ⟨le_rfl, by linarith⟩

/-- Under $2$-local max-sum optimality, the strip `SSet d a b i j` is nonempty. -/
theorem nonempty_SSet_of_isTwoLocalMaxSum {X : Type*} {n : ℕ} {d : X → X → ℝ}
    {a b : Fin n → X} (hM : IsTwoLocalMaxSum d a b) (i j : Fin n) :
    (SSet d a b i j).Nonempty :=
  ⟨b i, mem_SSet_of_isTwoLocalMaxSum_left hM i j⟩

/-! ### Directed Red Cycles, Cycle Gains, and Cycle Permutations -/

/-- Cyclic successor on `Fin m`: `j ↦ (j + 1) mod m`. -/
def cycleNext {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩

theorem cycleNext_def {m : ℕ} (j : Fin m) :
    cycleNext j = ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩ := by rfl

private def cyclePrev {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ j.pos⟩

private lemma cyclePrev_cycleNext {m : ℕ} (j : Fin m) : cyclePrev (cycleNext j) = j := by
  apply Fin.ext
  change ((j.1 + 1) % m + (m - 1)) % m = j.1
  rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le j.pos, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt j.isLt

private lemma cycleNext_cyclePrev {m : ℕ} (j : Fin m) : cycleNext (cyclePrev j) = j := by
  apply Fin.ext
  change ((j.1 + (m - 1)) % m + 1) % m = j.1
  rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel j.pos, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt j.isLt

private def cycleNextEquiv (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := cycleNext
  invFun := cyclePrev
  left_inv := cyclePrev_cycleNext
  right_inv := cycleNext_cyclePrev

/-- `cycleNext` is injective on `Fin m`. -/
theorem cycleNext_injective {m : ℕ} : Function.Injective (cycleNext (m := m)) :=
  (cycleNextEquiv m).injective

/-- `cycleNext` is bijective on `Fin m`. -/
theorem cycleNext_bijective {m : ℕ} : Function.Bijective (cycleNext (m := m)) :=
  (cycleNextEquiv m).bijective

/-- Summing a function over `Fin m` is invariant under precomposition with `cycleNext`. -/
theorem sum_comp_cycleNext {m : ℕ} (f : Fin m → ℝ) :
    ∑ j : Fin m, f (cycleNext j) = ∑ j : Fin m, f j :=
  Fintype.sum_bijective cycleNext cycleNext_bijective _ _ fun _ ↦ rfl

/-- The gain of a directed red cycle `c : Fin m → Fin n`, measuring the change in total matching
weight when each `a (c j)` is reassigned from `b (c j)` to `b (c (cycleNext j))`. -/
def cycleGain {α β : Type*} {n m : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β)
    (c : Fin m → Fin n) : ℝ :=
  ∑ j : Fin m, (d (a (c j)) (b (c (cycleNext j))) - d (a (c j)) (b (c j)))

theorem cycleGain_def {α β : Type*} {n m : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) (c : Fin m → Fin n) :
    cycleGain d a b c =
      ∑ j : Fin m, (d (a (c j)) (b (c (cycleNext j))) - d (a (c j)) (b (c j))) := by rfl

/-- Relabeled cycle gain grouping terms by the shifted blue endpoint `b (c (cycleNext j))`. -/
theorem cycleGain_eq_sum_sub_next {α β : Type*} {n m : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) (c : Fin m → Fin n) :
    cycleGain d a b c =
      ∑ j : Fin m,
        (d (a (c j)) (b (c (cycleNext j))) - d (a (c (cycleNext j))) (b (c (cycleNext j)))) := by
  rw [cycleGain_def, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  exact (sum_comp_cycleNext fun k ↦ d (a (c k)) (b (c k))).symm

/-- Permutation of `Fin n` induced by an injective directed cycle `c : Fin m → Fin n`, sending
`c j ↦ c (cycleNext j)` and fixing all indices outside `Set.range c`. -/
noncomputable def cyclePerm {n m : ℕ} (c : Fin m → Fin n) (hc : Function.Injective c) :
    Equiv.Perm (Fin n) :=
  (cycleNextEquiv m).viaEmbedding ⟨c, hc⟩

theorem cyclePerm_apply_cycle {n m : ℕ} (c : Fin m → Fin n) (hc : Function.Injective c)
    (j : Fin m) : cyclePerm c hc (c j) = c (cycleNext j) := by
  exact (cycleNextEquiv m).viaEmbedding_apply ⟨c, hc⟩ j

theorem cyclePerm_apply_of_notMem_range {n m : ℕ} (c : Fin m → Fin n) (hc : Function.Injective c)
    {i : Fin n} (hi : i ∉ Set.range c) : cyclePerm c hc i = i := by
  exact (cycleNextEquiv m).viaEmbedding_apply_of_notMem ⟨c, hc⟩ i hi

/-- Shifting along an injective cycle `c` changes the matching weight by `cycleGain d a b c`. -/
theorem matchingWeight_cyclePerm_sub {α β : Type*} {n m : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) (c : Fin m → Fin n) (hc : Function.Injective c) :
    matchingWeight d a b (cyclePerm c hc) - matchingWeight d a b 1 = cycleGain d a b c := by
  rw [matchingWeight_def, matchingWeight_one, ← Finset.sum_sub_distrib]
  have hsub :
      ∑ i : Fin n, (d (a i) (b (cyclePerm c hc i)) - d (a i) (b i)) =
        ∑ i ∈ Finset.univ.map ⟨c, hc⟩, (d (a i) (b (cyclePerm c hc i)) - d (a i) (b i)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hi_range : i ∉ Set.range c := by
      rintro ⟨j, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    rw [cyclePerm_apply_of_notMem_range c hc hi_range, sub_self]
  rw [hsub, Finset.sum_map, cycleGain_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change d (a (c j)) (b (cyclePerm c hc (c j))) - d (a (c j)) (b (c j)) = _
  rw [cyclePerm_apply_cycle]

/-! ### Distance Matrix, Distance-Difference Functions, and Difference Spans -/

/-- The `n × n` distance matrix with `(i, j)` entry `d (a i) (b j)`. -/
def distMatrix {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ d (a i) (b j)

theorem distMatrix_def {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    distMatrix d a b = Matrix.of fun i j ↦ d (a i) (b j) := by rfl

@[simp] theorem distMatrix_apply {α β : Type*} {n : ℕ} (d : α → β → ℝ) (a : Fin n → α)
    (b : Fin n → β) (i j : Fin n) : distMatrix d a b i j = d (a i) (b j) := by rfl

/-- The red-pair distance-difference function `Φ_{ik}(x) = d (a i) x - d (a k) x`. -/
def redDiffFun {X : Type*} {n : ℕ} (d : X → X → ℝ) (a : Fin n → X) (i k : Fin n) (x : X) :
    ℝ :=
  d (a i) x - d (a k) x

theorem redDiffFun_def {X : Type*} {n : ℕ} (d : X → X → ℝ) (a : Fin n → X) (i k : Fin n) :
    redDiffFun d a i k = fun x ↦ d (a i) x - d (a k) x := by rfl

@[simp] theorem redDiffFun_apply {X : Type*} {n : ℕ} (d : X → X → ℝ) (a : Fin n → X)
    (i k : Fin n) (x : X) : redDiffFun d a i k x = d (a i) x - d (a k) x := by rfl

/-- The blue-pair distance-difference function `Ψ_{jℓ}(x) = d x (b j) - d x (b l)`. -/
def blueDiffFun {X : Type*} {n : ℕ} (d : X → X → ℝ) (b : Fin n → X) (j l : Fin n) (x : X) :
    ℝ :=
  d x (b j) - d x (b l)

theorem blueDiffFun_def {X : Type*} {n : ℕ} (d : X → X → ℝ) (b : Fin n → X) (j l : Fin n) :
    blueDiffFun d b j l = fun x ↦ d x (b j) - d x (b l) := by rfl

@[simp] theorem blueDiffFun_apply {X : Type*} {n : ℕ} (d : X → X → ℝ) (b : Fin n → X)
    (j l : Fin n) (x : X) : blueDiffFun d b j l x = d x (b j) - d x (b l) := by rfl

/-- The linear span of all pairwise differences `p i - p k` of a finite family `p : Fin n → V`. -/
def diffSpan {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (p : Fin n → V) :
    Submodule ℝ V :=
  Submodule.span ℝ {v : V | ∃ i k : Fin n, v = p i - p k}

theorem diffSpan_def {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (p : Fin n → V) :
    diffSpan p = Submodule.span ℝ {v : V | ∃ i k : Fin n, v = p i - p k} := by rfl

/-- Every pairwise difference `p i - p k` belongs to `diffSpan p`. -/
theorem sub_mem_diffSpan {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (p : Fin n → V)
    (i k : Fin n) : p i - p k ∈ diffSpan p := by
  exact Submodule.subset_span ⟨i, k, rfl⟩

end Papers.arxiv_2607_10070
