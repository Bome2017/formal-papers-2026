module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "A problem on sumset
   sizes of sets of lattice points", arXiv:2607.20571, https://arxiv.org/abs/2607.20571.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2607_20571.SumsetSizes

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Bounds, Lattice-Point Diameters, and Cube Bounds for Sumset Sizes

This module formalizes the second part of Melvyn B. Nathanson,
*"A problem on sumset sizes of sets of lattice points"* (`arXiv:2607.20571`), studying the finite
interval and discrete-cube cutoffs that realize every $h$-fold (and restricted $h$-fold) sumset
size of $k$-element subsets of $\mathbb{Z}$ and $\mathbb{Z}^n$, together with the
$\ell^\infty$-diameter translation reduction and the root-comparison inequality
$N_n(h, k) \le N(h, k)^{1/n}$, proved under standard Lean axioms.

## Main declarations

* `sumsetSizeRange_finite`, `restrictedSumsetSizeRange_finite`: finiteness of $\mathcal{R}_X(h, k)$
  and $\widehat{\mathcal{R}}_X(h, k)$ for every additive commutative semigroup $X$.
* `intervalSumsetSizes`, `intervalRestrictedSumsetSizes`, `cubeSumsetSizes`,
  `cubeRestrictedSumsetSizes`: sumset-size ranges restricted to $[0, N] \cap \mathbb{Z}$ and
  $[0, M]^n \cap \mathbb{Z}^n$, with finite-cutoff existence (`exists_pos_intervalSumsetSizes_eq`,
  `exists_pos_intervalRestrictedSumsetSizes_eq`, `exists_int_intervalSumsetSizes_eq`,
  `exists_int_intervalRestrictedSumsetSizes_eq`, `exists_pos_cubeSumsetSizes_eq`,
  `exists_pos_cubeRestrictedSumsetSizes_eq`).
* `minIntervalBound`, `minRestrictedIntervalBound`, `minCubeBound`, `minRestrictedCubeBound`:
  minimal positive cutoffs $N(h, k)$, $\widehat{N}(h, k)$, $N_n(h, k)$, $\widehat{N}_n(h, k)$, with
  `IsLeast` characterizations over $\mathbb{N}$ and (for $k \ge 2$) over $\mathbb{Z}$, dimension
  antitonicity, and the $g$-adic Freiman bound `minIntervalBound_le_gAdic_sum`.
* `intToRealVec`, `norm_pi_eq_sup'_abs`, `diam_eq_sSup_norm_sub`,
  `exists_vadd_subset_Icc_of_diam_le`, `diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube`:
  $\ell^\infty$-norm and diameter identities on $\mathbb{R}^n$ and translation into $[0, d]^n$.
* `CubeBoundLeRoot`: the root inequality $N_n(h, k) \le N(h, k)^{1/n}$, proved for $k = 2$
  (`cubeBoundLeRoot_two_right`), with arithmetic-progression rigidity (`sub_one_le_minCubeBound`),
  high-dimensional failure for $h \ge 2$, $k \ge 3$ (`exists_not_cubeBoundLeRoot`), and exact
  disproof at $(h, k) = (2, 3)$ for all $n \ge 2$ (`not_cubeBoundLeRoot_two_three`).

## Source correspondence

* Lines 188–196: `sumsetSizeRange_finite`, `restrictedSumsetSizeRange_finite`,
  `exists_pos_intervalSumsetSizes_eq`, `exists_pos_intervalRestrictedSumsetSizes_eq`.
* Problem 1 (`\label{lattice:N}`, lines 200–210): `intervalSumsetSizes`,
  `intervalRestrictedSumsetSizes`, `exists_int_intervalSumsetSizes_eq`,
  `exists_int_intervalRestrictedSumsetSizes_eq`.
* Problem 2 (lines 212–216): `minIntervalBound`, `minRestrictedIntervalBound`,
  `isLeast_minIntervalBound`, `isLeast_minRestrictedIntervalBound`,
  `isLeast_int_minIntervalBound`, `isLeast_int_minRestrictedIntervalBound`.
* Lines 226–235: `norm_pi_eq_sup'_abs`, `diam_eq_sSup_norm_sub`,
  `exists_vadd_subset_Icc_of_diam_le`, `exists_vadd_subset_Icc_diam`,
  `diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube`,
  `mem_cubeSumsetSizes_iff_exists_diam_le`.
* Problem 3 (lines 242–255): `cubeSumsetSizes`, `minCubeBound`, `CubeBoundLeRoot`,
  `cubeBoundLeRoot_iff_pow_le`, `cubeBoundLeRoot_two_right`, `sub_one_le_minCubeBound`,
  `exists_not_cubeBoundLeRoot`, `sumsetSizeRange_int_two_three`, `minIntervalBound_two_three`,
  `minCubeBound_two_three`, `not_cubeBoundLeRoot_two_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2607_20571

/-! ### Finiteness of sumset-size ranges -/

section FiniteRange

/-- When `1 ≤ k`, `A.ncard = k` implies `A.Finite`, simplifying `mem_sumsetSizeRange_iff`. -/
theorem mem_sumsetSizeRange_of_pos_iff {X : Type*} [AddCommSemigroup X] {h k t : ℕ} (hk : 1 ≤ k) :
    t ∈ sumsetSizeRange X h k ↔ ∃ A : Set X, A.ncard = k ∧ (hFoldSumset h A).ncard = t := by
  rw [mem_sumsetSizeRange_iff]
  exact ⟨fun ⟨A, _, hcard, ht⟩ => ⟨A, hcard, ht⟩,
    fun ⟨A, hcard, ht⟩ => ⟨A, Set.finite_of_ncard_pos (by omega), hcard, ht⟩⟩

/-- When `1 ≤ k`, `A.ncard = k` implies `A.Finite`, simplifying
`mem_restrictedSumsetSizeRange_iff`. -/
theorem mem_restrictedSumsetSizeRange_of_pos_iff {X : Type*} [AddCommSemigroup X] {h k t : ℕ}
    (hk : 1 ≤ k) :
    t ∈ restrictedSumsetSizeRange X h k ↔
      ∃ A : Set X, A.ncard = k ∧ (restrictedSumset h A).ncard = t := by
  rw [mem_restrictedSumsetSizeRange_iff]
  exact ⟨fun ⟨A, _, hcard, ht⟩ => ⟨A, hcard, ht⟩,
    fun ⟨A, hcard, ht⟩ => ⟨A, Set.finite_of_ncard_pos (by omega), hcard, ht⟩⟩

/-- Every range of `h`-fold sumset sizes `sumsetSizeRange X h k` is finite (`⊆ [0, k ^ h]`). -/
theorem sumsetSizeRange_finite (X : Type*) [AddCommSemigroup X] (h k : ℕ) :
    (sumsetSizeRange X h k).Finite := by
  refine (Set.finite_Iic (k ^ h)).subset fun t ht => ?_
  rcases mem_sumsetSizeRange_iff.mp ht with ⟨A, hA, hcard, rfl⟩
  rw [Set.mem_Iic]
  cases h with
  | zero => simp
  | succ m => exact hcard ▸ ncard_hFoldSumset_le hA (Nat.succ_pos m)

/-- Every range of restricted `h`-fold sumset sizes `restrictedSumsetSizeRange X h k` is finite. -/
theorem restrictedSumsetSizeRange_finite (X : Type*) [AddCommSemigroup X] (h k : ℕ) :
    (restrictedSumsetSizeRange X h k).Finite := by
  refine (Set.finite_Iic (k ^ h)).subset fun t ht => ?_
  rcases mem_restrictedSumsetSizeRange_iff.mp ht with ⟨A, hA, hcard, rfl⟩
  rw [Set.mem_Iic]
  cases h with
  | zero => simp
  | succ m =>
    exact (Set.ncard_le_ncard (restrictedSumset_subset_hFoldSumset (m + 1) A)
      (hFoldSumset_finite hA (m + 1))).trans (hcard ▸ ncard_hFoldSumset_le hA (Nat.succ_pos m))

end FiniteRange

/-! ### Interval and cube bounded sumset-size ranges -/

section BoundedRanges

private theorem ncard_vadd_set_eq {G : Type*} [AddGroup G] (c : G) (A : Set G) :
    (c +ᵥ A).ncard = A.ncard := by
  have hinj : Function.Injective (fun x : G => c +ᵥ x) := add_right_injective c
  rw [← Set.image_vadd, Set.ncard_image_of_injective _ hinj]

private theorem card_vadd_finset_eq {G : Type*} [AddGroup G] [DecidableEq G] (c : G)
    (A : Finset G) : #(c +ᵥ A) = #A := by
  rw [← Set.ncard_coe_finset, Finset.coe_vadd_finset, ncard_vadd_set_eq, Set.ncard_coe_finset]

private theorem exists_subset_coe_iff_finset {α : Type*} (U : Finset α) (S : Set α → Set α)
    (F : Finset α → Finset α) (hSF : ∀ A : Finset α, (S ↑A).ncard = #(F A)) (k t : ℕ) :
    (∃ A ⊆ (U : Set α), A.ncard = k ∧ (S A).ncard = t) ↔
      ∃ A : Finset α, A ⊆ U ∧ #A = k ∧ #(F A) = t := by
  constructor
  · rintro ⟨A, hAU, hcard, rfl⟩
    have hfin : A.Finite := U.finite_toSet.subset hAU
    exact ⟨hfin.toFinset, by rwa [← Finset.coe_subset, hfin.coe_toFinset],
      by rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard],
      by rw [← hSF, hfin.coe_toFinset]⟩
  · rintro ⟨A, hAU, hcard, rfl⟩
    exact ⟨(A : Set α), Finset.coe_subset.mpr hAU, by rw [Set.ncard_coe_finset, hcard], hSF A⟩

/-- Sizes of `h`-fold sumsets of `k`-element integer subsets contained in `{0, …, N}`. -/
def intervalSumsetSizes (h k N : ℕ) : Set ℕ :=
  { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) (N : ℤ), A.ncard = k ∧ (hFoldSumset h A).ncard = t }

/-- Explicit unfolding equation for `intervalSumsetSizes`. -/
theorem intervalSumsetSizes_def (h k N : ℕ) :
    intervalSumsetSizes h k N =
      { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) (N : ℤ), A.ncard = k ∧ (hFoldSumset h A).ncard = t } := rfl

/-- Membership characterization for `intervalSumsetSizes`. -/
@[simp, grind =] theorem mem_intervalSumsetSizes_iff {h k N t : ℕ} :
    t ∈ intervalSumsetSizes h k N ↔
      ∃ A ⊆ Set.Icc (0 : ℤ) (N : ℤ), A.ncard = k ∧ (hFoldSumset h A).ncard = t := Iff.rfl

/-- Sizes of restricted `h`-fold sumsets of `k`-element integer subsets contained in `{0, …, N}`. -/
def intervalRestrictedSumsetSizes (h k N : ℕ) : Set ℕ :=
  { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) (N : ℤ), A.ncard = k ∧ (restrictedSumset h A).ncard = t }

/-- Explicit unfolding equation for `intervalRestrictedSumsetSizes`. -/
theorem intervalRestrictedSumsetSizes_def (h k N : ℕ) :
    intervalRestrictedSumsetSizes h k N =
      { t | ∃ A ⊆ Set.Icc (0 : ℤ) (N : ℤ), A.ncard = k ∧ (restrictedSumset h A).ncard = t } := rfl

/-- Membership characterization for `intervalRestrictedSumsetSizes`. -/
@[simp, grind =] theorem mem_intervalRestrictedSumsetSizes_iff {h k N t : ℕ} :
    t ∈ intervalRestrictedSumsetSizes h k N ↔
      ∃ A ⊆ Set.Icc (0 : ℤ) (N : ℤ), A.ncard = k ∧ (restrictedSumset h A).ncard = t := Iff.rfl

/-- Sizes of `h`-fold sumsets of `k`-element lattice subsets contained in `{0, …, M}ⁿ ⊆ ℤⁿ`. -/
def cubeSumsetSizes (n h k M : ℕ) : Set ℕ :=
  { t | ∃ A ⊆ (latticeCubeFinset n M : Set (Fin n → ℤ)), A.ncard = k ∧ (hFoldSumset h A).ncard = t }

/-- Explicit unfolding equation for `cubeSumsetSizes`. -/
theorem cubeSumsetSizes_def (n h k M : ℕ) :
    cubeSumsetSizes n h k M = { t | ∃ A ⊆ (latticeCubeFinset n M : Set (Fin n → ℤ)),
      A.ncard = k ∧ (hFoldSumset h A).ncard = t } := rfl

/-- Membership characterization for `cubeSumsetSizes`. -/
@[simp, grind =] theorem mem_cubeSumsetSizes_iff {n h k M t : ℕ} :
    t ∈ cubeSumsetSizes n h k M ↔ ∃ A ⊆ (latticeCubeFinset n M : Set (Fin n → ℤ)),
      A.ncard = k ∧ (hFoldSumset h A).ncard = t := Iff.rfl

/-- Sizes of restricted `h`-fold sumsets of `k`-element lattice subsets in `{0, …, M}ⁿ ⊆ ℤⁿ`. -/
def cubeRestrictedSumsetSizes (n h k M : ℕ) : Set ℕ :=
  { t | ∃ A ⊆ (latticeCubeFinset n M : Set (Fin n → ℤ)),
      A.ncard = k ∧ (restrictedSumset h A).ncard = t }

/-- Explicit unfolding equation for `cubeRestrictedSumsetSizes`. -/
theorem cubeRestrictedSumsetSizes_def (n h k M : ℕ) :
    cubeRestrictedSumsetSizes n h k M = { t | ∃ A ⊆ (latticeCubeFinset n M : Set (Fin n → ℤ)),
      A.ncard = k ∧ (restrictedSumset h A).ncard = t } := rfl

/-- Membership characterization for `cubeRestrictedSumsetSizes`. -/
@[simp, grind =] theorem mem_cubeRestrictedSumsetSizes_iff {n h k M t : ℕ} :
    t ∈ cubeRestrictedSumsetSizes n h k M ↔ ∃ A ⊆ (latticeCubeFinset n M : Set (Fin n → ℤ)),
      A.ncard = k ∧ (restrictedSumset h A).ncard = t := Iff.rfl

/-- `Finset` characterization of `intervalSumsetSizes` for `1 ≤ h`. -/
theorem mem_intervalSumsetSizes_iff_finset {h : ℕ} (hh : 1 ≤ h) {k N t : ℕ} :
    t ∈ intervalSumsetSizes h k N ↔
      ∃ A : Finset ℤ, A ⊆ Finset.Icc (0 : ℤ) (N : ℤ) ∧ #A = k ∧ #(h • A) = t := by
  simpa [mem_intervalSumsetSizes_iff, Finset.coe_Icc] using
    exists_subset_coe_iff_finset (Finset.Icc (0 : ℤ) (N : ℤ)) (hFoldSumset h) (h • ·)
      (ncard_hFoldSumset_coe hh) k t

/-- `Finset` characterization of `intervalRestrictedSumsetSizes` for `1 ≤ h`. -/
theorem mem_intervalRestrictedSumsetSizes_iff_finset {h : ℕ} (hh : 1 ≤ h) {k N t : ℕ} :
    t ∈ intervalRestrictedSumsetSizes h k N ↔
      ∃ A : Finset ℤ,
        A ⊆ Finset.Icc (0 : ℤ) (N : ℤ) ∧ #A = k ∧ #(finsetRestrictedSumset h A) = t := by
  simpa [mem_intervalRestrictedSumsetSizes_iff, Finset.coe_Icc] using
    exists_subset_coe_iff_finset (Finset.Icc (0 : ℤ) (N : ℤ)) (restrictedSumset h)
      (finsetRestrictedSumset h) (ncard_restrictedSumset_coe hh) k t

/-- `Finset` characterization of `cubeSumsetSizes` for `1 ≤ h`. -/
theorem mem_cubeSumsetSizes_iff_finset {n h : ℕ} (hh : 1 ≤ h) {k M t : ℕ} :
    t ∈ cubeSumsetSizes n h k M ↔
      ∃ A : Finset (Fin n → ℤ), A ⊆ latticeCubeFinset n M ∧ #A = k ∧ #(h • A) = t :=
  exists_subset_coe_iff_finset (latticeCubeFinset n M) (hFoldSumset h) (h • ·)
    (ncard_hFoldSumset_coe hh) k t

/-- `Finset` characterization of `cubeRestrictedSumsetSizes` for `1 ≤ h`. -/
theorem mem_cubeRestrictedSumsetSizes_iff_finset {n h : ℕ} (hh : 1 ≤ h) {k M t : ℕ} :
    t ∈ cubeRestrictedSumsetSizes n h k M ↔
      ∃ A : Finset (Fin n → ℤ),
        A ⊆ latticeCubeFinset n M ∧ #A = k ∧ #(finsetRestrictedSumset h A) = t :=
  exists_subset_coe_iff_finset (latticeCubeFinset n M) (restrictedSumset h)
    (finsetRestrictedSumset h) (ncard_restrictedSumset_coe hh) k t

/-- Monotonicity of `intervalSumsetSizes` in the interval endpoint `N`. -/
theorem intervalSumsetSizes_mono {h k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    intervalSumsetSizes h k N₁ ⊆ intervalSumsetSizes h k N₂ := fun _ ⟨A, hA, hcard, ht⟩ =>
  ⟨A, hA.trans (Set.Icc_subset_Icc_right (by exact_mod_cast hN)), hcard, ht⟩

/-- Monotonicity of `intervalRestrictedSumsetSizes` in the interval endpoint `N`. -/
theorem intervalRestrictedSumsetSizes_mono {h k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    intervalRestrictedSumsetSizes h k N₁ ⊆ intervalRestrictedSumsetSizes h k N₂ :=
  fun _ ⟨A, hA, hcard, ht⟩ =>
    ⟨A, hA.trans (Set.Icc_subset_Icc_right (by exact_mod_cast hN)), hcard, ht⟩

/-- Monotonicity of `cubeSumsetSizes` in the cube side length `M`. -/
theorem cubeSumsetSizes_mono {n h k M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    cubeSumsetSizes n h k M₁ ⊆ cubeSumsetSizes n h k M₂ := fun _ ⟨A, hA, hcard, ht⟩ =>
  ⟨A, hA.trans (Finset.coe_subset.mpr (latticeCubeFinset_mono hM)), hcard, ht⟩

/-- Monotonicity of `cubeRestrictedSumsetSizes` in the cube side length `M`. -/
theorem cubeRestrictedSumsetSizes_mono {n h k M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    cubeRestrictedSumsetSizes n h k M₁ ⊆ cubeRestrictedSumsetSizes n h k M₂ :=
  fun _ ⟨A, hA, hcard, ht⟩ =>
    ⟨A, hA.trans (Finset.coe_subset.mpr (latticeCubeFinset_mono hM)), hcard, ht⟩

/-- Every interval-bounded sumset size belongs to `sumsetSizeRange ℤ h k`. -/
theorem intervalSumsetSizes_subset_sumsetSizeRange (h k N : ℕ) :
    intervalSumsetSizes h k N ⊆ sumsetSizeRange ℤ h k := fun _ ⟨A, hA, hcard, ht⟩ =>
  ⟨A, (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset hA, hcard, ht⟩

/-- Every interval-bounded restricted sumset size belongs to `restrictedSumsetSizeRange ℤ h k`. -/
theorem intervalRestrictedSumsetSizes_subset_restrictedSumsetSizeRange (h k N : ℕ) :
    intervalRestrictedSumsetSizes h k N ⊆ restrictedSumsetSizeRange ℤ h k :=
  fun _ ⟨A, hA, hcard, ht⟩ => ⟨A, (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset hA, hcard, ht⟩

/-- For `1 ≤ n`, every cube-bounded sumset size in `ℤⁿ` belongs to `sumsetSizeRange ℤ h k`. -/
theorem cubeSumsetSizes_subset_sumsetSizeRange {n : ℕ} (hn : 1 ≤ n) (h k M : ℕ) :
    cubeSumsetSizes n h k M ⊆ sumsetSizeRange ℤ h k := by
  rw [sumsetSizeRange_int_eq_lattice hn h k]
  exact fun _ ⟨A, hA, hcard, ht⟩ => ⟨A, (latticeCubeFinset n M).finite_toSet.subset hA, hcard, ht⟩

/-- For `1 ≤ n`, every cube-bounded restricted sumset size in `ℤⁿ` belongs to
`restrictedSumsetSizeRange ℤ h k`. -/
theorem cubeRestrictedSumsetSizes_subset_restrictedSumsetSizeRange {n : ℕ} (hn : 1 ≤ n)
    (h k M : ℕ) :
    cubeRestrictedSumsetSizes n h k M ⊆ restrictedSumsetSizeRange ℤ h k := by
  rw [restrictedSumsetSizeRange_int_eq_lattice hn h k]
  exact fun _ ⟨A, hA, hcard, ht⟩ => ⟨A, (latticeCubeFinset n M).finite_toSet.subset hA, hcard, ht⟩

private theorem map_bounded_sumsetSizes {X Y : Type*} [Add X] [Add Y] (φ : X →ₙ+ Y)
    (hφ : Function.Injective φ) {U : Set X} {V : Set Y} (hUV : ∀ x ∈ U, φ x ∈ V) (h k : ℕ) :
    { t | ∃ A ⊆ U, A.ncard = k ∧ (hFoldSumset h A).ncard = t } ⊆
      { t | ∃ B ⊆ V, B.ncard = k ∧ (hFoldSumset h B).ncard = t } := by
  rintro t ⟨A, hA, hcard, rfl⟩
  refine ⟨φ '' A, ?_, by rw [Set.ncard_image_of_injective A hφ, hcard],
    by rw [← image_hFoldSumset φ h A, Set.ncard_image_of_injective _ hφ]⟩
  rintro _ ⟨x, hx, rfl⟩; exact hUV x (hA hx)

private theorem map_bounded_restrictedSumsetSizes {X Y : Type*} [Add X] [Add Y] (φ : X →ₙ+ Y)
    (hφ : Function.Injective φ) {U : Set X} {V : Set Y} (hUV : ∀ x ∈ U, φ x ∈ V) (h k : ℕ) :
    { t | ∃ A ⊆ U, A.ncard = k ∧ (restrictedSumset h A).ncard = t } ⊆
      { t | ∃ B ⊆ V, B.ncard = k ∧ (restrictedSumset h B).ncard = t } := by
  rintro t ⟨A, hA, hcard, rfl⟩
  refine ⟨φ '' A, ?_, by rw [Set.ncard_image_of_injective A hφ, hcard],
    by rw [← image_restrictedSumset_of_injOn φ h hφ.injOn, Set.ncard_image_of_injective _ hφ]⟩
  rintro _ ⟨x, hx, rfl⟩; exact hUV x (hA hx)

private def finOneIntEquiv : (Fin 1 → ℤ) ≃+ ℤ where
  toFun x := x 0
  invFun z _ := z
  left_inv x := funext fun i => by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- In dimension `1`, `cubeSumsetSizes 1 h k M` coincides with `intervalSumsetSizes h k M`. -/
@[simp] theorem cubeSumsetSizes_one (h k M : ℕ) :
    cubeSumsetSizes 1 h k M = intervalSumsetSizes h k M :=
  Set.Subset.antisymm
    (map_bounded_sumsetSizes (finOneIntEquiv : (Fin 1 → ℤ) →ₙ+ ℤ) finOneIntEquiv.injective
      (fun _ hx => mem_latticeCubeFinset_iff.mp hx 0) h k)
    (map_bounded_sumsetSizes (finOneIntEquiv.symm : ℤ →ₙ+ (Fin 1 → ℤ))
      finOneIntEquiv.symm.injective
      (fun _ hz => Finset.mem_coe.mpr (mem_latticeCubeFinset_iff.mpr fun _ => hz)) h k)

/-- In dimension `1`, `cubeRestrictedSumsetSizes 1 h k M` coincides with
`intervalRestrictedSumsetSizes h k M`. -/
@[simp] theorem cubeRestrictedSumsetSizes_one (h k M : ℕ) :
    cubeRestrictedSumsetSizes 1 h k M = intervalRestrictedSumsetSizes h k M :=
  Set.Subset.antisymm
    (map_bounded_restrictedSumsetSizes (finOneIntEquiv : (Fin 1 → ℤ) →ₙ+ ℤ)
      finOneIntEquiv.injective (fun _ hx => mem_latticeCubeFinset_iff.mp hx 0) h k)
    (map_bounded_restrictedSumsetSizes (finOneIntEquiv.symm : ℤ →ₙ+ (Fin 1 → ℤ))
      finOneIntEquiv.symm.injective
      (fun _ hz => Finset.mem_coe.mpr (mem_latticeCubeFinset_iff.mpr fun _ => hz)) h k)

private def zeroExtendIntHom {m n : ℕ} : (Fin m → ℤ) →+ (Fin n → ℤ) where
  toFun x i := if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0
  map_zero' := by ext i; split_ifs <;> rfl
  map_add' x y := by ext i; simp only [Pi.add_apply]; split_ifs <;> simp

private theorem zeroExtendIntHom_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (zeroExtendIntHom (m := m) (n := n)) := fun _ _ hxy =>
  funext fun j => by simpa [zeroExtendIntHom, j.2] using congr_fun hxy ⟨j, j.2.trans_le hmn⟩

private theorem zeroExtendIntHom_mem_latticeCube {m n M : ℕ} {x : Fin m → ℤ}
    (hx : x ∈ (latticeCubeFinset m M : Set (Fin m → ℤ))) :
    zeroExtendIntHom (n := n) x ∈ (latticeCubeFinset n M : Set (Fin n → ℤ)) := by
  rw [Finset.mem_coe, mem_latticeCubeFinset_iff]
  intro i
  simp only [zeroExtendIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with hi
  · exact mem_latticeCubeFinset_iff.mp hx ⟨i, hi⟩
  · exact ⟨le_rfl, Nat.cast_nonneg M⟩

/-- Zero-padding coordinates makes `cubeSumsetSizes` monotone in the ambient dimension. -/
theorem cubeSumsetSizes_mono_dim {m n : ℕ} (hmn : m ≤ n) (h k M : ℕ) :
    cubeSumsetSizes m h k M ⊆ cubeSumsetSizes n h k M :=
  map_bounded_sumsetSizes (zeroExtendIntHom (m := m) (n := n)) (zeroExtendIntHom_injective hmn)
    (fun _ hx => zeroExtendIntHom_mem_latticeCube hx) h k

/-- Zero-padding coordinates makes `cubeRestrictedSumsetSizes` monotone in dimension. -/
theorem cubeRestrictedSumsetSizes_mono_dim {m n : ℕ} (hmn : m ≤ n) (h k M : ℕ) :
    cubeRestrictedSumsetSizes m h k M ⊆ cubeRestrictedSumsetSizes n h k M :=
  map_bounded_restrictedSumsetSizes (zeroExtendIntHom (m := m) (n := n))
    (zeroExtendIntHom_injective hmn) (fun _ hx => zeroExtendIntHom_mem_latticeCube hx) h k

private theorem exists_vadd_subset_Icc_nat_of_finite {A₀ : Set ℤ} (hA₀ : A₀.Finite) :
    ∃ (c : ℤ) (N : ℕ), c +ᵥ A₀ ⊆ Set.Icc (0 : ℤ) (N : ℤ) := by
  rcases A₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, by simp⟩
  · have hBne : hA₀.toFinset.Nonempty := hA₀.toFinset_nonempty.mpr hne
    let lo : ℤ := hA₀.toFinset.min' hBne
    let hi : ℤ := hA₀.toFinset.max' hBne
    refine ⟨-lo, (hi - lo).toNat, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hxB : x ∈ hA₀.toFinset := hA₀.mem_toFinset.mpr hx
    have hlo : lo ≤ x := hA₀.toFinset.min'_le x hxB
    have hhi : x ≤ hi := hA₀.toFinset.le_max' x hxB
    simp only [vadd_eq_add, Set.mem_Icc]
    omega

private theorem exists_pos_eq_of_finite_mono {S : Set ℕ} (hS : S.Finite) {F : ℕ → Set ℕ}
    (hmono : ∀ ⦃a b⦄, a ≤ b → F a ⊆ F b) (hsub : ∀ N, F N ⊆ S)
    (hpoint : ∀ t ∈ S, ∃ N, t ∈ F N) : ∃ N : ℕ, 1 ≤ N ∧ F N = S := by
  classical
  choose f hf using hpoint
  let T : Finset ℕ := hS.toFinset
  let N : ℕ := max 1 (T.attach.sup fun x => f x.1 (hS.mem_toFinset.mp x.2))
  refine ⟨N, le_max_left _ _, Set.Subset.antisymm (hsub N) fun t ht => ?_⟩
  have hle : f t ht ≤ N := le_trans
    (Finset.le_sup (f := fun x : { x // x ∈ T } => f x.1 (hS.mem_toFinset.mp x.2))
      (Finset.mem_attach T ⟨t, hS.mem_toFinset.mpr ht⟩))
    (le_max_right 1 _)
  exact hmono hle (hf t ht)

/-- There exists a positive integer `N` such that subsets of `{0, …, N}` realize the entire
range `sumsetSizeRange ℤ h k`. -/
theorem exists_pos_intervalSumsetSizes_eq (h k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ intervalSumsetSizes h k N = sumsetSizeRange ℤ h k := by
  refine exists_pos_eq_of_finite_mono (sumsetSizeRange_finite ℤ h k)
    (fun _ _ hle => intervalSumsetSizes_mono hle) (intervalSumsetSizes_subset_sumsetSizeRange h k)
    fun t ht => ?_
  rcases mem_sumsetSizeRange_iff.mp ht with ⟨A₀, hA₀, hcard, rfl⟩
  obtain ⟨c, N, hsub⟩ := exists_vadd_subset_Icc_nat_of_finite hA₀
  exact ⟨N, c +ᵥ A₀, hsub, by rw [ncard_vadd_set_eq, hcard], ncard_hFoldSumset_vadd c h A₀⟩

/-- There exists a positive integer `N` such that subsets of `{0, …, N}` realize the entire
restricted range `restrictedSumsetSizeRange ℤ h k`. -/
theorem exists_pos_intervalRestrictedSumsetSizes_eq (h k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ intervalRestrictedSumsetSizes h k N = restrictedSumsetSizeRange ℤ h k := by
  refine exists_pos_eq_of_finite_mono (restrictedSumsetSizeRange_finite ℤ h k)
    (fun _ _ hle => intervalRestrictedSumsetSizes_mono hle)
    (intervalRestrictedSumsetSizes_subset_restrictedSumsetSizeRange h k) fun t ht => ?_
  rcases mem_restrictedSumsetSizeRange_iff.mp ht with ⟨A₀, hA₀, hcard, rfl⟩
  obtain ⟨c, N, hsub⟩ := exists_vadd_subset_Icc_nat_of_finite hA₀
  exact ⟨N, c +ᵥ A₀, hsub, by rw [ncard_vadd_set_eq, hcard], ncard_restrictedSumset_vadd c h A₀⟩

/-- Integer formulation: there exists `N : ℤ` such that subsets of `Set.Icc 0 N` realize
`sumsetSizeRange ℤ h k`. -/
theorem exists_int_intervalSumsetSizes_eq (h k : ℕ) :
    ∃ N : ℤ, sumsetSizeRange ℤ h k =
      { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) N, A.ncard = k ∧ (hFoldSumset h A).ncard = t } :=
  let ⟨N, _, hN⟩ := exists_pos_intervalSumsetSizes_eq h k; ⟨(N : ℤ), hN.symm⟩

/-- Integer formulation: there exists `N : ℤ` such that subsets of `Set.Icc 0 N` realize
`restrictedSumsetSizeRange ℤ h k`. -/
theorem exists_int_intervalRestrictedSumsetSizes_eq (h k : ℕ) :
    ∃ N : ℤ, restrictedSumsetSizeRange ℤ h k =
      { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) N, A.ncard = k ∧ (restrictedSumset h A).ncard = t } :=
  let ⟨N, _, hN⟩ := exists_pos_intervalRestrictedSumsetSizes_eq h k; ⟨(N : ℤ), hN.symm⟩

/-- For `1 ≤ n`, there exists a positive integer `M` such that subsets of `{0, …, M}ⁿ ⊆ ℤⁿ`
realize `sumsetSizeRange ℤ h k`. -/
theorem exists_pos_cubeSumsetSizes_eq {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ cubeSumsetSizes n h k M = sumsetSizeRange ℤ h k := by
  obtain ⟨M, hM, heq⟩ := exists_pos_intervalSumsetSizes_eq h k
  refine ⟨M, hM, Set.Subset.antisymm (cubeSumsetSizes_subset_sumsetSizeRange hn h k M) ?_⟩
  rw [← heq, ← cubeSumsetSizes_one]
  exact cubeSumsetSizes_mono_dim hn h k M

/-- For `1 ≤ n`, there exists a positive integer `M` such that subsets of `{0, …, M}ⁿ ⊆ ℤⁿ`
realize `restrictedSumsetSizeRange ℤ h k`. -/
theorem exists_pos_cubeRestrictedSumsetSizes_eq {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ cubeRestrictedSumsetSizes n h k M = restrictedSumsetSizeRange ℤ h k := by
  obtain ⟨M, hM, heq⟩ := exists_pos_intervalRestrictedSumsetSizes_eq h k
  refine ⟨M, hM,
    Set.Subset.antisymm (cubeRestrictedSumsetSizes_subset_restrictedSumsetSizeRange hn h k M) ?_⟩
  rw [← heq, ← cubeRestrictedSumsetSizes_one]
  exact cubeRestrictedSumsetSizes_mono_dim hn h k M

end BoundedRanges

/-! ### Minimal interval and cube bounds -/

section MinBounds

/-- Smallest positive integer `N(h, k)` whose `{0, …, N}` realizes `sumsetSizeRange ℤ h k`. -/
noncomputable def minIntervalBound (h k : ℕ) : ℕ :=
  sInf { N : ℕ | 1 ≤ N ∧ intervalSumsetSizes h k N = sumsetSizeRange ℤ h k }

/-- Explicit unfolding equation for `minIntervalBound`. -/
theorem minIntervalBound_def (h k : ℕ) :
    minIntervalBound h k =
      sInf { N : ℕ | 1 ≤ N ∧ intervalSumsetSizes h k N = sumsetSizeRange ℤ h k } := rfl

/-- Smallest positive integer `N̂(h, k)` whose `{0, …, N̂}` realizes
`restrictedSumsetSizeRange ℤ h k`. -/
noncomputable def minRestrictedIntervalBound (h k : ℕ) : ℕ :=
  sInf { N : ℕ | 1 ≤ N ∧ intervalRestrictedSumsetSizes h k N = restrictedSumsetSizeRange ℤ h k }

/-- Explicit unfolding equation for `minRestrictedIntervalBound`. -/
theorem minRestrictedIntervalBound_def (h k : ℕ) :
    minRestrictedIntervalBound h k =
      sInf { N | 1 ≤ N ∧ intervalRestrictedSumsetSizes h k N = restrictedSumsetSizeRange ℤ h k } :=
  rfl

/-- Smallest positive integer `N_n(h, k)` whose `{0, …, M}ⁿ` realizes `sumsetSizeRange ℤ h k`. -/
noncomputable def minCubeBound (n h k : ℕ) : ℕ :=
  sInf { M : ℕ | 1 ≤ M ∧ cubeSumsetSizes n h k M = sumsetSizeRange ℤ h k }

/-- Explicit unfolding equation for `minCubeBound`. -/
theorem minCubeBound_def (n h k : ℕ) :
    minCubeBound n h k = sInf { M : ℕ | 1 ≤ M ∧ cubeSumsetSizes n h k M = sumsetSizeRange ℤ h k } :=
  rfl

/-- Smallest positive integer `N̂_n(h, k)` whose `{0, …, M}ⁿ` realizes
`restrictedSumsetSizeRange ℤ h k`. -/
noncomputable def minRestrictedCubeBound (n h k : ℕ) : ℕ :=
  sInf { M : ℕ | 1 ≤ M ∧ cubeRestrictedSumsetSizes n h k M = restrictedSumsetSizeRange ℤ h k }

/-- Explicit unfolding equation for `minRestrictedCubeBound`. -/
theorem minRestrictedCubeBound_def (n h k : ℕ) :
    minRestrictedCubeBound n h k =
      sInf { M | 1 ≤ M ∧ cubeRestrictedSumsetSizes n h k M = restrictedSumsetSizeRange ℤ h k } :=
  rfl

/-- `minIntervalBound h k` is the least positive integer realizing `sumsetSizeRange ℤ h k`. -/
theorem isLeast_minIntervalBound (h k : ℕ) :
    IsLeast { N : ℕ | 1 ≤ N ∧ intervalSumsetSizes h k N = sumsetSizeRange ℤ h k }
      (minIntervalBound h k) :=
  ⟨Nat.sInf_mem (exists_pos_intervalSumsetSizes_eq h k), fun _ hN => Nat.sInf_le hN⟩

/-- `minRestrictedIntervalBound h k` is the least positive integer realizing
`restrictedSumsetSizeRange ℤ h k`. -/
theorem isLeast_minRestrictedIntervalBound (h k : ℕ) :
    IsLeast { N | 1 ≤ N ∧ intervalRestrictedSumsetSizes h k N = restrictedSumsetSizeRange ℤ h k }
      (minRestrictedIntervalBound h k) :=
  ⟨Nat.sInf_mem (exists_pos_intervalRestrictedSumsetSizes_eq h k), fun _ hN => Nat.sInf_le hN⟩

/-- For `1 ≤ n`, `minCubeBound n h k` is the least positive cube bound realizing
`sumsetSizeRange ℤ h k`. -/
theorem isLeast_minCubeBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    IsLeast { M : ℕ | 1 ≤ M ∧ cubeSumsetSizes n h k M = sumsetSizeRange ℤ h k }
      (minCubeBound n h k) :=
  ⟨Nat.sInf_mem (exists_pos_cubeSumsetSizes_eq hn h k), fun _ hM => Nat.sInf_le hM⟩

/-- For `1 ≤ n`, `minRestrictedCubeBound n h k` is the least positive cube bound realizing
`restrictedSumsetSizeRange ℤ h k`. -/
theorem isLeast_minRestrictedCubeBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    IsLeast { M | 1 ≤ M ∧ cubeRestrictedSumsetSizes n h k M = restrictedSumsetSizeRange ℤ h k }
      (minRestrictedCubeBound n h k) :=
  ⟨Nat.sInf_mem (exists_pos_cubeRestrictedSumsetSizes_eq hn h k), fun _ hM => Nat.sInf_le hM⟩

/-- Lower bound `1 ≤ minIntervalBound h k`. -/
theorem one_le_minIntervalBound (h k : ℕ) : 1 ≤ minIntervalBound h k :=
  (isLeast_minIntervalBound h k).1.1

/-- Strict positivity of `minIntervalBound h k`. -/
theorem minIntervalBound_pos (h k : ℕ) : 0 < minIntervalBound h k := one_le_minIntervalBound h k

/-- Lower bound `1 ≤ minRestrictedIntervalBound h k`. -/
theorem one_le_minRestrictedIntervalBound (h k : ℕ) : 1 ≤ minRestrictedIntervalBound h k :=
  (isLeast_minRestrictedIntervalBound h k).1.1

/-- Strict positivity of `minRestrictedIntervalBound h k`. -/
theorem minRestrictedIntervalBound_pos (h k : ℕ) : 0 < minRestrictedIntervalBound h k :=
  one_le_minRestrictedIntervalBound h k

/-- Lower bound `1 ≤ minCubeBound n h k` for `1 ≤ n`. -/
theorem one_le_minCubeBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) : 1 ≤ minCubeBound n h k :=
  (isLeast_minCubeBound hn h k).1.1

/-- Strict positivity of `minCubeBound n h k` for `1 ≤ n`. -/
theorem minCubeBound_pos {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) : 0 < minCubeBound n h k :=
  one_le_minCubeBound hn h k

/-- Lower bound `1 ≤ minRestrictedCubeBound n h k` for `1 ≤ n`. -/
theorem one_le_minRestrictedCubeBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    1 ≤ minRestrictedCubeBound n h k := (isLeast_minRestrictedCubeBound hn h k).1.1

/-- Strict positivity of `minRestrictedCubeBound n h k` for `1 ≤ n`. -/
theorem minRestrictedCubeBound_pos {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    0 < minRestrictedCubeBound n h k := one_le_minRestrictedCubeBound hn h k

/-- `{0, …, minIntervalBound h k}` realizes `sumsetSizeRange ℤ h k`. -/
@[simp] theorem intervalSumsetSizes_minIntervalBound (h k : ℕ) :
    intervalSumsetSizes h k (minIntervalBound h k) = sumsetSizeRange ℤ h k :=
  (isLeast_minIntervalBound h k).1.2

/-- `{0, …, minRestrictedIntervalBound h k}` realizes `restrictedSumsetSizeRange ℤ h k`. -/
@[simp] theorem intervalRestrictedSumsetSizes_minRestrictedIntervalBound (h k : ℕ) :
    intervalRestrictedSumsetSizes h k (minRestrictedIntervalBound h k) =
      restrictedSumsetSizeRange ℤ h k := (isLeast_minRestrictedIntervalBound h k).1.2

/-- For `1 ≤ n`, `{0, …, minCubeBound n h k}ⁿ` realizes `sumsetSizeRange ℤ h k`. -/
@[simp] theorem cubeSumsetSizes_minCubeBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    cubeSumsetSizes n h k (minCubeBound n h k) = sumsetSizeRange ℤ h k :=
  (isLeast_minCubeBound hn h k).1.2

/-- For `1 ≤ n`, `{0, …, minRestrictedCubeBound n h k}ⁿ` realizes
`restrictedSumsetSizeRange ℤ h k`. -/
@[simp] theorem cubeRestrictedSumsetSizes_minRestrictedCubeBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    cubeRestrictedSumsetSizes n h k (minRestrictedCubeBound n h k) =
      restrictedSumsetSizeRange ℤ h k := (isLeast_minRestrictedCubeBound hn h k).1.2

/-- Order characterization of `minIntervalBound h k` among positive integers `N`. -/
theorem minIntervalBound_le_iff {h k N : ℕ} (hN : 1 ≤ N) :
    minIntervalBound h k ≤ N ↔ intervalSumsetSizes h k N = sumsetSizeRange ℤ h k :=
  ⟨fun hle => Set.Subset.antisymm (intervalSumsetSizes_subset_sumsetSizeRange h k N)
      (intervalSumsetSizes_minIntervalBound h k ▸ intervalSumsetSizes_mono hle),
    fun heq => (isLeast_minIntervalBound h k).2 ⟨hN, heq⟩⟩

/-- Order characterization of `minRestrictedIntervalBound h k` among positive integers `N`. -/
theorem minRestrictedIntervalBound_le_iff {h k N : ℕ} (hN : 1 ≤ N) :
    minRestrictedIntervalBound h k ≤ N ↔
      intervalRestrictedSumsetSizes h k N = restrictedSumsetSizeRange ℤ h k :=
  ⟨fun hle => Set.Subset.antisymm
      (intervalRestrictedSumsetSizes_subset_restrictedSumsetSizeRange h k N)
      (intervalRestrictedSumsetSizes_minRestrictedIntervalBound h k ▸
        intervalRestrictedSumsetSizes_mono hle),
    fun heq => (isLeast_minRestrictedIntervalBound h k).2 ⟨hN, heq⟩⟩

/-- Order characterization of `minCubeBound n h k` among positive integers `M` when `1 ≤ n`. -/
theorem minCubeBound_le_iff {n : ℕ} (hn : 1 ≤ n) {h k M : ℕ} (hM : 1 ≤ M) :
    minCubeBound n h k ≤ M ↔ cubeSumsetSizes n h k M = sumsetSizeRange ℤ h k :=
  ⟨fun hle => Set.Subset.antisymm (cubeSumsetSizes_subset_sumsetSizeRange hn h k M)
      (cubeSumsetSizes_minCubeBound hn h k ▸ cubeSumsetSizes_mono hle),
    fun heq => (isLeast_minCubeBound hn h k).2 ⟨hM, heq⟩⟩

/-- Order characterization of `minRestrictedCubeBound n h k` for `1 ≤ M` and `1 ≤ n`. -/
theorem minRestrictedCubeBound_le_iff {n : ℕ} (hn : 1 ≤ n) {h k M : ℕ} (hM : 1 ≤ M) :
    minRestrictedCubeBound n h k ≤ M ↔
      cubeRestrictedSumsetSizes n h k M = restrictedSumsetSizeRange ℤ h k :=
  ⟨fun hle => Set.Subset.antisymm
      (cubeRestrictedSumsetSizes_subset_restrictedSumsetSizeRange hn h k M)
      (cubeRestrictedSumsetSizes_minRestrictedCubeBound hn h k ▸
        cubeRestrictedSumsetSizes_mono hle),
    fun heq => (isLeast_minRestrictedCubeBound hn h k).2 ⟨hM, heq⟩⟩

private theorem isLeast_int_of_pos_bound {k : ℕ} (hk : 2 ≤ k) {R : Set ℕ} (hne : R.Nonempty)
    (G : Set ℤ → Set ℤ) {m : ℕ}
    (hatt : R = { t | ∃ A ⊆ Set.Icc (0 : ℤ) (m : ℤ), A.ncard = k ∧ (G A).ncard = t })
    (hle : ∀ M : ℕ, 1 ≤ M →
      R = { t | ∃ A ⊆ Set.Icc (0 : ℤ) (M : ℤ), A.ncard = k ∧ (G A).ncard = t } → m ≤ M) :
    IsLeast { N : ℤ | R = { t | ∃ A ⊆ Set.Icc (0 : ℤ) N, A.ncard = k ∧ (G A).ncard = t } }
      (m : ℤ) := by
  refine ⟨hatt, fun N hN => ?_⟩
  change R = { t | ∃ A ⊆ Set.Icc (0 : ℤ) N, A.ncard = k ∧ (G A).ncard = t } at hN
  obtain ⟨t₀, ht₀⟩ := hne; rw [hN] at ht₀; rcases ht₀ with ⟨A₀, hA₀, hcard₀, _⟩
  have hNpos : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have hsub : A₀ ⊆ ({0} : Set ℤ) := fun x hx => by
      rcases hA₀ hx with ⟨_, _⟩; exact Set.mem_singleton_iff.mpr (by omega)
    have h1 : A₀.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans_eq (Set.ncard_singleton 0)
    omega
  have hMN : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  rw [← hMN]; exact_mod_cast hle N.toNat (by omega) (by simpa [hMN] using hN)

/-- When `2 ≤ k`, `(minIntervalBound h k : ℤ)` is the least integer `N : ℤ` whose `Set.Icc 0 N`
realizes `sumsetSizeRange ℤ h k`. -/
theorem isLeast_int_minIntervalBound {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    IsLeast { N : ℤ | sumsetSizeRange ℤ h k =
        { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) N, A.ncard = k ∧ (hFoldSumset h A).ncard = t } }
      (minIntervalBound h k : ℤ) :=
  isLeast_int_of_pos_bound hk (sumsetSizeRange_nonempty ℤ h k) (hFoldSumset h)
    (intervalSumsetSizes_minIntervalBound h k).symm
    fun _ hM heq => (minIntervalBound_le_iff hM).mpr heq.symm

/-- When `2 ≤ k`, `(minRestrictedIntervalBound h k : ℤ)` is the least integer `N : ℤ` whose
`Set.Icc 0 N` realizes `restrictedSumsetSizeRange ℤ h k`. -/
theorem isLeast_int_minRestrictedIntervalBound {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    IsLeast { N : ℤ | restrictedSumsetSizeRange ℤ h k =
        { t : ℕ | ∃ A ⊆ Set.Icc (0 : ℤ) N, A.ncard = k ∧ (restrictedSumset h A).ncard = t } }
      (minRestrictedIntervalBound h k : ℤ) :=
  isLeast_int_of_pos_bound hk (restrictedSumsetSizeRange_nonempty ℤ h k) (restrictedSumset h)
    (intervalRestrictedSumsetSizes_minRestrictedIntervalBound h k).symm
    fun _ hM heq => (minRestrictedIntervalBound_le_iff hM).mpr heq.symm

/-- In dimension `1`, `minCubeBound 1 h k` equals `minIntervalBound h k`. -/
@[simp] theorem minCubeBound_one (h k : ℕ) : minCubeBound 1 h k = minIntervalBound h k := by
  simp [minCubeBound_def, minIntervalBound_def]

/-- In dimension `1`, `minRestrictedCubeBound 1 h k` equals `minRestrictedIntervalBound h k`. -/
@[simp] theorem minRestrictedCubeBound_one (h k : ℕ) :
    minRestrictedCubeBound 1 h k = minRestrictedIntervalBound h k := by
  simp [minRestrictedCubeBound_def, minRestrictedIntervalBound_def]

/-- Increasing dimension from `m` to `n` (`1 ≤ m ≤ n`) does not increase `minCubeBound`. -/
theorem minCubeBound_le_of_le_dim {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h k : ℕ) :
    minCubeBound n h k ≤ minCubeBound m h k := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [minCubeBound_le_iff hn (one_le_minCubeBound hm h k)]
  refine Set.Subset.antisymm
    (cubeSumsetSizes_subset_sumsetSizeRange hn h k (minCubeBound m h k)) ?_
  rw [← cubeSumsetSizes_minCubeBound hm h k]
  exact cubeSumsetSizes_mono_dim hmn h k (minCubeBound m h k)

/-- Increasing dimension from `m` to `n` (`1 ≤ m ≤ n`) does not increase
`minRestrictedCubeBound`. -/
theorem minRestrictedCubeBound_le_of_le_dim {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h k : ℕ) :
    minRestrictedCubeBound n h k ≤ minRestrictedCubeBound m h k := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [minRestrictedCubeBound_le_iff hn (one_le_minRestrictedCubeBound hm h k)]
  refine Set.Subset.antisymm
    (cubeRestrictedSumsetSizes_subset_restrictedSumsetSizeRange hn h k
      (minRestrictedCubeBound m h k)) ?_
  rw [← cubeRestrictedSumsetSizes_minRestrictedCubeBound hm h k]
  exact cubeRestrictedSumsetSizes_mono_dim hmn h k (minRestrictedCubeBound m h k)

/-- For every `1 ≤ n`, `minCubeBound n h k ≤ minIntervalBound h k`. -/
theorem minCubeBound_le_minIntervalBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    minCubeBound n h k ≤ minIntervalBound h k :=
  minCubeBound_one h k ▸ minCubeBound_le_of_le_dim le_rfl hn h k

/-- For every `1 ≤ n`, `minRestrictedCubeBound n h k ≤ minRestrictedIntervalBound h k`. -/
theorem minRestrictedCubeBound_le_minRestrictedIntervalBound {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    minRestrictedCubeBound n h k ≤ minRestrictedIntervalBound h k :=
  minRestrictedCubeBound_one h k ▸ minRestrictedCubeBound_le_of_le_dim le_rfl hn h k

/-- Projecting `{0, …, minCubeBound n h k}ⁿ` into `ℤ` via the `(h * minCubeBound n h k + 1)`-adic
Freiman isomorphism bounds `minIntervalBound h k` above. -/
theorem minIntervalBound_le_gAdic_sum {n : ℕ} (hn : 1 ≤ n) {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    minIntervalBound h k ≤
      ∑ i : Fin n, minCubeBound n h k * (h * minCubeBound n h k + 1) ^ (i : ℕ) := by
  let M : ℕ := minCubeBound n h k
  let S : ℕ := ∑ i : Fin n, M * (h * M + 1) ^ (i : ℕ)
  have hSpos : 1 ≤ S := (one_le_minCubeBound hn h k).trans <| by
    simpa [S] using Finset.single_le_sum (f := fun i : Fin n => M * (h * M + 1) ^ (i : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hn⟩)
  rw [minIntervalBound_le_iff hSpos]
  refine Set.Subset.antisymm (intervalSumsetSizes_subset_sumsetSizeRange h k S) fun t ht => ?_
  rw [← cubeSumsetSizes_minCubeBound hn h k, mem_cubeSumsetSizes_iff_finset hh] at ht
  rcases ht with ⟨A, hA, hcard, hsum⟩
  let g : ℤ := ((h * M + 1 : ℕ) : ℤ)
  have hg : ((h * M : ℕ) : ℤ) < g := by simp [g]
  have hMg : (M : ℤ) < g := lt_of_le_of_lt (by exact_mod_cast Nat.le_mul_of_pos_left M hh) hg
  refine (mem_intervalSumsetSizes_iff_finset hh).mpr ⟨A.image (gAdicIntHom n g),
    fun z hz => ?_, by rw [card_image_gAdicIntHom_of_subset_latticeCube hA hMg, hcard],
    by rw [card_nsmul_image_gAdicIntHom hA hg, hsum]⟩
  have hb := mem_image_gAdicIntHom_bounds (by positivity : (0 : ℤ) ≤ g) hA z hz
  exact Finset.mem_Icc.mpr ⟨hb.1, hb.2.trans_eq (by simp [S, g, M])⟩

/-- Restricted counterpart: projecting `{0, …, minRestrictedCubeBound n h k}ⁿ` via the
`(h * minRestrictedCubeBound n h k + 1)`-adic map bounds `minRestrictedIntervalBound h k` above. -/
theorem minRestrictedIntervalBound_le_gAdic_sum {n : ℕ} (hn : 1 ≤ n) {h : ℕ} (hh : 1 ≤ h)
    (k : ℕ) :
    minRestrictedIntervalBound h k ≤
      ∑ i : Fin n,
        minRestrictedCubeBound n h k * (h * minRestrictedCubeBound n h k + 1) ^ (i : ℕ) := by
  let M : ℕ := minRestrictedCubeBound n h k
  let S : ℕ := ∑ i : Fin n, M * (h * M + 1) ^ (i : ℕ)
  have hSpos : 1 ≤ S := (one_le_minRestrictedCubeBound hn h k).trans <| by
    simpa [S] using Finset.single_le_sum (f := fun i : Fin n => M * (h * M + 1) ^ (i : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hn⟩)
  rw [minRestrictedIntervalBound_le_iff hSpos]
  refine Set.Subset.antisymm
    (intervalRestrictedSumsetSizes_subset_restrictedSumsetSizeRange h k S) fun t ht => ?_
  rw [← cubeRestrictedSumsetSizes_minRestrictedCubeBound hn h k,
    mem_cubeRestrictedSumsetSizes_iff_finset hh] at ht
  rcases ht with ⟨A, hA, hcard, hsum⟩
  let g : ℤ := ((h * M + 1 : ℕ) : ℤ)
  have hg : ((h * M : ℕ) : ℤ) < g := by simp [g]
  have hMg : (M : ℤ) < g := lt_of_le_of_lt (by exact_mod_cast Nat.le_mul_of_pos_left M hh) hg
  refine (mem_intervalRestrictedSumsetSizes_iff_finset hh).mpr ⟨A.image (gAdicIntHom n g),
    fun z hz => ?_, by rw [card_image_gAdicIntHom_of_subset_latticeCube hA hMg, hcard],
    by rw [card_finsetRestrictedSumset_image_gAdicIntHom hA hg, hsum]⟩
  have hb := mem_image_gAdicIntHom_bounds (by positivity : (0 : ℤ) ≤ g) hA z hz
  exact Finset.mem_Icc.mpr ⟨hb.1, hb.2.trans_eq (by simp [S, g, M])⟩

end MinBounds

/-! ### $\ell^\infty$-norm, diameter, and cube-translation reduction -/

section NormAndDiameter

/-- Coordinatewise cast embedding `ℤⁿ` into `ℝⁿ` as an additive group homomorphism. -/
def intToRealVec (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun x i := (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Explicit unfolding equation for `intToRealVec`. -/
theorem intToRealVec_def (n : ℕ) :
    (intToRealVec n : (Fin n → ℤ) → (Fin n → ℝ)) = fun x i => (x i : ℝ) := rfl

/-- Coordinatewise evaluation of `intToRealVec`. -/
@[simp, grind =] theorem intToRealVec_apply (n : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    intToRealVec n x i = (x i : ℝ) := rfl

/-- Injectivity of the lattice embedding `intToRealVec n : (Fin n → ℤ) →+ (Fin n → ℝ)`. -/
theorem intToRealVec_injective (n : ℕ) : Function.Injective (intToRealVec n) :=
  fun _ _ hxy => funext fun i => Int.cast_injective (congr_fun hxy i)

/-- Image of `latticeCubeFinset n m` under `intToRealVec n` equals `realLatticeCube n m`. -/
@[simp] theorem image_intToRealVec_latticeCubeFinset (n m : ℕ) :
    intToRealVec n '' (latticeCubeFinset n m : Set (Fin n → ℤ)) = realLatticeCube n m := by
  rw [realLatticeCube_def, intToRealVec_def]

/-- On `Fin n → ℝ` (`1 ≤ n`), Mathlib's supremum norm equals `max_{i} |x_i|`. -/
theorem norm_pi_eq_sup'_abs {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ‖x‖ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |x i|) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ Finset.univ.sup' hne (fun i => |x i|) :=
      (abs_nonneg (x ⟨0, hn⟩)).trans (Finset.le_sup' (fun i : Fin n => |x i|) (by simp))
    rw [pi_norm_le_iff_of_nonneg hnonneg]
    exact fun i => Real.norm_eq_abs (x i) ▸ Finset.le_sup' (fun j : Fin n => |x j|) (by simp)
  · exact Finset.sup'_le hne (fun i => |x i|) fun i _ =>
      Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i

/-- For any nonempty bounded subset `A ⊆ ℝⁿ`, `Metric.diam A` equals
`sSup { ‖x - y‖ | x ∈ A, y ∈ A }`. -/
theorem diam_eq_sSup_norm_sub {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) :
    Metric.diam A = sSup { r : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ = r } := by
  let S : Set ℝ := { r : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ = r }
  rcases hA with ⟨x₀, hx₀⟩
  have hSup : ∀ r ∈ S, r ≤ Metric.diam A := by
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hbdd hx hy
  refine le_antisymm ?_ (csSup_le ⟨‖x₀ - x₀‖, x₀, hx₀, x₀, hx₀, rfl⟩ hSup)
  refine Metric.diam_le_of_forall_dist_le_of_nonempty ⟨x₀, hx₀⟩ fun x hx y hy => ?_
  exact dist_eq_norm x y ▸ le_csSup ⟨Metric.diam A, hSup⟩ ⟨x, hx, y, hy, rfl⟩

/-- Any bounded subset `A ⊆ ℝⁿ` of `ℓ^∞`-diameter at most `d` (`0 ≤ d`) can be translated into
the cube `[0, d]ⁿ`. -/
theorem exists_vadd_subset_Icc_of_diam_le {n : ℕ} {A : Set (Fin n → ℝ)}
    (hbdd : Bornology.IsBounded A) {d : ℝ} (hd0 : 0 ≤ d) (hd : Metric.diam A ≤ d) :
    ∃ c : Fin n → ℝ, c +ᵥ A ⊆ { y : Fin n → ℝ | ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) d } := by
  classical
  let B : Set (Fin n → ℝ) := if A.Nonempty then A else {0}
  have hAB : A ⊆ B := by
    by_cases hne : A.Nonempty; · simp [B, hne]
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hBne : B.Nonempty := by by_cases hne : A.Nonempty <;> simp [B, hne]
  have hBbdd : Bornology.IsBounded B := by by_cases hne : A.Nonempty <;> simp [B, hne, hbdd]
  have hBdiam : Metric.diam B ≤ d := by
    by_cases hne : A.Nonempty; · simpa [B, hne] using hd
    · simpa [B, hne] using hd0
  rcases hBne with ⟨x₀, hx₀⟩
  let proj : Fin n → Set ℝ := fun i => (fun x : Fin n → ℝ => x i) '' B
  have hdiff : ∀ x ∈ B, ∀ y ∈ B, ∀ i : Fin n, |x i - y i| ≤ d := fun x hx y hy i =>
    (Real.norm_eq_abs _).symm.trans_le <| (norm_le_pi_norm (x - y) i).trans <|
      (dist_eq_norm x y).symm.trans_le <| (Metric.dist_le_diam_of_mem hBbdd hx hy).trans hBdiam
  have hbddBelow : ∀ i : Fin n, BddBelow (proj i) := fun i =>
    ⟨x₀ i - d, by rintro _ ⟨x, hx, rfl⟩; linarith [(abs_le.mp (hdiff x hx x₀ hx₀ i)).1]⟩
  let m : Fin n → ℝ := fun i => sInf (proj i)
  refine ⟨-m, ?_⟩; rintro _ ⟨x, hxA, rfl⟩ i; have hx : x ∈ B := hAB hxA
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Set.mem_Icc]
  have hlow : m i ≤ x i := csInf_le (hbddBelow i) ⟨x, hx, rfl⟩
  have hhigh : x i - d ≤ m i := le_csInf ⟨x₀ i, x₀, hx₀, rfl⟩ <| by
    rintro _ ⟨y, hy, rfl⟩; linarith [(abs_le.mp (hdiff x hx y hy i)).2]
  exact ⟨by linarith, by linarith⟩

/-- Any bounded subset `A ⊆ ℝⁿ` can be translated into `[0, Metric.diam A]ⁿ`. -/
theorem exists_vadd_subset_Icc_diam {n : ℕ} {A : Set (Fin n → ℝ)}
    (hbdd : Bornology.IsBounded A) :
    ∃ c : Fin n → ℝ,
      c +ᵥ A ⊆ { y : Fin n → ℝ | ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) (Metric.diam A) } :=
  exists_vadd_subset_Icc_of_diam_le hbdd Metric.diam_nonneg le_rfl

/-- A finite lattice subset `A ⊆ ℤⁿ` has `ℓ^∞`-diameter at most `d` in `ℝⁿ` if and only if some
integer translate `c +ᵥ A` lies in `latticeCubeFinset n d`. -/
theorem diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube {n d : ℕ}
    (A : Finset (Fin n → ℤ)) :
    Metric.diam (intToRealVec n '' (A : Set (Fin n → ℤ))) ≤ (d : ℝ) ↔
      ∃ c : Fin n → ℤ, c +ᵥ A ⊆ latticeCubeFinset n d := by
  let S : Set (Fin n → ℝ) := intToRealVec n '' (A : Set (Fin n → ℤ))
  have hSbdd : Bornology.IsBounded S := (A.finite_toSet.image (intToRealVec n)).isBounded
  constructor
  · intro hd
    refine exists_vadd_subset_latticeCubeFinset_of_sub_le fun x hx y hy i => ?_
    have hreal : ((x i - y i : ℤ) : ℝ) ≤ (d : ℝ) := calc
      ((x i - y i : ℤ) : ℝ) = (x i : ℝ) - (y i : ℝ) := by push_cast; ring
      _ ≤ |(x i : ℝ) - (y i : ℝ)| := le_abs_self _
      _ = ‖(intToRealVec n x - intToRealVec n y) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖intToRealVec n x - intToRealVec n y‖ := norm_le_pi_norm _ i
      _ = dist (intToRealVec n x) (intToRealVec n y) := (dist_eq_norm _ _).symm
      _ ≤ Metric.diam S := Metric.dist_le_diam_of_mem hSbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      _ ≤ (d : ℝ) := hd
    exact_mod_cast hreal
  · rintro ⟨c, hc⟩
    refine Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg d) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg d)]; intro i
    have hcx := mem_latticeCubeFinset_iff.mp (hc (Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩)) i
    have hcy := mem_latticeCubeFinset_iff.mp (hc (Finset.mem_vadd_finset.mpr ⟨y, hy, rfl⟩)) i
    simp only [vadd_eq_add, Pi.add_apply] at hcx hcy
    have habs : |x i - y i| ≤ (d : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hcast : |(x i : ℝ) - (y i : ℝ)| ≤ (d : ℝ) := by exact_mod_cast habs
    simpa [Real.norm_eq_abs] using hcast

private theorem zero_vadd_subset_latticeCube {n d : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : A ⊆ latticeCubeFinset n d) : (0 : Fin n → ℤ) +ᵥ A ⊆ latticeCubeFinset n d := by
  intro x hx; rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩; simpa using hA hy

/-- For `1 ≤ h`, `cubeSumsetSizes n h k d` is precisely the set of `h`-fold sumset sizes of
`k`-element subsets of `ℤⁿ` having `ℓ^∞`-diameter at most `d`. -/
theorem mem_cubeSumsetSizes_iff_exists_diam_le {n h : ℕ} (hh : 1 ≤ h) {k d t : ℕ} :
    t ∈ cubeSumsetSizes n h k d ↔ ∃ A : Finset (Fin n → ℤ),
      Metric.diam (intToRealVec n '' (A : Set (Fin n → ℤ))) ≤ (d : ℝ) ∧ #A = k ∧ #(h • A) = t := by
  rw [mem_cubeSumsetSizes_iff_finset hh]
  refine ⟨fun ⟨A, hA, hcard, hsum⟩ => ⟨A,
    (diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube A).mpr
      ⟨0, zero_vadd_subset_latticeCube hA⟩, hcard, hsum⟩, ?_⟩
  rintro ⟨A, hdiam, hcard, hsum⟩
  rcases (diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube A).mp hdiam with ⟨c, hc⟩
  refine ⟨c +ᵥ A, hc, by rw [card_vadd_finset_eq, hcard], ?_⟩
  rw [← ncard_hFoldSumset_coe hh (c +ᵥ A), Finset.coe_vadd_finset, ncard_hFoldSumset_vadd,
    ncard_hFoldSumset_coe hh A, hsum]

/-- For `1 ≤ h`, `cubeRestrictedSumsetSizes n h k d` is precisely the set of restricted `h`-fold
sumset sizes of `k`-element subsets of `ℤⁿ` having `ℓ^∞`-diameter at most `d`. -/
theorem mem_cubeRestrictedSumsetSizes_iff_exists_diam_le {n h : ℕ} (hh : 1 ≤ h) {k d t : ℕ} :
    t ∈ cubeRestrictedSumsetSizes n h k d ↔ ∃ A : Finset (Fin n → ℤ),
      Metric.diam (intToRealVec n '' (A : Set (Fin n → ℤ))) ≤ (d : ℝ) ∧
        #A = k ∧ #(finsetRestrictedSumset h A) = t := by
  rw [mem_cubeRestrictedSumsetSizes_iff_finset hh]
  refine ⟨fun ⟨A, hA, hcard, hsum⟩ => ⟨A,
    (diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube A).mpr
      ⟨0, zero_vadd_subset_latticeCube hA⟩, hcard, hsum⟩, ?_⟩
  rintro ⟨A, hdiam, hcard, hsum⟩
  rcases (diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube A).mp hdiam with ⟨c, hc⟩
  refine ⟨c +ᵥ A, hc, by rw [card_vadd_finset_eq, hcard], ?_⟩
  rw [← ncard_restrictedSumset_coe hh (c +ᵥ A), Finset.coe_vadd_finset,
    ncard_restrictedSumset_vadd, ncard_restrictedSumset_coe hh A, hsum]

end NormAndDiameter

/-! ### Root comparison inequality, arithmetic-progression rigidity, and exact benchmarks -/

section RootInequality

/-- The root-comparison inequality $N_n(h, k) \le N(h, k)^{1/n}$ relating the minimal discrete
cube bound in $\mathbb{Z}^n$ to the $n$-th root of the minimal interval bound in $\mathbb{Z}$. -/
def CubeBoundLeRoot (n h k : ℕ) : Prop :=
  (minCubeBound n h k : ℝ) ≤ (minIntervalBound h k : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- Explicit unfolding equivalence for `CubeBoundLeRoot`. -/
theorem cubeBoundLeRoot_def (n h k : ℕ) :
    CubeBoundLeRoot n h k ↔
      (minCubeBound n h k : ℝ) ≤ (minIntervalBound h k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := Iff.rfl

/-- In dimension `1`, `CubeBoundLeRoot 1 h k` holds trivially with equality. -/
theorem cubeBoundLeRoot_one_left (h k : ℕ) : CubeBoundLeRoot 1 h k := by
  rw [cubeBoundLeRoot_def, minCubeBound_one]; norm_num

/-- For `1 ≤ n`, `CubeBoundLeRoot n h k` is equivalent to `minCubeBound n h k ^ n ≤
minIntervalBound h k`. -/
@[simp] theorem cubeBoundLeRoot_iff_pow_le {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    CubeBoundLeRoot n h k ↔ minCubeBound n h k ^ n ≤ minIntervalBound h k := by
  rw [cubeBoundLeRoot_def, one_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn_pos,
    Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_le]

private theorem nsmul_pair_int (u v : ℤ) :
    ∀ h : ℕ, h • ({u, v} : Finset ℤ) =
      (Finset.range (h + 1)).image (fun j : ℕ => (h : ℤ) * u + (j : ℤ) * (v - u))
  | 0 => by ext z; simp
  | h + 1 => by
    rw [succ_nsmul, nsmul_pair_int u v h]; ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, w, rfl | rfl, rfl⟩
      · exact ⟨j, by omega, by push_cast; ring⟩
      · exact ⟨j + 1, by omega, by push_cast; ring⟩
    · rintro ⟨m, hm, rfl⟩
      cases m with
      | zero => exact ⟨(h : ℤ) * u + (0 : ℕ) * (v - u), ⟨0, by omega, rfl⟩, u, Or.inl rfl,
          by push_cast; ring⟩
      | succ j => exact ⟨(h : ℤ) * u + (j : ℤ) * (v - u), ⟨j, by omega, rfl⟩, v, Or.inr rfl,
          by push_cast; ring⟩

private theorem card_nsmul_pair_int {u v : ℤ} (huv : u ≠ v) (h : ℕ) :
    #(h • ({u, v} : Finset ℤ)) = h + 1 := by
  rw [nsmul_pair_int u v h, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  exact_mod_cast mul_right_cancel₀ (sub_ne_zero.mpr huv.symm) (add_left_cancel hij)

/-- Every `2`-element subset of `ℤ` has `h`-fold sumset of cardinality `h + 1` for `1 ≤ h`. -/
theorem sumsetSizeRange_int_two_right {h : ℕ} (hh : 1 ≤ h) :
    sumsetSizeRange ℤ h 2 = {h + 1} := by
  ext t
  rw [mem_sumsetSizeRange_iff_finset hh, Set.mem_singleton_iff]
  refine ⟨?_, fun ht => ht ▸ ⟨{0, 1}, by decide, card_nsmul_pair_int (by decide) h⟩⟩
  rintro ⟨A, hA, rfl⟩
  rcases Finset.card_eq_two.mp hA with ⟨u, v, huv, rfl⟩
  exact card_nsmul_pair_int huv h

/-- At `k = 2`, the minimal interval bound `minIntervalBound h 2` equals `1` for every `h : ℕ`. -/
@[simp]
theorem minIntervalBound_two_right (h : ℕ) : minIntervalBound h 2 = 1 := by
  refine le_antisymm ?_ (one_le_minIntervalBound h 2)
  rw [minIntervalBound_le_iff le_rfl]
  refine Set.Subset.antisymm (intervalSumsetSizes_subset_sumsetSizeRange h 2 1) ?_
  cases h with
  | zero =>
    rintro t ⟨A, _, _, rfl⟩
    rw [hFoldSumset_zero, Set.ncard_empty, mem_intervalSumsetSizes_iff]
    exact ⟨({0, 1} : Set ℤ), fun x hx => by rcases hx with rfl | rfl <;> simp, by simp, by simp⟩
  | succ m =>
    rw [sumsetSizeRange_int_two_right (Nat.succ_pos m)]
    rintro _ rfl
    rw [mem_intervalSumsetSizes_iff_finset (Nat.succ_pos m)]
    exact ⟨{0, 1}, by decide, by decide, card_nsmul_pair_int (by decide) (m + 1)⟩

/-- At `k = 2` and `1 ≤ n`, the minimal cube bound `minCubeBound n h 2` equals `1`. -/
@[simp]
theorem minCubeBound_two_right {n : ℕ} (hn : 1 ≤ n) (h : ℕ) : minCubeBound n h 2 = 1 :=
  le_antisymm
    ((minCubeBound_le_minIntervalBound hn h 2).trans_eq (minIntervalBound_two_right h))
    (one_le_minCubeBound hn h 2)

/-- Positive benchmark: `CubeBoundLeRoot n h 2` holds for all `1 ≤ n` and all `h : ℕ`. -/
theorem cubeBoundLeRoot_two_right {n : ℕ} (hn : 1 ≤ n) (h : ℕ) : CubeBoundLeRoot n h 2 := by
  simp [hn]

private theorem nsmul_mem_nsmul_finset {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {A : Finset X} {x : X} (hx : x ∈ A) : ∀ u : ℕ, u • x ∈ u • A
  | 0 => by simp
  | u + 1 => by
    rw [succ_nsmul, succ_nsmul]; exact Finset.add_mem_add (nsmul_mem_nsmul_finset hx u) hx

private theorem add_nsmul_mem_nsmul_finset_eq {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) {u v h : ℕ} (huv : u + v = h) :
    u • x + v • y ∈ h • A :=
  huv ▸ add_nsmul A u v ▸
    Finset.add_mem_add (nsmul_mem_nsmul_finset hx u) (nsmul_mem_nsmul_finset hy v)

private theorem add3_nsmul_mem_nsmul_finset_eq {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {A : Finset X} {x y z : X} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) {u v w h : ℕ}
    (huvw : u + v + w = h) : u • x + v • y + w • z ∈ h • A :=
  huvw ▸ add_nsmul A (u + v) w ▸
    Finset.add_mem_add (add_nsmul_mem_nsmul_finset_eq hx hy rfl) (nsmul_mem_nsmul_finset hz w)

private def sumsetChain {k : ℕ} (hk : 1 ≤ k) (h : ℕ) (b : Fin k ↪o ℤ)
    (m : Fin (h * (k - 1) + 1)) : ℤ :=
  if hm : (m : ℕ) < h * (k - 1) then
    let q := (m : ℕ) / h
    let r := (m : ℕ) % h
    have hq1 : q + 1 < k := by
      have hpos : 0 < h := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hm
      have hlt : q < k - 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm h (k - 1) ▸ hm)
      omega
    (h - r) • b ⟨q, by omega⟩ + r • b ⟨q + 1, hq1⟩
  else
    h • b ⟨k - 1, by omega⟩

private theorem sumsetChain_eq_of_mul_add {k h : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (b : Fin k ↪o ℤ)
    {q r : ℕ} (hq : q + 1 < k) (hr : r < h) :
    sumsetChain hk h b ⟨h * q + r, by
      have h1 : h * q + r < h * (q + 1) := by rw [Nat.mul_succ]; omega
      exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_left h (by omega)).trans (Nat.le_succ _))⟩ =
      (h - r) • b ⟨q, by omega⟩ + r • b ⟨q + 1, hq⟩ := by
  have hm : h * q + r < h * (k - 1) := by
    have h1 : h * q + r < h * (q + 1) := by rw [Nat.mul_succ]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left h (by omega))
  have heq : h * q + r = r + h * q := Nat.add_comm _ _
  have hdiv : (h * q + r) / h = q := by
    rw [heq, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (h * q + r) % h = r := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp [sumsetChain, hm, hdiv, hmod]

private theorem sumsetChain_mem {B : Finset ℤ} {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hB : #B = k) (m : Fin (h * (k - 1) + 1)) :
    sumsetChain hk h (B.orderEmbOfFin hB) m ∈ h • B := by
  unfold sumsetChain
  split_ifs with hm
  · have hr : (m : ℕ) % h < h := Nat.mod_lt _ hh
    exact add_nsmul_mem_nsmul_finset_eq
      (B.orderEmbOfFin_mem hB _) (B.orderEmbOfFin_mem hB _) (by omega)
  · exact nsmul_mem_nsmul_finset (B.orderEmbOfFin_mem hB _) h

private theorem sumsetChain_lt_succ {k h : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (b : Fin k ↪o ℤ)
    {m : ℕ} (hm : m < h * (k - 1)) :
    sumsetChain hk h b ⟨m, by omega⟩ < sumsetChain hk h b ⟨m + 1, by omega⟩ := by
  let q := m / h; let r := m % h
  have hr : r < h := Nat.mod_lt m hh
  have hdivmod : h * q + r = m := Nat.div_add_mod m h
  have hqlt : q < k - 1 := (Nat.div_lt_iff_lt_mul hh).mpr (Nat.mul_comm h (k - 1) ▸ hm)
  have hq1 : q + 1 < k := by omega
  have hblt : b ⟨q, by omega⟩ < b ⟨q + 1, hq1⟩ :=
    b.strictMono (show (⟨q, by omega⟩ : Fin k) < ⟨q + 1, hq1⟩ from Nat.lt_succ_self q)
  have lhs_eq :
      sumsetChain hk h b ⟨m, by omega⟩ = (h - r) • b ⟨q, by omega⟩ + r • b ⟨q + 1, hq1⟩ := by
    simp [sumsetChain, hm, q, r]
  rw [lhs_eq]
  rcases lt_or_eq_of_le (show r + 1 ≤ h from hr) with hr1 | hr1
  · have hm1_bound : h * q + (r + 1) < h * (k - 1) + 1 := by omega
    have hfin_eq : (⟨m + 1, by omega⟩ : Fin (h * (k - 1) + 1)) = ⟨h * q + (r + 1), hm1_bound⟩ := by
      ext; dsimp only; omega
    rw [hfin_eq, sumsetChain_eq_of_mul_add hh hk b hq1 hr1]; simp only [nsmul_eq_mul]
    have hcast : ((h - r : ℕ) : ℤ) = ((h - (r + 1) : ℕ) : ℤ) + 1 := by omega
    rw [hcast]; push_cast; linarith
  · have hm1_eq : m + 1 = h * (q + 1) := by rw [Nat.mul_succ]; omega
    have rhs_eq : sumsetChain hk h b ⟨m + 1, by omega⟩ = h • b ⟨q + 1, hq1⟩ := by
      by_cases hq2 : q + 2 < k
      · have hfin_eq :
            (⟨m + 1, by omega⟩ : Fin (h * (k - 1) + 1)) = ⟨h * (q + 1) + 0, by omega⟩ := by
          ext; dsimp only; omega
        rw [hfin_eq, sumsetChain_eq_of_mul_add hh hk b hq2 hh]; simp
      · have hm1_not : ¬ m + 1 < h * (k - 1) := by
          have : h * (k - 1) ≤ h * (q + 1) := Nat.mul_le_mul_left h (by omega); omega
        have hfin_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨q + 1, hq1⟩ := by ext; dsimp only; omega
        simp [sumsetChain, hm1_not, hfin_eq]
    rw [rhs_eq]; simp only [nsmul_eq_mul]
    have hhr : h - r = 1 := by omega
    have hr_cast : (r : ℤ) = (h : ℤ) - 1 := by omega
    rw [hhr, Nat.cast_one, one_mul, hr_cast]; linarith

private theorem sumsetChain_strictMono {k h : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (b : Fin k ↪o ℤ) :
    StrictMono (sumsetChain hk h b) :=
  Fin.strictMono_iff_lt_succ.mpr fun i => sumsetChain_lt_succ hh hk b i.2

/-- Every `k`-element `Finset ℤ` (`1 ≤ k`, `1 ≤ h`) has `h`-fold sumset of cardinality at least
`h * (k - 1) + 1`. -/
theorem le_card_nsmul_int {B : Finset ℤ} {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hB : #B = k) :
    h * (k - 1) + 1 ≤ #(h • B) := by
  let c := sumsetChain hk h (B.orderEmbOfFin hB)
  calc
    h * (k - 1) + 1 = #(Finset.univ.image c) := by
      rw [Finset.card_image_of_injective _ (sumsetChain_strictMono hh hk _).injective,
        Finset.card_fin]
    _ ≤ #(h • B) := Finset.card_le_card fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩; exact sumsetChain_mem hh hk hB m

private theorem nsmul_Icc_subset_Icc_int (M : ℕ) :
    ∀ h : ℕ, h • Finset.Icc (0 : ℤ) (M : ℤ) ⊆ Finset.Icc (0 : ℤ) ((h * M : ℕ) : ℤ)
  | 0 => fun x hx => by rw [zero_nsmul, Finset.mem_zero] at hx; simp [hx]
  | h + 1 => fun x hx => by
    rw [succ_nsmul, Finset.mem_add] at hx; rcases hx with ⟨y, hy, z, hz, rfl⟩
    have hy' := Finset.mem_Icc.mp (nsmul_Icc_subset_Icc_int M h hy)
    have hz' := Finset.mem_Icc.mp hz
    rw [Finset.mem_Icc]; simp only [Nat.add_mul, one_mul, Nat.cast_add]; omega

/-- The interval `Finset.Icc (0 : ℤ) (k - 1)` achieves the minimum `h`-fold sumset cardinality
`h * (k - 1) + 1` for `1 ≤ h` and `1 ≤ k`. -/
theorem card_nsmul_Icc_int {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    #(h • Finset.Icc (0 : ℤ) ((k - 1 : ℕ) : ℤ)) = h * (k - 1) + 1 := by
  have hcardI : #(Finset.Icc (0 : ℤ) ((k - 1 : ℕ) : ℤ)) = k := by rw [Int.card_Icc]; omega
  exact le_antisymm ((Finset.card_le_card (nsmul_Icc_subset_Icc_int (k - 1) h)).trans_eq
    (by rw [Int.card_Icc]; omega)) (le_card_nsmul_int hh hk hcardI)

/-- For `1 ≤ h` and `1 ≤ k`, the minimum sumset size `h * (k - 1) + 1` belongs to
`sumsetSizeRange ℤ h k`. -/
theorem min_mem_sumsetSizeRange_int {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    h * (k - 1) + 1 ∈ sumsetSizeRange ℤ h k :=
  (mem_sumsetSizeRange_iff_finset hh).mpr
    ⟨Finset.Icc (0 : ℤ) ((k - 1 : ℕ) : ℤ), by rw [Int.card_Icc]; omega, card_nsmul_Icc_int hh hk⟩

/-- Arithmetic-progression rigidity step: if `2 ≤ h`, `1 ≤ k`, `#B = k`, and
`#(h • B) = h * (k - 1) + 1`, then consecutive differences of `B.orderEmbOfFin hB` are equal. -/
theorem orderEmbOfFin_add_eq_two_mul_of_card_nsmul_eq {B : Finset ℤ} {h k : ℕ} (hh : 2 ≤ h)
    (hk : 1 ≤ k) (hB : #B = k) (hmin : #(h • B) = h * (k - 1) + 1) {j : ℕ} (hj : j + 2 < k) :
    B.orderEmbOfFin hB ⟨j, by omega⟩ + B.orderEmbOfFin hB ⟨j + 2, hj⟩ =
      2 * B.orderEmbOfFin hB ⟨j + 1, by omega⟩ := by
  have hh1 : 1 ≤ h := by omega
  let b := B.orderEmbOfFin hB; let c := sumsetChain hk h b
  have hc_sub : Finset.univ.image c ⊆ h • B := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩; exact sumsetChain_mem hh1 hk hB m
  have hc_card : #(Finset.univ.image c) = h * (k - 1) + 1 := by
    rw [Finset.card_image_of_injective _ (sumsetChain_strictMono hh1 hk b).injective,
      Finset.card_fin]
  have hc_eq : Finset.univ.image c = h • B :=
    Finset.eq_of_subset_of_card_le hc_sub (by rw [hc_card, hmin])
  have hm₃_bound : h * (j + 1) + 1 < h * (k - 1) + 1 := by
    have hmul : h * (j + 2) = h * (j + 1) + h := Nat.mul_succ h (j + 1)
    have hle : h * (j + 2) ≤ h * (k - 1) := Nat.mul_le_mul_left h (by omega); omega
  have hm₁₂ : (h * j + (h - 1)) + 1 = h * (j + 1) := by rw [Nat.mul_succ]; omega
  have hm₁_val :
      c ⟨h * j + (h - 1), by omega⟩ = 1 • b ⟨j, by omega⟩ + (h - 1) • b ⟨j + 1, by omega⟩ := by
    simpa [show h - (h - 1) = 1 by omega] using
      sumsetChain_eq_of_mul_add hh1 hk b (q := j) (r := h - 1) (by omega) (by omega)
  have hm₂_val : c ⟨h * (j + 1), by omega⟩ = h • b ⟨j + 1, by omega⟩ := by
    simpa using sumsetChain_eq_of_mul_add hh1 hk b (q := j + 1) (r := 0) hj hh1
  have hm₃_val :
      c ⟨h * (j + 1) + 1, hm₃_bound⟩ = (h - 1) • b ⟨j + 1, by omega⟩ + 1 • b ⟨j + 2, hj⟩ :=
    sumsetChain_eq_of_mul_add hh1 hk b (q := j + 1) (r := 1) hj hh
  let s : ℤ := 1 • b ⟨j, by omega⟩ + (h - 2) • b ⟨j + 1, by omega⟩ + 1 • b ⟨j + 2, hj⟩
  have hs_mem : s ∈ h • B := add3_nsmul_mem_nsmul_finset_eq
    (B.orderEmbOfFin_mem hB _) (B.orderEmbOfFin_mem hB _) (B.orderEmbOfFin_mem hB _) (by omega)
  rw [← hc_eq, Finset.mem_image] at hs_mem; rcases hs_mem with ⟨idx, _, hidx⟩
  have hb01 : b ⟨j, by omega⟩ < b ⟨j + 1, by omega⟩ :=
    b.strictMono (show (⟨j, by omega⟩ : Fin k) < ⟨j + 1, by omega⟩ from Nat.lt_succ_self j)
  have hb12 : b ⟨j + 1, by omega⟩ < b ⟨j + 2, hj⟩ :=
    b.strictMono (show (⟨j + 1, by omega⟩ : Fin k) < ⟨j + 2, hj⟩ from Nat.lt_succ_self (j + 1))
  have hcast1 : ((h - 1 : ℕ) : ℤ) = ((h - 2 : ℕ) : ℤ) + 1 := by omega
  have hlt_left : c ⟨h * j + (h - 1), by omega⟩ < c idx := by
    rw [hidx, hm₁_val]; simp only [s, nsmul_eq_mul, Nat.cast_one, one_mul, hcast1]; linarith
  have hlt_right : c idx < c ⟨h * (j + 1) + 1, hm₃_bound⟩ := by
    rw [hidx, hm₃_val]; simp only [s, nsmul_eq_mul, Nat.cast_one, one_mul, hcast1]; linarith
  have hidx_gt : h * j + (h - 1) < (idx : ℕ) :=
    (sumsetChain_strictMono hh1 hk b).lt_iff_lt.mp hlt_left
  have hidx_lt : (idx : ℕ) < h * (j + 1) + 1 :=
    (sumsetChain_strictMono hh1 hk b).lt_iff_lt.mp hlt_right
  have hidx_eq : idx = ⟨h * (j + 1), by omega⟩ := by ext; dsimp only; omega
  rw [hidx_eq, hm₂_val] at hidx; simp only [s, nsmul_eq_mul, Nat.cast_one, one_mul] at hidx
  have hcast2 : (h : ℤ) = ((h - 2 : ℕ) : ℤ) + 2 := by omega
  rw [hcast2] at hidx; linarith

/-- Explicit arithmetic-progression formula for any `k`-element integer set `B` (`2 ≤ h`, `2 ≤ k`)
attaining the minimum sumset size `#(h • B) = h * (k - 1) + 1`. -/
theorem orderEmbOfFin_eq_arithProg_of_card_nsmul_eq {B : Finset ℤ} {h k : ℕ} (hh : 2 ≤ h)
    (hk : 2 ≤ k) (hB : #B = k) (hmin : #(h • B) = h * (k - 1) + 1) (i : Fin k) :
    B.orderEmbOfFin hB i =
      B.orderEmbOfFin hB ⟨0, by omega⟩ +
        (i : ℤ) * (B.orderEmbOfFin hB ⟨1, by omega⟩ - B.orderEmbOfFin hB ⟨0, by omega⟩) := by
  have hk1 : 1 ≤ k := by omega
  have hrec : ∀ m : ℕ, (hm : m < k) →
      B.orderEmbOfFin hB ⟨m, hm⟩ =
        B.orderEmbOfFin hB ⟨0, by omega⟩ +
          (m : ℤ) * (B.orderEmbOfFin hB ⟨1, by omega⟩ - B.orderEmbOfFin hB ⟨0, by omega⟩) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; match m with
      | 0 => simp
      | 1 => ring
      | j + 2 =>
        have hstep := orderEmbOfFin_add_eq_two_mul_of_card_nsmul_eq hh hk1 hB hmin hm
        have ih0 := ih j (by omega) (by omega)
        have ih1 := ih (j + 1) (by omega) (by omega)
        push_cast at ih1 ⊢; linarith
  exact hrec i.1 i.2

/-- Any `k`-element subset `A ⊆ latticeCubeFinset n M` (`2 ≤ h`, `2 ≤ k`) attaining the minimum
`h`-fold sumset size `#(h • A) = h * (k - 1) + 1` must be a nondegenerate `k`-term arithmetic
progression in `ℤⁿ`, forcing `k - 1 ≤ M`. -/
theorem sub_one_le_of_subset_latticeCube_of_card_nsmul_eq {n h k M : ℕ} (hh : 2 ≤ h)
    (hk : 2 ≤ k) {A : Finset (Fin n → ℤ)} (hA : A ⊆ latticeCubeFinset n M) (hcard : #A = k)
    (hmin : #(h • A) = h * (k - 1) + 1) : k - 1 ≤ M := by
  let g : ℤ := ((h * M + 1 : ℕ) : ℤ)
  have hg : ((h * M : ℕ) : ℤ) < g := by simp [g]
  have hMg : (M : ℤ) < g :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_mul_of_pos_left M (by omega)) hg
  have h2Mg : ((2 * M : ℕ) : ℤ) < g :=
    lt_of_le_of_lt (by exact_mod_cast Nat.mul_le_mul_right M hh) hg
  let φ := gAdicIntHom n g; let B : Finset ℤ := A.image φ
  have hBcard : #B = k := by rw [card_image_gAdicIntHom_of_subset_latticeCube hA hMg, hcard]
  have hBmin : #(h • B) = h * (k - 1) + 1 := by rw [card_nsmul_image_gAdicIntHom hA hg, hmin]
  let b : Fin k ↪o ℤ := B.orderEmbOfFin hBcard
  choose a haA hφa using fun j : Fin k => Finset.mem_image.mp (B.orderEmbOfFin_mem hBcard j)
  have ha_step : ∀ j : ℕ, (hj : j + 1 < k) →
      a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩ = a ⟨1, by omega⟩ - a ⟨0, by omega⟩ := by
    intro j hj
    have h2A : ∀ u v : Fin k, a u + a v ∈ (latticeCubeFinset n (2 * M) : Set (Fin n → ℤ)) :=
      fun u v => nsmul_subset_latticeCubeFinset hA 2
        (two_nsmul A ▸ Finset.add_mem_add (haA u) (haA v))
    have heq_sum : a ⟨j + 1, hj⟩ + a ⟨0, by omega⟩ = a ⟨j, by omega⟩ + a ⟨1, by omega⟩ := by
      refine injOn_gAdicIntHom_latticeCube h2Mg (h2A _ _) (h2A _ _) ?_
      change φ (a ⟨j + 1, hj⟩ + a ⟨0, by omega⟩) = φ (a ⟨j, by omega⟩ + a ⟨1, by omega⟩)
      rw [map_add, map_add, hφa, hφa, hφa, hφa]
      have hap1 := orderEmbOfFin_eq_arithProg_of_card_nsmul_eq hh hk hBcard hBmin ⟨j + 1, hj⟩
      have hap0 := orderEmbOfFin_eq_arithProg_of_card_nsmul_eq hh hk hBcard hBmin ⟨j, by omega⟩
      change b ⟨j + 1, hj⟩ + b ⟨0, by omega⟩ = b ⟨j, by omega⟩ + b ⟨1, by omega⟩
      rw [hap1, hap0]; push_cast; ring
    ext i; have hi := congr_fun heq_sum i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
  have ha_ap : ∀ j : ℕ, (hj : j < k) →
      a ⟨j, hj⟩ - a ⟨0, by omega⟩ = ((j : ℕ) : ℤ) • (a ⟨1, by omega⟩ - a ⟨0, by omega⟩) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; ext i
      have hs := congr_fun (ha_step j hj) i; have hp := congr_fun (ih (by omega)) i
      simp only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul] at hs hp ⊢; push_cast at hp ⊢; linarith
  have ha_ne : a ⟨1, by omega⟩ ≠ a ⟨0, by omega⟩ := fun heq => by
    have hφeq : b ⟨1, by omega⟩ = b ⟨0, by omega⟩ := by
      rw [← hφa ⟨1, by omega⟩, ← hφa ⟨0, by omega⟩, heq]
    have hlt : b ⟨0, by omega⟩ < b ⟨1, by omega⟩ :=
      b.strictMono (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    omega
  have hex_coord : ∃ i : Fin n, a ⟨1, by omega⟩ i ≠ a ⟨0, by omega⟩ i := by
    by_contra hall; push Not at hall; exact ha_ne (funext hall)
  rcases hex_coord with ⟨i₀, hi₀⟩
  have habs_pos : 1 ≤ |a ⟨1, by omega⟩ i₀ - a ⟨0, by omega⟩ i₀| := by
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have hlast := congr_fun (ha_ap (k - 1) (by omega)) i₀
  simp only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul] at hlast
  have h0_mem := mem_latticeCubeFinset_iff.mp (hA (haA ⟨0, by omega⟩)) i₀
  have hlast_mem := mem_latticeCubeFinset_iff.mp (hA (haA ⟨k - 1, by omega⟩)) i₀
  have habs_le : |a ⟨k - 1, by omega⟩ i₀ - a ⟨0, by omega⟩ i₀| ≤ (M : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have habs_k : |((k - 1 : ℕ) : ℤ)| = ((k - 1 : ℕ) : ℤ) := abs_of_nonneg (Nat.cast_nonneg (k - 1))
  have hbound : ((k - 1 : ℕ) : ℤ) ≤ (M : ℤ) :=
    calc
      ((k - 1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) * 1 := (mul_one _).symm
      _ ≤ ((k - 1 : ℕ) : ℤ) * |a ⟨1, by omega⟩ i₀ - a ⟨0, by omega⟩ i₀| :=
        mul_le_mul_of_nonneg_left habs_pos (Nat.cast_nonneg (k - 1))
      _ = |((k - 1 : ℕ) : ℤ)| * |a ⟨1, by omega⟩ i₀ - a ⟨0, by omega⟩ i₀| :=
        congr_arg (· * _) habs_k.symm
      _ = |((k - 1 : ℕ) : ℤ) * (a ⟨1, by omega⟩ i₀ - a ⟨0, by omega⟩ i₀)| := (abs_mul _ _).symm
      _ = |a ⟨k - 1, by omega⟩ i₀ - a ⟨0, by omega⟩ i₀| := congr_arg abs hlast.symm
      _ ≤ (M : ℤ) := habs_le
  exact_mod_cast hbound

/-- Universal arithmetic-progression lower bound: for `1 ≤ n`, `2 ≤ h`, and `2 ≤ k`,
`k - 1 ≤ minCubeBound n h k`. -/
theorem sub_one_le_minCubeBound {n h k : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h) (hk : 2 ≤ k) :
    k - 1 ≤ minCubeBound n h k := by
  have hmem : h * (k - 1) + 1 ∈ cubeSumsetSizes n h k (minCubeBound n h k) :=
    (cubeSumsetSizes_minCubeBound hn h k).symm ▸ min_mem_sumsetSizeRange_int (by omega) (by omega)
  rcases (mem_cubeSumsetSizes_iff_finset (by omega)).mp hmem with ⟨A, hA, hcard, hmin⟩
  exact sub_one_le_of_subset_latticeCube_of_card_nsmul_eq hh hk hA hcard hmin

/-- Universal arithmetic-progression lower bound for intervals: for `2 ≤ h` and `2 ≤ k`,
`k - 1 ≤ minIntervalBound h k`. -/
theorem sub_one_le_minIntervalBound {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    k - 1 ≤ minIntervalBound h k :=
  minCubeBound_one h k ▸ sub_one_le_minCubeBound le_rfl hh hk

/-- Negative answer in high dimension: for every `2 ≤ h` and `3 ≤ k`, there exists `n₀` such that
`¬ CubeBoundLeRoot n h k` for all `n ≥ n₀`. -/
theorem exists_not_cubeBoundLeRoot {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ¬ CubeBoundLeRoot n h k := by
  refine ⟨minIntervalBound h k + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  rw [cubeBoundLeRoot_iff_pow_le hn1 h k]
  have hbase : 2 ≤ minCubeBound n h k := by
    have hsub := sub_one_le_minCubeBound (n := n) (h := h) (k := k) hn1 hh (by omega); omega
  have hpow : minIntervalBound h k < minCubeBound n h k ^ n :=
    lt_of_lt_of_le (lt_of_lt_of_le (by omega : minIntervalBound h k < n) n.lt_two_pow_self.le)
      (Nat.pow_le_pow_left hbase n)
  omega

/-- Exact range of `2`-fold sumset sizes of `3`-element subsets of `ℤ`:
`sumsetSizeRange ℤ 2 3 = {5, 6}`. -/
theorem sumsetSizeRange_int_two_three : sumsetSizeRange ℤ 2 3 = {5, 6} := by
  ext t
  rw [mem_sumsetSizeRange_iff_finset (by decide), Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hlow : 5 ≤ #(2 • B) := le_card_nsmul_int (h := 2) (k := 3) (by decide) (by decide) hB
    rcases Finset.card_eq_three.mp hB with ⟨a, b, c, _, _, _, rfl⟩
    have hsub : 2 • ({a, b, c} : Finset ℤ) ⊆ {a + a, a + b, a + c, b + b, b + c, c + c} := by
      intro z hz
      rw [two_nsmul, Finset.mem_add] at hz
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
    have hhigh : #(2 • ({a, b, c} : Finset ℤ)) ≤ 6 := by
      refine (Finset.card_le_card hsub).trans ?_
      iterate 5 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    omega
  · rintro (rfl | rfl)
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩

/-- Exact minimal interval bound at `(h, k) = (2, 3)`: `minIntervalBound 2 3 = 3`. -/
@[simp] theorem minIntervalBound_two_three : minIntervalBound 2 3 = 3 := by
  have hle : minIntervalBound 2 3 ≤ 3 := by
    rw [minIntervalBound_le_iff (by decide)]
    refine Set.Subset.antisymm (intervalSumsetSizes_subset_sumsetSizeRange 2 3 3) ?_
    rw [sumsetSizeRange_int_two_three]
    rintro t (rfl | rfl) <;> rw [mem_intervalSumsetSizes_iff_finset (by decide)]
    · exact ⟨{0, 1, 2}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide, by decide⟩
  have hnot2 : ¬ minIntervalBound 2 3 ≤ 2 := fun hle2 => by
    have heq := (minIntervalBound_le_iff (by decide)).mp hle2
    have h6 : 6 ∈ intervalSumsetSizes 2 3 2 := by rw [heq, sumsetSizeRange_int_two_three]; simp
    rcases (mem_intervalSumsetSizes_iff_finset (by decide)).mp h6 with ⟨A, hA, hcard, hsum⟩
    have hIcc_card : #(Finset.Icc (0 : ℤ) 2) = 3 := by decide
    have hAeq : A = Finset.Icc (0 : ℤ) 2 :=
      Finset.eq_of_subset_of_card_le hA (by rw [hIcc_card, hcard])
    subst hAeq
    have hcard5 : #(2 • Finset.Icc (0 : ℤ) 2) = 5 := by decide
    omega
  omega

/-- Exact minimal cube bound at `(h, k) = (2, 3)` in every dimension `2 ≤ n`:
`minCubeBound n 2 3 = 2`. -/
@[simp] theorem minCubeBound_two_three {n : ℕ} (hn : 2 ≤ n) : minCubeBound n 2 3 = 2 := by
  have hlow : 2 ≤ minCubeBound n 2 3 :=
    sub_one_le_minCubeBound (n := n) (h := 2) (k := 3) (by omega) (by decide) (by decide)
  have hhigh2 : minCubeBound 2 2 3 ≤ 2 := by
    rw [minCubeBound_le_iff (by decide) (by decide)]
    refine Set.Subset.antisymm (cubeSumsetSizes_subset_sumsetSizeRange (by decide) 2 3 2) ?_
    rw [sumsetSizeRange_int_two_three]
    rintro t (rfl | rfl)
    · refine cubeSumsetSizes_mono_dim (by decide : 1 ≤ 2) 2 3 2 ?_
      rw [cubeSumsetSizes_one, mem_intervalSumsetSizes_iff_finset (by decide)]
      exact ⟨{0, 1, 2}, by decide, by decide, by decide⟩
    · rw [mem_cubeSumsetSizes_iff_finset (by decide)]
      let v₀ : Fin 2 → ℤ := 0; let v₁ : Fin 2 → ℤ := Pi.single 0 1
      let v₂ : Fin 2 → ℤ := Pi.single 1 1; let A₂ : Finset (Fin 2 → ℤ) := {v₀, v₁, v₂}
      have hA₂_cube1 : A₂ ⊆ latticeCubeFinset 2 1 := fun x hx => by
        rw [mem_latticeCubeFinset_iff]
        simp only [A₂, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> intro i <;> fin_cases i <;> simp [v₀, v₁, v₂]
      have himg : A₂.image (gAdicIntHom 2 3) = ({0, 1, 3} : Finset ℤ) := by
        ext z
        simp only [A₂, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
          Finset.mem_singleton]
        have hv₀ : gAdicIntHom 2 3 v₀ = 0 := by simp [v₀]
        have hv₁ : gAdicIntHom 2 3 v₁ = 1 := by rw [gAdicIntHom_apply, Fin.sum_univ_two]; simp [v₁]
        have hv₂ : gAdicIntHom 2 3 v₂ = 3 := by rw [gAdicIntHom_apply, Fin.sum_univ_two]; simp [v₂]
        rw [hv₀, hv₁, hv₂]
      refine ⟨A₂, hA₂_cube1.trans (latticeCubeFinset_mono (by decide)), ?_, ?_⟩
      · rw [← card_image_gAdicIntHom_of_subset_latticeCube hA₂_cube1 (by decide : (1 : ℤ) < 3),
          himg]; decide
      · rw [← card_nsmul_image_gAdicIntHom hA₂_cube1 (by decide : ((2 * 1 : ℕ) : ℤ) < 3),
          himg]; decide
  exact le_antisymm ((minCubeBound_le_of_le_dim (by decide) hn 2 3).trans hhigh2) hlow

/-- Disproof of the root-comparison inequality at `(h, k) = (2, 3)` in every dimension `2 ≤ n`:
`minCubeBound n 2 3 = 2 > 3 ^ (1 / n) = minIntervalBound 2 3 ^ (1 / n)`. -/
theorem not_cubeBoundLeRoot_two_three {n : ℕ} (hn : 2 ≤ n) : ¬ CubeBoundLeRoot n 2 3 := by
  rw [cubeBoundLeRoot_iff_pow_le (by omega) 2 3, minCubeBound_two_three hn,
    minIntervalBound_two_three]
  have h4 : 4 ≤ 2 ^ n := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  omega

end RootInequality

end Papers.arxiv_2607_20571
