module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Spectral Theory of the
   Toroidal 3D Queen Graph", arXiv:2604.03842, https://arxiv.org/abs/2604.03842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Toroidal 3D Queen Graph

This module formalizes the combinatorial and algebraic setup for the toroidal three-dimensional
queen graph $G_n = \mathrm{Cay}((\mathbb{Z}/n\mathbb{Z})^3, S)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_03842.castVec`: coordinatewise reduction of an integer vector in
  $\mathbb{Z}^3$ to $(\mathbb{Z}/n\mathbb{Z})^3$.
* `Papers.arxiv_2604_03842.queenDirections`: the 13 canonical direction representatives in
  $\{-1, 0, 1\}^3 \setminus \{0\}$.
* `Papers.arxiv_2604_03842.queenStepSet`, `Papers.arxiv_2604_03842.queenStepFinset`: the
  symmetric generating set $S = \{t u \bmod n : u \in U,\ 1 \le t \le n - 1\}$.
* `Papers.arxiv_2604_03842.queenGraph`: the toroidal 3D queen graph $G_n$ on
  $(\mathbb{Z}/n\mathbb{Z})^3$, together with decidable adjacency and $13(n-1)$-regularity
  for all odd $n \ge 1$.
* `Papers.arxiv_2604_03842.queenMu`, `Papers.arxiv_2604_03842.hyperplaneFinset`: the
  orthogonality count $\mu(a)$ and orthogonal hyperplanes $H_u$ of cardinality $n^2$.
* `Papers.arxiv_2604_03842.SignedPerm3`, `Papers.arxiv_2604_03842.signedPermAct`: the signed
  coordinate permutation group $B_3$ and invariance of $\mu(a)$ under its action.

## Source correspondence

* Section 2 (Definition 2.1): `queenDirections`, `queenStepSet`, `queenGraph`,
  `queenStepSet_neg_mem`, and `isRegularOfDegree_queenGraph`.
* Section 3: `queenMu`, `queenMu_le_thirteen`, `queenMu_zero`, and
  `card_hyperplaneFinset`.
* Section 4 setup: `hyperplaneFinset`, `SignedPerm3`, `signedPermAct`, and
  `queenMu_signedPermAct`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03842

/-! ### Coordinate Reduction Modulo `n` -/

/-- Coordinatewise reduction of a 3-dimensional integer vector modulo `n`. -/
def castVec (n : ℕ) (u : Fin 3 → ℤ) : Fin 3 → ZMod n :=
  fun i ↦ (u i : ZMod n)

/-- Definitional unfolding of `castVec`. -/
theorem castVec_def (n : ℕ) (u : Fin 3 → ℤ) :
    castVec n u = fun i ↦ (u i : ZMod n) :=
  rfl

/-- Evaluation of `castVec` at a coordinate index. -/
@[simp, grind =]
theorem castVec_apply (n : ℕ) (u : Fin 3 → ℤ) (i : Fin 3) :
    castVec n u i = (u i : ZMod n) :=
  rfl

/-- Reduction modulo `n` preserves the zero vector. -/
@[simp]
theorem castVec_zero (n : ℕ) : castVec n 0 = 0 := by
  ext i
  simp

/-- Reduction modulo `n` commutes with negation. -/
@[simp]
theorem castVec_neg (n : ℕ) (u : Fin 3 → ℤ) : castVec n (-u) = -castVec n u := by
  ext i
  simp

/-- Reduction modulo `n` commutes with vector addition. -/
@[simp]
theorem castVec_add (n : ℕ) (u v : Fin 3 → ℤ) :
    castVec n (u + v) = castVec n u + castVec n v := by
  ext i
  simp

/-- Reduction modulo `n` intertwines integer scalar multiplication with `ZMod n` scaling. -/
theorem castVec_smul (n : ℕ) (c : ℤ) (u : Fin 3 → ℤ) :
    castVec n (c • u) = (c : ZMod n) • castVec n u := by
  ext i
  simp

/-! ### The 13 Queen Direction Representatives -/

/-- The 13 canonical queen direction representatives in `{-1, 0, 1} ^ 3 \ {0}`. -/
def queenDirections : Finset (Fin 3 → ℤ) :=
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
   ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1],
   ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]}

/-- Definitional unfolding of `queenDirections`. -/
theorem queenDirections_def :
    queenDirections =
      {![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
       ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1],
       ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]} :=
  rfl

/-- There are exactly 13 canonical queen directions. -/
theorem queenDirections_card : queenDirections.card = 13 := by
  decide

/-- Every canonical queen direction is a nonzero vector with entries in `{-1, 0, 1}`. -/
theorem queenDirections_mem_cube :
    ∀ u ∈ queenDirections, (∀ i : Fin 3, u i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ u ≠ 0 := by
  decide

private def cubeVecs : Finset (Fin 3 → ℤ) :=
  (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).image
    fun p ↦ ![p.1, p.2.1, p.2.2]

private lemma mem_cubeVecs (v : Fin 3 → ℤ) :
    v ∈ cubeVecs ↔ ∀ i : Fin 3, v i ∈ ({-1, 0, 1} : Finset ℤ) := by
  constructor
  · revert v
    decide
  · intro hv
    refine Finset.mem_image.mpr ⟨(v 0, v 1, v 2), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hv 0, Finset.mem_product.mpr ⟨hv 1, hv 2⟩⟩
    · ext i
      fin_cases i <;> rfl

private lemma cubeVecs_opposite_pair :
    ∀ v ∈ cubeVecs, v ≠ 0 →
      (v ∈ queenDirections ∧ -v ∉ queenDirections) ∨
      (-v ∈ queenDirections ∧ v ∉ queenDirections) := by
  decide

/-- Every nonzero vector in `{-1, 0, 1} ^ 3` has a unique sign representative in
`queenDirections`. -/
theorem queenDirections_opposite_pair :
    ∀ v : Fin 3 → ℤ, (∀ i : Fin 3, v i ∈ ({-1, 0, 1} : Finset ℤ)) → v ≠ 0 →
      (v ∈ queenDirections ∧ -v ∉ queenDirections) ∨
      (-v ∈ queenDirections ∧ v ∉ queenDirections) := by
  intro v hv hv0
  exact cubeVecs_opposite_pair v ((mem_cubeVecs v).mpr hv) hv0

/-- Every direction in `queenDirections` has its first nonzero coordinate equal to `1`. -/
theorem queenDirections_exists_coord_eq_one :
    ∀ u ∈ queenDirections, ∃ i : Fin 3, u i = 1 ∧ ∀ j : Fin 3, j < i → u j = 0 := by
  decide

/-- Reduction modulo `n` is injective on `queenDirections` whenever `3 ≤ n`. -/
theorem queenDirections_cast_injOn (n : ℕ) (hn : 3 ≤ n) :
    Set.InjOn (castVec n) queenDirections := by
  intro u hu v hv huv
  ext i
  have hui := (queenDirections_mem_cube u hu).1 i
  have hvi := (queenDirections_mem_cube v hv).1 i
  have hmod : (u i : ZMod n) = (v i : ZMod n) := congrArg (· i) huv
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
  obtain ⟨k, hk⟩ := hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hui hvi
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hmul : (n : ℤ) * k ≤ (n : ℤ) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · omega
  · have hmul : (n : ℤ) * 1 ≤ (n : ℤ) * k :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ### Generating Step Set and Cayley Graph -/

/-- The generating set of queen moves in `(ZMod n) ^ 3`. -/
def queenStepSet (n : ℕ) : Set (Fin 3 → ZMod n) :=
  {s | ∃ u ∈ queenDirections, ∃ t ∈ Finset.Icc 1 (n - 1),
    s = (t : ZMod n) • castVec n u}

/-- Definitional unfolding of `queenStepSet`. -/
theorem queenStepSet_def (n : ℕ) :
    queenStepSet n =
      {s | ∃ u ∈ queenDirections, ∃ t ∈ Finset.Icc 1 (n - 1),
        s = (t : ZMod n) • castVec n u} :=
  rfl

/-- Finite realization of the generating set of queen moves in `(ZMod n) ^ 3`. -/
def queenStepFinset (n : ℕ) : Finset (Fin 3 → ZMod n) :=
  (queenDirections ×ˢ Finset.Icc 1 (n - 1)).image fun p ↦ (p.2 : ZMod n) • castVec n p.1

/-- Definitional unfolding of `queenStepFinset`. -/
theorem queenStepFinset_def (n : ℕ) :
    queenStepFinset n =
      (queenDirections ×ˢ Finset.Icc 1 (n - 1)).image fun p ↦ (p.2 : ZMod n) • castVec n p.1 :=
  rfl

/-- Membership in `queenStepFinset n` coincides with membership in `queenStepSet n`. -/
@[simp, grind =]
theorem mem_queenStepFinset (n : ℕ) (s : Fin 3 → ZMod n) :
    s ∈ queenStepFinset n ↔ s ∈ queenStepSet n := by
  simp only [queenStepFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, t, ⟨hu, ht⟩, rfl⟩
    exact ⟨u, hu, t, ht, rfl⟩
  · rintro ⟨u, hu, t, ht, rfl⟩
    exact ⟨u, t, ⟨hu, ht⟩, rfl⟩

/-- Coercion of `queenStepFinset n` to a set equals `queenStepSet n`. -/
@[simp, grind =]
theorem coe_queenStepFinset (n : ℕ) :
    (queenStepFinset n : Set (Fin 3 → ZMod n)) = queenStepSet n := by
  ext s
  simp

/-- The generating set `queenStepSet n` is closed under negation. -/
theorem queenStepSet_neg_mem {n : ℕ} {s : Fin 3 → ZMod n} (hs : s ∈ queenStepSet n) :
    -s ∈ queenStepSet n := by
  rcases hs with ⟨u, hu, t, ht, rfl⟩
  rw [Finset.mem_Icc] at ht
  refine ⟨u, hu, n - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have htn : t ≤ n := by omega
  rw [Nat.cast_sub htn, ZMod.natCast_self, zero_sub, neg_smul]

/-- For `n ≠ 0`, the zero vector does not belong to `queenStepSet n`. -/
theorem zero_notMem_queenStepSet (n : ℕ) [NeZero n] :
    (0 : Fin 3 → ZMod n) ∉ queenStepSet n := by
  rintro ⟨u, hu, t, ht, hzero⟩
  rw [Finset.mem_Icc] at ht
  obtain ⟨i, hui, _⟩ := queenDirections_exists_coord_eq_one u hu
  have hi := congrArg (· i) hzero.symm
  simp only [Pi.smul_apply, smul_eq_mul, castVec_apply, hui, Int.cast_one, mul_one,
    Pi.zero_apply] at hi
  rw [ZMod.natCast_eq_zero_iff] at hi
  have hpos : 0 < n := NeZero.pos n
  have hle : n ≤ t := Nat.le_of_dvd (by omega) hi
  omega

/-- The toroidal 3D queen graph on `(ZMod n) ^ 3`, defined as an additive Cayley graph. -/
def queenGraph (n : ℕ) : SimpleGraph (Fin 3 → ZMod n) :=
  SimpleGraph.addCayley (queenStepSet n)

/-- Definitional unfolding of `queenGraph`. -/
theorem queenGraph_def (n : ℕ) :
    queenGraph n = SimpleGraph.addCayley (queenStepSet n) :=
  rfl

/-- Explicit characterization of adjacency in `queenGraph n`. -/
theorem queenGraph_adj_iff (n : ℕ) (x y : Fin 3 → ZMod n) :
    (queenGraph n).Adj x y ↔
      x ≠ y ∧ ∃ u ∈ queenDirections, ∃ t ∈ Finset.Icc 1 (n - 1),
        y = x + (t : ZMod n) • castVec n u := by
  rw [queenGraph_def, SimpleGraph.addCayley_adj]
  have hneg : -y + x ∈ queenStepSet n ↔ -x + y ∈ queenStepSet n := by
    constructor <;> intro h <;>
      simpa [neg_add_rev, neg_neg, add_comm] using queenStepSet_neg_mem h
  rw [hneg, or_self]
  change x ≠ y ∧ (∃ u ∈ queenDirections, ∃ t ∈ Finset.Icc 1 (n - 1),
    -x + y = (t : ZMod n) • castVec n u) ↔ _
  have hadd : ∀ z : Fin 3 → ZMod n, (-x + y = z) ↔ (y = x + z) := fun z ↦
    ⟨fun h ↦ by rw [← h, add_neg_cancel_left], fun h ↦ by rw [h, neg_add_cancel_left]⟩
  simp_rw [hadd]

/-- Decidable adjacency relation for `queenGraph n`. -/
instance instDecidableRelQueenGraphAdj (n : ℕ) : DecidableRel (queenGraph n).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ ∃ u ∈ queenDirections, ∃ t ∈ Finset.Icc 1 (n - 1),
      y = x + (t : ZMod n) • castVec n u)
    (queenGraph_adj_iff n x y).symm

/-! ### Distinctness of Moves and Regularity in the Odd Regime -/

/-- When `n` is odd and nonzero, all `13 * (n - 1)` queen moves `(u, t) ↦ t • u` in
`(ZMod n) ^ 3` are pairwise distinct. -/
theorem queenMove_injOn (n : ℕ) [NeZero n] (hodd : Odd n) :
    Set.InjOn (fun p : (Fin 3 → ℤ) × ℕ ↦ (p.2 : ZMod n) • castVec n p.1)
      (queenDirections ×ˢ Finset.Icc 1 (n - 1)) := by
  rintro ⟨u, s⟩ hus ⟨v, t⟩ hvt hst_vec
  dsimp only at hus hvt hst_vec
  rw [Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_Icc] at hus hvt
  rcases hus with ⟨hu, hs⟩
  rcases hvt with ⟨hv, ht⟩
  have hpos : 0 < n := NeZero.pos n
  obtain ⟨i, hui, hui_lt⟩ := queenDirections_exists_coord_eq_one u hu
  obtain ⟨j, hvj, hvj_lt⟩ := queenDirections_exists_coord_eq_one v hv
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hi0 := congrArg (· i) hst_vec
      simp only [Pi.smul_apply, smul_eq_mul, castVec_apply, hui, Int.cast_one, mul_one,
        hvj_lt i hij, Int.cast_zero, mul_zero] at hi0
      rw [ZMod.natCast_eq_zero_iff] at hi0
      have hle : n ≤ s := Nat.le_of_dvd (by omega) hi0
      omega
    · rfl
    · have hj0 := (congrArg (· j) hst_vec).symm
      simp only [Pi.smul_apply, smul_eq_mul, castVec_apply, hvj, Int.cast_one, mul_one,
        hui_lt j hij, Int.cast_zero, mul_zero] at hj0
      rw [ZMod.natCast_eq_zero_iff] at hj0
      have hle : n ≤ t := Nat.le_of_dvd (by omega) hj0
      omega
  subst hij
  have hst_mod : (s : ZMod n) = (t : ZMod n) := by
    have hi := congrArg (· i) hst_vec
    simpa [Pi.smul_apply, smul_eq_mul, castVec_apply, hui, hvj] using hi
  have hst : s = t := by
    rw [← ZMod.val_natCast_of_lt (a := s) (n := n) (by omega),
      ← ZMod.val_natCast_of_lt (a := t) (n := n) (by omega), hst_mod]
  subst hst
  ext k
  · dsimp only
    have huk := (queenDirections_mem_cube u hu).1 k
    have hvk := (queenDirections_mem_cube v hv).1 k
    simp only [Finset.mem_insert, Finset.mem_singleton] at huk hvk
    have hk_mod : (((s : ℤ) * (u k - v k) : ℤ) : ZMod n) = 0 := by
      have hk := congrArg (· k) hst_vec
      simp only [Pi.smul_apply, smul_eq_mul, castVec_apply] at hk
      push_cast
      rw [mul_sub, hk, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk_mod
    have hdvd_nat : n ∣ s * (u k - v k).natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hk_mod
    have hd_cases :
        (u k - v k).natAbs = 0 ∨ (u k - v k).natAbs = 1 ∨ (u k - v k).natAbs = 2 := by
      omega
    rcases hd_cases with hd | hd | hd
    · omega
    · rw [hd, mul_one] at hdvd_nat
      have hle : n ≤ s := Nat.le_of_dvd (by omega) hdvd_nat
      omega
    · rw [hd] at hdvd_nat
      have hns : n ∣ s := hodd.coprime_two_right.dvd_of_dvd_mul_right hdvd_nat
      have hle : n ≤ s := Nat.le_of_dvd (by omega) hns
      omega
  · rfl

/-- When `n` is odd and nonzero, the generating set `queenStepFinset n` has cardinality
`13 * (n - 1)`. -/
theorem card_queenStepFinset (n : ℕ) [NeZero n] (hodd : Odd n) :
    (queenStepFinset n).card = 13 * (n - 1) := by
  have hinj : Set.InjOn (fun p : (Fin 3 → ℤ) × ℕ ↦ (p.2 : ZMod n) • castVec n p.1)
      ↑(queenDirections ×ˢ Finset.Icc 1 (n - 1)) := by
    simpa [Finset.coe_product] using queenMove_injOn n hodd
  rw [queenStepFinset_def, Finset.card_image_of_injOn hinj,
    Finset.card_product, queenDirections_card, Nat.card_Icc]
  have hpos : 0 < n := NeZero.pos n
  omega

/-- Neighbor finset of a vertex in `queenGraph n` as a translate of `queenStepFinset n`. -/
theorem neighborFinset_queenGraph (n : ℕ) [NeZero n] (x : Fin 3 → ZMod n) :
    (queenGraph n).neighborFinset x = (queenStepFinset n).image (x + ·) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, queenGraph_adj_iff, Finset.mem_image,
    mem_queenStepFinset]
  constructor
  · rintro ⟨_, u, hu, t, ht, rfl⟩
    exact ⟨(t : ZMod n) • castVec n u, ⟨u, hu, t, ht, rfl⟩, rfl⟩
  · rintro ⟨s, ⟨u, hu, t, ht, rfl⟩, rfl⟩
    refine ⟨?_, u, hu, t, ht, rfl⟩
    intro hxeq
    have hs0 : (t : ZMod n) • castVec n u = 0 := by simpa using hxeq.symm
    exact zero_notMem_queenStepSet n ⟨u, hu, t, ht, hs0.symm⟩

/-- When `n` is odd and nonzero, `queenGraph n` is regular of degree `13 * (n - 1)`. -/
theorem isRegularOfDegree_queenGraph (n : ℕ) [NeZero n] (hodd : Odd n) :
    (queenGraph n).IsRegularOfDegree (13 * (n - 1)) := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_queenGraph n x,
    Finset.card_image_of_injective _ (add_right_injective x), card_queenStepFinset n hodd]

/-! ### Orthogonality Count and Orthogonal Hyperplanes -/

/-- Number of canonical queen directions orthogonal to a frequency `a` modulo `n`. -/
def queenMu (n : ℕ) (a : Fin 3 → ZMod n) : ℕ :=
  (queenDirections.filter fun u ↦ a ⬝ᵥ castVec n u = 0).card

/-- Definitional unfolding of `queenMu`. -/
theorem queenMu_def (n : ℕ) (a : Fin 3 → ZMod n) :
    queenMu n a = (queenDirections.filter fun u ↦ a ⬝ᵥ castVec n u = 0).card :=
  rfl

/-- At most 13 queen directions are orthogonal to any frequency `a`. -/
theorem queenMu_le_thirteen (n : ℕ) (a : Fin 3 → ZMod n) :
    queenMu n a ≤ 13 := by
  rw [queenMu_def, ← queenDirections_card]
  exact Finset.card_filter_le _ _

/-- The zero frequency is orthogonal to all 13 queen directions. -/
theorem queenMu_zero (n : ℕ) : queenMu n 0 = 13 := by
  rw [queenMu_def, Finset.filter_true_of_mem (fun u _ ↦ zero_dotProduct _), queenDirections_card]

/-- The orthogonal hyperplane of frequencies in `(ZMod n) ^ 3` perpendicular to `u`. -/
def hyperplaneFinset (n : ℕ) [NeZero n] (u : Fin 3 → ℤ) : Finset (Fin 3 → ZMod n) :=
  Finset.univ.filter fun a ↦ a ⬝ᵥ castVec n u = 0

/-- Definitional unfolding of `hyperplaneFinset`. -/
theorem hyperplaneFinset_def (n : ℕ) [NeZero n] (u : Fin 3 → ℤ) :
    hyperplaneFinset n u = Finset.univ.filter fun a ↦ a ⬝ᵥ castVec n u = 0 :=
  rfl

/-- Membership characterization for `hyperplaneFinset`. -/
@[simp, grind =]
theorem mem_hyperplaneFinset (n : ℕ) [NeZero n] (u : Fin 3 → ℤ) (a : Fin 3 → ZMod n) :
    a ∈ hyperplaneFinset n u ↔ a ⬝ᵥ castVec n u = 0 := by
  simp [hyperplaneFinset]

private lemma dotProduct_castVec_split (n : ℕ) (i₀ : Fin 3) (u : Fin 3 → ℤ) (hui : u i₀ = 1)
    (v : Fin 3 → ZMod n) :
    v ⬝ᵥ castVec n u =
      v i₀ + ∑ j : {j : Fin 3 // j ∈ Finset.univ.erase i₀}, v j.1 * (u j.1 : ZMod n) := by
  simp only [dotProduct, castVec_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ v i * (u i : ZMod n)) (Finset.mem_univ i₀),
    hui, Int.cast_one, mul_one, ← Finset.sum_coe_sort (Finset.univ.erase i₀)]

/-- For `n ≠ 0` and `u ∈ queenDirections`, the orthogonal hyperplane `hyperplaneFinset n u` has
cardinality `n ^ 2`. -/
theorem card_hyperplaneFinset (n : ℕ) [NeZero n] {u : Fin 3 → ℤ} (hu : u ∈ queenDirections) :
    (hyperplaneFinset n u).card = n ^ 2 := by
  obtain ⟨i₀, hui, _⟩ := queenDirections_exists_coord_eq_one u hu
  let s := Finset.univ.erase i₀
  let e : {a : Fin 3 → ZMod n // a ∈ hyperplaneFinset n u} ≃
      ({j : Fin 3 // j ∈ s} → ZMod n) :=
    { toFun := fun a j ↦ a.1 j.1
      invFun := fun f ↦
        ⟨fun i ↦ if h : i ∈ s then f ⟨i, h⟩
          else -∑ j : {j : Fin 3 // j ∈ s}, f j * (u j.1 : ZMod n), by
          rw [mem_hyperplaneFinset, dotProduct_castVec_split n i₀ u hui]
          have h1 : (if h : i₀ ∈ s then f ⟨i₀, h⟩
              else -∑ j : {j : Fin 3 // j ∈ s}, f j * (u j.1 : ZMod n)) =
              -∑ j : {j : Fin 3 // j ∈ s}, f j * (u j.1 : ZMod n) :=
            dite_eq_right (Finset.notMem_erase i₀ Finset.univ)
          have h2 : (∑ j : {j : Fin 3 // j ∈ s},
              (if h : j.1 ∈ s then f ⟨j.1, h⟩
                else -∑ k : {k : Fin 3 // k ∈ s}, f k * (u k.1 : ZMod n)) *
                (u j.1 : ZMod n)) =
              ∑ j : {j : Fin 3 // j ∈ s}, f j * (u j.1 : ZMod n) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dite_eq_left j.2]
          rw [h1, h2, neg_add_cancel]⟩
      left_inv := by
        rintro ⟨a, ha⟩
        ext i
        dsimp only
        rw [mem_hyperplaneFinset, dotProduct_castVec_split n i₀ u hui] at ha
        by_cases hi : i ∈ s
        · rw [dite_eq_left hi]
        · have hii0 : i = i₀ := by
            by_contra hne
            exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
          subst hii0
          rw [dite_eq_right hi]
          exact (eq_neg_of_add_eq_zero_left ha).symm
      right_inv := by
        intro f
        ext j
        dsimp only
        exact dite_eq_left j.2 }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Fintype.card_fin]

/-! ### Signed Coordinate Permutation Action -/

/-- The signed coordinate permutation group acting on 3-dimensional vectors. -/
abbrev SignedPerm3 := Equiv.Perm (Fin 3) × (Fin 3 → ℤˣ)

/-- Action of a signed coordinate permutation `g : SignedPerm3` on `Fin 3 → R`. -/
def signedPermAct (R : Type*) [CommRing R] (g : SignedPerm3) (v : Fin 3 → R) : Fin 3 → R :=
  fun i ↦ ((g.2 i : ℤ) : R) * v (g.1 i)

/-- Definitional unfolding of `signedPermAct`. -/
theorem signedPermAct_def (R : Type*) [CommRing R] (g : SignedPerm3) (v : Fin 3 → R) :
    signedPermAct R g v = fun i ↦ ((g.2 i : ℤ) : R) * v (g.1 i) :=
  rfl

/-- Evaluation of `signedPermAct` at a coordinate index. -/
@[simp, grind =]
theorem signedPermAct_apply (R : Type*) [CommRing R] (g : SignedPerm3) (v : Fin 3 → R)
    (i : Fin 3) :
    signedPermAct R g v i = ((g.2 i : ℤ) : R) * v (g.1 i) :=
  rfl

private def signedPermInv (g : SignedPerm3) : SignedPerm3 :=
  (g.1.symm, fun i ↦ g.2 (g.1.symm i))

private lemma signedPermAct_inv_apply (R : Type*) [CommRing R] (g : SignedPerm3)
    (v : Fin 3 → R) :
    signedPermAct R (signedPermInv g) (signedPermAct R g v) = v := by
  ext i
  simp only [signedPermAct_apply, signedPermInv, Equiv.apply_symm_apply]
  rcases Int.units_eq_one_or (g.2 (g.1.symm i)) with h | h <;> simp [h]

private lemma signedPermAct_zero (R : Type*) [CommRing R] (g : SignedPerm3) :
    signedPermAct R g 0 = 0 := by
  ext i
  simp

private lemma signedPermAct_neg (R : Type*) [CommRing R] (g : SignedPerm3) (v : Fin 3 → R) :
    signedPermAct R g (-v) = -signedPermAct R g v := by
  ext i
  simp

private lemma castVec_signedPermAct (n : ℕ) (g : SignedPerm3) (u : Fin 3 → ℤ) :
    castVec n (signedPermAct ℤ g u) = signedPermAct (ZMod n) g (castVec n u) := by
  ext i
  simp

/-- For every `g : SignedPerm3`, the linear map `signedPermAct R g` is injective. -/
theorem signedPermAct_injective (R : Type*) [CommRing R] (g : SignedPerm3) :
    Function.Injective (signedPermAct R g) := by
  intro u v huv
  have h := congrArg (signedPermAct R (signedPermInv g)) huv
  simpa [signedPermAct_inv_apply] using h

/-- Signed coordinate permutations preserve the dot product. -/
theorem signedPermAct_dotProduct (R : Type*) [CommRing R] (g : SignedPerm3)
    (u v : Fin 3 → R) :
    signedPermAct R g u ⬝ᵥ signedPermAct R g v = u ⬝ᵥ v := by
  simp only [dotProduct, signedPermAct_apply]
  have hmul : ∀ i : Fin 3,
      (((g.2 i : ℤ) : R) * u (g.1 i)) * (((g.2 i : ℤ) : R) * v (g.1 i)) =
        u (g.1 i) * v (g.1 i) := by
    intro i
    rcases Int.units_eq_one_or (g.2 i) with h | h <;> simp [h]
  simp_rw [hmul]
  exact Equiv.sum_comp g.1 (fun j ↦ u j * v j)

/-- For every `u ∈ queenDirections` and `g : SignedPerm3`, either `signedPermAct ℤ g u` or its
negation belongs to `queenDirections`. -/
theorem signedPermAct_mem_signedDirections :
    ∀ (g : SignedPerm3) {u : Fin 3 → ℤ}, u ∈ queenDirections →
      signedPermAct ℤ g u ∈ queenDirections ∨ -signedPermAct ℤ g u ∈ queenDirections := by
  intro g u hu
  obtain ⟨hcube, hu0⟩ := queenDirections_mem_cube u hu
  have hw_cube : ∀ i : Fin 3, (signedPermAct ℤ g u) i ∈ ({-1, 0, 1} : Finset ℤ) := by
    intro i
    simp only [signedPermAct_apply]
    have hi := hcube (g.1 i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases Int.units_eq_one_or (g.2 i) with hs | hs <;> rcases hi with h | h | h <;> simp [hs, h]
  have hw0 : signedPermAct ℤ g u ≠ 0 := by
    intro h
    apply hu0
    apply signedPermAct_injective ℤ g
    rw [h, signedPermAct_zero]
  rcases queenDirections_opposite_pair (signedPermAct ℤ g u) hw_cube hw0 with
    ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

private noncomputable def dirSignMap (g : SignedPerm3) (u : Fin 3 → ℤ) : Fin 3 → ℤ :=
  by
    classical
    exact if signedPermAct ℤ g u ∈ queenDirections then signedPermAct ℤ g u
      else -signedPermAct ℤ g u

private lemma dirSignMap_mem {g : SignedPerm3} {u : Fin 3 → ℤ} (hu : u ∈ queenDirections) :
    dirSignMap g u ∈ queenDirections := by
  classical
  simp only [dirSignMap]
  split_ifs with h
  · exact h
  · exact (signedPermAct_mem_signedDirections g hu).resolve_left h

private lemma signedPermAct_ne_neg_of_mem (g : SignedPerm3) {u v : Fin 3 → ℤ}
    (hu : u ∈ queenDirections) (hv : v ∈ queenDirections) :
    signedPermAct ℤ g u ≠ -signedPermAct ℤ g v := by
  intro h
  have huv : u = -v := signedPermAct_injective ℤ g (by rw [signedPermAct_neg, h])
  obtain ⟨hvcube, hv0⟩ := queenDirections_mem_cube v hv
  rcases queenDirections_opposite_pair v hvcube hv0 with ⟨_, hnv⟩ | ⟨_, hv'⟩
  · exact hnv (huv ▸ hu)
  · exact hv' hv

private lemma dirSignMap_injOn (g : SignedPerm3) :
    Set.InjOn (dirSignMap g) queenDirections := by
  classical
  intro u hu v hv huv
  simp only [dirSignMap] at huv
  split_ifs at huv
  · exact signedPermAct_injective ℤ g huv
  · exact False.elim (signedPermAct_ne_neg_of_mem g hu hv huv)
  · exact False.elim (signedPermAct_ne_neg_of_mem g hv hu huv.symm)
  · exact signedPermAct_injective ℤ g (neg_inj.mp huv)

private lemma dirSignMap_dotProduct_eq_zero (n : ℕ) (g : SignedPerm3)
    (a : Fin 3 → ZMod n) (u : Fin 3 → ℤ) :
    signedPermAct (ZMod n) g a ⬝ᵥ castVec n (dirSignMap g u) = 0 ↔
      a ⬝ᵥ castVec n u = 0 := by
  classical
  simp only [dirSignMap]
  split_ifs
  · rw [castVec_signedPermAct, signedPermAct_dotProduct]
  · rw [castVec_neg, castVec_signedPermAct, dotProduct_neg, signedPermAct_dotProduct, neg_eq_zero]

private lemma queenMu_le_signedPermAct (n : ℕ) (g : SignedPerm3) (a : Fin 3 → ZMod n) :
    queenMu n a ≤ queenMu n (signedPermAct (ZMod n) g a) := by
  classical
  let fa := queenDirections.filter fun u ↦ a ⬝ᵥ castVec n u = 0
  let fga := queenDirections.filter fun w ↦ signedPermAct (ZMod n) g a ⬝ᵥ castVec n w = 0
  have hinj : Set.InjOn (dirSignMap g) fa :=
    (dirSignMap_injOn g).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hsub : fa.image (dirSignMap g) ⊆ fga := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨dirSignMap_mem hu.1, (dirSignMap_dotProduct_eq_zero n g a u).mpr hu.2⟩
  rw [queenMu_def, queenMu_def, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- The orthogonality count `queenMu` is invariant under the signed coordinate permutation
action on `(ZMod n) ^ 3`. -/
theorem queenMu_signedPermAct (n : ℕ) (g : SignedPerm3) (a : Fin 3 → ZMod n) :
    queenMu n (signedPermAct (ZMod n) g a) = queenMu n a := by
  refine le_antisymm ?_ (queenMu_le_signedPermAct n g a)
  have h := queenMu_le_signedPermAct n (signedPermInv g) (signedPermAct (ZMod n) g a)
  rwa [signedPermAct_inv_apply] at h

end Papers.arxiv_2604_03842
