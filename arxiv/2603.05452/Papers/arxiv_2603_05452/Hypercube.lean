module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Boolean Hypercube Flip Characterization

This module formalizes Appendix B (`app:hypercube`) and Lemma `lem:hypercube-flip` of
`arXiv:2603.05452` on the canonical hypercube graph `SimpleGraph.hypercubeGraph n` from
`PaperLib.Combinatorics.SimpleGraph.HammingGraph`.

## Main definitions

* `Papers.arxiv_2603_05452.flipBit`: flipping a single coordinate of a bit string `x ∈ {0,1}^n`.
* `Papers.arxiv_2603_05452.IsHypercubeFlipPartition`: the balanced partition and path-counting
  hypotheses `(i)`–`(iii)` of `lem:hypercube-flip`.

## Main results

* `Papers.arxiv_2603_05452.hypercubeGraph_succ_iso_boxProd_top`: the recursive Cartesian product
  decomposition `Q_{n+1} ≃g Q_n □ K_2` (`eq:cart-prod`).
* `Papers.arxiv_2603_05452.min_hammingDist_eq_one`: `lem:min-dist`, showing that any partition
  satisfying the hypotheses of `lem:hypercube-flip` has minimum cross-distance `1`.
* `Papers.arxiv_2603_05452.exists_flipBit_iff_mem`: repaired `lem:hypercube-flip`, proving that
  there exists a coordinate `i : Fin n` such that `x ∈ A ↔ flipBit x i ∈ B` for all `x`.
* `Papers.arxiv_2603_05452.hypercube_flip_not_unique_counterexample`: counterexample on `Q_2`
  showing that the coordinate `i` in `lem:hypercube-flip` need not be unique (e.g., for parity
  `A = {00, 11}`, `B = {01, 10}`, both coordinates `0` and `1` swap `A` and `B`).
-/

public section

namespace Papers.arxiv_2603_05452

open Finset Cslib SimpleGraph

/-- Flip the `i`-th bit of `x : BitString n`, written `x^{(i)}` in the paper. -/
def flipBit {n : ℕ} (x : BitString n) (i : Fin n) : BitString n :=
  Function.update x i (!x i)

/-- Reading `flipBit x i` at coordinate `i` negates `x i`. -/
@[simp]
theorem flipBit_self {n : ℕ} (x : BitString n) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- Reading `flipBit x i` at coordinate `j ≠ i` leaves `x j` unchanged. -/
theorem flipBit_ne {n : ℕ} (x : BitString n) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- Flipping coordinate `i` twice recovers `x`. -/
@[simp]
theorem flipBit_flipBit_self {n : ℕ} (x : BitString n) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [flipBit_ne, h]

/-- Flipping distinct coordinates commutes. -/
theorem flipBit_comm {n : ℕ} (x : BitString n) (i k : Fin n) :
    flipBit (flipBit x i) k = flipBit (flipBit x k) i := by
  ext j
  by_cases hji : j = i
  · subst hji
    by_cases hik : j = k
    · subst hik; simp
    · simp [flipBit_ne, hik]
  · by_cases hjk : j = k
    · subst hjk; simp [flipBit_ne, hji]
    · simp [flipBit_ne, hji, hjk]

/-- `flipBit x i` is adjacent to `x` in `SimpleGraph.hypercubeGraph n`. -/
theorem adj_hypercubeGraph_flipBit {n : ℕ} (x : BitString n) (i : Fin n) :
    (hypercubeGraph n).Adj x (flipBit x i) :=
  adj_hypercubeGraph_update x i (Bool.not_ne_self (x i))

/-- The Hamming distance between `x` and `flipBit x i` is `1`. -/
@[simp]
theorem hammingDist_flipBit_self {n : ℕ} (x : BitString n) (i : Fin n) :
    hammingDist x (flipBit x i) = 1 :=
  (hypercubeGraph_adj_iff_hammingDist_eq_one).mp (adj_hypercubeGraph_flipBit x i)

/-- The Hamming distance between `flipBit x i` and `x` is `1`. -/
@[simp]
theorem hammingDist_self_flipBit {n : ℕ} (x : BitString n) (i : Fin n) :
    hammingDist (flipBit x i) x = 1 := by
  rw [hammingDist_comm, hammingDist_flipBit_self]

/-- The recursive Cartesian product isomorphism `Q_{n+1} ≃g Q_n □ K_2` (`eq:cart-prod`). -/
def hypercubeGraph_succ_iso_boxProd_top (n : ℕ) :
    hypercubeGraph (n + 1) ≃g hypercubeGraph n □ (⊤ : SimpleGraph Bool) :=
  let e₁ := hypercubeGraphAddIsoBoxProd n 1
  let e₂ := hammingGraphUniqueIsoTop (Fin 1) Bool
  { toEquiv := e₁.toEquiv.trans (Equiv.prodCongr (Equiv.refl _) e₂.toEquiv)
    map_rel_iff' := by
      intro x y
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Equiv.refl_apply, boxProd_adj, RelIso.coe_fn_toEquiv]
      have h1 : (⊤ : SimpleGraph Bool).Adj (e₂ (e₁ x).2) (e₂ (e₁ y).2) ↔
          (hypercubeGraph 1).Adj (e₁ x).2 (e₁ y).2 := e₂.map_rel_iff
      have h2 : e₂ (e₁ x).2 = e₂ (e₁ y).2 ↔ (e₁ x).2 = (e₁ y).2 := e₂.injective.eq_iff
      rw [h1, h2]
      exact e₁.map_rel_iff }

/-- Hypotheses `(i)`–`(iii)` of `lem:hypercube-flip` for a partition `(A, B)` of `V(Q_n)`. -/
structure IsHypercubeFlipPartition {n : ℕ} (A B : Finset (BitString n)) : Prop where
  /-- `(i)` `A ∪ B = V(Q_n)`. -/
  union_eq_univ : A ∪ B = Finset.univ
  /-- `(i)` `A ∩ B = ∅`. -/
  disjoint : Disjoint A B
  /-- `(ii)` `|A| = 2^{n-1}`. -/
  card_left : A.card = 2 ^ (n - 1)
  /-- `(ii)` `|B| = 2^{n-1}`. -/
  card_right : B.card = 2 ^ (n - 1)
  /-- `(iii)` Path-counting symmetry (`eq:count-condition`) for all `L ∈ ℕ`, `x ∈ A`, `y ∈ B`. -/
  count_eq : ∀ (L : ℕ) (x : BitString n), x ∈ A → ∀ (y : BitString n), y ∈ B →
    (A.filter fun u ↦ (hypercubeGraph n).dist x u + (hypercubeGraph n).dist u y = L).card =
      (B.filter fun v ↦ (hypercubeGraph n).dist x v + (hypercubeGraph n).dist v y = L).card

/-- Every vertex belongs to `A` or `B`, and not both. -/
theorem IsHypercubeFlipPartition.mem_or_mem {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) (x : BitString n) : x ∈ A ∨ x ∈ B := by
  have hx : x ∈ A ∪ B := by rw [h.union_eq_univ]; exact Finset.mem_univ x
  exact Finset.mem_union.mp hx

/-- Membership in `B` is equivalent to non-membership in `A`. -/
theorem IsHypercubeFlipPartition.mem_right_iff_not_mem_left {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) {x : BitString n} : x ∈ B ↔ x ∉ A := by
  constructor
  · intro hxB hxA
    exact Finset.disjoint_left.mp h.disjoint hxA hxB
  · intro hxA
    exact (h.mem_or_mem x).resolve_left hxA

/-- Membership in `A` is equivalent to non-membership in `B`. -/
theorem IsHypercubeFlipPartition.mem_left_iff_not_mem_right {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) {x : BitString n} : x ∈ A ↔ x ∉ B := by
  rw [h.mem_right_iff_not_mem_left, not_not]

/-- Both parts of a balanced partition of `Q_n` are nonempty. -/
theorem IsHypercubeFlipPartition.nonempty_left {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) : A.Nonempty :=
  Finset.card_pos.mp (by rw [h.card_left]; positivity)

/-- Both parts of a balanced partition of `Q_n` are nonempty. -/
theorem IsHypercubeFlipPartition.nonempty_right {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) : B.Nonempty :=
  Finset.card_pos.mp (by rw [h.card_right]; positivity)

/-- Every vertex in `A` and every vertex in `B` are at Hamming distance at least `1`. -/
theorem IsHypercubeFlipPartition.one_le_dist {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) {x y : BitString n} (hx : x ∈ A) (hy : y ∈ B) :
    1 ≤ (hypercubeGraph n).dist x y := by
  rw [dist_hypercubeGraph]
  have hne : x ≠ y := fun heq ↦ Finset.disjoint_left.mp h.disjoint hx (heq ▸ hy)
  exact Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hne)

/-- Moving one coordinate from `x` toward `y` decreases `hammingDist` by `1`. -/
private theorem hammingDist_flipBit_of_ne {n : ℕ} {x y : BitString n} {i : Fin n}
    (hxy : x i ≠ y i) :
    hammingDist (flipBit x i) y + 1 = hammingDist x y := by
  have heq : (!(x i)) = y i := by revert hxy; cases x i <;> cases y i <;> decide
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) =
      insert i (Finset.univ.filter fun j : Fin n ↦ flipBit x i j ≠ y j) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hxy, heq]
    · simp [flipBit_ne, hj]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ flipBit x i j ≠ y j) := by
    simp [heq]
  unfold hammingDist
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]

/-- **Lemma `lem:min-dist`**: under the hypotheses of `lem:hypercube-flip`, there exist adjacent
vertices `x ∈ A` and `y ∈ B` (at distance `1`). -/
theorem exists_adjacent_of_isHypercubeFlipPartition {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) :
    ∃ x ∈ A, ∃ y ∈ B, (hypercubeGraph n).dist x y = 1 := by
  let S : Finset (BitString n × BitString n) := A ×ˢ B
  have hS : S.Nonempty := h.nonempty_left.product h.nonempty_right
  obtain ⟨⟨x, y⟩, hxyS, hmin⟩ := S.exists_min_image (fun p ↦ hammingDist p.1 p.2) hS
  have hxA : x ∈ A := (Finset.mem_product.mp hxyS).1
  have hyB : y ∈ B := (Finset.mem_product.mp hxyS).2
  have hpos : 1 ≤ hammingDist x y := by
    simpa [dist_hypercubeGraph] using h.one_le_dist hxA hyB
  refine ⟨x, hxA, y, hyB, ?_⟩
  rw [dist_hypercubeGraph]
  by_contra hne1
  have hgt1 : 1 < hammingDist x y := lt_of_le_of_ne hpos (Ne.symm hne1)
  have hdiff : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).Nonempty :=
    Finset.card_pos.mp (by unfold hammingDist at hpos; omega)
  obtain ⟨i, hi⟩ := hdiff
  have hxi : x i ≠ y i := (Finset.mem_filter.mp hi).2
  let x₁ := flipBit x i
  have hstep : hammingDist x₁ y + 1 = hammingDist x y := hammingDist_flipBit_of_ne hxi
  rcases h.mem_or_mem x₁ with hx₁A | hx₁B
  · have hle := hmin (x₁, y) (Finset.mem_product.mpr ⟨hx₁A, hyB⟩)
    dsimp only at hle
    omega
  · have hle := hmin (x, x₁) (Finset.mem_product.mpr ⟨hxA, hx₁B⟩)
    dsimp only at hle
    rw [hammingDist_flipBit_self] at hle
    omega

/-- **Lemma `lem:min-dist`** in exact `sInf` form: `min {d(x, y) : x ∈ A, y ∈ B} = 1`. -/
theorem min_hammingDist_eq_one {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) :
    sInf { d : ℕ | ∃ x ∈ A, ∃ y ∈ B, (hypercubeGraph n).dist x y = d } = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxA, y, hyB, hd⟩ := exists_adjacent_of_isHypercubeFlipPartition h
    exact Nat.sInf_le ⟨x, hxA, y, hyB, hd⟩
  · obtain ⟨x, hxA, y, hyB, hd⟩ := exists_adjacent_of_isHypercubeFlipPartition h
    exact le_csInf ⟨1, x, hxA, y, hyB, hd⟩ fun d ⟨u, huA, v, hvB, huv⟩ ↦
      huv ▸ h.one_le_dist huA hvB

/-- The four vertices `u` satisfying `d(x, u) + d(u, flipBit (flipBit x i) k) = 2` for `i ≠ k`
are precisely `{x, x^{(i)}, x^{(k)}, x^{(i,k)}}`. -/
private theorem filter_dist_add_dist_eq_two {n : ℕ} (x : BitString n) {i k : Fin n} (hik : i ≠ k) :
    Finset.univ.filter (fun u : BitString n ↦
        hammingDist x u + hammingDist u (flipBit (flipBit x i) k) = 2) =
      {x, flipBit x i, flipBit x k, flipBit (flipBit x i) k} := by
  let y := flipBit (flipBit x i) k
  have hdy : hammingDist x y = 2 := by
    have h1 : hammingDist (flipBit x i) y = 1 := hammingDist_flipBit_self (flipBit x i) k
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) = {i, k} := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [y, flipBit_ne, hik]
      · by_cases hjk : j = k
        · subst hjk; simp [y, flipBit_ne, Ne.symm hik]
        · simp [y, flipBit_ne, hji, hjk]
    unfold hammingDist
    rw [hfilt, Finset.card_pair hik]
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsum
    -- First show `u j = x j` for all `j ∉ {i, k}`
    have hout : ∀ j : Fin n, j ≠ i → j ≠ k → u j = x j := by
      intro j hji hjk
      by_contra hne
      have hyj : y j = x j := by simp [y, flipBit_ne, hji, hjk]
      have hge1 : ∀ r : Fin n, r ∈ ({i, k} : Finset (Fin n)) →
          (if x r ≠ u r then 1 else 0) + (if u r ≠ y r then 1 else 0) ≥ 1 := by
        intro r hr
        have hxr : x r ≠ y r := by
          rcases Finset.mem_insert.mp hr with rfl | hrk
          · simp [y, flipBit_ne, hik]
          · rw [Finset.mem_singleton.mp hrk]; simp [y, flipBit_ne, Ne.symm hik]
        by_cases h1 : x r = u r
        · have h2 : u r ≠ y r := h1 ▸ hxr
          simp [h1, h2]
        · simp [h1]
      have hj_contrib : (if x j ≠ u j then 1 else 0) + (if u j ≠ y j then 1 else 0) = 2 := by
        have h1 : x j ≠ u j := Ne.symm hne
        have h2 : u j ≠ y j := by rw [hyj]; exact hne
        simp [h1, h2]
      have hexpand : hammingDist x u + hammingDist u y =
          ∑ r : Fin n, ((if x r ≠ u r then 1 else 0) + (if u r ≠ y r then 1 else 0)) := by
        unfold hammingDist
        simp only [Finset.card_filter, Finset.sum_add_distrib]
      have hsub : ({i, k, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      let f : Fin n → ℕ := fun r ↦ (if x r ≠ u r then 1 else 0) + (if u r ≠ y r then 1 else 0)
      have hle_sum : ∑ r ∈ ({i, k, j} : Finset (Fin n)), f r ≤ ∑ r : Fin n, f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      have hcard3 : ∑ r ∈ ({i, k, j} : Finset (Fin n)), f r ≥ 4 := by
        have hjnot : j ∉ ({i, k} : Finset (Fin n)) := by simp [hji, hjk]
        have hins : ({i, k, j} : Finset (Fin n)) = insert j {i, k} := by
          ext r; simp [or_comm, or_left_comm]
        rw [hins, Finset.sum_insert hjnot, Finset.sum_pair hik]
        have hi1 := hge1 i (by simp)
        have hk1 := hge1 k (by simp)
        dsimp only [f] at hi1 hk1 ⊢
        omega
      change hammingDist x u + hammingDist u y = ∑ r : Fin n, f r at hexpand
      change hammingDist x u + hammingDist u y = 2 at hsum
      omega
    -- Now case split on `u i` and `u k`
    by_cases hui : u i = x i
    · by_cases huk : u k = x k
      · left; ext j
        by_cases hji : j = i
        · subst hji; exact hui
        · by_cases hjk : j = k
          · subst hjk; exact huk
          · exact hout j hji hjk
      · right; right; left; ext j
        by_cases hji : j = i
        · subst hji; simp [flipBit_ne, hik, hui]
        · by_cases hjk : j = k
          · subst hjk
            cases hx : x j <;> cases hu : u j <;> simp_all
          · simp [flipBit_ne, hjk, hout j hji hjk]
    · by_cases huk : u k = x k
      · right; left; ext j
        by_cases hji : j = i
        · subst hji
          cases hx : x j <;> cases hu : u j <;> simp_all
        · by_cases hjk : j = k
          · subst hjk; simp [flipBit_ne, Ne.symm hik, huk]
          · simp [flipBit_ne, hji, hout j hji hjk]
      · right; right; right; ext j
        by_cases hji : j = i
        · subst hji
          simp only [flipBit_ne _ hik, flipBit_self]
          cases hx : x j <;> cases hu : u j <;> simp_all
        · by_cases hjk : j = k
          · subst hjk
            simp only [flipBit_self, flipBit_ne _ (Ne.symm hik)]
            cases hx : x j <;> cases hu : u j <;> simp_all
          · simp [flipBit_ne, hji, hjk, hout j hji hjk]
  · rintro (rfl | rfl | rfl | rfl)
    · rw [hammingDist_self, zero_add]; exact hdy
    · rw [hammingDist_flipBit_self, hammingDist_flipBit_self]
    · rw [hammingDist_flipBit_self, flipBit_comm x i k, hammingDist_flipBit_self]
    · rw [hammingDist_self, add_zero]; exact hdy

/-- Propagation property (`main.tex:1138-1167`): if `x ∈ A` and `x^{(i)} ∈ B`, then for every
coordinate `k ≠ i`, the pair `(x^{(k)}, x^{(i,k)})` is also split between `A` and `B`. -/
private theorem split_pair_step {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) {x : BitString n} {i k : Fin n} (hik : i ≠ k)
    (hxA : x ∈ A) (hxiB : flipBit x i ∈ B) :
    (flipBit x k ∈ A ↔ flipBit (flipBit x i) k ∈ B) := by
  let y := flipBit (flipBit x i) k
  -- Helper: count A-members and B-members among `{x, x^{(i)}, x^{(k)}, x^{(i,k)}}`
  have hpair_card : ∀ (p q : BitString n) (hpA : p ∈ A) (hqB : q ∈ B),
      (Finset.univ.filter fun u : BitString n ↦ hammingDist p u + hammingDist u q = 2) =
        {x, flipBit x i, flipBit x k, y} →
      (A.filter fun u ↦ u ∈ ({x, flipBit x i, flipBit x k, y} : Finset (BitString n))).card =
        (B.filter fun u ↦ u ∈ ({x, flipBit x i, flipBit x k, y} : Finset (BitString n))).card := by
    intro p q hpA hqB hS
    have hcnt := h.count_eq 2 p hpA q hqB
    simp only [dist_hypercubeGraph] at hcnt
    have hA_eq : (A.filter fun u ↦ hammingDist p u + hammingDist u q = 2) =
        A.filter (fun u ↦ u ∈ ({x, flipBit x i, flipBit x k, y} : Finset (BitString n))) := by
      ext u
      simp only [Finset.mem_filter, ← hS, Finset.mem_univ, true_and]
    have hB_eq : (B.filter fun u ↦ hammingDist p u + hammingDist u q = 2) =
        B.filter (fun u ↦ u ∈ ({x, flipBit x i, flipBit x k, y} : Finset (BitString n))) := by
      ext u
      simp only [Finset.mem_filter, ← hS, Finset.mem_univ, true_and]
    rw [hA_eq, hB_eq] at hcnt
    exact hcnt
  -- Distinctness of the 4 vertices in the 4-cycle
  have h12 : x ≠ flipBit x i := fun heq ↦ by
    have := congrFun heq i; simp at this
  have h13 : x ≠ flipBit x k := fun heq ↦ by
    have := congrFun heq k; simp at this
  have h14 : x ≠ y := fun heq ↦ by
    have := congrFun heq k
    simp [y, flipBit_ne _ (Ne.symm hik)] at this
  have h23 : flipBit x i ≠ flipBit x k := fun heq ↦ by
    have := congrFun heq i; simp [flipBit_ne, hik] at this
  have h24 : flipBit x i ≠ y := fun heq ↦ by
    have := congrFun heq k; simp [y] at this
  have h34 : flipBit x k ≠ y := fun heq ↦ by
    have := congrFun heq i; simp [y, flipBit_ne, hik] at this
  -- Filter membership on a 4-element set equals sum of indicators
  have hcount_four : ∀ (S : Finset (BitString n)),
      (S.filter fun u ↦ u ∈ ({x, flipBit x i, flipBit x k, y} : Finset (BitString n))).card =
        (if x ∈ S then 1 else 0) + (if flipBit x i ∈ S then 1 else 0) +
          (if flipBit x k ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
    intro S
    have h1 : (S.filter fun u ↦ u ∈ ({x, flipBit x i, flipBit x k, y} : Finset (BitString n))) =
        ({x, flipBit x i, flipBit x k, y} : Finset (BitString n)).filter (fun u ↦ u ∈ S) := by
      ext u; simp [and_comm]
    rw [h1, Finset.card_filter,
      Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    ring
  have hxnotB : x ∉ B := h.mem_left_iff_not_mem_right.mp hxA
  have hxinotA : flipBit x i ∉ A := h.mem_right_iff_not_mem_left.mp hxiB
  rcases h.mem_or_mem y with hyA | hyB
  · -- Case 2: y ∈ A; show flipBit x k ∉ A (hence ∈ B)
    have hynotB : y ∉ B := h.mem_left_iff_not_mem_right.mp hyA
    have hxk_notA : flipBit x k ∉ A := by
      intro hxkA
      have hS : (Finset.univ.filter fun u : BitString n ↦
          hammingDist (flipBit x k) u + hammingDist u (flipBit x i) = 2) =
          {x, flipBit x i, flipBit x k, y} := by
        have hstep : flipBit (flipBit (flipBit x k) k) i = flipBit x i := by simp
        have hraw := filter_dist_add_dist_eq_two (flipBit x k) (Ne.symm hik)
        rw [hstep] at hraw
        rw [hraw]
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton, flipBit_flipBit_self, y,
          flipBit_comm x i k]
        tauto
      have hcnt := hpair_card (flipBit x k) (flipBit x i) hxkA hxiB hS
      rw [hcount_four A, hcount_four B] at hcnt
      have hxk_notB : flipBit x k ∉ B := h.mem_left_iff_not_mem_right.mp hxkA
      simp [hxA, hxinotA, hxkA, hyA, hxnotB, hxiB, hxk_notB, hynotB] at hcnt
    exact ⟨fun hxkA ↦ (hxk_notA hxkA).elim, fun hyB' ↦ (hynotB hyB').elim⟩
  · -- Case 1: y ∈ B; show flipBit x k ∈ A
    have hynotA : y ∉ A := h.mem_right_iff_not_mem_left.mp hyB
    have hS : (Finset.univ.filter fun u : BitString n ↦
        hammingDist x u + hammingDist u y = 2) = {x, flipBit x i, flipBit x k, y} :=
      filter_dist_add_dist_eq_two x hik
    have hcnt := hpair_card x y hxA hyB hS
    rw [hcount_four A, hcount_four B] at hcnt
    have hxkA : flipBit x k ∈ A := by
      by_contra hxk_notA
      have hxkB : flipBit x k ∈ B := h.mem_right_iff_not_mem_left.mpr hxk_notA
      simp [hxA, hxinotA, hxk_notA, hynotA, hxnotB, hxiB, hxkB, hyB] at hcnt
    exact ⟨fun _ ↦ hyB, fun _ ↦ hxkA⟩

/-- **Lemma `lem:hypercube-flip` (repaired)**: under hypotheses `(i)`–`(iii)` of
`lem:hypercube-flip`, there exists a coordinate `i : Fin n` such that flipping bit `i` exchanges
`A` and `B` (`∀ x, x ∈ A ↔ flipBit x i ∈ B`).

Note: the source paper states "there exists a unique index `i`", which fails whenever the
associated affine function depends on at least two coordinates (see
`hypercube_flip_not_unique_counterexample`). Existence suffices for all downstream results. -/
theorem exists_flipBit_iff_mem {n : ℕ} {A B : Finset (BitString n)}
    (h : IsHypercubeFlipPartition A B) :
    ∃ i : Fin n, ∀ x : BitString n, x ∈ A ↔ flipBit x i ∈ B := by
  obtain ⟨x₀, hx₀A, y₀, hy₀B, hdist⟩ := exists_adjacent_of_isHypercubeFlipPartition h
  rw [dist_hypercubeGraph] at hdist
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp
    (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hdist)
  refine ⟨i, ?_⟩
  -- Prove by induction on `d = hammingDist x₀ z` that `z ∈ A ↔ flipBit z i ∈ B`.
  have hstep_all : ∀ z : BitString n, (z ∈ A ↔ flipBit z i ∈ B) →
      ∀ k : Fin n, (flipBit z k ∈ A ↔ flipBit (flipBit z k) i ∈ B) := by
    intro z hz k
    by_cases hki : k = i
    · subst hki
      rw [flipBit_flipBit_self]
      have h1 := h.mem_right_iff_not_mem_left (x := flipBit z k)
      have h2 := h.mem_right_iff_not_mem_left (x := z)
      tauto
    · rw [flipBit_comm z k i]
      by_cases hzA : z ∈ A
      · exact split_pair_step h (Ne.symm hki) hzA (hz.mp hzA)
      · have hzB : z ∈ B := h.mem_right_iff_not_mem_left.mpr hzA
        have hziA : flipBit z i ∈ A := h.mem_left_iff_not_mem_right.mpr fun hziB ↦ hzA (hz.mpr hziB)
        have hzi_step := split_pair_step h (Ne.symm hki) hziA (by simpa using hzB)
        rw [flipBit_flipBit_self] at hzi_step
        have h1 := h.mem_right_iff_not_mem_left (x := flipBit z k)
        have h2 := h.mem_right_iff_not_mem_left (x := flipBit (flipBit z i) k)
        tauto
  have hind : ∀ d : ℕ, ∀ z : BitString n, hammingDist x₀ z = d → (z ∈ A ↔ flipBit z i ∈ B) := by
    intro d
    induction d with
    | zero =>
      intro z hd
      have hz : z = x₀ := (hammingDist_eq_zero.mp hd).symm
      subst hz
      exact ⟨fun _ ↦ hy₀B, fun _ ↦ hx₀A⟩
    | succ d ih =>
      intro z hd
      have hdiff : (Finset.univ.filter fun k : Fin n ↦ z k ≠ x₀ k).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 : hammingDist z x₀ = 0 := by unfold hammingDist; simp [hemp]
        rw [hammingDist_comm] at h0
        omega
      obtain ⟨k, hk⟩ := hdiff
      have hzk : z k ≠ x₀ k := (Finset.mem_filter.mp hk).2
      have hprev_dist : hammingDist x₀ (flipBit z k) = d := by
        have h1 := hammingDist_flipBit_of_ne hzk
        rw [hammingDist_comm z x₀, hammingDist_comm (flipBit z k) x₀] at h1
        omega
      have hprev := ih (flipBit z k) hprev_dist
      simpa only [flipBit_flipBit_self] using hstep_all (flipBit z k) hprev k
  intro z
  exact hind (hammingDist x₀ z) z rfl

/-- **Counterexample to the uniqueness claim in `lem:hypercube-flip` (`main.tex:738`)**:
On the 2-dimensional hypercube `Q_2`, the balanced parity partition
`A = {00, 11}`, `B = {01, 10}` satisfies all hypotheses `(i)`–`(iii)` of `lem:hypercube-flip`,
yet both coordinates `0 : Fin 2` and `1 : Fin 2` satisfy `∀ x, x ∈ A ↔ flipBit x i ∈ B`. -/
theorem hypercube_flip_not_unique_counterexample :
    let A : Finset (BitString 2) := Finset.univ.filter fun x ↦ x 0 = x 1
    let B : Finset (BitString 2) := Finset.univ.filter fun x ↦ x 0 ≠ x 1
    IsHypercubeFlipPartition A B ∧
      (∀ x : BitString 2, x ∈ A ↔ flipBit x 0 ∈ B) ∧
      (∀ x : BitString 2, x ∈ A ↔ flipBit x 1 ∈ B) ∧
      ¬ ∃! i : Fin 2, ∀ x : BitString 2, x ∈ A ↔ flipBit x i ∈ B := by
  dsimp only
  let A : Finset (BitString 2) := Finset.univ.filter fun x ↦ x 0 = x 1
  let B : Finset (BitString 2) := Finset.univ.filter fun x ↦ x 0 ≠ x 1
  have h0 : ∀ x : BitString 2, x ∈ A ↔ flipBit x 0 ∈ B := by
    intro x
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, flipBit_self]
    have h1 : flipBit x 0 1 = x 1 := flipBit_ne x (by decide)
    rw [h1]
    cases x 0 <;> cases x 1 <;> decide
  have h1 : ∀ x : BitString 2, x ∈ A ↔ flipBit x 1 ∈ B := by
    intro x
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, flipBit_self]
    have h0' : flipBit x 1 0 = x 0 := flipBit_ne x (by decide)
    rw [h0']
    cases x 0 <;> cases x 1 <;> decide
  have hpart : IsHypercubeFlipPartition A B := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext x; simp [A, B, em]
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      exact hxB hxA
    · decide
    · decide
    · intro L x hxA y hyB
      simp only [dist_hypercubeGraph]
      by_cases hL : L ≤ 4
      · interval_cases L <;> revert x y hxA hyB <;> decide
      · have hzeroA : (A.filter fun u ↦ hammingDist x u + hammingDist u y = L).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _
          have h1' : hammingDist x u ≤ 2 := hammingDist_le_card_fintype
          have h2' : hammingDist u y ≤ 2 := hammingDist_le_card_fintype
          omega
        have hzeroB : (B.filter fun v ↦ hammingDist x v + hammingDist v y = L).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _
          have h1' : hammingDist x v ≤ 2 := hammingDist_le_card_fintype
          have h2' : hammingDist v y ≤ 2 := hammingDist_le_card_fintype
          omega
        rw [hzeroA, hzeroB]
  refine ⟨hpart, h0, h1, ?_⟩
  rintro ⟨i, _, huniq⟩
  have h0eq : (0 : Fin 2) = i := huniq 0 h0
  have h1eq : (1 : Fin 2) = i := huniq 1 h1
  have : (0 : Fin 2) = 1 := h0eq.trans h1eq.symm
  exact absurd this (by decide)

end Papers.arxiv_2603_05452
