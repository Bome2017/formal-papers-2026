module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.GreedyPermutation
public import Mathlib.Order.WithBot

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-!
# Compressed Net-Trees and Binary Greedy Trees

Compressed net-tree carrier `NetTree` and its zero-sorting $O(|S|)$ binarization
`NetTree.toBallTree` proving space, covering, independent-set packing (Lemma 5.1 of
Chubet et al. 2023), and $2^{O(\delta)} (\log_2 \Delta + 1)$ height bounds for
`arXiv:2603.22500`.

## Main definitions

- `NetTree`: compressed net-tree on a nonempty finite subset `S` of `(P, d)` with nested
  $2^k$-packing, $(2 \cdot 2^k)$-covering, strict level decrease, and non-increasing child lists.
- `NetTree.singleton`, `NetTree.toBallTree`: base singleton tree and zero-sorting binarization.

## Main results

- `NetTree.toBallTree_nodeCount`: exact `2 * |S| - 1 = O(|S|)` space (`lem:construction`, bullet 3,
  `main.tex:300`).
- `NetTree.toBallTree_isGreedyBallTree`: covering, radius, and factor-$2$ right-child decay.
- `NetTree.toBallTree_independent_packing`: independent-set $(r/32)$-packing (Lemma 5.1 of
  Chubet et al. 2023, `main.tex:573`).
- `NetTree.toBallTree_height_le`: height bound
  $\mathrm{height}(T) \le (16^\delta + 1)(\log_2 \Delta + 4)$ (`main.tex:564`).
- `uniform_metric_caterpillar_height`: uniform-metric lower-bound witness showing binary greedy
  tree height reaches $2^\delta - 1$ even at spread $\Delta = 1$.
-/

public section

namespace Papers.arxiv_2603_22500

/-- A compressed net-tree on a nonempty finite subset `S` of a metric space `(P, d)`,
combining nested $2^k$-packing, $(2 \cdot 2^k)$-covering, strict parent level increase,
and non-increasing child lists for zero-sorting $O(|S|)$ binarization. -/
public structure NetTree {P : Type*} [MetricSpace P] (S : Finset P) where
  /-- Unique root point (with level `⊤`). -/
  root : P
  /-- Birth level of each point in `S` (`⊤` for `root`, an integer `k : ℤ` for `p ≠ root`). -/
  level : P → WithTop ℤ
  /-- Parent map (`parent root = root`). -/
  parent : P → P
  /-- Children list of each point, stored in non-increasing order of `level`. -/
  children : P → List P
  /-- `root` belongs to `S`. -/
  root_mem : root ∈ S
  /-- `root` has level `⊤`. -/
  level_root : level root = ⊤
  /-- `parent root = root`. -/
  parent_root : parent root = root
  /-- Non-root points have finite integer levels. -/
  level_ne_top : ∀ p ∈ S, p ≠ root → level p ≠ ⊤
  /-- Non-root parents lie in `S`. -/
  parent_mem : ∀ p ∈ S, p ≠ root → parent p ∈ S
  /-- **(N1)**: Every non-root point has strictly smaller level than its parent. -/
  level_lt_parent : ∀ p ∈ S, p ≠ root → level p < level (parent p)
  /-- **(N2)**: Every non-root point at level `k` lies within distance `< 4 · 2^k` of its
  parent. -/
  dist_parent_lt : ∀ p ∈ S, p ≠ root → ∀ k : ℤ, level p = (k : WithTop ℤ) →
    dist p (parent p) < 4 * (2 : ℝ) ^ k
  /-- **(N3)**: Distinct points `p, q ∈ S` of level `≥ k` are at distance `≥ 2^k`. -/
  packing : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ k : ℤ,
    (k : WithTop ℤ) ≤ level p → (k : WithTop ℤ) ≤ level q → (2 : ℝ) ^ k ≤ dist p q
  /-- **(N4)**: For every `k : ℤ` and `x ∈ S`, some point of level `≥ k` lies within
  `< 2 · 2^k` of `x`. -/
  covering : ∀ (k : ℤ), ∀ x ∈ S,
    ∃ a ∈ S, (k : WithTop ℤ) ≤ level a ∧ dist x a < 2 * (2 : ℝ) ^ k
  /-- Children lists have no duplicates. -/
  children_nodup : ∀ p ∈ S, (children p).Nodup
  /-- Children lists match the `parent` relation on `S \ {root}`. -/
  mem_children_iff : ∀ p ∈ S, ∀ c : P,
    c ∈ children p ↔ c ∈ S ∧ c ≠ root ∧ parent c = p
  /-- Children of every `p ∈ S` are ordered by non-increasing `level`. -/
  children_sorted : ∀ p ∈ S, (children p).Pairwise (fun c₁ c₂ ↦ level c₂ ≤ level c₁)

namespace NetTree

/-- Singleton compressed net-tree on `{p}`. -/
public noncomputable def singleton {P : Type*} [MetricSpace P] (p : P) : NetTree ({p} : Finset P) :=
  { root := p
    level := fun _ ↦ ⊤
    parent := fun _ ↦ p
    children := fun _ ↦ []
    root_mem := Finset.mem_singleton_self p
    level_root := rfl
    parent_root := rfl
    level_ne_top := fun _ hx hne ↦ absurd (Finset.mem_singleton.1 hx) hne
    parent_mem := fun _ hx hne ↦ absurd (Finset.mem_singleton.1 hx) hne
    level_lt_parent := fun _ hx hne ↦ absurd (Finset.mem_singleton.1 hx) hne
    dist_parent_lt := fun _ hx hne ↦ absurd (Finset.mem_singleton.1 hx) hne
    packing := fun a ha b hb hab ↦ by
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    covering := fun k x hx ↦ by
      rw [Finset.mem_singleton] at hx
      refine ⟨p, Finset.mem_singleton_self p, le_top, ?_⟩
      rw [hx, dist_self]
      positivity
    children_nodup := fun _ _ ↦ List.nodup_nil
    mem_children_iff := fun _ _ c ↦ by
      simp only [List.not_mem_nil, Finset.mem_singleton, false_iff, not_and]
      intro hc hne
      exact absurd hc hne
    children_sorted := fun _ _ ↦ List.Pairwise.nil }

/-- Integer level of a non-root point `p ∈ S` in `T`. -/
public noncomputable def intLevel {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) : ℤ :=
  WithTop.untopD 0 (T.level p)

/-- For any non-root `p ∈ S`, `(T.intLevel p : WithTop ℤ) = T.level p`. -/
public theorem coe_intLevel {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {p : P} (hp : p ∈ S) (hne : p ≠ T.root) :
    (T.intLevel p : WithTop ℤ) = T.level p := by
  unfold intLevel
  cases h : T.level p with
  | top => exact absurd h (T.level_ne_top p hp hne)
  | coe k => rfl

/-- Cardinality of points in `S` strictly below `p`'s level. -/
private noncomputable def lowerCount {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) : ℕ := by
  classical
  exact (S.filter (fun x ↦ T.level x < T.level p)).card

private lemma lowerCount_lt_of_mem_children {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {p c : P} (hp : p ∈ S) (hc : c ∈ T.children p) :
    T.lowerCount c < T.lowerCount p := by
  classical
  have hmem := (T.mem_children_iff p hp c).1 hc
  have hlt : T.level c < T.level p := by
    have := T.level_lt_parent c hmem.1 hmem.2.1
    rwa [hmem.2.2] at this
  unfold lowerCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c, Finset.mem_filter.2 ⟨hmem.1, hlt⟩, by simp⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hlt⟩

private lemma children_length_le_card {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {p : P} (hp : p ∈ S) :
    (T.children p).length ≤ S.card := by
  classical
  have hsub : (T.children p).toFinset ⊆ S := by
    intro c hc
    rw [List.mem_toFinset] at hc
    exact ((T.mem_children_iff p hp c).1 hc).1
  calc (T.children p).length
      = (T.children p).toFinset.card := (List.toFinset_card_of_nodup (T.children_nodup p hp)).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Zero-sorting recursive binarization of a `NetTree S` starting from `p ∈ S` and a suffix
`rem` of `T.children p`. -/
public noncomputable def toBallTreeAux {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p) : BallTree P :=
  match rem with
  | [] => .leaf p
  | c :: cs =>
    have hc_ch : c ∈ T.children p := hrem c (List.mem_cons_self ..)
    have hc_S : c ∈ S := ((T.mem_children_iff p hp c).1 hc_ch).1
    let left := T.toBallTreeAux p hp cs (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx))
    let right := T.toBallTreeAux c hc_S (T.children c) (fun _ h ↦ h)
    let k := T.intLevel c
    .node p (32 * (2 : ℝ) ^ k) k left right
termination_by T.lowerCount p * (S.card + 1) + rem.length
decreasing_by
  · simp only [List.length_cons]
    omega
  · have hlt : T.lowerCount c < T.lowerCount p := T.lowerCount_lt_of_mem_children hp hc_ch
    have hlen : (T.children c).length ≤ S.card := T.children_length_le_card hc_S
    have hmul : (T.lowerCount c + 1) * (S.card + 1) ≤ T.lowerCount p * (S.card + 1) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Zero-sorting binarization of `T : NetTree S` into a `BallTree P` (`O(|S|)` time & space). -/
public noncomputable def toBallTree {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) : BallTree P :=
  T.toBallTreeAux T.root T.root_mem (T.children T.root) (fun _ h ↦ h)

/-- Helper equation when `rem = []` (avoids dependent-rewrite issues). -/
public theorem toBallTreeAux_eq_leaf_of_nil {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p) (hnil : rem = []) :
    T.toBallTreeAux p hp rem hrem = .leaf p :=
  by subst hnil; exact show T.toBallTreeAux p hp [] _ = .leaf p from by unfold toBallTreeAux; rfl

/-- Helper equation when `rem = c :: cs`. -/
public theorem toBallTreeAux_eq_node_of_cons {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p) {c : P} {cs : List P} (hcons : rem = c :: cs) :
    T.toBallTreeAux p hp rem hrem =
      .node p (32 * (2 : ℝ) ^ (T.intLevel c)) (T.intLevel c)
        (T.toBallTreeAux p hp cs (fun x hx ↦ hrem x (hcons ▸ List.mem_cons_of_mem _ hx)))
        (T.toBallTreeAux c ((T.mem_children_iff p hp c).1
          (hrem c (hcons ▸ List.mem_cons_self ..))).1 (T.children c) (fun _ h ↦ h)) := by
  subst hcons
  exact show T.toBallTreeAux p hp (c :: cs) _ = _ from by rw [toBallTreeAux]

/-- Root center of `toBallTreeAux` is always `p`. -/
public theorem toBallTreeAux_pt {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p) :
    (T.toBallTreeAux p hp rem hrem).pt = p := by
  cases rem with
  | nil => rw [T.toBallTreeAux_eq_leaf_of_nil p hp [] hrem rfl, BallTree.pt_leaf]
  | cons c cs =>
    rw [T.toBallTreeAux_eq_node_of_cons p hp (c :: cs) hrem rfl, BallTree.pt_node]

/-- Radius of `toBallTreeAux` on a nonempty child suffix is `32 * 2^(intLevel c)`. -/
public theorem toBallTreeAux_rad_cons {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (c : P) (cs : List P)
    (hrem : ∀ x ∈ c :: cs, x ∈ T.children p) :
    (T.toBallTreeAux p hp (c :: cs) hrem).rad = 32 * (2 : ℝ) ^ (T.intLevel c) := by
  rw [T.toBallTreeAux_eq_node_of_cons p hp (c :: cs) hrem rfl, BallTree.rad_node]

/-- Ancestor relation in `T`: `IsAncestor T a x` holds if iterating `T.parent` reaches `a`. -/
public def IsAncestor {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (a x : P) : Prop :=
  ∃ n : ℕ, (T.parent^[n]) x = a

/-- Ancestor relation is transitive. -/
public theorem IsAncestor.trans {P : Type*} [MetricSpace P] {S : Finset P}
    {T : NetTree S} {a b c : P} (hab : T.IsAncestor a b) (hbc : T.IsAncestor b c) :
    T.IsAncestor a c := by
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, rfl⟩ := hbc
  exact ⟨m + n, by rw [Function.iterate_add_apply]⟩

/-- Every point is an ancestor of itself. -/
public theorem isAncestor_refl {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (x : P) : T.IsAncestor x x := ⟨0, rfl⟩

/-- Parent is an ancestor of its child. -/
public theorem isAncestor_parent {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (x : P) : T.IsAncestor (T.parent x) x := ⟨1, rfl⟩

/-- Iterating `T.parent` starting from `T.root` stays at `T.root`. -/
private lemma iterate_parent_root {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (n : ℕ) : (T.parent^[n]) T.root = T.root := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, T.parent_root, ih]

/-- Every `x ∈ S` has `T.root` as an ancestor. -/
public theorem isAncestor_root {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {x : P} (hx : x ∈ S) : T.IsAncestor T.root x := by
  classical
  let upperCount (y : P) : ℕ := (S.filter (fun z ↦ T.level y < T.level z)).card
  suffices ∀ (m : ℕ) (y : P), y ∈ S → upperCount y ≤ m → T.IsAncestor T.root y from
    this (upperCount x) x hx le_rfl
  intro m
  induction m with
  | zero =>
    intro y hy hm
    by_cases hyr : y = T.root
    · exact ⟨0, hyr⟩
    · exfalso
      have hp_mem := T.parent_mem y hy hyr
      have hlt := T.level_lt_parent y hy hyr
      have hpos : 0 < upperCount y :=
        Finset.card_pos.2 ⟨T.parent y, Finset.mem_filter.2 ⟨hp_mem, hlt⟩⟩
      omega
  | succ m ih =>
    intro y hy hm
    by_cases hyr : y = T.root
    · exact ⟨0, hyr⟩
    · have hp_mem := T.parent_mem y hy hyr
      have hlt := T.level_lt_parent y hy hyr
      have huc : upperCount (T.parent y) < upperCount y := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨T.parent y, Finset.mem_filter.2 ⟨hp_mem, hlt⟩, by simp⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hlt.trans hz.2⟩
      obtain ⟨n, hn⟩ := ih (T.parent y) hp_mem (by omega)
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hn

/-- Along any ancestor chain inside `S`, levels are non-decreasing (`level x ≤ level a`),
and strictly increasing if `x ≠ a`. -/
public theorem level_le_of_isAncestor {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {a x : P} (hx : x ∈ S) (hanc : T.IsAncestor a x) :
    T.level x ≤ T.level a ∧ (x ≠ a → T.level x < T.level a) := by
  obtain ⟨n, hn⟩ := hanc
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply] at hn
    subst hn
    exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    by_cases hxr : x = T.root
    · subst hxr
      rw [T.parent_root] at hn
      exact ih hx hn
    · have hp_mem := T.parent_mem x hx hxr
      have hstep := T.level_lt_parent x hx hxr
      have ⟨hle, _⟩ := ih hp_mem hn
      exact ⟨hstep.le.trans hle, fun _ ↦ lt_of_lt_of_le hstep hle⟩

/-- If `a ∈ S` is a proper ancestor of `x ∈ S`, then some child `d ∈ T.children a` is an
ancestor of `x`. -/
private lemma exists_child_isAncestor {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {a x : P} (ha : a ∈ S) (hx : x ∈ S) (hne : x ≠ a)
    (hanc : T.IsAncestor a x) :
    ∃ d ∈ T.children a, T.IsAncestor d x := by
  obtain ⟨n, hn⟩ := hanc
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply] at hn
    exact absurd hn hne
  | succ n ih =>
    by_cases hxp : T.parent x = a
    · have hx_ne_r : x ≠ T.root := by
        intro hr
        rw [hr, T.parent_root] at hxp
        exact hne (hr.trans hxp)
      exact ⟨x, (T.mem_children_iff a ha x).2 ⟨hx, hx_ne_r, hxp⟩, T.isAncestor_refl x⟩
    · rw [Function.iterate_succ_apply] at hn
      have hx_ne_r : x ≠ T.root := by
        intro hr
        rw [hr, T.parent_root, T.iterate_parent_root] at hn
        exact hne (hr.trans hn)
      have hpmem := T.parent_mem x hx hx_ne_r
      obtain ⟨d, hd, hanc'⟩ := ih hpmem hxp hn
      exact ⟨d, hd, hanc'.trans (T.isAncestor_parent x)⟩

/-- Two distinct children of the same parent have disjoint ancestor cones in `S`. -/
private lemma disjoint_ancestors_of_ne_children {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {p c₁ c₂ x : P} (hp : p ∈ S)
    (hc₁ : c₁ ∈ T.children p) (hc₂ : c₂ ∈ T.children p) (hne : c₁ ≠ c₂)
    (h1 : T.IsAncestor c₁ x) (h2 : T.IsAncestor c₂ x) : False := by
  have hm₁ := (T.mem_children_iff p hp c₁).1 hc₁
  have hm₂ := (T.mem_children_iff p hp c₂).1 hc₂
  obtain ⟨n₁, hn₁⟩ := h1
  obtain ⟨n₂, hn₂⟩ := h2
  have haux : ∀ {a b : P}, a ∈ S → a ≠ T.root → T.parent a = p →
      b ∈ S → b ≠ T.root → T.parent b = p → a ≠ b →
      ∀ (m k : ℕ), (T.parent^[m]) x = a → (T.parent^[k]) x = b → m ≤ k → False := by
    intro a b ha ha_ne hpa hb hb_ne hpb hab m k hm hk hmk
    have hk' : (T.parent^[k - m]) a = b := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hmk]
      exact hk
    cases hsub : k - m with
    | zero =>
      rw [hsub, Function.iterate_zero_apply] at hk'
      exact hab hk'
    | succ d =>
      rw [hsub, Function.iterate_succ_apply, hpa] at hk'
      have hgt : T.level p ≤ T.level b := (T.level_le_of_isAncestor hp ⟨d, hk'⟩).1
      have hlt : T.level b < T.level p := by
        have := T.level_lt_parent b hb hb_ne
        rwa [hpb] at this
      exact not_lt.2 hgt hlt
  rcases le_total n₁ n₂ with hle | hle
  · exact haux hm₁.1 hm₁.2.1 hm₁.2.2 hm₂.1 hm₂.2.1 hm₂.2.2 hne n₁ n₂ hn₁ hn₂ hle
  · exact haux hm₂.1 hm₂.2.1 hm₂.2.2 hm₁.1 hm₁.2.1 hm₁.2.2 hne.symm n₂ n₁ hn₂ hn₁ hle

/-- Termination-measure decrease when descending from `p` to a child `c ∈ T.children p`. -/
private lemma toBallTreeAux_measure_lt_child {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {p c : P} (hp : p ∈ S) (hc_ch : c ∈ T.children p) (cs : List P) :
    T.lowerCount c * (S.card + 1) + (T.children c).length <
      T.lowerCount p * (S.card + 1) + (c :: cs).length := by
  have hc_S : c ∈ S := ((T.mem_children_iff p hp c).1 hc_ch).1
  have hlt : T.lowerCount c < T.lowerCount p := T.lowerCount_lt_of_mem_children hp hc_ch
  have hlen : (T.children c).length ≤ S.card := T.children_length_le_card hc_S
  have hmul : (T.lowerCount c + 1) * (S.card + 1) ≤ T.lowerCount p * (S.card + 1) :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Membership in `(T.toBallTreeAux p hp rem hrem).ptList` characterizes `p` together with all
descendants in `S` via children in `rem`. -/
public theorem mem_ptList_toBallTreeAux_iff {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p) (x : P) :
    x ∈ (T.toBallTreeAux p hp rem hrem).ptList ↔
      x = p ∨ ∃ c ∈ rem, x ∈ S ∧ T.IsAncestor c x := by
  match rem with
  | [] =>
    rw [T.toBallTreeAux_eq_leaf_of_nil p hp [] hrem rfl]
    simp
  | c :: cs =>
    have hc_ch : c ∈ T.children p := hrem c (List.mem_cons_self ..)
    have hc_mem := (T.mem_children_iff p hp c).1 hc_ch
    have hc_S : c ∈ S := hc_mem.1
    rw [T.toBallTreeAux_eq_node_of_cons p hp (c :: cs) hrem rfl]
    simp only [BallTree.ptList_node, List.mem_append]
    rw [mem_ptList_toBallTreeAux_iff T p hp cs (fun y hy ↦ hrem y (List.mem_cons_of_mem _ hy)) x]
    rw [mem_ptList_toBallTreeAux_iff T c hc_S (T.children c) (fun _ h ↦ h) x]
    constructor
    · rintro ((hxp | ⟨c', hc', hxS, hanc⟩) | (hxc | ⟨c', hc', hxS, hanc⟩))
      · exact Or.inl hxp
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hxS, hanc⟩
      · exact Or.inr ⟨c, List.mem_cons_self .., hxc ▸ hc_S, hxc ▸ T.isAncestor_refl c⟩
      · have hc'_mem := (T.mem_children_iff c hc_S c').1 hc'
        have hc_anc : T.IsAncestor c c' := by
          rw [← hc'_mem.2.2]; exact T.isAncestor_parent c'
        exact Or.inr ⟨c, List.mem_cons_self .., hxS, hc_anc.trans hanc⟩
    · rintro (hxp | ⟨c', hc', hxS, hanc⟩)
      · exact Or.inl (Or.inl hxp)
      · rw [List.mem_cons] at hc'
        rcases hc' with hcc' | hcs
        · rw [hcc'] at hanc
          rcases eq_or_ne x c with hxc | hne
          · exact Or.inr (Or.inl hxc)
          · obtain ⟨d, hd, hanc'⟩ := T.exists_child_isAncestor hc_S hxS hne hanc
            exact Or.inr (Or.inr ⟨d, hd, hxS, hanc'⟩)
        · exact Or.inl (Or.inr ⟨c', hcs, hxS, hanc⟩)
termination_by T.lowerCount p * (S.card + 1) + rem.length
decreasing_by
  · simp only [List.length_cons]; omega
  · exact T.toBallTreeAux_measure_lt_child hp hc_ch cs

/-- Every `x ∈ S` appears in `T.toBallTree.ptList`, and conversely. -/
public theorem mem_ptList_toBallTree_iff {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (x : P) : x ∈ T.toBallTree.ptList ↔ x ∈ S := by
  unfold toBallTree
  rw [T.mem_ptList_toBallTreeAux_iff T.root T.root_mem (T.children T.root) (fun _ h ↦ h)]
  constructor
  · rintro (rfl | ⟨_, _, hxS, _⟩)
    · exact T.root_mem
    · exact hxS
  · intro hxS
    by_cases hxr : x = T.root
    · exact Or.inl hxr
    · obtain ⟨c, hc, hanc⟩ := T.exists_child_isAncestor T.root_mem hxS hxr (T.isAncestor_root hxS)
      exact Or.inr ⟨c, hc, hxS, hanc⟩

/-- Unfolding equation for `T.toBallTree` in terms of `T.toBallTreeAux`. -/
public theorem toBallTree_eq_aux {P : Type*} [MetricSpace P] {S : Finset P} (T : NetTree S) :
    T.toBallTree = T.toBallTreeAux T.root T.root_mem (T.children T.root) (fun _ h ↦ h) := by rfl

/-- The center point of `T.toBallTree` is `T.root`. -/
public theorem toBallTree_pt {P : Type*} [MetricSpace P] {S : Finset P} (T : NetTree S) :
    T.toBallTree.pt = T.root := by
  rw [T.toBallTree_eq_aux]
  exact T.toBallTreeAux_pt T.root T.root_mem (T.children T.root) (fun _ h ↦ h)

/-- `toBallTreeAux` produces a duplicate-free `ptList` whenever `rem.Nodup`. -/
public theorem toBallTreeAux_nodup {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p) (hnd : rem.Nodup) :
    (T.toBallTreeAux p hp rem hrem).ptList.Nodup := by
  match rem with
  | [] =>
    rw [T.toBallTreeAux_eq_leaf_of_nil p hp [] hrem rfl, BallTree.ptList_leaf]
    exact List.nodup_singleton p
  | c :: cs =>
    have hc_ch : c ∈ T.children p := hrem c (List.mem_cons_self ..)
    have hc_mem := (T.mem_children_iff p hp c).1 hc_ch
    have hc_S : c ∈ S := hc_mem.1
    rw [List.nodup_cons] at hnd
    rw [T.toBallTreeAux_eq_node_of_cons p hp (c :: cs) hrem rfl]
    simp only [BallTree.ptList_node, List.nodup_append]
    refine ⟨toBallTreeAux_nodup T p hp cs (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx)) hnd.2,
      toBallTreeAux_nodup T c hc_S (T.children c) (fun _ h ↦ h) (T.children_nodup c hc_S), ?_⟩
    intro x hxl y hyr hxy
    subst hxy
    rw [T.mem_ptList_toBallTreeAux_iff] at hxl hyr
    have hx_anc_c : T.IsAncestor c x := by
      rcases hyr with hxc | ⟨d, hd, _, hanc⟩
      · exact hxc ▸ T.isAncestor_refl c
      · have hd_mem := (T.mem_children_iff c hc_S d).1 hd
        have hc_anc_d : T.IsAncestor c d := by
          rw [← hd_mem.2.2]; exact T.isAncestor_parent d
        exact hc_anc_d.trans hanc
    rcases hxl with hxp | ⟨c', hc', _, hanc'⟩
    · have hlt1 : T.level c < T.level p := by
        have := T.level_lt_parent c hc_S hc_mem.2.1
        rwa [hc_mem.2.2] at this
      have hle2 : T.level p ≤ T.level c := (T.level_le_of_isAncestor hp (hxp ▸ hx_anc_c)).1
      exact not_lt.2 hle2 hlt1
    · have hne : c ≠ c' := fun h ↦ hnd.1 (h ▸ hc')
      exact T.disjoint_ancestors_of_ne_children hp hc_ch
        (hrem c' (List.mem_cons_of_mem _ hc')) hne hx_anc_c hanc'
termination_by T.lowerCount p * (S.card + 1) + rem.length
decreasing_by
  · simp only [List.length_cons]; omega
  · exact T.toBallTreeAux_measure_lt_child hp hc_ch cs

/-- `T.toBallTree.ptList` has no duplicates. -/
public theorem toBallTree_nodup {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) : T.toBallTree.ptList.Nodup :=
  T.toBallTreeAux_nodup T.root T.root_mem (T.children T.root) (fun _ h ↦ h)
    (T.children_nodup T.root T.root_mem)

/-- `T.toBallTree.pts = S`. -/
public theorem toBallTree_pts {P : Type*} [MetricSpace P] [DecidableEq P] {S : Finset P}
    (T : NetTree S) : T.toBallTree.pts = S := by
  ext x
  simp [T.mem_ptList_toBallTree_iff]

/-- `T.toBallTree.leafCount = S.card`. -/
public theorem toBallTree_leafCount {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) : T.toBallTree.leafCount = S.card := by
  classical
  rw [← T.toBallTree.card_pts_eq_leafCount T.toBallTree_nodup, T.toBallTree_pts]

/-- **Lemma 2.3 (bullet 3, `lem:construction`, `main.tex:300`)**:
A greedy tree on `S` is stored in exact `2 * |S| - 1 = O(|S|)` space. -/
public theorem toBallTree_nodeCount {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) : T.toBallTree.nodeCount = 2 * S.card - 1 := by
  rw [BallTree.nodeCount_eq_two_mul_leafCount_sub_one, T.toBallTree_leafCount]

/-- Covering radius bound for every non-root subtree: if `c ∈ S \ {root}` has `T.level c = k`,
every descendant `x` of `c` satisfies `dist c x < 4 * 2^k`. -/
public theorem dist_lt_four_pow_of_isAncestor {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {c : P} (hc : c ∈ S) (hc_ne : c ≠ T.root)
    {x : P} (hx : x ∈ S) (hanc : T.IsAncestor c x) :
    dist c x < 4 * (2 : ℝ) ^ (T.intLevel c) := by
  suffices ∀ (m : ℕ) (a : P), a ∈ S → a ≠ T.root → T.lowerCount a ≤ m →
      ∀ y ∈ S, T.IsAncestor a y → dist a y < 4 * (2 : ℝ) ^ (T.intLevel a) from
    this (T.lowerCount c) c hc hc_ne le_rfl x hx hanc
  intro m
  induction m with
  | zero =>
    intro a ha ha_ne hm y hy hanc_ay
    rcases eq_or_ne y a with rfl | hne
    · rw [dist_self]; positivity
    · exfalso
      obtain ⟨d, hd, _⟩ := T.exists_child_isAncestor ha hy hne hanc_ay
      have hlt := T.lowerCount_lt_of_mem_children ha hd
      omega
  | succ m ih =>
    intro a ha ha_ne hm y hy hanc_ay
    rcases eq_or_ne y a with rfl | hne
    · rw [dist_self]; positivity
    · obtain ⟨d, hd, hanc_dy⟩ := T.exists_child_isAncestor ha hy hne hanc_ay
      have hd_mem := (T.mem_children_iff a ha d).1 hd
      have hlc : T.lowerCount d < T.lowerCount a := T.lowerCount_lt_of_mem_children ha hd
      have hdy : dist d y < 4 * (2 : ℝ) ^ (T.intLevel d) :=
        ih d hd_mem.1 hd_mem.2.1 (by omega) y hy hanc_dy
      have had : dist a d < 4 * (2 : ℝ) ^ (T.intLevel d) := by
        rw [dist_comm]
        have := T.dist_parent_lt d hd_mem.1 hd_mem.2.1 (T.intLevel d)
          (T.coe_intLevel hd_mem.1 hd_mem.2.1).symm
        rwa [hd_mem.2.2] at this
      have hlev_lt : T.intLevel d < T.intLevel a := by
        have h1 := T.level_lt_parent d hd_mem.1 hd_mem.2.1
        rw [hd_mem.2.2, ← T.coe_intLevel hd_mem.1 hd_mem.2.1, ← T.coe_intLevel ha ha_ne] at h1
        exact WithTop.coe_lt_coe.1 h1
      have hpow : (2 : ℝ) ^ (T.intLevel d + 1) ≤ (2 : ℝ) ^ (T.intLevel a) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2eq : 4 * (2 : ℝ) ^ (T.intLevel d) + 4 * (2 : ℝ) ^ (T.intLevel d) =
          4 * (2 : ℝ) ^ (T.intLevel d + 1) := by
        rw [zpow_add_one₀ (by norm_num)]; ring
      calc dist a y ≤ dist a d + dist d y := dist_triangle a d y
        _ < 4 * (2 : ℝ) ^ (T.intLevel d) + 4 * (2 : ℝ) ^ (T.intLevel d) := add_lt_add had hdy
        _ = 4 * (2 : ℝ) ^ (T.intLevel d + 1) := h2eq
        _ ≤ 4 * (2 : ℝ) ^ (T.intLevel a) := by linarith

/-- Every subtree of `T.toBallTreeAux` is itself of the form `T.toBallTreeAux q hq rem' hrem'`
with `rem'` sorted non-increasing by `T.level`. -/
public theorem subtrees_toBallTreeAux_spec {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (p : P) (hp : p ∈ S) (rem : List P)
    (hrem : ∀ c ∈ rem, c ∈ T.children p)
    (hsort : rem.Pairwise (fun c₁ c₂ ↦ T.level c₂ ≤ T.level c₁))
    {u : BallTree P} (hu : u ∈ (T.toBallTreeAux p hp rem hrem).subtrees) :
    ∃ (q : P) (hq : q ∈ S) (rem' : List P) (hrem' : ∀ c ∈ rem', c ∈ T.children q),
      rem'.Pairwise (fun c₁ c₂ ↦ T.level c₂ ≤ T.level c₁) ∧
      u = T.toBallTreeAux q hq rem' hrem' := by
  match rem with
  | [] =>
    have heq := T.toBallTreeAux_eq_leaf_of_nil p hp [] hrem rfl
    rw [heq] at hu
    simp only [BallTree.subtrees_leaf, List.mem_singleton] at hu
    exact ⟨p, hp, [], hrem, hsort, hu.trans heq.symm⟩
  | c :: cs =>
    have hc_ch : c ∈ T.children p := hrem c (List.mem_cons_self ..)
    have hc_S : c ∈ S := ((T.mem_children_iff p hp c).1 hc_ch).1
    have hcons_eq := T.toBallTreeAux_eq_node_of_cons p hp (c :: cs) hrem rfl
    rw [hcons_eq] at hu
    simp only [BallTree.subtrees_node, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hl | hr
    · exact ⟨p, hp, c :: cs, hrem, hsort, hcons_eq.symm⟩
    · exact subtrees_toBallTreeAux_spec T p hp cs
        (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx)) (List.Pairwise.of_cons hsort) hl
    · exact subtrees_toBallTreeAux_spec T c hc_S (T.children c) (fun _ h ↦ h)
        (T.children_sorted c hc_S) hr
termination_by T.lowerCount p * (S.card + 1) + rem.length
decreasing_by
  · simp only [List.length_cons]; omega
  · exact T.toBallTreeAux_measure_lt_child hp hc_ch cs

/-- `T.toBallTree` satisfies all greedy ball-tree covering, radius, and child-decay invariants. -/
public theorem toBallTree_isGreedyBallTree {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) : T.toBallTree.IsGreedyBallTree := by
  rw [BallTree.isGreedyBallTree_iff]
  refine ⟨T.toBallTree_nodup, ?_⟩
  intro u hu
  obtain ⟨q, hq, rem, hrem, hsort, rfl⟩ :=
    T.subtrees_toBallTreeAux_spec T.root T.root_mem (T.children T.root)
      (fun _ h ↦ h) (T.children_sorted T.root T.root_mem) hu
  cases rem with
  | nil =>
    rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] hrem rfl]
    refine ⟨by simp, by simp, ?_, trivial⟩
    intro x hx
    simp only [BallTree.ptList_leaf, List.mem_singleton] at hx
    rw [hx, BallTree.pt_leaf, BallTree.rad_leaf, dist_self]
  | cons c cs =>
    have hc_ch : c ∈ T.children q := hrem c (List.mem_cons_self ..)
    have hc_mem := (T.mem_children_iff q hq c).1 hc_ch
    have hc_S : c ∈ S := hc_mem.1
    have hdist_8 : ∀ x ∈ (T.toBallTreeAux q hq (c :: cs) hrem).ptList,
        dist q x < 8 * (2 : ℝ) ^ (T.intLevel c) := by
      intro x hx
      rw [T.mem_ptList_toBallTreeAux_iff] at hx
      rcases hx with rfl | ⟨c', hc', hxS, hanc⟩
      · rw [dist_self]; positivity
      · have hc'_ch : c' ∈ T.children q := hrem c' hc'
        have hc'_mem := (T.mem_children_iff q hq c').1 hc'_ch
        have hlev_le : T.intLevel c' ≤ T.intLevel c := by
          rw [List.mem_cons] at hc'
          rcases hc' with rfl | hcs
          · exact le_rfl
          · have h1 := (List.pairwise_cons.1 hsort).1 c' hcs
            rw [← T.coe_intLevel hc'_mem.1 hc'_mem.2.1, ← T.coe_intLevel hc_S hc_mem.2.1] at h1
            exact WithTop.coe_le_coe.1 h1
        have hqc' : dist q c' < 4 * (2 : ℝ) ^ (T.intLevel c') := by
          rw [dist_comm]
          have := T.dist_parent_lt c' hc'_mem.1 hc'_mem.2.1 (T.intLevel c')
            (T.coe_intLevel hc'_mem.1 hc'_mem.2.1).symm
          rwa [hc'_mem.2.2] at this
        have hc'x : dist c' x < 4 * (2 : ℝ) ^ (T.intLevel c') :=
          T.dist_lt_four_pow_of_isAncestor hc'_mem.1 hc'_mem.2.1 hxS hanc
        have hpow : (2 : ℝ) ^ (T.intLevel c') ≤ (2 : ℝ) ^ (T.intLevel c) :=
          zpow_le_zpow_right₀ (by norm_num) hlev_le
        calc dist q x ≤ dist q c' + dist c' x := dist_triangle q c' x
          _ < 4 * (2 : ℝ) ^ (T.intLevel c') + 4 * (2 : ℝ) ^ (T.intLevel c') :=
            add_lt_add hqc' hc'x
          _ = 8 * (2 : ℝ) ^ (T.intLevel c') := by ring
          _ ≤ 8 * (2 : ℝ) ^ (T.intLevel c) := by linarith
    have hpt_mem : q ∈ (T.toBallTreeAux q hq (c :: cs) hrem).ptList := by
      rw [T.mem_ptList_toBallTreeAux_iff]; exact Or.inl rfl
    have hcons_eq := T.toBallTreeAux_eq_node_of_cons q hq (c :: cs) hrem rfl
    rw [hcons_eq] at hpt_mem hdist_8 ⊢
    refine ⟨by simpa using hpt_mem, by rw [BallTree.rad_node]; positivity, ?_, rfl, ?_, ?_, ?_, ?_,
      hdist_8⟩
    · intro x hx
      rw [BallTree.pt_node, BallTree.rad_node]
      have h8 := hdist_8 x hx
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (T.intLevel c) := by positivity
      linarith
    · exact T.toBallTreeAux_pt q hq cs _
    · cases cs with
      | nil =>
        rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] _ rfl, BallTree.rad_leaf]
        positivity
      | cons c₂ cs₂ =>
        rw [T.toBallTreeAux_rad_cons]
        have h1 := (List.pairwise_cons.1 hsort).1 c₂ (List.mem_cons_self ..)
        have hc₂_ch := hrem c₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hc₂_mem := (T.mem_children_iff q hq c₂).1 hc₂_ch
        rw [← T.coe_intLevel hc₂_mem.1 hc₂_mem.2.1, ← T.coe_intLevel hc_S hc_mem.2.1] at h1
        have hle : T.intLevel c₂ ≤ T.intLevel c := WithTop.coe_le_coe.1 h1
        have hpow : (2 : ℝ) ^ (T.intLevel c₂) ≤ (2 : ℝ) ^ (T.intLevel c) :=
          zpow_le_zpow_right₀ (by norm_num) hle
        linarith
    · by_cases hnil : T.children c = []
      · rw [T.toBallTreeAux_eq_leaf_of_nil c hc_S (T.children c) _ hnil, BallTree.rad_leaf]
        positivity
      · obtain ⟨c', cs', hchc⟩ := List.exists_cons_of_ne_nil hnil
        rw [T.toBallTreeAux_eq_node_of_cons c hc_S (T.children c) _ hchc, BallTree.rad_node]
        have hc'_ch : c' ∈ T.children c := by rw [hchc]; exact List.mem_cons_self ..
        have hc'_mem := (T.mem_children_iff c hc_S c').1 hc'_ch
        have hlt := T.level_lt_parent c' hc'_mem.1 hc'_mem.2.1
        rw [hc'_mem.2.2, ← T.coe_intLevel hc'_mem.1 hc'_mem.2.1,
          ← T.coe_intLevel hc_S hc_mem.2.1] at hlt
        have hle : T.intLevel c' + 1 ≤ T.intLevel c := WithTop.coe_lt_coe.1 hlt
        have hpow : (2 : ℝ) ^ (T.intLevel c' + 1) ≤ (2 : ℝ) ^ (T.intLevel c) :=
          zpow_le_zpow_right₀ (by norm_num) hle
        rw [zpow_add_one₀ (by norm_num)] at hpow
        linarith
    · rw [T.toBallTreeAux_pt, dist_comm]
      have := T.dist_parent_lt c hc_S hc_mem.2.1 (T.intLevel c)
        (T.coe_intLevel hc_S hc_mem.2.1).symm
      rwa [hc_mem.2.2] at this

/-- **Independent-set packing lemma (Lemma 5.1 of Chubet et al. 2023, cited at `main.tex:573`)**:
If `X` is a set of pairwise-disjoint subtrees of `T.toBallTree` such that every `u ∈ X` is a
child of an internal node `pu ∈ T.toBallTree.subtrees` with `r ≤ pu.rad`, then the centers of
`X` are `(r / 32)`-packed. -/
public theorem toBallTree_independent_packing {P : Type*} [MetricSpace P] [DecidableEq P]
    {S : Finset P} (T : NetTree S) {X : Finset (BallTree P)} {r : ℝ}
    (hX_sub : ∀ u ∈ X, u ∈ T.toBallTree.subtrees)
    (hX_disj : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → Disjoint u.pts v.pts)
    (hX_par : ∀ u ∈ X, ∃ pu ∈ T.toBallTree.subtrees,
      (∃ s l rt, pu = BallTree.node pu.pt pu.rad s l rt ∧ (u = l ∨ u = rt)) ∧ r ≤ pu.rad) :
    (∀ u ∈ X, ∀ v ∈ X, u ≠ v → u.pt ≠ v.pt) ∧
    IsRPacked (r / 32) (X.image BallTree.pt) := by
  have hgreedy := (BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree)
  have hpt_inj : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u.pt ≠ v.pt := by
    intro u hu v hv huv hpt
    have hdisj := hX_disj u hu v hv huv
    have h1 : u.pt ∈ u.pts := by
      rw [BallTree.mem_pts]
      exact (hgreedy.2 u (hX_sub u hu)).1
    have h2 : u.pt ∈ v.pts := by
      rw [hpt, BallTree.mem_pts]
      exact (hgreedy.2 v (hX_sub v hv)).1
    exact Finset.disjoint_left.1 hdisj h1 h2
  refine ⟨hpt_inj, ?_⟩
  have hlvl_ge : ∀ u ∈ X, u.pt ∈ S ∧
      ∀ k : ℤ, T.level u.pt = (k : WithTop ℤ) → r / 32 ≤ (2 : ℝ) ^ k := by
    intro u hu
    obtain ⟨pu, hpu_sub, ⟨s, l, rt, hpu_eq, hchild⟩, hrad_ge⟩ := hX_par u hu
    obtain ⟨q, hq, rem, hrem, _, hpu_aux⟩ :=
      T.subtrees_toBallTreeAux_spec T.root T.root_mem (T.children T.root)
        (fun _ h ↦ h) (T.children_sorted T.root T.root_mem) hpu_sub
    cases rem with
    | nil =>
      rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] hrem rfl] at hpu_aux
      rw [hpu_aux] at hpu_eq
      exact absurd hpu_eq (by simp)
    | cons c cs =>
      have hc_ch : c ∈ T.children q := hrem c (List.mem_cons_self ..)
      have hc_mem := (T.mem_children_iff q hq c).1 hc_ch
      have hc_S : c ∈ S := hc_mem.1
      rw [T.toBallTreeAux_eq_node_of_cons q hq (c :: cs) hrem rfl] at hpu_aux
      have hpu_rad : pu.rad = 32 * (2 : ℝ) ^ (T.intLevel c) := by
        rw [hpu_aux, BallTree.rad_node]
      have hpu_eq' : BallTree.node q (32 * (2 : ℝ) ^ (T.intLevel c)) (T.intLevel c)
          (T.toBallTreeAux q hq cs (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx)))
          (T.toBallTreeAux c hc_S (T.children c) (fun _ h ↦ h)) =
          BallTree.node pu.pt pu.rad s l rt := hpu_aux.symm.trans hpu_eq
      have hlr := BallTree.node.inj hpu_eq'
      rcases hchild with rfl | rfl
      · have hu_pt : u.pt = q := by
          rw [← hlr.2.2.2.1]; exact T.toBallTreeAux_pt q hq cs _
        refine ⟨hu_pt ▸ hq, ?_⟩
        intro k hk
        rw [hu_pt] at hk
        have hlt := T.level_lt_parent c hc_S hc_mem.2.1
        rw [hc_mem.2.2, hk, ← T.coe_intLevel hc_S hc_mem.2.1] at hlt
        have hle : T.intLevel c ≤ k := (WithTop.coe_lt_coe.1 hlt).le
        have hpow : (2 : ℝ) ^ (T.intLevel c) ≤ (2 : ℝ) ^ k :=
          zpow_le_zpow_right₀ (by norm_num) hle
        linarith
      · have hu_pt : u.pt = c := by
          rw [← hlr.2.2.2.2]; exact T.toBallTreeAux_pt c hc_S (T.children c) _
        refine ⟨hu_pt ▸ hc_S, ?_⟩
        intro k hk
        rw [hu_pt, ← T.coe_intLevel hc_S hc_mem.2.1] at hk
        have heq : T.intLevel c = k := WithTop.coe_inj.1 hk
        rw [← heq]
        linarith
  rw [isRPacked_iff]
  intro a ha b hb hab
  rw [Finset.mem_image] at ha hb
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  have ⟨huS, hulev⟩ := hlvl_ge u hu
  have ⟨hvS, hvlev⟩ := hlvl_ge v hv
  cases hlu : T.level u.pt with
  | top =>
    cases hlv : T.level v.pt with
    | top =>
      have hur : u.pt = T.root := by
        by_contra hne; exact T.level_ne_top u.pt huS hne hlu
      have hvr : v.pt = T.root := by
        by_contra hne; exact T.level_ne_top v.pt hvS hne hlv
      exact absurd (hur.trans hvr.symm) hab
    | coe kv =>
      have h1 := hvlev kv hlv
      have h2 := T.packing u.pt huS v.pt hvS hab kv (hlu ▸ le_top) (hlv ▸ le_rfl)
      linarith
  | coe ku =>
    cases hlv : T.level v.pt with
    | top =>
      have h1 := hulev ku hlu
      have h2 := T.packing u.pt huS v.pt hvS hab ku (hlu ▸ le_rfl) (hlv ▸ le_top)
      linarith
    | coe kv =>
      have h1 := hulev ku hlu
      have h2 := hvlev kv hlv
      have hpack := T.packing u.pt huS v.pt hvS hab (min ku kv)
        (by rw [hlu]; exact WithTop.coe_le_coe.2 (min_le_left ku kv))
        (by rw [hlv]; exact WithTop.coe_le_coe.2 (min_le_right ku kv))
      rcases le_total ku kv with hle | hle
      · rw [min_eq_left hle] at hpack; linarith
      · rw [min_eq_right hle] at hpack; linarith

/-- Helper inductive height bound on `toBallTreeAux`. -/
private lemma toBallTreeAux_height_le_budget {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) (kMin : ℤ) (M : ℕ) (hM1 : 1 ≤ M)
    (hmin_lvl : ∀ c ∈ S, c ≠ T.root → kMin ≤ T.intLevel c)
    (hsame_le : ∀ q ∈ S, ∀ k : ℤ,
      ((T.children q).filter (fun x ↦ T.intLevel x == k)).length ≤ M - 1) :
    ∀ (q : P) (hq : q ∈ S) (rem : List P)
      (hrem : ∀ c ∈ rem, c ∈ T.children q)
      (_hnd : rem.Nodup)
      (_hsort : rem.Pairwise (fun c₁ c₂ ↦ T.level c₂ ≤ T.level c₁))
      (c : P) (cs : List P), rem = c :: cs →
      (T.toBallTreeAux q hq rem hrem).height ≤
        M * (T.intLevel c - kMin).toNat +
          (rem.filter (fun x ↦ T.intLevel x == T.intLevel c)).length := by
  suffices ∀ (n : ℕ) (q : P) (hq : q ∈ S) (rem : List P)
      (hrem : ∀ c ∈ rem, c ∈ T.children q),
      T.lowerCount q * (S.card + 1) + rem.length ≤ n →
      rem.Nodup →
      rem.Pairwise (fun c₁ c₂ ↦ T.level c₂ ≤ T.level c₁) →
      ∀ c cs, rem = c :: cs →
      (T.toBallTreeAux q hq rem hrem).height ≤
        M * (T.intLevel c - kMin).toNat +
          (rem.filter (fun x ↦ T.intLevel x == T.intLevel c)).length from
    fun q hq rem hrem hnd hsort c cs hcons ↦
      this (T.lowerCount q * (S.card + 1) + rem.length) q hq rem hrem le_rfl hnd hsort c cs hcons
  intro n
  induction n with
  | zero =>
    intro q hq rem hrem hle _ _ c cs hcons
    rw [hcons] at hle
    simp only [List.length_cons] at hle
    omega
  | succ n ih =>
    intro q hq rem hrem hle hnd hsort c cs hcons
    have hc_ch : c ∈ T.children q := hrem c (hcons ▸ List.mem_cons_self ..)
    have hc_mem := (T.mem_children_iff q hq c).1 hc_ch
    have hc_S : c ∈ S := hc_mem.1
    have hc_ge : kMin ≤ T.intLevel c := hmin_lvl c hc_S hc_mem.2.1
    rw [T.toBallTreeAux_eq_node_of_cons q hq rem hrem hcons]
    simp only [BallTree.height_node]
    have hfilt_cons : (rem.filter (fun x ↦ T.intLevel x == T.intLevel c)).length =
        1 + (cs.filter (fun x ↦ T.intLevel x == T.intLevel c)).length := by
      rw [hcons]; simp; omega
    have hright_bound :
        1 + (T.toBallTreeAux c hc_S (T.children c) (fun _ h ↦ h)).height ≤
          M * (T.intLevel c - kMin).toNat +
            (rem.filter (fun x ↦ T.intLevel x == T.intLevel c)).length := by
      by_cases hnil : T.children c = []
      · rw [T.toBallTreeAux_eq_leaf_of_nil c hc_S (T.children c) _ hnil, BallTree.height_leaf]
        omega
      · obtain ⟨c', cs', hchc⟩ := List.exists_cons_of_ne_nil hnil
        have hlt_lc : T.lowerCount c < T.lowerCount q := T.lowerCount_lt_of_mem_children hq hc_ch
        have hlen_c : (T.children c).length ≤ S.card := T.children_length_le_card hc_S
        have hmul_lc : (T.lowerCount c + 1) * (S.card + 1) ≤ T.lowerCount q * (S.card + 1) :=
          Nat.mul_le_mul_right _ hlt_lc
        rw [Nat.add_mul, Nat.one_mul] at hmul_lc
        have hih := ih c hc_S (T.children c) (fun _ h ↦ h) (by omega)
          (T.children_nodup c hc_S) (T.children_sorted c hc_S) c' cs' hchc
        have hc'_ch : c' ∈ T.children c := by rw [hchc]; exact List.mem_cons_self ..
        have hc'_mem := (T.mem_children_iff c hc_S c').1 hc'_ch
        have hc'_ge : kMin ≤ T.intLevel c' := hmin_lvl c' hc'_mem.1 hc'_mem.2.1
        have hlt_int : T.intLevel c' < T.intLevel c := by
          have h1 := T.level_lt_parent c' hc'_mem.1 hc'_mem.2.1
          rw [hc'_mem.2.2, ← T.coe_intLevel hc'_mem.1 hc'_mem.2.1,
            ← T.coe_intLevel hc_S hc_mem.2.1] at h1
          exact WithTop.coe_lt_coe.1 h1
        have hfl_le : ((T.children c).filter (fun x ↦ T.intLevel x == T.intLevel c')).length ≤
            M - 1 := hsame_le c hc_S (T.intLevel c')
        have htoNat : (T.intLevel c' - kMin).toNat + 1 ≤ (T.intLevel c - kMin).toNat := by omega
        have hmul : M * ((T.intLevel c' - kMin).toNat + 1) ≤ M * (T.intLevel c - kMin).toNat :=
          Nat.mul_le_mul_left M htoNat
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    have hleft_bound :
        1 + (T.toBallTreeAux q hq cs
          (fun x hx ↦ hrem x (hcons ▸ List.mem_cons_of_mem _ hx))).height ≤
          M * (T.intLevel c - kMin).toNat +
            (rem.filter (fun x ↦ T.intLevel x == T.intLevel c)).length := by
      cases cs with
      | nil =>
        rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] _ rfl, BallTree.height_leaf]
        omega
      | cons c₂ cs₂ =>
        have hnd_cs : (c₂ :: cs₂).Nodup := (List.nodup_cons.1 (hcons ▸ hnd)).2
        have hsort_cs : (c₂ :: cs₂).Pairwise (fun c₁ c₂ ↦ T.level c₂ ≤ T.level c₁) :=
          List.Pairwise.of_cons (hcons ▸ hsort)
        have hle_cs : T.lowerCount q * (S.card + 1) + (c₂ :: cs₂).length ≤ n := by
          rw [hcons] at hle; simp only [List.length_cons] at hle ⊢; omega
        have hih := ih q hq (c₂ :: cs₂)
          (fun x hx ↦ hrem x (hcons ▸ List.mem_cons_of_mem _ hx)) hle_cs
          hnd_cs hsort_cs c₂ cs₂ rfl
        have hc₂_ch : c₂ ∈ T.children q :=
          hrem c₂ (hcons ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hc₂_mem := (T.mem_children_iff q hq c₂).1 hc₂_ch
        have hc₂_ge : kMin ≤ T.intLevel c₂ := hmin_lvl c₂ hc₂_mem.1 hc₂_mem.2.1
        have hle_int : T.intLevel c₂ ≤ T.intLevel c := by
          have h1 := (List.pairwise_cons.1 (hcons ▸ hsort)).1 c₂ (List.mem_cons_self ..)
          rw [← T.coe_intLevel hc₂_mem.1 hc₂_mem.2.1, ← T.coe_intLevel hc_S hc_mem.2.1] at h1
          exact WithTop.coe_le_coe.1 h1
        rcases eq_or_lt_of_le hle_int with heq | hlt_int
        · rw [heq] at hih
          omega
        · classical
          have hsub_filt :
              ((c₂ :: cs₂).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).length ≤ M - 1 := by
            have hsub : ((c₂ :: cs₂).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).toFinset ⊆
                ((T.children q).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).toFinset := by
              intro x hx
              rw [List.mem_toFinset, List.mem_filter] at hx ⊢
              exact ⟨hrem x (hcons ▸ List.mem_cons_of_mem _ hx.1), hx.2⟩
            have hnd1 := hnd_cs.filter (fun x ↦ T.intLevel x == T.intLevel c₂)
            have hnd2 := (T.children_nodup q hq).filter (fun x ↦ T.intLevel x == T.intLevel c₂)
            calc ((c₂ :: cs₂).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).length
                = ((c₂ :: cs₂).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).toFinset.card :=
                  (List.toFinset_card_of_nodup hnd1).symm
              _ ≤ ((T.children q).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).toFinset.card :=
                  Finset.card_le_card hsub
              _ = ((T.children q).filter (fun x ↦ T.intLevel x == T.intLevel c₂)).length :=
                  List.toFinset_card_of_nodup hnd2
              _ ≤ M - 1 := hsame_le q hq (T.intLevel c₂)
          have htoNat : (T.intLevel c₂ - kMin).toNat + 1 ≤ (T.intLevel c - kMin).toNat := by omega
          have hmul : M * ((T.intLevel c₂ - kMin).toNat + 1) ≤ M * (T.intLevel c - kMin).toNat :=
            Nat.mul_le_mul_left M htoNat
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
    omega

/-- **Height bound of a binary greedy tree (`main.tex:564`)**:
On any nontrivial finite ambient metric space `(P, d)` with doubling dimension `δ` and spread `Δ`,
every net-tree on any subset `S ⊆ P` has binary height at most
`(16 ^ δ + 1) * (log₂ Δ + 4) = 2^{O(δ)} (log₂ Δ + 1)`. -/
public theorem toBallTree_height_le {P : Type*} [MetricSpace P] [Fintype P] [Nontrivial P]
    {S : Finset P} (T : NetTree S) :
    (T.toBallTree.height : ℝ) ≤
      ((16 : ℝ) ^ doublingDim P + 1) * (Real.logb 2 (metricSpread P) + 4) := by
  classical
  let kMin : ℤ := Int.floor (Real.logb 2 (minPairwiseDist P)) - 1
  let kMax : ℤ := Int.ceil (Real.logb 2 (metricDiam P))
  let M : ℕ := Nat.floor ((16 : ℝ) ^ doublingDim P) + 1
  have hmin_pos : 0 < minPairwiseDist P := minPairwiseDist_pos P
  have hdiam_pos : 0 < metricDiam P := lt_of_lt_of_le hmin_pos (minPairwiseDist_le_metricDiam P)
  have hlevel_bounds : ∀ c ∈ S, c ≠ T.root → kMin ≤ T.intLevel c ∧ T.intLevel c ≤ kMax := by
    intro c hc hc_ne
    have hp_mem := T.parent_mem c hc hc_ne
    have hcp_ne : c ≠ T.parent c := by
      intro hEq
      have hlt := T.level_lt_parent c hc hc_ne
      rw [← hEq] at hlt
      exact lt_irrefl _ hlt
    constructor
    · have h1 : minPairwiseDist P ≤ dist c (T.parent c) := minPairwiseDist_le_dist hcp_ne
      have h2 : dist c (T.parent c) < 4 * (2 : ℝ) ^ (T.intLevel c) :=
        T.dist_parent_lt c hc hc_ne (T.intLevel c) (T.coe_intLevel hc hc_ne).symm
      have h3 : minPairwiseDist P < (2 : ℝ) ^ (T.intLevel c + 2) := by
        rw [zpow_add₀ (by norm_num)]; norm_num; linarith
      have hlog : Real.logb 2 (minPairwiseDist P) < ((T.intLevel c + 2 : ℤ) : ℝ) := by
        have hlt_log := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hmin_pos h3
        rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at hlt_log
        exact hlt_log
      have hfl : Int.floor (Real.logb 2 (minPairwiseDist P)) < T.intLevel c + 2 :=
        Int.floor_lt.2 hlog
      dsimp [kMin]
      omega
    · have h1 : (2 : ℝ) ^ (T.intLevel c) ≤ dist c (T.parent c) :=
        T.packing c hc (T.parent c) hp_mem hcp_ne (T.intLevel c)
          (by rw [T.coe_intLevel hc hc_ne])
          (by rw [T.coe_intLevel hc hc_ne]; exact (T.level_lt_parent c hc hc_ne).le)
      have h2 : dist c (T.parent c) ≤ metricDiam P := dist_le_metricDiam c (T.parent c)
      have hlog : ((T.intLevel c : ℤ) : ℝ) ≤ Real.logb 2 (metricDiam P) := by
        have hle_log := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
          (h1.trans h2)
        rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at hle_log
        exact hle_log
      have hle_ceil : ((T.intLevel c : ℤ) : ℝ) ≤ (kMax : ℝ) :=
        hlog.trans (Int.le_ceil _)
      exact_mod_cast hle_ceil
  have hsame_le : ∀ q ∈ S, ∀ k : ℤ,
      ((T.children q).filter (fun x ↦ T.intLevel x == k)).length ≤ M - 1 := by
    intro q hq k
    let L := (T.children q).filter (fun x ↦ T.intLevel x == k)
    have hL_nd : L.Nodup := (T.children_nodup q hq).filter _
    let Z : Finset P := L.toFinset
    have hZ_card : L.length = Z.card := (List.toFinset_card_of_nodup hL_nd).symm
    have hZ_pack : IsRPacked ((2 : ℝ) ^ k) Z := by
      rw [isRPacked_iff]
      intro a ha b hb hab
      rw [List.mem_toFinset, List.mem_filter] at ha hb
      have ha_mem := (T.mem_children_iff q hq a).1 ha.1
      have hb_mem := (T.mem_children_iff q hq b).1 hb.1
      have hka : T.intLevel a = k := beq_iff_eq.1 ha.2
      have hkb : T.intLevel b = k := beq_iff_eq.1 hb.2
      exact T.packing a ha_mem.1 b hb_mem.1 hab k
        (by rw [← hka, T.coe_intLevel ha_mem.1 ha_mem.2.1])
        (by rw [← hkb, T.coe_intLevel hb_mem.1 hb_mem.2.1])
    have hZ_ball : (Z : Set P) ⊆ Metric.closedBall q (4 * (2 : ℝ) ^ k) := by
      intro a ha
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha
      have ha_mem := (T.mem_children_iff q hq a).1 ha.1
      have hka : T.intLevel a = k := beq_iff_eq.1 ha.2
      rw [Metric.mem_closedBall]
      have hlt := T.dist_parent_lt a ha_mem.1 ha_mem.2.1 k
        (by rw [← hka, T.coe_intLevel ha_mem.1 ha_mem.2.1])
      rw [ha_mem.2.2] at hlt
      exact hlt.le
    have hr_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpack_bound := standard_packing_lemma hr_pos (by linarith) hZ_pack hZ_ball
    have hratio : 4 * (4 * (2 : ℝ) ^ k) / (2 : ℝ) ^ k = 16 := by
      field_simp [hr_pos.ne']; ring
    rw [hratio] at hpack_bound
    have hnat : Z.card ≤ Nat.floor ((16 : ℝ) ^ doublingDim P) := Nat.le_floor hpack_bound
    rw [hZ_card]
    dsimp [M]
    omega
  have hspread_ge : (1 : ℝ) ≤ metricSpread P := one_le_metricSpread P
  have hlog_spread_nonneg : 0 ≤ Real.logb 2 (metricSpread P) :=
    Real.logb_nonneg (by norm_num) hspread_ge
  cases hchr : T.children T.root with
  | nil =>
    have h0 : T.toBallTree.height = 0 := by
      unfold toBallTree
      rw [T.toBallTreeAux_eq_leaf_of_nil T.root T.root_mem (T.children T.root) _ hchr,
        BallTree.height_leaf]
    rw [h0, Nat.cast_zero]
    positivity
  | cons c cs =>
    have hht := T.toBallTreeAux_height_le_budget kMin M (Nat.succ_le_succ (Nat.zero_le _))
      (fun x hx hne ↦ (hlevel_bounds x hx hne).1) hsame_le
      T.root T.root_mem (T.children T.root) (fun _ h ↦ h)
      (T.children_nodup T.root T.root_mem) (T.children_sorted T.root T.root_mem) c cs hchr
    have hc_ch : c ∈ T.children T.root := by rw [hchr]; exact List.mem_cons_self ..
    have hc_mem := (T.mem_children_iff T.root T.root_mem c).1 hc_ch
    have hcb := hlevel_bounds c hc_mem.1 hc_mem.2.1
    have hfl_le : ((T.children T.root).filter (fun x ↦ T.intLevel x == T.intLevel c)).length ≤
        M := by
      have := hsame_le T.root T.root_mem (T.intLevel c)
      omega
    have hht_nat : T.toBallTree.height ≤ M * ((kMax - kMin).toNat + 1) := by
      have h1 : (T.intLevel c - kMin).toNat ≤ (kMax - kMin).toNat := by omega
      have h2 := Nat.mul_le_mul_left M h1
      rw [Nat.mul_add, Nat.mul_one]
      unfold toBallTree
      omega
    have hM_real : (M : ℝ) ≤ (16 : ℝ) ^ doublingDim P + 1 := by
      dsimp [M]
      push_cast
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ doublingDim P)]
    have hspan_real : (((kMax - kMin).toNat + 1 : ℕ) : ℝ) ≤ Real.logb 2 (metricSpread P) + 4 := by
      have hnonneg : (0 : ℤ) ≤ kMax - kMin := by omega
      have hcast : ((kMax - kMin).toNat : ℝ) = ((kMax - kMin : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      have hceil : (kMax : ℝ) < Real.logb 2 (metricDiam P) + 1 := Int.ceil_lt_add_one _
      have hfloor : Real.logb 2 (minPairwiseDist P) - 1 <
          (Int.floor (Real.logb 2 (minPairwiseDist P)) : ℝ) := Int.sub_one_lt_floor _
      have hkMin_cast : (kMin : ℝ) = (Int.floor (Real.logb 2 (minPairwiseDist P)) : ℝ) - 1 := by
        dsimp [kMin]; push_cast; ring
      have hlog_div : Real.logb 2 (metricSpread P) =
          Real.logb 2 (metricDiam P) - Real.logb 2 (minPairwiseDist P) := by
        rw [metricSpread_eq]
        exact Real.logb_div hdiam_pos.ne' hmin_pos.ne'
      push_cast
      rw [hcast, Int.cast_sub, hkMin_cast, hlog_div]
      linarith
    calc (T.toBallTree.height : ℝ)
        ≤ (M : ℝ) * (((kMax - kMin).toNat + 1 : ℕ) : ℝ) := by exact_mod_cast hht_nat
      _ ≤ ((16 : ℝ) ^ doublingDim P + 1) * (Real.logb 2 (metricSpread P) + 4) :=
        mul_le_mul hM_real hspan_real (by positivity) (by positivity)

end NetTree

/-- **Witness documenting Theorem 3.1's `2^{O(δ)}` factor (`main.tex:164, 191, 346`)**:
On the uniform metric on `Fin (2 ^ k)` (`k ≥ 1`), the spread is `Δ = 1`, the doubling dimension
is `δ = k`, and the canonical net-tree (all non-root points attached to root `0` at level `0`)
binarizes to a caterpillar of exact height `2 ^ k - 1 = 2 ^ δ - 1`. -/
public theorem uniform_metric_caterpillar_height (k : ℕ) (hk : 1 ≤ k) :
    let d := uniformMetric (2 ^ k)
    have : Nontrivial (Fin (2 ^ k)) := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact Fintype.one_lt_card_iff_nontrivial.1 (by simp; omega)
    @metricSpread (Fin (2 ^ k)) d _ _ = 1 ∧
    @doublingDim (Fin (2 ^ k)) d = (k : ℝ) ∧
    ∃ T : @NetTree (Fin (2 ^ k)) d Finset.univ, T.toBallTree.height = 2 ^ k - 1 := by
  let d := uniformMetric (2 ^ k)
  let _ : MetricSpace (Fin (2 ^ k)) := d
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have : Nontrivial (Fin (2 ^ k)) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by simp; omega)
  have hdiam : @metricDiam (Fin (2 ^ k)) d _ _ = 1 := by
    apply le_antisymm
    · obtain ⟨x, y, hxy⟩ := @exists_dist_eq_metricDiam (Fin (2 ^ k)) d _ _
      rw [← hxy, dist_uniformMetric]
      split_ifs <;> norm_num
    · obtain ⟨x, y, hne⟩ := exists_pair_ne (Fin (2 ^ k))
      have h1 : @dist (Fin (2 ^ k)) d.toDist x y = 1 := by
        rw [dist_uniformMetric]; simp [hne]
      rw [← h1]
      exact @dist_le_metricDiam (Fin (2 ^ k)) d _ _ x y
  have hmin : @minPairwiseDist (Fin (2 ^ k)) d _ _ = 1 := by
    obtain ⟨x, y, hne, hxy⟩ := @exists_dist_eq_minPairwiseDist (Fin (2 ^ k)) d _ _
    rw [← hxy, dist_uniformMetric]
    simp [hne]
  have hspread : @metricSpread (Fin (2 ^ k)) d _ _ = 1 := by
    rw [metricSpread_eq, hdiam, hmin, div_one]
  have hρ : @doublingConst (Fin (2 ^ k)) d = 2 ^ k := by
    apply le_antisymm
    · simpa using @doublingConst_le (Fin (2 ^ k)) d (Fintype.card (Fin (2 ^ k)))
        (@hasDoublingConst_card (Fin (2 ^ k)) d _)
    · apply @le_doublingConst (Fin (2 ^ k)) d _
      intro ρ hρ
      rw [hasDoublingConst_iff] at hρ
      obtain ⟨C, hC, hcov⟩ := hρ ⟨0, by omega⟩ 1 zero_le_one
      have hsub : (Finset.univ : Finset (Fin (2 ^ k))) ⊆ C := by
        intro j _
        have hj : j ∈ @Metric.closedBall (Fin (2 ^ k)) d.toPseudoMetricSpace ⟨0, by omega⟩ 1 := by
          rw [@Metric.mem_closedBall (Fin (2 ^ k)) d.toPseudoMetricSpace, dist_uniformMetric]
          split_ifs <;> norm_num
        obtain ⟨y, hyC, hjy⟩ := Set.mem_iUnion₂.1 (hcov hj)
        have heq : j = y := by
          by_contra hne
          have h1 : @dist (Fin (2 ^ k)) d.toDist j y = 1 := by
            rw [dist_uniformMetric]; simp [hne]
          have h2' : @dist (Fin (2 ^ k)) d.toDist j y ≤ 1 / 2 :=
            (@Metric.mem_closedBall (Fin (2 ^ k)) d.toPseudoMetricSpace _ _ _).1 hjy
          linarith
        rwa [heq]
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this.trans hC
  have hdim : @doublingDim (Fin (2 ^ k)) d = (k : ℝ) := by
    rw [doublingDim_eq, hρ, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  refine ⟨hspread, hdim, ?_⟩
  let r0 : Fin (2 ^ k) := ⟨0, by omega⟩
  let ch0 : List (Fin (2 ^ k)) := (List.finRange (2 ^ k)).filter (fun x ↦ x != r0)
  have hch0_nodup : ch0.Nodup := (List.nodup_finRange _).filter _
  have hch0_mem : ∀ c : Fin (2 ^ k), c ∈ ch0 ↔ c ≠ r0 := by
    intro c
    simp [ch0, List.mem_finRange]
  let T : @NetTree (Fin (2 ^ k)) d Finset.univ :=
    { root := r0
      level := fun x ↦ if x = r0 then ⊤ else (0 : ℤ)
      parent := fun _ ↦ r0
      children := fun x ↦ if x = r0 then ch0 else []
      root_mem := Finset.mem_univ r0
      level_root := by simp
      parent_root := rfl
      level_ne_top := fun p _ hne ↦ by simp [hne]
      parent_mem := fun _ _ _ ↦ Finset.mem_univ r0
      level_lt_parent := fun p _ hne ↦ by simp [hne]
      dist_parent_lt := fun p _ hne l hl ↦ by
        simp only [hne, ↓reduceIte, WithTop.coe_inj] at hl
        subst hl
        rw [dist_uniformMetric]
        simp [hne]
      packing := fun p _ q _ hpq l hlp hlq ↦ by
        rw [dist_uniformMetric]
        simp only [hpq, ↓reduceIte]
        have hl0 : l ≤ 0 := by
          by_cases hpr : p = r0
          · have hqr : q ≠ r0 := fun h ↦ hpq (hpr.trans h.symm)
            simp only [hqr, ↓reduceIte, WithTop.coe_le_coe] at hlq
            exact hlq
          · simp only [hpr, ↓reduceIte, WithTop.coe_le_coe] at hlp
            exact hlp
        calc (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hl0
          _ = 1 := by norm_num
      covering := fun l x _ ↦ by
        by_cases hl : l ≤ 0
        · refine ⟨x, Finset.mem_univ x, ?_, ?_⟩
          · by_cases hxr : x = r0
            · simp [hxr]
            · simp [hxr, hl]
          · rw [@dist_self _ d.toPseudoMetricSpace]; positivity
        · push Not at hl
          refine ⟨r0, Finset.mem_univ r0, by simp, ?_⟩
          have hle1 : (1 : ℝ) ≤ (2 : ℝ) ^ (l - 1) := by
            calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ (l - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ l := by
            have : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
              rw [← zpow_one_add₀ (by norm_num)]; congr 1; omega
            linarith
          rw [dist_uniformMetric]
          split_ifs <;> linarith
      children_nodup := fun p _ ↦ by
        by_cases hpr : p = r0 <;> simp [hpr, hch0_nodup]
      mem_children_iff := fun p _ c ↦ by
        by_cases hpr : p = r0
        · simp [hpr, hch0_mem]
        · simp [hpr, Ne.symm hpr]
      children_sorted := fun p _ ↦ by
        by_cases hpr : p = r0
        · simp only [hpr, ↓reduceIte]
          apply List.pairwise_iff_getElem.2
          intro i j hi hj _
          have hi_ne : ch0[i] ≠ r0 := (hch0_mem _).1 (List.getElem_mem hi)
          have hj_ne : ch0[j] ≠ r0 := (hch0_mem _).1 (List.getElem_mem hj)
          simp [hi_ne, hj_ne]
        · simp [hpr] }
  refine ⟨T, ?_⟩
  have hht_rem : ∀ (rem : List (Fin (2 ^ k))) (hrem : ∀ c ∈ rem, c ∈ T.children r0),
      (T.toBallTreeAux r0 (Finset.mem_univ r0) rem hrem).height = rem.length := by
    intro rem
    induction rem with
    | nil =>
      intro hrem
      rw [T.toBallTreeAux_eq_leaf_of_nil r0 (Finset.mem_univ r0) [] hrem rfl, BallTree.height_leaf]
      rfl
    | cons c cs ih =>
      intro hrem
      have hc_ch : c ∈ T.children r0 := hrem c (List.mem_cons_self ..)
      have hc_ne : c ≠ r0 := (hch0_mem c).1 (by simpa [T] using hc_ch)
      rw [T.toBallTreeAux_eq_node_of_cons r0 (Finset.mem_univ r0) (c :: cs) hrem rfl]
      simp only [BallTree.height_node]
      have hnil : T.children c = [] := by simp [T, hc_ne]
      rw [T.toBallTreeAux_eq_leaf_of_nil c (Finset.mem_univ c) (T.children c) _ hnil,
        BallTree.height_leaf]
      rw [ih (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx))]
      simp only [List.length_cons]
      omega
  have hlen_ch0 : ch0.length = 2 ^ k - 1 := by
    have hset : ch0.toFinset = (Finset.univ : Finset (Fin (2 ^ k))).erase r0 := by
      ext x
      simp [hch0_mem, Finset.mem_erase]
    rw [← List.toFinset_card_of_nodup hch0_nodup, hset,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hEq : T.toBallTree.height = (T.children r0).length :=
    hht_rem (T.children r0) (fun _ h ↦ h)
  simpa [T, hlen_ch0] using hEq

end Papers.arxiv_2603_22500
