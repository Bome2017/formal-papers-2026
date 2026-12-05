module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2603_18347.BonsaiImperfect

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Twenty-Vertex Path Example (Section 4.2, Example & Figure `F:brainstorm`)

This module formalizes the 20-vertex path counterexample of Section 4.2 (lines 404–406,
Figure `F:brainstorm`) of Clelland and Tapp (`arXiv:2603.18347`):

- `path20 := SimpleGraph.pathGraph 20`, with `path20Pop v = 9` for `v < 10` and `11` for
  `v ≥ 10`, target `k = 20`, tolerance `ε = 1/10`, and ideal population `I = 10`.
- `path20_unique_balancedPlan`: the singleton partition is the unique valid 20-district plan.
- `path20_e2_unique_mostBalanced`: cutting edge `e₂ = s(10, 11)` with `(10, 10)` gives left
  population `101` and right population `99`, and is the unique "most balanced" valid triple under
  both `φ = 1` and `φ(n) = n`.
- `path20_e2_unpartitionable`: neither the 9-vertex right piece nor the 11-vertex left piece can
  be partitioned into 10 valid districts.
- `path20_e1_valid_and_partitionable`: cutting edge `e₁ = s(9, 10)` with `(10, 10)` gives left
  population `90` and right population `110`, is invalid under `φ = 1`, is valid under `φ(n) = n`,
  and both resulting 10-vertex halves admit valid 10-district partitions.

## Main definitions

* `Papers.arxiv_2603_18347.path20`, `Papers.arxiv_2603_18347.path20Pop`
* `Papers.arxiv_2603_18347.path20Left`, `Papers.arxiv_2603_18347.path20Right`
* `Papers.arxiv_2603_18347.path20SingletonPlan`, `Papers.arxiv_2603_18347.path20Edge`

## Main results

* `Papers.arxiv_2603_18347.path20_idealPop`
* `Papers.arxiv_2603_18347.path20_unique_balancedPlan`
* `Papers.arxiv_2603_18347.path20_e2_unique_mostBalanced`
* `Papers.arxiv_2603_18347.path20_e2_unpartitionable`
* `Papers.arxiv_2603_18347.path20_e1_valid_and_partitionable`
-/

public section

namespace Papers.arxiv_2603_18347

section Path20Example

/-- The 20-vertex path graph of Section 4.2 (Example, lines 404–406). -/
abbrev path20 : SimpleGraph (Fin 20) := SimpleGraph.pathGraph 20

/-- Vertex populations on `path20`: the first 10 vertices have population `9`, and the last 10
vertices have population `11`. -/
def path20Pop (v : Fin 20) : ℝ :=
  if v.val < 10 then 9 else 11

/-- The unique spanning tree of `path20` lifted to `(Finset.univ : Finset (Fin 20))`. -/
def path20Tree : SimpleGraph ((Finset.univ : Finset (Fin 20)) : Set (Fin 20)) :=
  liftToUniv path20

/-- Left prefix `{0, ..., m}` of `path20`. -/
def path20Left (m : ℕ) : Finset (Fin 20) :=
  Finset.univ.filter fun v : Fin 20 ↦ v.val ≤ m

/-- Right suffix `{m + 1, ..., 19}` of `path20`. -/
def path20Right (m : ℕ) : Finset (Fin 20) :=
  Finset.univ.filter fun v : Fin 20 ↦ m < v.val

/-- The singleton 20-district plan on `path20`. -/
def path20SingletonPlan : Finset (Finset (Fin 20)) :=
  Finset.univ.image fun v : Fin 20 ↦ ({v} : Finset (Fin 20))

/-- The `m`-th edge `s(m, m + 1)` of `path20Tree` for `m < 19`. -/
def path20Edge (m : ℕ) (hm : m < 19) : Sym2 ((Finset.univ : Finset (Fin 20)) : Set (Fin 20)) :=
  s(⟨⟨m, by omega⟩, Finset.mem_univ _⟩, ⟨⟨m + 1, by omega⟩, Finset.mem_univ _⟩)

private lemma regionPop_eq_sum (pop : Fin 20 → ℝ) (S : Finset (Fin 20)) :
    regionPop pop S = ∑ v ∈ S, pop v := by
  have hbi : S.biUnion (fun v ↦ ({v} : Finset (Fin 20))) = S := by ext v; simp
  have hdisj : (S : Set (Fin 20)).PairwiseDisjoint (fun v ↦ ({v} : Finset (Fin 20))) :=
    fun a _ b _ h ↦ Finset.disjoint_singleton.mpr h
  calc
    regionPop pop S = regionPop pop (S.biUnion fun v ↦ {v}) := by rw [hbi]
    _ = ∑ v ∈ S, regionPop pop {v} := regionPop_biUnion pop S _ hdisj
    _ = ∑ v ∈ S, pop v := Finset.sum_congr rfl fun v _ ↦ regionPop_singleton pop v

private lemma popDev_eq_of_pos {pop : Fin 20 → ℝ} {I : ℝ} (hI : 0 < I)
    (H : Finset (Fin 20)) (m : ℕ) :
    popDev pop I H m = |regionPop pop H - (m : ℝ) * I| / I :=
  le_antisymm ((popDev_le_iff hI H m _).mpr (by rw [div_mul_cancel₀ _ hI.ne']))
    ((div_le_iff₀ hI).mpr ((popDev_le_iff hI H m _).mp le_rfl))

private lemma path20Tree_adj_iff {a b : ((Finset.univ : Finset (Fin 20)) : Set (Fin 20))} :
    path20Tree.Adj a b ↔ path20.Adj a.1 b.1 := by
  rw [path20Tree, liftToUniv_eq_induce]
  rfl

/-- Every vertex of `path20` has strictly positive population (`≥ 9`). -/
theorem path20Pop_pos (v : Fin 20) : 0 < path20Pop v := by
  unfold path20Pop; split_ifs <;> norm_num

private lemma card_filter_lt (n : ℕ) (hn : n ≤ 20) :
    (Finset.univ.filter fun v : Fin 20 ↦ v.val < n).card = n := by
  have hbij : (Finset.univ.filter fun v : Fin 20 ↦ v.val < n).card = (Finset.range n).card := by
    refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro i hi
      have hilt : i < n := Finset.mem_range.mp hi
      exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `path20Left m` is `m + 1` for `m < 20`. -/
theorem card_path20Left {m : ℕ} (hm : m < 20) : (path20Left m).card = m + 1 := by
  have hEq : path20Left m = Finset.univ.filter fun v : Fin 20 ↦ v.val < m + 1 := by
    ext v; simp [path20Left]
  rw [hEq, card_filter_lt (m + 1) (by omega)]

/-- Cardinality of `path20Right m` is `19 - m` for `m < 20`. -/
theorem card_path20Right {m : ℕ} (hm : m < 20) : (path20Right m).card = 19 - m := by
  have hdisj : Disjoint (path20Left m) (path20Right m) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : path20Left m ∪ path20Right m = Finset.univ := by
    ext v; simp only [Finset.mem_union, path20Left, path20Right, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_path20Left hm] at hcard
  omega

/-- Population of `path20Left m` for `m < 20`. -/
theorem regionPop_path20Left {m : ℕ} (hm : m < 20) :
    regionPop path20Pop (path20Left m) =
      if m < 10 then 9 * ((m + 1 : ℕ) : ℝ) else 90 + 11 * ((m - 9 : ℕ) : ℝ) := by
  rw [regionPop_eq_sum]
  split_ifs with h10
  · have hconst : ∑ v ∈ path20Left m, path20Pop v = ∑ _v ∈ path20Left m, (9 : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvle := (Finset.mem_filter.mp hv).2
      unfold path20Pop
      have : v.val < 10 := by omega
      simp [this]
    rw [hconst, Finset.sum_const, card_path20Left hm, nsmul_eq_mul, mul_comm]
  · have hsplit : path20Left m = path20Left 9 ∪
        ((path20Left m).filter fun v : Fin 20 ↦ 10 ≤ v.val) := by
      ext v
      simp only [Finset.mem_union, path20Left, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (path20Left 9) ((path20Left m).filter fun v : Fin 20 ↦ 10 ≤ v.val) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hcardHi : ((path20Left m).filter fun v : Fin 20 ↦ 10 ≤ v.val).card = m - 9 := by
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [← hsplit, card_path20Left hm, card_path20Left (by omega)] at hcard
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : ∑ v ∈ path20Left 9, path20Pop v = 90 := by
      have hc : ∑ v ∈ path20Left 9, path20Pop v = ∑ _v ∈ path20Left 9, (9 : ℝ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hle := (Finset.mem_filter.mp hv).2
        unfold path20Pop
        have hlt : v.val < 10 := by omega
        simp [hlt]
      rw [hc, Finset.sum_const, card_path20Left (by omega), nsmul_eq_mul]
      norm_num
    have hhi : ∑ v ∈ (path20Left m).filter (fun v : Fin 20 ↦ 10 ≤ v.val), path20Pop v =
        11 * ((m - 9 : ℕ) : ℝ) := by
      have hc : ∑ v ∈ (path20Left m).filter (fun v : Fin 20 ↦ 10 ≤ v.val), path20Pop v =
          ∑ _v ∈ (path20Left m).filter (fun v : Fin 20 ↦ 10 ≤ v.val), (11 : ℝ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hge := (Finset.mem_filter.mp hv).2
        unfold path20Pop
        have hnot : ¬ v.val < 10 := by omega
        simp [hnot]
      rw [hc, Finset.sum_const, hcardHi, nsmul_eq_mul, mul_comm]
    rw [hlo, hhi]

/-- Total population of `path20` is `200`, so the ideal population for `k = 20` districts is
`10`. -/
theorem path20_idealPop : idealPop path20Pop 20 = 10 := by
  have huniv : path20Left 19 = Finset.univ := by
    ext v; simp [path20Left]; omega
  have htot : regionPop path20Pop Finset.univ = 200 := by
    have h := regionPop_path20Left (m := 19) (by omega)
    rw [huniv] at h
    norm_num at h
    exact h
  have hmul := mul_idealPop_eq_total path20Pop (k := 20) (by omega)
  rw [htot] at hmul
  norm_num at hmul
  linarith

/-- Population of `path20Right m` is `200 - pop(path20Left m)`. -/
theorem regionPop_path20Right (m : ℕ) :
    regionPop path20Pop (path20Right m) = 200 - regionPop path20Pop (path20Left m) := by
  have hdisj : Disjoint (path20Left m) (path20Right m) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : path20Left m ∪ path20Right m = Finset.univ := by
    ext v; simp only [Finset.mem_union, path20Left, path20Right, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; omega
  have htot : regionPop path20Pop Finset.univ = 200 := by
    have h := mul_idealPop_eq_total path20Pop (k := 20) (by omega)
    rw [path20_idealPop] at h
    norm_num at h
    linarith
  have hadd := regionPop_union_of_disjoint path20Pop hdisj
  rw [hunion, htot] at hadd
  linarith

/-- **Unique Valid Plan (Section 4.2, line 405)**: for `k = 20` and `ε = 0.1`, the singleton
partition is the unique balanced district plan on `path20`. -/
theorem path20_unique_balancedPlan (P : Finset (Finset (Fin 20))) :
    IsBalancedPlan path20 path20Pop 20 (1 / 10 : ℝ) P ↔ P = path20SingletonPlan := by
  constructor
  · intro hP
    have hsing : ∀ D ∈ P, D.card = 1 := by
      intro D hDP
      have hpos : 1 ≤ D.card := Finset.card_pos.mpr (hP.nonempty D hDP)
      by_contra hne1
      have hge2 : 2 ≤ D.card := by omega
      have hlow : (D.card : ℝ) * 9 ≤ regionPop path20Pop D := by
        rw [regionPop_eq_sum]
        calc
          (D.card : ℝ) * 9 = ∑ _v ∈ D, (9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ D, path20Pop v := Finset.sum_le_sum fun v _ ↦ by
                unfold path20Pop; split_ifs <;> norm_num
      have hbal := hP.balanced D hDP
      rw [path20_idealPop, abs_le] at hbal
      have h2r : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hge2
      linarith
    ext D
    simp only [path20SingletonPlan, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hDP
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hsing D hDP)
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨D', ⟨hD'P, hvD'⟩, _⟩ := hP.existsUnique_mem (Finset.mem_univ v)
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (hsing D' hD'P)
      have hvw : v = w := Finset.mem_singleton.mp hvD'
      subst hvw
      exact hD'P
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro D hD
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
      exact Finset.singleton_nonempty v
    · intro A hA B hB hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
    · ext v; simp [path20SingletonPlan]
    · intro D hD
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
      have : Nonempty (({v} : Finset (Fin 20)) : Set (Fin 20)) := ⟨⟨v, by simp⟩⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      have hx : x.1 = v := Finset.mem_singleton.mp x.2
      have hy : y.1 = v := Finset.mem_singleton.mp y.2
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst hxy
      exact SimpleGraph.Reachable.refl x
    · rw [path20SingletonPlan, Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_univ, Fintype.card_fin]
    · intro D hD
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
      rw [regionPop_singleton, path20_idealPop]
      unfold path20Pop; split_ifs <;> norm_num

/-- `path20Tree` is a spanning tree of `path20.induce Finset.univ`. -/
theorem path20Tree_isSpanningTree :
    SimpleGraph.IsSpanningTree (path20.induce ((Finset.univ : Finset (Fin 20)) : Set (Fin 20)))
      path20Tree := by
  rw [path20Tree, isSpanningTree_liftToUniv_iff]
  exact ⟨le_rfl, SimpleGraph.isTree_pathGraph.mpr (by decide)⟩

/-- Deleting edge `e_m = s(m, m + 1)` from `path20Tree` produces the two-part partition
`{path20Left m, path20Right m}`. -/
theorem path20Tree_cut_partition {m : ℕ} (hm : m < 19) :
    path20Edge m hm ∈ path20Tree.edgeSet ∧
    liftedComponentPartition path20Tree {path20Edge m hm} = {path20Left m, path20Right m} ∧
    path20Left m ≠ path20Right m := by
  have hedge : path20Edge m hm ∈ path20Tree.edgeSet := by
    rw [path20Edge, SimpleGraph.mem_edgeSet, path20Tree_adj_iff, SimpleGraph.pathGraph_adj]
    left; rfl
  have hne : path20Left m ≠ path20Right m := by
    intro hEq
    have h0L : (⟨0, by omega⟩ : Fin 20) ∈ path20Left m := by simp [path20Left]
    have h0R : (⟨0, by omega⟩ : Fin 20) ∈ path20Right m := hEq ▸ h0L
    simp [path20Right] at h0R
  set H := path20Tree.deleteEdges {path20Edge m hm}
  have hreach_iff : ∀ x y : ((Finset.univ : Finset (Fin 20)) : Set (Fin 20)),
      H.Reachable x y ↔ (x.1.val ≤ m ↔ y.1.val ≤ m) := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | @nil _ => exact Iff.rfl
      | @cons a b c hab _ ih =>
        obtain ⟨hadj, hnot⟩ := (SimpleGraph.deleteEdges_adj).mp hab
        have hpath : a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val :=
          SimpleGraph.pathGraph_adj.mp ((path20Tree_adj_iff).mp hadj)
        have hsame : a.1.val ≤ m ↔ b.1.val ≤ m := by
          rcases hpath with h1 | h1
          · by_cases ha : a.1.val = m
            · exfalso; apply hnot
              rw [Set.mem_singleton_iff, path20Edge, Sym2.eq_iff]
              exact Or.inl ⟨Subtype.ext (Fin.ext ha),
                Subtype.ext (Fin.ext (show b.1.val = m + 1 by omega))⟩
            · omega
          · by_cases hb : b.1.val = m
            · exfalso; apply hnot
              rw [Set.mem_singleton_iff, path20Edge, Sym2.eq_iff]
              exact Or.inr ⟨Subtype.ext (Fin.ext (show a.1.val = m + 1 by omega)),
                Subtype.ext (Fin.ext hb)⟩
            · omega
        exact hsame.trans ih
    · intro hiff
      -- Step along the path from `x.1.val` to `y.1.val` staying on the same side of `m`.
      have hstep : ∀ (a b : Fin 20), a.val ≤ b.val → (a.val ≤ m ↔ b.val ≤ m) →
          H.Reachable ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
        intro a b hle hside
        suffices ∀ d : ℕ, ∀ (a : Fin 20) (ha : a.val + d < 20),
            (a.val ≤ m ↔ a.val + d ≤ m) →
            H.Reachable ⟨a, Finset.mem_univ a⟩ ⟨⟨a.val + d, ha⟩, Finset.mem_univ _⟩ by
          have hr := this (b.val - a.val) a (by omega) (by omega)
          have hbEq : (⟨⟨a.val + (b.val - a.val), by omega⟩, Finset.mem_univ _⟩ :
              ((Finset.univ : Finset (Fin 20)) : Set (Fin 20))) = ⟨b, Finset.mem_univ b⟩ :=
            Subtype.ext (Fin.ext (show a.val + (b.val - a.val) = b.val by omega))
          exact hbEq ▸ hr
        intro d
        induction d with
        | zero =>
          intro a _ _
          exact SimpleGraph.Reachable.refl _
        | succ d ih =>
          intro a ha hside'
          have hadj : H.Adj ⟨⟨a.val + d, by omega⟩, Finset.mem_univ _⟩
              ⟨⟨a.val + d + 1, ha⟩, Finset.mem_univ _⟩ := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨(path20Tree_adj_iff).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)),
              fun hEq ↦ ?_⟩
            rw [Set.mem_singleton_iff, path20Edge] at hEq
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have hv : a.val + d = m := congrArg (fun z : ((Finset.univ : Finset (Fin 20)) :
                Set (Fin 20)) ↦ z.1.val) h1
              omega
            · have hv1 : a.val + d = m + 1 := congrArg (fun z : ((Finset.univ : Finset (Fin 20)) :
                Set (Fin 20)) ↦ z.1.val) h1
              have hv2 : a.val + d + 1 = m := congrArg (fun z : ((Finset.univ : Finset (Fin 20)) :
                Set (Fin 20)) ↦ z.1.val) h2
              omega
          exact (ih a (by omega) (by omega)).trans hadj.reachable
      by_cases hle : x.1.val ≤ y.1.val
      · exact hstep x.1 y.1 hle hiff
      · exact (hstep y.1 x.1 (by omega) hiff.symm).symm
  refine ⟨hedge, ?_, hne⟩
  ext D
  rw [mem_liftedComponentPartition]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := componentFinset_nonempty H c
    by_cases hxm : x.1.val ≤ m
    · left
      ext v
      simp only [Finset.mem_image, mem_componentFinset, path20Left, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ((hreach_iff x y).mp (SimpleGraph.ConnectedComponent.exact
          ((mem_componentFinset.mp hx).trans hy.symm))).mp hxm
      · intro hvm
        refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
        have hr := (hreach_iff x ⟨v, Finset.mem_univ v⟩).mpr (by dsimp only; omega)
        exact (SimpleGraph.ConnectedComponent.sound hr.symm).trans (mem_componentFinset.mp hx)
    · right
      ext v
      simp only [Finset.mem_image, mem_componentFinset, path20Right, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyiff := (hreach_iff x y).mp (SimpleGraph.ConnectedComponent.exact
          ((mem_componentFinset.mp hx).trans hy.symm))
        omega
      · intro hvm
        refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
        have hr := (hreach_iff x ⟨v, Finset.mem_univ v⟩).mpr (by dsimp only; omega)
        exact (SimpleGraph.ConnectedComponent.sound hr.symm).trans (mem_componentFinset.mp hx)
  · rintro (rfl | rfl)
    · refine ⟨H.connectedComponentMk ⟨⟨0, by omega⟩, Finset.mem_univ _⟩, ?_⟩
      ext v
      simp only [Finset.mem_image, mem_componentFinset, path20Left, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ((hreach_iff y _).mp (SimpleGraph.ConnectedComponent.exact hy)).mpr
          (by dsimp only; omega)
      · intro hv
        refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
        exact SimpleGraph.ConnectedComponent.sound ((hreach_iff _ _).mpr (by dsimp only; omega))
    · refine ⟨H.connectedComponentMk ⟨⟨19, by omega⟩, Finset.mem_univ _⟩, ?_⟩
      ext v
      simp only [Finset.mem_image, mem_componentFinset, path20Right, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h := (hreach_iff y _).mp (SimpleGraph.ConnectedComponent.exact hy)
        dsimp only at h
        omega
      · intro hv
        refine ⟨⟨v, Finset.mem_univ v⟩, ?_, rfl⟩
        exact SimpleGraph.ConnectedComponent.sound ((hreach_iff _ _).mpr (by dsimp only; omega))

/-- Every edge of `path20Tree` has the form `path20Edge m hm` for some `m < 19`. -/
private lemma exists_path20Edge_of_mem {e : Sym2 ((Finset.univ : Finset (Fin 20)) : Set (Fin 20))}
    (he : e ∈ path20Tree.edgeSet) : ∃ (m : ℕ) (hm : m < 19), e = path20Edge m hm := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val :=
      SimpleGraph.pathGraph_adj.mp ((path20Tree_adj_iff).mp he)
    rcases hadj with hxy | hyx
    · refine ⟨x.1.val, by omega, ?_⟩
      rw [path20Edge, Sym2.eq_iff]
      exact Or.inl ⟨Subtype.ext (Fin.ext rfl), Subtype.ext (Fin.ext hxy.symm)⟩
    · refine ⟨y.1.val, by omega, ?_⟩
      rw [path20Edge, Sym2.eq_iff]
      exact Or.inr ⟨Subtype.ext (Fin.ext hyx.symm), Subtype.ext (Fin.ext rfl)⟩

/-- The cut triple `(e₂, 10, 10)` at edge `e₂ = s(10, 11)` of `path20` (left population `101`,
right population `99`). -/
def path20TripleE2 : ImperfectCutTriple (Fin 20) Finset.univ :=
  ⟨path20Edge 10 (by omega), {(path20Left 10, 10), (path20Right 10, 10)}⟩

/-- The cut triple `(e₁, 10, 10)` at edge `e₁ = s(9, 10)` of `path20` (left population `90`,
right population `110`). -/
def path20TripleE1 : ImperfectCutTriple (Fin 20) Finset.univ :=
  ⟨path20Edge 9 (by omega), {(path20Left 9, 10), (path20Right 9, 10)}⟩

/-- Exact populations on the two sides of `e₂ = s(10, 11)`: left `101`, right `99`. -/
theorem path20_e2_pops :
    regionPop path20Pop (path20Left 10) = 101 ∧
    regionPop path20Pop (path20Right 10) = 99 := by
  have hL := regionPop_path20Left (m := 10) (by omega)
  have hR := regionPop_path20Right 10
  norm_num at hL hR
  exact ⟨hL, by linarith⟩

/-- Exact populations on the two sides of `e₁ = s(9, 10)`: left `90`, right `110`. -/
theorem path20_e1_pops :
    regionPop path20Pop (path20Left 9) = 90 ∧
    regionPop path20Pop (path20Right 9) = 110 := by
  have hL := regionPop_path20Left (m := 9) (by omega)
  have hR := regionPop_path20Right 9
  norm_num at hL hR
  exact ⟨hL, by linarith⟩

/-- **Unique "Most Balanced" Triple at `e₂` (Section 4.2, line 405)**: for ANY tolerance
multiplier `φ` (in particular both `φ = 1` and `φ(n) = n`), `(e₂, 10, 10)` is the unique
most-balanced valid cut triple on `path20` (`|k₁ - k₂| = 0`, `max(δ₁, δ₂) = 0.1`). -/
theorem path20_e2_unique_mostBalanced {φ : ℕ → ℝ} (hφ : IsToleranceMultiplier φ) :
    IsMostBalancedTriple path20Pop 10 (1 / 10 : ℝ) φ path20Tree 20 path20TripleE2 ∧
    ∀ t, IsMostBalancedTriple path20Pop 10 (1 / 10 : ℝ) φ path20Tree 20 t →
      t = path20TripleE2 := by
  have ⟨hL10, hR10⟩ := path20_e2_pops
  have ⟨he10, hpart10, hne10⟩ := path20Tree_cut_partition (m := 10) (by omega)
  have hφ10 : 1 ≤ φ 10 := (hφ.bounds (by omega)).1
  have h10pos : (0 : ℝ) < 10 := by norm_num
  have hdL10 : popDev path20Pop 10 (path20Left 10) 10 = 1 / 10 := by
    rw [popDev_eq_of_pos h10pos, hL10]; norm_num
  have hdR10 : popDev path20Pop 10 (path20Right 10) 10 = 1 / 10 := by
    rw [popDev_eq_of_pos h10pos, hR10]; norm_num
  have hvalidE2 : IsValidImperfectCutTriple path20Pop 10 (1 / 10 : ℝ) φ path20Tree 20
      path20TripleE2 := by
    rw [isValidImperfectCutTriple_iff]
    refine ⟨he10, path20Left 10, path20Right 10, 10, 10, hpart10, hne10, rfl,
      by omega, by omega, rfl, ?_, ?_⟩
    · rw [hdL10]; linarith
    · rw [hdR10]; linarith
  have hdiffE2 : tripleCountDiff path20TripleE2 = 0 := by
    rw [path20TripleE2, tripleCountDiff_pair]
  have hmaxE2 : tripleMaxDev path20Pop 10 path20TripleE2 = 1 / 10 := by
    rw [path20TripleE2, tripleMaxDev_pair, hdL10, hdR10, max_self]
  have hstrict : ∀ t', IsValidImperfectCutTriple path20Pop 10 (1 / 10 : ℝ) φ path20Tree 20 t' →
      t' ≠ path20TripleE2 →
      0 < tripleCountDiff t' ∨
        (tripleCountDiff t' = 0 ∧ (1 / 10 : ℝ) < tripleMaxDev path20Pop 10 t') := by
    intro t' ht' hne_t
    obtain ⟨he', H₁, H₂, k₁, k₂, hpart', hneH', hparts', _, _, hksum', _, _⟩ :=
      isValidImperfectCutTriple_iff.mp ht'
    obtain ⟨m, hm, hedgeEq⟩ := exists_path20Edge_of_mem he'
    have ⟨_, hpartm, _⟩ := path20Tree_cut_partition hm
    have hdiff' : tripleCountDiff t' = (k₁ - k₂) + (k₂ - k₁) := by
      have : t' = ⟨t'.edge, {(H₁, k₁), (H₂, k₂)}⟩ := ImperfectCutTriple.ext rfl hparts'
      rw [this, tripleCountDiff_pair]
    by_cases hk10 : k₁ = 10 ∧ k₂ = 10
    · rcases hk10 with ⟨rfl, rfl⟩
      right
      refine ⟨by omega, ?_⟩
      have hsetEq : ({H₁, H₂} : Finset (Finset (Fin 20))) = {path20Left m, path20Right m} := by
        rw [← hpart', hedgeEq, hpartm]
      have hmaxEq : tripleMaxDev path20Pop 10 t' =
          max (popDev path20Pop 10 (path20Left m) 10) (popDev path20Pop 10 (path20Right m) 10) := by
        have ht'eq : t' = ⟨t'.edge, {(H₁, 10), (H₂, 10)}⟩ := ImperfectCutTriple.ext rfl hparts'
        rw [ht'eq, tripleMaxDev_pair]
        have h1mem : H₁ ∈ ({path20Left m, path20Right m} : Finset (Finset (Fin 20))) :=
          hsetEq ▸ Finset.mem_insert_self H₁ {H₂}
        have h2mem : H₂ ∈ ({path20Left m, path20Right m} : Finset (Finset (Fin 20))) :=
          hsetEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
        rcases h1mem with rfl | rfl
        · rw [h2mem.resolve_left hneH'.symm]
        · rw [h2mem.resolve_right hneH'.symm, max_comm]
      have hm_ne10 : m ≠ 10 := by
        intro hm10; subst hm10
        apply hne_t
        refine ImperfectCutTriple.ext hedgeEq ?_
        rw [hparts', path20TripleE2]
        have h1mem : H₁ ∈ ({path20Left 10, path20Right 10} : Finset (Finset (Fin 20))) :=
          hsetEq ▸ Finset.mem_insert_self H₁ {H₂}
        have h2mem : H₂ ∈ ({path20Left 10, path20Right 10} : Finset (Finset (Fin 20))) :=
          hsetEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
        rcases h1mem with rfl | rfl
        · rw [h2mem.resolve_left hneH'.symm]
        · rw [h2mem.resolve_right hneH'.symm, Finset.pair_comm]
      rw [hmaxEq]
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rw [popDev_eq_of_pos h10pos, regionPop_path20Left (by omega)]
      split_ifs with hlt10
      · have hle9 : m ≤ 9 := by omega
        have hle9r : ((m + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (by omega : m + 1 ≤ 10)
        have hneg : 9 * ((m + 1 : ℕ) : ℝ) - (10 : ℕ) * 10 ≤ -10 := by
          push_cast at hle9r ⊢; linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hge11 : 11 ≤ m := by omega
        have hge2r : (2 : ℝ) ≤ ((m - 9 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - 9)
        have hpos : (12 : ℝ) ≤ 90 + 11 * ((m - 9 : ℕ) : ℝ) - (10 : ℕ) * 10 := by
          norm_num; linarith
        rw [abs_of_nonneg (by linarith)]
        linarith
    · left; omega
  constructor
  · rw [isMostBalancedTriple_iff]
    refine ⟨hvalidE2, fun t' ht' ↦ ?_⟩
    by_cases hEq : t' = path20TripleE2
    · subst hEq; right; exact ⟨rfl, le_rfl⟩
    · rcases hstrict t' ht' hEq with hgt | ⟨heq0, hgt⟩
      · left; omega
      · right; exact ⟨by omega, by linarith⟩
  · intro t ht
    have ⟨ht1, ht2⟩ := isMostBalancedTriple_iff.mp ht
    by_contra hne_t
    have hcomp := ht2 path20TripleE2 hvalidE2
    rcases hstrict t ht1 hne_t with hgt | ⟨heq0, hgt⟩
    · rcases hcomp with hlt | ⟨heq, _⟩ <;> omega
    · rcases hcomp with hlt | ⟨_, hle⟩
      · omega
      · linarith

/-- **Impossibility of Further Partitioning After Choosing `e₂` (Section 4.2, line 405)**:
1. The right piece `path20Right 10` has only 9 vertices, so it cannot be partitioned into 10
   nonempty districts at all.
2. The left piece `path20Left 10` has 11 vertices (each of population `≥ 9`), so it cannot be
   partitioned into 10 districts satisfying `|pop(D) - 10| ≤ 1`. -/
theorem path20_e2_unpartitionable :
    (¬ ∃ Q, IsConnectedPartition path20 (path20Right 10) Q ∧ Q.card = 10) ∧
    (¬ ∃ Q, IsConnectedPartition path20 (path20Left 10) Q ∧ Q.card = 10 ∧
        ∀ D ∈ Q, |regionPop path20Pop D - 10| ≤ 1) := by
  constructor
  · rintro ⟨Q, hQ, hcard⟩
    have hsum := hQ.card_eq_sum
    have hge : Q.card ≤ ∑ D ∈ Q, D.card := by
      calc
        Q.card = ∑ _D ∈ Q, 1 := by simp
        _ ≤ ∑ D ∈ Q, D.card := Finset.sum_le_sum fun D hD ↦ Finset.card_pos.mpr (hQ.nonempty D hD)
    rw [card_path20Right (by omega)] at hsum
    omega
  · rintro ⟨Q, hQ, hcard, hbal⟩
    have hsum := hQ.card_eq_sum
    rw [card_path20Left (by omega)] at hsum
    have hex2 : ∃ D ∈ Q, 2 ≤ D.card := by
      by_contra hall
      push Not at hall
      have hle : ∑ D ∈ Q, D.card ≤ ∑ _D ∈ Q, 1 :=
        Finset.sum_le_sum fun D hD ↦ by have := hall D hD; omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hle
      omega
    obtain ⟨D, hDQ, hDge2⟩ := hex2
    have hlow : (D.card : ℝ) * 9 ≤ regionPop path20Pop D := by
      rw [regionPop_eq_sum]
      calc
        (D.card : ℝ) * 9 = ∑ _v ∈ D, (9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ D, path20Pop v := Finset.sum_le_sum fun v _ ↦ by
              unfold path20Pop; split_ifs <;> norm_num
    have hb := (abs_le.mp (hbal D hDQ)).2
    have h2r : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hDge2
    linarith

/-- **Successful Cut at `e₁` Under `φ(n) = n` Only (Section 4.2, line 406)**:
1. `(e₁, 10, 10)` is NOT valid under `φ = 1` (`δ₁ = δ₂ = 1.0 > 0.1`).
2. `(e₁, 10, 10)` IS valid under `φ(n) = n` (`δ₁ = δ₂ = 1.0 ≤ 10 * 0.1`).
3. Both resulting pieces `path20Left 9` and `path20Right 9` admit valid 10-district connected
   partitions satisfying `|pop(D) - 10| ≤ 1`. -/
theorem path20_e1_valid_and_partitionable :
    (¬ IsValidImperfectCutTriple path20Pop 10 (1 / 10 : ℝ) (fun _ ↦ 1) path20Tree 20
        path20TripleE1) ∧
    IsValidImperfectCutTriple path20Pop 10 (1 / 10 : ℝ) (fun n ↦ (n : ℝ)) path20Tree 20
      path20TripleE1 ∧
    (∃ Q, IsConnectedPartition path20 (path20Left 9) Q ∧ Q.card = 10 ∧
        ∀ D ∈ Q, |regionPop path20Pop D - 10| ≤ 1) ∧
    (∃ Q, IsConnectedPartition path20 (path20Right 9) Q ∧ Q.card = 10 ∧
        ∀ D ∈ Q, |regionPop path20Pop D - 10| ≤ 1) := by
  have ⟨hL9, hR9⟩ := path20_e1_pops
  have ⟨he9, hpart9, hne9⟩ := path20Tree_cut_partition (m := 9) (by omega)
  have h10pos : (0 : ℝ) < 10 := by norm_num
  have hdL9 : popDev path20Pop 10 (path20Left 9) 10 = 1 := by
    rw [popDev_eq_of_pos h10pos, hL9]; norm_num
  have hdR9 : popDev path20Pop 10 (path20Right 9) 10 = 1 := by
    rw [popDev_eq_of_pos h10pos, hR9]; norm_num
  have hsingPart : ∀ U : Finset (Fin 20),
      IsConnectedPartition path20 U (U.image fun v ↦ ({v} : Finset (Fin 20))) ∧
      (U.image fun v ↦ ({v} : Finset (Fin 20))).card = U.card ∧
      ∀ D ∈ U.image (fun v ↦ ({v} : Finset (Fin 20))), |regionPop path20Pop D - 10| ≤ 1 := by
    intro U
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Finset.card_image_of_injective _ Finset.singleton_injective, ?_⟩
    · intro D hD; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD; exact Finset.singleton_nonempty v
    · intro A hA B hB hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
    · ext v; simp
    · intro D hD
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
      have : Nonempty (({v} : Finset (Fin 20)) : Set (Fin 20)) := ⟨⟨v, by simp⟩⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      have hxy : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans
        (Finset.mem_singleton.mp y.2).symm)
      subst hxy
      exact SimpleGraph.Reachable.refl x
    · intro D hD
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
      rw [regionPop_singleton]; unfold path20Pop; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hvalid
    obtain ⟨_, H₁, H₂, k₁, k₂, hpart, _, hparts, _, _, _, hd₁, _⟩ :=
      isValidImperfectCutTriple_iff.mp hvalid
    have hmem : (H₁, k₁) ∈ path20TripleE1.parts := hparts ▸ Finset.mem_insert_self _ _
    change (H₁, k₁) ∈ ({(path20Left 9, 10), (path20Right 9, 10)} :
        Finset (Finset (Fin 20) × ℕ)) at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hdL9] at hd₁; norm_num at hd₁
    · rw [hdR9] at hd₁; norm_num at hd₁
  · rw [isValidImperfectCutTriple_iff]
    refine ⟨he9, path20Left 9, path20Right 9, 10, 10, hpart9, hne9, rfl,
      by omega, by omega, rfl, ?_, ?_⟩
    · rw [hdL9]; norm_num
    · rw [hdR9]; norm_num
  · obtain ⟨hp, hc, hb⟩ := hsingPart (path20Left 9)
    exact ⟨_, hp, by rw [hc, card_path20Left (by omega)], hb⟩
  · obtain ⟨hp, hc, hb⟩ := hsingPart (path20Right 9)
    exact ⟨_, hp, by rw [hc, card_path20Right (by omega)], hb⟩

end Path20Example

end Papers.arxiv_2603_18347
