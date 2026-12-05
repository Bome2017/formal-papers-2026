module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biclique Decompositions of Cliques, Comparability, and Permutation Graphs

This module provides reusable divide-and-conquer biclique decomposition building blocks for
`lem:intervalCircle` (`main.tex:822-841`, `[CY25, Theorems 8-9]`):
- Edge-disjoint graph union decomposition (`exists_bicliqueDecomp_union_disjoint`).
- 1D and 2D bipartite comparability graphs (`O(m * log m)` and `O(m * (log m) ^ 2)`).
- Cliques (`O(m * log m)`) and 2D comparability / permutation graphs (`O(m * (log m) ^ 2)`).
-/

namespace Papers.arxiv_2606_09785

public section

/-! ### 2. Combinatorial Biclique Decomposition Building Blocks -/

section BicliqueBuildingBlocks

theorem clog_half_add_one_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m := by
  have h1 : 1 < 2 := by omega
  have h2 : 1 < m := by omega
  rw [Nat.clog_of_one_lt h1 h2]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

theorem clog_div_two_add_one_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m :=
  (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega : m / 2 ≤ (m + 1) / 2)) 1).trans
    (clog_half_add_one_le hm)

private lemma biclique_size_eq {V : Type*} {G : SimpleGraph V} (B : Biclique G) :
    B.size = B.left.card + B.right.card := by
  classical
  rw [← B.card_vertices]
  have h : B.vertices = B.left ∪ B.right := by ext v; simp [Biclique.mem_vertices]
  rw [h, Finset.card_union_of_disjoint B.disjoint]

/-- Lift a biclique decomposition of a subgraph `H ≤ G` to a list of bicliques of `G` with the
same total size and exact same covered edges. -/
private def liftBicliques {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (ℬ : List (Biclique H)) : List (Biclique G) :=
  ℬ.map fun B ↦
    { left := B.left
      right := B.right
      disjoint := B.disjoint
      adj := fun u hu v hv ↦ hle (B.adj u hu v hv) }

private lemma liftBicliques_size {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (ℬ : List (Biclique H)) :
    bicliqueCoverSize (liftBicliques hle ℬ) = bicliqueCoverSize ℬ := by
  induction ℬ with
  | nil => simp [liftBicliques]
  | cons B rest ih =>
    simp only [liftBicliques, List.map_cons, bicliqueCoverSize_cons, biclique_size_eq] at ih ⊢
    omega

private lemma liftBicliques_countP {V : Type*} [DecidableEq V] {H G : SimpleGraph V}
    (hle : H ≤ G) (ℬ : List (Biclique H)) (u v : V) :
    (liftBicliques hle ℬ).countP (fun B ↦ decide (B.CoversEdge u v)) =
      ℬ.countP (fun B ↦ decide (B.CoversEdge u v)) := by
  induction ℬ with
  | nil => rfl
  | cons B rest ih =>
    simp only [liftBicliques, List.map_cons, List.countP_cons] at ih ⊢
    have heq :
        decide ((⟨B.left, B.right, B.disjoint, fun a ha b hb ↦ hle (B.adj a ha b hb)⟩ :
            Biclique G).CoversEdge u v) =
          decide (B.CoversEdge u v) := by
      simp [Biclique.coversEdge_iff]
    rw [heq, ih]

/-- Combining biclique decompositions of two edge-disjoint subgraphs `H₁, H₂` covering `G`. -/
theorem exists_bicliqueDecomp_union_disjoint {V : Type*} [DecidableEq V]
    {G H₁ H₂ : SimpleGraph V} (h1 : H₁ ≤ G) (h2 : H₂ ≤ G)
    (hcov : ∀ u v, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)
    (hdisj : ∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v))
    {s₁ s₂ : ℕ}
    (hD₁ : ∃ ℬ₁ : List (Biclique H₁), IsBicliqueDecomposition ℬ₁ ∧ bicliqueCoverSize ℬ₁ ≤ s₁)
    (hD₂ : ∃ ℬ₂ : List (Biclique H₂), IsBicliqueDecomposition ℬ₂ ∧ bicliqueCoverSize ℬ₂ ≤ s₂) :
    ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧ bicliqueCoverSize ℬ ≤ s₁ + s₂ := by
  obtain ⟨ℬ₁, hdec₁, hs₁⟩ := hD₁
  obtain ⟨ℬ₂, hdec₂, hs₂⟩ := hD₂
  refine ⟨liftBicliques h1 ℬ₁ ++ liftBicliques h2 ℬ₂, (isBicliqueDecomposition_iff _).mpr ?_, ?_⟩
  · intro u v huv
    rw [List.countP_append, liftBicliques_countP, liftBicliques_countP]
    rcases hcov u v huv with hH1 | hH2
    · have hnot2 : ¬ H₂.Adj u v := fun h ↦ hdisj u v ⟨hH1, h⟩
      have hc2 : ℬ₂.countP (fun B ↦ decide (B.CoversEdge u v)) = 0 := by
        rw [List.countP_eq_zero]
        intro B _ hcovB
        exact hnot2 (B.adj_of_coversEdge (of_decide_eq_true hcovB))
      rw [(isBicliqueDecomposition_iff _).mp hdec₁ hH1, hc2]
    · have hnot1 : ¬ H₁.Adj u v := fun h ↦ hdisj u v ⟨h, hH2⟩
      have hc1 : ℬ₁.countP (fun B ↦ decide (B.CoversEdge u v)) = 0 := by
        rw [List.countP_eq_zero]
        intro B _ hcovB
        exact hnot1 (B.adj_of_coversEdge (of_decide_eq_true hcovB))
      rw [hc1, (isBicliqueDecomposition_iff _).mp hdec₂ hH2, zero_add]
  · rw [bicliqueCoverSize_append, liftBicliques_size, liftBicliques_size]
    omega

/-- Bipartite graph between two disjoint vertex sets `A, B : Finset V` with edge relation `R`. -/
@[expose] def disjBipGraph {V : Type*} (A B : Finset V) (hAB : Disjoint A B)
    (R : V → V → Prop) : SimpleGraph V where
  Adj u v := (u ∈ A ∧ v ∈ B ∧ R u v) ∨ (u ∈ B ∧ v ∈ A ∧ R v u)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hA, hB, _⟩ | ⟨hB, hA, _⟩ <;> exact Finset.disjoint_left.mp hAB hA hB⟩

/-- Adjacency characterization of `disjBipGraph`. -/
theorem disjBipGraph_adj_iff {V : Type*} (A B : Finset V) (hAB : Disjoint A B)
    (R : V → V → Prop) (u v : V) :
    (disjBipGraph A B hAB R).Adj u v ↔
      (u ∈ A ∧ v ∈ B ∧ R u v) ∨ (u ∈ B ∧ v ∈ A ∧ R v u) :=
  Iff.rfl

/-- Full bipartite graph between disjoint sets `A` and `B` has a 1-biclique decomposition of size
`A.card + B.card`. -/
theorem exists_bicliqueDecomp_fullBip {V : Type*} [DecidableEq V]
    (A B : Finset V) (hAB : Disjoint A B) :
    ∃ ℬ : List (Biclique (disjBipGraph A B hAB fun _ _ ↦ True)),
      IsBicliqueDecomposition ℬ ∧ bicliqueCoverSize ℬ ≤ A.card + B.card := by
  let G := disjBipGraph A B hAB fun _ _ ↦ True
  let bk : Biclique G :=
    { left := A
      right := B
      disjoint := hAB
      adj := fun u hu v hv ↦ Or.inl ⟨hu, hv, trivial⟩ }
  refine ⟨[bk], (isBicliqueDecomposition_iff _).mpr fun u v huv ↦ ?_, ?_⟩
  · have hcov : bk.CoversEdge u v := by
      rw [Biclique.coversEdge_iff]
      rcases huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    simp [hcov]
  · simp [biclique_size_eq, bk]

/-- Half-split of any finite subset `A ⊆ Fin n` (`|A| ≥ 2`) sorted by a real key `x : Fin n → ℝ`:
partitions `A = A₁ ⊔ A₂` with `|A₁| = |A| / 2`, `|A₂| = |A| - |A| / 2`, and a threshold `M`
separating `x` on `A₁` (`≤ M`) from `x` on `A₂` (`≥ M`). -/
private lemma exists_half_split_fin {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ)
    (hA : 2 ≤ A.card) :
    ∃ (A₁ A₂ : Finset (Fin n)) (M : ℝ),
      A₁ ∪ A₂ = A ∧ Disjoint A₁ A₂ ∧
      A₁.card = A.card / 2 ∧ A₂.card = A.card - A.card / 2 ∧
      (∀ u ∈ A₁, x u ≤ M) ∧ (∀ u ∈ A₂, M ≤ x u) := by
  classical
  let r : Fin n → Fin n → Prop := fun u v ↦ x u < x v ∨ (x u = x v ∧ u.1 ≤ v.1)
  have hr_trans : IsTrans (Fin n) r := ⟨fun a b c hab hbc ↦ by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩⟩
  have hr_anti : Std.Antisymm r := ⟨fun {a b} hab hba ↦ by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · exact absurd (h1.trans h3) (lt_irrefl _)
    · exact absurd (h3 ▸ h1) (lt_irrefl _)
    · exact absurd (h1 ▸ h3) (lt_irrefl _)
    · exact Fin.ext (le_antisymm h2 h4)⟩
  have hr_tot : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.1 b.1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)⟩
  let L : List (Fin n) := A.sort r
  have hL_len : L.length = A.card := A.length_sort r
  have hL_nd : L.Nodup := A.sort_nodup r
  have hL_pw : L.Pairwise r := A.pairwise_sort r
  have hL_mem : ∀ u, u ∈ L ↔ u ∈ A := fun u ↦ A.mem_sort r
  let k : ℕ := A.card / 2
  have hk_lt : k < L.length := by omega
  let A₁ : Finset (Fin n) := (L.take k).toFinset
  let A₂ : Finset (Fin n) := (L.drop k).toFinset
  let M : ℝ := x (L[k]'hk_lt)
  have htake_nd : (L.take k).Nodup := hL_nd.sublist (List.take_sublist k L)
  have hdrop_nd : (L.drop k).Nodup := hL_nd.sublist (List.drop_sublist k L)
  have hdisj_list : List.Disjoint (L.take k) (L.drop k) := by
    have hnd_app : (L.take k ++ L.drop k).Nodup := by rwa [List.take_append_drop]
    exact List.disjoint_left.mpr fun a ha1 ha2 ↦ (List.nodup_append.mp hnd_app).2.2 a ha1 a ha2 rfl
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hdisj_list (List.mem_toFinset.mp hu1) (List.mem_toFinset.mp hu2)
  have hunion : A₁ ∪ A₂ = A := by
    ext u
    simp only [A₁, A₂, Finset.mem_union, List.mem_toFinset, ← List.mem_append,
      List.take_append_drop, hL_mem]
  have hcard1 : A₁.card = k := by
    rw [List.toFinset_card_of_nodup htake_nd, List.length_take, hL_len]; omega
  have hcard2 : A₂.card = A.card - k := by
    rw [List.toFinset_card_of_nodup hdrop_nd, List.length_drop, hL_len]
  have hle_M : ∀ u ∈ A₁, x u ≤ M := by
    intro u hu
    have hu' : u ∈ L.take k := List.mem_toFinset.mp hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu'
    rw [List.length_take] at hi
    have hi_lt : i < k := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hiL : i < L.length := hi_lt.trans hk_lt
    have hget : (L.take k)[i] = L[i]'hiL := List.getElem_take
    rw [hget]
    have hrel := List.pairwise_iff_getElem.mp hL_pw i k hiL hk_lt hi_lt
    rcases hrel with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hge_M : ∀ u ∈ A₂, M ≤ x u := by
    intro u hu
    have hu' : u ∈ L.drop k := List.mem_toFinset.mp hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu'
    rw [List.length_drop] at hi
    have hkiL : k + i < L.length := by omega
    have hget : (L.drop k)[i] = L[k + i]'hkiL := List.getElem_drop
    rw [hget]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp [M]
    · have hrel := List.pairwise_iff_getElem.mp hL_pw k (k + i) hk_lt hkiL (by omega)
      rcases hrel with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  exact ⟨A₁, A₂, M, hunion, hdisj, hcard1, hcard2, hle_M, hge_M⟩

/-- Comparison relation parameterized by `strict : Bool` (`<` when `true`, `≤` when `false`). -/
@[expose] def cmp1D (strict : Bool) (a b : ℝ) : Prop :=
  if strict then a < b else a ≤ b

/-- Strict branch of `cmp1D`. -/
@[simp] theorem cmp1D_true_iff (a b : ℝ) : cmp1D true a b ↔ a < b := by
  simp [cmp1D]

/-- Non-strict branch of `cmp1D`. -/
@[simp] theorem cmp1D_false_iff (a b : ℝ) : cmp1D false a b ↔ a ≤ b := by
  simp [cmp1D]

private lemma cmp1D_trans_left {strict : Bool} {a M b : ℝ} (h1 : a ≤ M) (h2 : cmp1D strict M b) :
    cmp1D strict a b := by
  cases strict <;> simp only [cmp1D, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> linarith

private lemma not_cmp1D_trans_left {strict : Bool} {M a b : ℝ}
    (h1 : M ≤ a) (h2 : ¬ cmp1D strict M b) : ¬ cmp1D strict a b := by
  cases strict <;> simp only [cmp1D, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> linarith

/-- **1D bipartite comparability decomposition (`[CY25, Theorem 8]`, `main.tex:837`)**:
for any disjoint `A, B ⊆ Fin n` and real keys `x, y : Fin n → ℝ`, the bipartite comparability graph
`cmp1D strict (x u) (y v)` has a biclique decomposition of size
`≤ (|A| + |B|) * (⌈log₂ |A|⌉ + 1)`. -/
theorem exists_bicliqueDecomp_bip1D {n : ℕ} (strict : Bool) (x y : Fin n → ℝ) :
    ∀ (m : ℕ) (A B : Finset (Fin n)) (hAB : Disjoint A B), A.card ≤ m →
      ∃ ℬ : List (Biclique (disjBipGraph A B hAB fun u v ↦ cmp1D strict (x u) (y v))),
        IsBicliqueDecomposition ℬ ∧
          bicliqueCoverSize ℬ ≤ (A.card + B.card) * (Nat.clog 2 A.card + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    intro A B hAB hAm
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      subst hAe
      refine ⟨[], (isBicliqueDecomposition_iff _).mpr fun u v huv ↦ ?_, by simp⟩
      rcases huv with ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> exact absurd h (Finset.notMem_empty _)
    · by_cases hA1 : A.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
        let B' := B.filter fun v ↦ cmp1D strict (x a) (y v)
        let G := disjBipGraph {a} B hAB fun u v ↦ cmp1D strict (x u) (y v)
        let bk : Biclique G :=
          { left := {a}
            right := B'
            disjoint := hAB.mono_right (Finset.filter_subset _ _)
            adj := fun u hu v hv ↦ by
              rw [Finset.mem_singleton.mp hu]
              obtain ⟨hvB, hcmp⟩ := Finset.mem_filter.mp hv
              exact Or.inl ⟨Finset.mem_singleton_self a, hvB, hcmp⟩ }
        refine ⟨[bk], (isBicliqueDecomposition_iff _).mpr fun u v huv ↦ ?_, ?_⟩
        · have hcov : bk.CoversEdge u v := by
            rw [Biclique.coversEdge_iff]
            rcases huv with ⟨hu, hv, hcmp⟩ | ⟨hu, hv, hcmp⟩
            · rw [Finset.mem_singleton.mp hu] at hcmp ⊢
              exact Or.inl ⟨Finset.mem_singleton_self a, Finset.mem_filter.mpr ⟨hv, hcmp⟩⟩
            · rw [Finset.mem_singleton.mp hv] at hcmp ⊢
              exact Or.inr ⟨Finset.mem_singleton_self a, Finset.mem_filter.mpr ⟨hu, hcmp⟩⟩
          simp [hcov]
        · have hle : B'.card ≤ B.card := Finset.card_filter_le _ _
          simp only [bicliqueCoverSize_cons, bicliqueCoverSize_nil, add_zero, biclique_size_eq,
            bk, Finset.card_singleton, Nat.clog_one_right, zero_add, mul_one]
          omega
      · have hA2 : 2 ≤ A.card := by omega
        obtain ⟨A₁, A₂, M, hAun, hAdisj, hA1c, hA2c, hleM, hgeM⟩ :=
          exists_half_split_fin A x hA2
        let B_lt := B.filter fun v ↦ ¬ cmp1D strict M (y v)
        let B_gt := B.filter fun v ↦ cmp1D strict M (y v)
        have hBdisj : Disjoint B_lt B_gt := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hBcard : B_lt.card + B_gt.card = B.card := by
          simpa only [B_lt, B_gt, add_comm] using
            Finset.card_filter_add_card_filter_not (s := B) (p := fun v ↦ cmp1D strict M (y v))
        have hA1_sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
        have hA2_sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
        have hBlt_sub : B_lt ⊆ B := Finset.filter_subset _ _
        have hBgt_sub : B_gt ⊆ B := Finset.filter_subset _ _
        have hD1l : Disjoint A₁ B_lt := hAB.mono hA1_sub hBlt_sub
        have hD1g : Disjoint A₁ B_gt := hAB.mono hA1_sub hBgt_sub
        have hD2g : Disjoint A₂ B_gt := hAB.mono hA2_sub hBgt_sub
        -- Subgraphs: full biclique `A₁ × B_gt`, recursive `A₁ × B_lt`, recursive `A₂ × B_gt`.
        let G := disjBipGraph A B hAB fun u v ↦ cmp1D strict (x u) (y v)
        let Hmid := disjBipGraph A₁ B_gt hD1g fun _ _ ↦ True
        let H1 := disjBipGraph A₁ B_lt hD1l fun u v ↦ cmp1D strict (x u) (y v)
        let H2 := disjBipGraph A₂ B_gt hD2g fun u v ↦ cmp1D strict (x u) (y v)
        have hHmid_le : Hmid ≤ G := fun u v h ↦ by
          rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · exact Or.inl ⟨hA1_sub h1, hBgt_sub h2,
              cmp1D_trans_left (hleM u h1) (Finset.mem_filter.mp h2).2⟩
          · exact Or.inr ⟨hBgt_sub h1, hA1_sub h2,
              cmp1D_trans_left (hleM v h2) (Finset.mem_filter.mp h1).2⟩
        have hH1_le : H1 ≤ G := fun u v h ↦ by
          rcases h with ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩
          · exact Or.inl ⟨hA1_sub h1, hBlt_sub h2, hc⟩
          · exact Or.inr ⟨hBlt_sub h1, hA1_sub h2, hc⟩
        have hH2_le : H2 ≤ G := fun u v h ↦ by
          rcases h with ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩
          · exact Or.inl ⟨hA2_sub h1, hBgt_sub h2, hc⟩
          · exact Or.inr ⟨hBgt_sub h1, hA2_sub h2, hc⟩
        have hrec_disj : ∀ u v, ¬ (H1.Adj u v ∧ H2.Adj u v) := fun u v ⟨h1, h2⟩ ↦ by
          rcases h1 with ⟨ha1, hb1, _⟩ | ⟨hb1, ha1, _⟩ <;>
          rcases h2 with ⟨ha2, hb2, _⟩ | ⟨hb2, ha2, _⟩
          · exact Finset.disjoint_left.mp hAdisj ha1 ha2
          · exact Finset.disjoint_left.mp hAB (hA1_sub ha1) (hBgt_sub hb2)
          · exact Finset.disjoint_left.mp hAB (hA2_sub ha2) (hBlt_sub hb1)
          · exact Finset.disjoint_left.mp hAdisj ha1 ha2
        let Hrec := H1 ⊔ H2
        have hHrec_le : Hrec ≤ G := sup_le hH1_le hH2_le
        have hmid_rec_disj : ∀ u v, ¬ (Hmid.Adj u v ∧ Hrec.Adj u v) := fun u v ⟨hm, hr⟩ ↦ by
          rcases hr with hr1 | hr2
          · rcases hm with ⟨ha1, hbg, _⟩ | ⟨hbg, ha1, _⟩ <;>
            rcases hr1 with ⟨ha1', hbl, _⟩ | ⟨hbl, ha1', _⟩
            · exact Finset.disjoint_left.mp hBdisj hbl hbg
            · exact Finset.disjoint_left.mp hAB (hA1_sub ha1) (hBlt_sub hbl)
            · exact Finset.disjoint_left.mp hAB (hA1_sub ha1') (hBgt_sub hbg)
            · exact Finset.disjoint_left.mp hBdisj hbl hbg
          · rcases hm with ⟨ha1, hbg, _⟩ | ⟨hbg, ha1, _⟩ <;>
            rcases hr2 with ⟨ha2, hbg', _⟩ | ⟨hbg', ha2, _⟩
            · exact Finset.disjoint_left.mp hAdisj ha1 ha2
            · exact Finset.disjoint_left.mp hAB (hA1_sub ha1) (hBgt_sub hbg')
            · exact Finset.disjoint_left.mp hAB (hA2_sub ha2) (hBgt_sub hbg)
            · exact Finset.disjoint_left.mp hAdisj ha1 ha2
        have hcov : ∀ u v, G.Adj u v → Hmid.Adj u v ∨ Hrec.Adj u v := fun u v huv ↦ by
          rcases huv with ⟨huA, hvB, hcmp⟩ | ⟨huB, hvA, hcmp⟩
          · rw [← hAun, Finset.mem_union] at huA
            by_cases hv : cmp1D strict M (y v)
            · have hvgt : v ∈ B_gt := Finset.mem_filter.mpr ⟨hvB, hv⟩
              rcases huA with hu1 | hu2
              · exact Or.inl (Or.inl ⟨hu1, hvgt, trivial⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨hu2, hvgt, hcmp⟩))
            · have hvlt : v ∈ B_lt := Finset.mem_filter.mpr ⟨hvB, hv⟩
              rcases huA with hu1 | hu2
              · exact Or.inr (Or.inl (Or.inl ⟨hu1, hvlt, hcmp⟩))
              · exact absurd hcmp (not_cmp1D_trans_left (hgeM u hu2) hv)
          · rw [← hAun, Finset.mem_union] at hvA
            by_cases hu : cmp1D strict M (y u)
            · have hugt : u ∈ B_gt := Finset.mem_filter.mpr ⟨huB, hu⟩
              rcases hvA with hv1 | hv2
              · exact Or.inl (Or.inr ⟨hugt, hv1, trivial⟩)
              · exact Or.inr (Or.inr (Or.inr ⟨hugt, hv2, hcmp⟩))
            · have hult : u ∈ B_lt := Finset.mem_filter.mpr ⟨huB, hu⟩
              rcases hvA with hv1 | hv2
              · exact Or.inr (Or.inl (Or.inr ⟨hult, hv1, hcmp⟩))
              · exact absurd hcmp (not_cmp1D_trans_left (hgeM v hv2) hu)
        have hrec1 := ih A₁.card (by omega) A₁ B_lt hD1l le_rfl
        have hrec2 := ih A₂.card (by omega) A₂ B_gt hD2g le_rfl
        have hDrec := exists_bicliqueDecomp_union_disjoint (G := Hrec) le_sup_left le_sup_right
          (fun _ _ h ↦ h) hrec_disj hrec1 hrec2
        have hDmid := exists_bicliqueDecomp_fullBip A₁ B_gt hD1g
        obtain ⟨ℬ, hdec, hsize⟩ := exists_bicliqueDecomp_union_disjoint (G := G)
          hHmid_le hHrec_le hcov hmid_rec_disj hDmid hDrec
        refine ⟨ℬ, hdec, hsize.trans ?_⟩
        have hc1 : Nat.clog 2 A₁.card + 1 ≤ Nat.clog 2 A.card := by
          rw [hA1c]; exact clog_div_two_add_one_le hA2
        have hc2 : Nat.clog 2 A₂.card + 1 ≤ Nat.clog 2 A.card := by
          have : A₂.card = (A.card + 1) / 2 := by omega
          rw [this]; exact clog_half_add_one_le hA2
        have hmid_le : A₁.card + B_gt.card ≤ A.card + B.card := by
          have : A₁.card ≤ A.card := by omega
          have : B_gt.card ≤ B.card := by omega
          omega
        have hsum_ab : (A₁.card + B_lt.card) + (A₂.card + B_gt.card) = A.card + B.card := by omega
        calc (A₁.card + B_gt.card) +
              ((A₁.card + B_lt.card) * (Nat.clog 2 A₁.card + 1) +
               (A₂.card + B_gt.card) * (Nat.clog 2 A₂.card + 1))
            ≤ (A.card + B.card) +
              ((A₁.card + B_lt.card) * Nat.clog 2 A.card +
               (A₂.card + B_gt.card) * Nat.clog 2 A.card) := by
              have h1 := Nat.mul_le_mul_left (A₁.card + B_lt.card) hc1
              have h2 := Nat.mul_le_mul_left (A₂.card + B_gt.card) hc2
              omega
          _ = (A.card + B.card) +
              ((A₁.card + B_lt.card) + (A₂.card + B_gt.card)) * Nat.clog 2 A.card := by ring
          _ = (A.card + B.card) * (Nat.clog 2 A.card + 1) := by rw [hsum_ab]; ring

/-- **2D bipartite comparability decomposition (`[CY25, Theorem 8]`, `main.tex:838`)**:
for any disjoint `A, B ⊆ Fin n` and two pairs of real keys `(x₁, y₁)` and `(x₂, y₂)`, the
bipartite 2D comparability graph `cmp1D s₁ (x₁ u) (y₁ v) ∧ cmp1D s₂ (x₂ u) (y₂ v)` has a biclique
decomposition of size `≤ (|A| + |B|) * (⌈log₂ |A|⌉ + 1) ^ 2`. -/
theorem exists_bicliqueDecomp_bip2D {n : ℕ} (s₁ s₂ : Bool)
    (x₁ y₁ x₂ y₂ : Fin n → ℝ) :
    ∀ (m : ℕ) (A B : Finset (Fin n)) (hAB : Disjoint A B), A.card ≤ m →
      ∃ ℬ : List (Biclique (disjBipGraph A B hAB fun u v ↦
          cmp1D s₁ (x₁ u) (y₁ v) ∧ cmp1D s₂ (x₂ u) (y₂ v))),
        IsBicliqueDecomposition ℬ ∧
          bicliqueCoverSize ℬ ≤ (A.card + B.card) * (Nat.clog 2 A.card + 1) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    intro A B hAB hAm
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      subst hAe
      refine ⟨[], (isBicliqueDecomposition_iff _).mpr fun u v huv ↦ ?_, by simp⟩
      rcases huv with ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> exact absurd h (Finset.notMem_empty _)
    · by_cases hA1 : A.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
        let B' := B.filter fun v ↦ cmp1D s₁ (x₁ a) (y₁ v) ∧ cmp1D s₂ (x₂ a) (y₂ v)
        let G := disjBipGraph {a} B hAB fun u v ↦
          cmp1D s₁ (x₁ u) (y₁ v) ∧ cmp1D s₂ (x₂ u) (y₂ v)
        let bk : Biclique G :=
          { left := {a}
            right := B'
            disjoint := hAB.mono_right (Finset.filter_subset _ _)
            adj := fun u hu v hv ↦ by
              rw [Finset.mem_singleton.mp hu]
              obtain ⟨hvB, hcmp⟩ := Finset.mem_filter.mp hv
              exact Or.inl ⟨Finset.mem_singleton_self a, hvB, hcmp⟩ }
        refine ⟨[bk], (isBicliqueDecomposition_iff _).mpr fun u v huv ↦ ?_, ?_⟩
        · have hcov : bk.CoversEdge u v := by
            rw [Biclique.coversEdge_iff]
            rcases huv with ⟨hu, hv, hcmp⟩ | ⟨hu, hv, hcmp⟩
            · rw [Finset.mem_singleton.mp hu] at hcmp ⊢
              exact Or.inl ⟨Finset.mem_singleton_self a, Finset.mem_filter.mpr ⟨hv, hcmp⟩⟩
            · rw [Finset.mem_singleton.mp hv] at hcmp ⊢
              exact Or.inr ⟨Finset.mem_singleton_self a, Finset.mem_filter.mpr ⟨hu, hcmp⟩⟩
          simp [hcov]
        · have hle : B'.card ≤ B.card := Finset.card_filter_le _ _
          simp only [bicliqueCoverSize_cons, bicliqueCoverSize_nil, add_zero, biclique_size_eq,
            bk, Finset.card_singleton, Nat.clog_one_right, zero_add, one_pow, mul_one]
          omega
      · have hA2 : 2 ≤ A.card := by omega
        obtain ⟨A₁, A₂, M, hAun, hAdisj, hA1c, hA2c, hleM, hgeM⟩ :=
          exists_half_split_fin A x₁ hA2
        let B_lt := B.filter fun v ↦ ¬ cmp1D s₁ M (y₁ v)
        let B_gt := B.filter fun v ↦ cmp1D s₁ M (y₁ v)
        have hBdisj : Disjoint B_lt B_gt := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hBcard : B_lt.card + B_gt.card = B.card := by
          simpa only [B_lt, B_gt, add_comm] using
            Finset.card_filter_add_card_filter_not (s := B) (p := fun v ↦ cmp1D s₁ M (y₁ v))
        have hA1_sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
        have hA2_sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
        have hBlt_sub : B_lt ⊆ B := Finset.filter_subset _ _
        have hBgt_sub : B_gt ⊆ B := Finset.filter_subset _ _
        have hD1l : Disjoint A₁ B_lt := hAB.mono hA1_sub hBlt_sub
        have hD1g : Disjoint A₁ B_gt := hAB.mono hA1_sub hBgt_sub
        have hD2g : Disjoint A₂ B_gt := hAB.mono hA2_sub hBgt_sub
        let G := disjBipGraph A B hAB fun u v ↦
          cmp1D s₁ (x₁ u) (y₁ v) ∧ cmp1D s₂ (x₂ u) (y₂ v)
        let Hmid := disjBipGraph A₁ B_gt hD1g fun u v ↦ cmp1D s₂ (x₂ u) (y₂ v)
        let H1 := disjBipGraph A₁ B_lt hD1l fun u v ↦
          cmp1D s₁ (x₁ u) (y₁ v) ∧ cmp1D s₂ (x₂ u) (y₂ v)
        let H2 := disjBipGraph A₂ B_gt hD2g fun u v ↦
          cmp1D s₁ (x₁ u) (y₁ v) ∧ cmp1D s₂ (x₂ u) (y₂ v)
        have hHmid_le : Hmid ≤ G := fun u v h ↦ by
          rcases h with ⟨h1, h2, hc2⟩ | ⟨h1, h2, hc2⟩
          · exact Or.inl ⟨hA1_sub h1, hBgt_sub h2,
              cmp1D_trans_left (hleM u h1) (Finset.mem_filter.mp h2).2, hc2⟩
          · exact Or.inr ⟨hBgt_sub h1, hA1_sub h2,
              cmp1D_trans_left (hleM v h2) (Finset.mem_filter.mp h1).2, hc2⟩
        have hH1_le : H1 ≤ G := fun u v h ↦ by
          rcases h with ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩
          · exact Or.inl ⟨hA1_sub h1, hBlt_sub h2, hc⟩
          · exact Or.inr ⟨hBlt_sub h1, hA1_sub h2, hc⟩
        have hH2_le : H2 ≤ G := fun u v h ↦ by
          rcases h with ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩
          · exact Or.inl ⟨hA2_sub h1, hBgt_sub h2, hc⟩
          · exact Or.inr ⟨hBgt_sub h1, hA2_sub h2, hc⟩
        have hrec_disj : ∀ u v, ¬ (H1.Adj u v ∧ H2.Adj u v) := fun u v ⟨h1, h2⟩ ↦ by
          rcases h1 with ⟨ha1, hb1, _⟩ | ⟨hb1, ha1, _⟩ <;>
          rcases h2 with ⟨ha2, hb2, _⟩ | ⟨hb2, ha2, _⟩
          · exact Finset.disjoint_left.mp hAdisj ha1 ha2
          · exact Finset.disjoint_left.mp hAB (hA1_sub ha1) (hBgt_sub hb2)
          · exact Finset.disjoint_left.mp hAB (hA2_sub ha2) (hBlt_sub hb1)
          · exact Finset.disjoint_left.mp hAdisj ha1 ha2
        let Hrec := H1 ⊔ H2
        have hHrec_le : Hrec ≤ G := sup_le hH1_le hH2_le
        have hmid_rec_disj : ∀ u v, ¬ (Hmid.Adj u v ∧ Hrec.Adj u v) := fun u v ⟨hm, hr⟩ ↦ by
          rcases hr with hr1 | hr2
          · rcases hm with ⟨ha1, hbg, _⟩ | ⟨hbg, ha1, _⟩ <;>
            rcases hr1 with ⟨ha1', hbl, _⟩ | ⟨hbl, ha1', _⟩
            · exact Finset.disjoint_left.mp hBdisj hbl hbg
            · exact Finset.disjoint_left.mp hAB (hA1_sub ha1) (hBlt_sub hbl)
            · exact Finset.disjoint_left.mp hAB (hA1_sub ha1') (hBgt_sub hbg)
            · exact Finset.disjoint_left.mp hBdisj hbl hbg
          · rcases hm with ⟨ha1, hbg, _⟩ | ⟨hbg, ha1, _⟩ <;>
            rcases hr2 with ⟨ha2, hbg', _⟩ | ⟨hbg', ha2, _⟩
            · exact Finset.disjoint_left.mp hAdisj ha1 ha2
            · exact Finset.disjoint_left.mp hAB (hA1_sub ha1) (hBgt_sub hbg')
            · exact Finset.disjoint_left.mp hAB (hA2_sub ha2) (hBgt_sub hbg)
            · exact Finset.disjoint_left.mp hAdisj ha1 ha2
        have hcov : ∀ u v, G.Adj u v → Hmid.Adj u v ∨ Hrec.Adj u v := fun u v huv ↦ by
          rcases huv with ⟨huA, hvB, hc1, hc2⟩ | ⟨huB, hvA, hc1, hc2⟩
          · rw [← hAun, Finset.mem_union] at huA
            by_cases hv : cmp1D s₁ M (y₁ v)
            · have hvgt : v ∈ B_gt := Finset.mem_filter.mpr ⟨hvB, hv⟩
              rcases huA with hu1 | hu2
              · exact Or.inl (Or.inl ⟨hu1, hvgt, hc2⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨hu2, hvgt, hc1, hc2⟩))
            · have hvlt : v ∈ B_lt := Finset.mem_filter.mpr ⟨hvB, hv⟩
              rcases huA with hu1 | hu2
              · exact Or.inr (Or.inl (Or.inl ⟨hu1, hvlt, hc1, hc2⟩))
              · exact absurd hc1 (not_cmp1D_trans_left (hgeM u hu2) hv)
          · rw [← hAun, Finset.mem_union] at hvA
            by_cases hu : cmp1D s₁ M (y₁ u)
            · have hugt : u ∈ B_gt := Finset.mem_filter.mpr ⟨huB, hu⟩
              rcases hvA with hv1 | hv2
              · exact Or.inl (Or.inr ⟨hugt, hv1, hc2⟩)
              · exact Or.inr (Or.inr (Or.inr ⟨hugt, hv2, hc1, hc2⟩))
            · have hult : u ∈ B_lt := Finset.mem_filter.mpr ⟨huB, hu⟩
              rcases hvA with hv1 | hv2
              · exact Or.inr (Or.inl (Or.inr ⟨hult, hv1, hc1, hc2⟩))
              · exact absurd hc1 (not_cmp1D_trans_left (hgeM v hv2) hu)
        have hDmid := exists_bicliqueDecomp_bip1D s₂ x₂ y₂ A₁.card A₁ B_gt hD1g le_rfl
        have hrec1 := ih A₁.card (by omega) A₁ B_lt hD1l le_rfl
        have hrec2 := ih A₂.card (by omega) A₂ B_gt hD2g le_rfl
        have hDrec := exists_bicliqueDecomp_union_disjoint (G := Hrec) le_sup_left le_sup_right
          (fun _ _ h ↦ h) hrec_disj hrec1 hrec2
        obtain ⟨ℬ, hdec, hsize⟩ := exists_bicliqueDecomp_union_disjoint (G := G)
          hHmid_le hHrec_le hcov hmid_rec_disj hDmid hDrec
        refine ⟨ℬ, hdec, hsize.trans ?_⟩
        have hc1 : Nat.clog 2 A₁.card + 1 ≤ Nat.clog 2 A.card := by
          rw [hA1c]; exact clog_div_two_add_one_le hA2
        have hc2 : Nat.clog 2 A₂.card + 1 ≤ Nat.clog 2 A.card := by
          have : A₂.card = (A.card + 1) / 2 := by omega
          rw [this]; exact clog_half_add_one_le hA2
        have hmid_le : A₁.card + B_gt.card ≤ A.card + B.card := by omega
        have hsum_ab : (A₁.card + B_lt.card) + (A₂.card + B_gt.card) = A.card + B.card := by omega
        have h1sq : (Nat.clog 2 A₁.card + 1) ^ 2 ≤ Nat.clog 2 A.card * (Nat.clog 2 A.card + 1) := by
          nlinarith
        have h2sq : (Nat.clog 2 A₂.card + 1) ^ 2 ≤ Nat.clog 2 A.card * (Nat.clog 2 A.card + 1) := by
          nlinarith
        have hmid_bd : (A₁.card + B_gt.card) * (Nat.clog 2 A₁.card + 1) ≤
            (A.card + B.card) * (Nat.clog 2 A.card + 1) :=
          Nat.mul_le_mul hmid_le (by omega)
        calc (A₁.card + B_gt.card) * (Nat.clog 2 A₁.card + 1) +
              ((A₁.card + B_lt.card) * (Nat.clog 2 A₁.card + 1) ^ 2 +
               (A₂.card + B_gt.card) * (Nat.clog 2 A₂.card + 1) ^ 2)
            ≤ (A.card + B.card) * (Nat.clog 2 A.card + 1) +
              ((A₁.card + B_lt.card) * (Nat.clog 2 A.card * (Nat.clog 2 A.card + 1)) +
               (A₂.card + B_gt.card) * (Nat.clog 2 A.card * (Nat.clog 2 A.card + 1))) := by
              have hm1 := Nat.mul_le_mul_left (A₁.card + B_lt.card) h1sq
              have hm2 := Nat.mul_le_mul_left (A₂.card + B_gt.card) h2sq
              omega
          _ = (A.card + B.card) * (Nat.clog 2 A.card + 1) +
              ((A₁.card + B_lt.card) + (A₂.card + B_gt.card)) *
                (Nat.clog 2 A.card * (Nat.clog 2 A.card + 1)) := by ring
          _ = (A.card + B.card) * (Nat.clog 2 A.card + 1) ^ 2 := by rw [hsum_ab]; ring

/-- Clique on a subset `S ⊆ Fin n`. -/
@[expose] def cliqueOn {n : ℕ} (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h rfl⟩

/-- Every clique on `S ⊆ Fin n` has a biclique decomposition of size `≤ |S| * ⌈log₂ |S|⌉`
(`main.tex:831`). -/
theorem exists_bicliqueDecomp_clique {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      ∃ ℬ : List (Biclique (cliqueOn S)),
        IsBicliqueDecomposition ℬ ∧ bicliqueCoverSize ℬ ≤ S.card * Nat.clog 2 S.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm
    by_cases hS2 : S.card < 2
    · refine ⟨[], (isBicliqueDecomposition_iff _).mpr fun u v ⟨hu, hv, hne⟩ ↦ ?_, by simp⟩
      have hcard2 : 2 ≤ S.card :=
        Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
      omega
    · have hge2 : 2 ≤ S.card := by omega
      obtain ⟨S₁, S₂, _, hSun, hSdisj, hS1c, hS2c, _, _⟩ :=
        exists_half_split_fin S (fun _ ↦ 0) hge2
      have hS1_sub : S₁ ⊆ S := hSun ▸ Finset.subset_union_left
      have hS2_sub : S₂ ⊆ S := hSun ▸ Finset.subset_union_right
      let G := cliqueOn S
      let Hmid := disjBipGraph S₁ S₂ hSdisj fun _ _ ↦ True
      let H1 := cliqueOn S₁
      let H2 := cliqueOn S₂
      have hHmid_le : Hmid ≤ G := fun u v h ↦ by
        rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact ⟨hS1_sub h1, hS2_sub h2, fun heq ↦ Finset.disjoint_left.mp hSdisj h1 (heq ▸ h2)⟩
        · exact ⟨hS2_sub h1, hS1_sub h2, fun heq ↦ Finset.disjoint_left.mp hSdisj h2 (heq ▸ h1)⟩
      have hH1_le : H1 ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hS1_sub h1, hS1_sub h2, h3⟩
      have hH2_le : H2 ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hS2_sub h1, hS2_sub h2, h3⟩
      have h12_disj : ∀ u v, ¬ (H1.Adj u v ∧ H2.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦
        Finset.disjoint_left.mp hSdisj h1.1 h2.1
      let Hrec := H1 ⊔ H2
      have hmid_rec_disj : ∀ u v, ¬ (Hmid.Adj u v ∧ Hrec.Adj u v) := fun _ _ ⟨hm, hr⟩ ↦ by
        rcases hr with h1 | h2 <;> rcases hm with ⟨a, b, _⟩ | ⟨a, b, _⟩
        · exact Finset.disjoint_left.mp hSdisj h1.2.1 b
        · exact Finset.disjoint_left.mp hSdisj h1.1 a
        · exact Finset.disjoint_left.mp hSdisj a h2.1
        · exact Finset.disjoint_left.mp hSdisj b h2.2.1
      have hcov : ∀ u v, G.Adj u v → Hmid.Adj u v ∨ Hrec.Adj u v := fun u v ⟨hu, hv, hne⟩ ↦ by
        rw [← hSun, Finset.mem_union] at hu hv
        rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
        · exact Or.inr (Or.inl ⟨hu1, hv1, hne⟩)
        · exact Or.inl (Or.inl ⟨hu1, hv2, trivial⟩)
        · exact Or.inl (Or.inr ⟨hu2, hv1, trivial⟩)
        · exact Or.inr (Or.inr ⟨hu2, hv2, hne⟩)
      have hDmid := exists_bicliqueDecomp_fullBip S₁ S₂ hSdisj
      have hrec1 := ih S₁.card (by omega) S₁ le_rfl
      have hrec2 := ih S₂.card (by omega) S₂ le_rfl
      have hDrec := exists_bicliqueDecomp_union_disjoint (G := Hrec) le_sup_left le_sup_right
        (fun _ _ h ↦ h) h12_disj hrec1 hrec2
      obtain ⟨ℬ, hdec, hsize⟩ := exists_bicliqueDecomp_union_disjoint (G := G)
        hHmid_le (sup_le hH1_le hH2_le) hcov hmid_rec_disj hDmid hDrec
      refine ⟨ℬ, hdec, hsize.trans ?_⟩
      have hc1 : Nat.clog 2 S₁.card + 1 ≤ Nat.clog 2 S.card := by
        rw [hS1c]; exact clog_div_two_add_one_le hge2
      have hc2 : Nat.clog 2 S₂.card + 1 ≤ Nat.clog 2 S.card := by
        have : S₂.card = (S.card + 1) / 2 := by omega
        rw [this]; exact clog_half_add_one_le hge2
      have hsum : S₁.card + S₂.card = S.card := by omega
      have hmul1 : S₁.card * Nat.clog 2 S₁.card + S₁.card ≤ S₁.card * Nat.clog 2 S.card := by
        calc S₁.card * Nat.clog 2 S₁.card + S₁.card
            = S₁.card * (Nat.clog 2 S₁.card + 1) := by ring
          _ ≤ S₁.card * Nat.clog 2 S.card := Nat.mul_le_mul_left _ hc1
      have hmul2 : S₂.card * Nat.clog 2 S₂.card + S₂.card ≤ S₂.card * Nat.clog 2 S.card := by
        calc S₂.card * Nat.clog 2 S₂.card + S₂.card
            = S₂.card * (Nat.clog 2 S₂.card + 1) := by ring
          _ ≤ S₂.card * Nat.clog 2 S.card := Nat.mul_le_mul_left _ hc2
      have hdist : S₁.card * Nat.clog 2 S.card + S₂.card * Nat.clog 2 S.card =
          S.card * Nat.clog 2 S.card := by rw [← Nat.add_mul, hsum]
      omega

/-- 2D comparability (permutation) graph on `S ⊆ Fin n`: `u` and `v` are adjacent iff
`x u < x v ∧ y u < y v` or `x v < x u ∧ y v < y u`. -/
@[expose] def perm2DGraph {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → ℝ) : SimpleGraph (Fin n) where
  Adj u v := u ∈ S ∧ v ∈ S ∧ ((x u < x v ∧ y u < y v) ∨ (x v < x u ∧ y v < y u))
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

/-- Every 2D comparability (permutation) graph on `S ⊆ Fin n` has a biclique decomposition of size
`≤ 2 * |S| * (⌈log₂ |S|⌉ + 1) ^ 2` (`[CY25, Theorem 9]`, `main.tex:832`). -/
theorem exists_bicliqueDecomp_perm2D {n : ℕ} (x y : Fin n → ℝ) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      ∃ ℬ : List (Biclique (perm2DGraph S x y)),
        IsBicliqueDecomposition ℬ ∧
          bicliqueCoverSize ℬ ≤ 2 * S.card * (Nat.clog 2 S.card + 1) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    intro S hSm
    by_cases hS2 : S.card < 2
    · refine ⟨[], (isBicliqueDecomposition_iff _).mpr fun u v ⟨hu, hv, hxy⟩ ↦ ?_, by simp⟩
      have hne : u ≠ v := fun h ↦ by
        subst h; rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h
      have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
      omega
    · have hge2 : 2 ≤ S.card := by omega
      obtain ⟨S₁, S₂, M, hSun, _, hS1c, hS2c, hleM, hgeM⟩ := exists_half_split_fin S x hge2
      let S_lt := S.filter fun u ↦ x u < M
      let S_eq := S.filter fun u ↦ x u = M
      let S_gt := S.filter fun u ↦ M < x u
      have hlt_sub_S1 : S_lt ⊆ S₁ := by
        intro u hu
        obtain ⟨huS, hlt⟩ := Finset.mem_filter.mp hu
        rw [← hSun, Finset.mem_union] at huS
        exact huS.resolve_right fun hu2 ↦ not_le_of_gt hlt (hgeM u hu2)
      have hgt_sub_S2 : S_gt ⊆ S₂ := by
        intro u hu
        obtain ⟨huS, hgt⟩ := Finset.mem_filter.mp hu
        rw [← hSun, Finset.mem_union] at huS
        exact huS.resolve_left fun hu1 ↦ not_le_of_gt hgt (hleM u hu1)
      have hlt_c : S_lt.card ≤ S.card / 2 := (Finset.card_le_card hlt_sub_S1).trans hS1c.le
      have hgt_c : S_gt.card ≤ (S.card + 1) / 2 :=
        (Finset.card_le_card hgt_sub_S2).trans (by omega)
      have hdisj_lg : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]; intro u h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hdisj_le : Disjoint S_lt S_eq := by
        rw [Finset.disjoint_left]; intro u h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hdisj_eg : Disjoint S_eq S_gt := by
        rw [Finset.disjoint_left]; intro u h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hdisj_l_eg : Disjoint S_lt (S_eq ∪ S_gt) := Finset.disjoint_union_right.mpr
        ⟨hdisj_le, hdisj_lg⟩
      have hcard_un : S_lt.card + (S_eq ∪ S_gt).card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj_l_eg]
        congr 1; ext u
        simp only [Finset.mem_union, S_lt, S_eq, S_gt, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy (x u) M with h1 | h1 | h1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr (Or.inl ⟨h, h1⟩)
          · exact Or.inr (Or.inr ⟨h, h1⟩)
      have hcard_eg : S_eq.card + S_gt.card = (S_eq ∪ S_gt).card :=
        (Finset.card_union_of_disjoint hdisj_eg).symm
      have hlt_sub : S_lt ⊆ S := Finset.filter_subset _ _
      have heq_sub : S_eq ⊆ S := Finset.filter_subset _ _
      have hgt_sub : S_gt ⊆ S := Finset.filter_subset _ _
      have heg_sub : S_eq ∪ S_gt ⊆ S := Finset.union_subset heq_sub hgt_sub
      -- Partition `perm2DGraph S x y` into 4 edge-disjoint subgraphs:
      -- `H_lt_eg` (1D), `H_eq_gt` (1D), `H_lt` (rec), `H_gt` (rec).
      let G := perm2DGraph S x y
      let H_lt_eg := disjBipGraph S_lt (S_eq ∪ S_gt) hdisj_l_eg fun u v ↦ cmp1D true (y u) (y v)
      let H_eq_gt := disjBipGraph S_eq S_gt hdisj_eg fun u v ↦ cmp1D true (y u) (y v)
      let H_lt := perm2DGraph S_lt x y
      let H_gt := perm2DGraph S_gt x y
      have hx_lt_eg : ∀ u ∈ S_lt, ∀ v ∈ S_eq ∪ S_gt, x u < x v := fun u hu v hv ↦ by
        have h1 := (Finset.mem_filter.mp hu).2
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · linarith [(Finset.mem_filter.mp hv1).2]
        · linarith [(Finset.mem_filter.mp hv2).2]
      have hx_eq_gt : ∀ u ∈ S_eq, ∀ v ∈ S_gt, x u < x v := fun u hu v hv ↦ by
        linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      have h1_le : H_lt_eg ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, hy⟩ | ⟨hu, hv, hy⟩
        · exact ⟨hlt_sub hu, heg_sub hv, Or.inl ⟨hx_lt_eg u hu v hv, hy⟩⟩
        · exact ⟨heg_sub hu, hlt_sub hv, Or.inr ⟨hx_lt_eg v hv u hu, hy⟩⟩
      have h2_le : H_eq_gt ≤ G := fun u v h ↦ by
        rcases h with ⟨hu, hv, hy⟩ | ⟨hu, hv, hy⟩
        · exact ⟨heq_sub hu, hgt_sub hv, Or.inl ⟨hx_eq_gt u hu v hv, hy⟩⟩
        · exact ⟨hgt_sub hu, heq_sub hv, Or.inr ⟨hx_eq_gt v hv u hu, hy⟩⟩
      have h3_le : H_lt ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hlt_sub h1, hlt_sub h2, h3⟩
      have h4_le : H_gt ≤ G := fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨hgt_sub h1, hgt_sub h2, h3⟩
      have hcross_disj : ∀ u v, ¬ (H_lt_eg.Adj u v ∧ H_eq_gt.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦ by
        rcases h1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases h2 with ⟨c, d, _⟩ | ⟨c, d, _⟩
        · exact Finset.disjoint_left.mp hdisj_le a c
        · exact Finset.disjoint_left.mp hdisj_lg a c
        · exact Finset.disjoint_left.mp hdisj_lg b d
        · exact Finset.disjoint_left.mp hdisj_le b d
      have hrec_disj : ∀ u v, ¬ (H_lt.Adj u v ∧ H_gt.Adj u v) := fun _ _ ⟨h1, h2⟩ ↦
        Finset.disjoint_left.mp hdisj_lg h1.1 h2.1
      let Hcross := H_lt_eg ⊔ H_eq_gt
      let Hrec := H_lt ⊔ H_gt
      have hcr_disj : ∀ u v, ¬ (Hcross.Adj u v ∧ Hrec.Adj u v) := fun _ _ ⟨hc, hr⟩ ↦ by
        rcases hc with h1 | h2 <;> rcases hr with h3 | h4
        · rcases h1 with ⟨_, b, _⟩ | ⟨a, _, _⟩
          · exact Finset.disjoint_left.mp hdisj_l_eg h3.2.1 b
          · exact Finset.disjoint_left.mp hdisj_l_eg h3.1 a
        · rcases h1 with ⟨a, _, _⟩ | ⟨_, b, _⟩
          · exact Finset.disjoint_left.mp hdisj_lg a h4.1
          · exact Finset.disjoint_left.mp hdisj_lg b h4.2.1
        · rcases h2 with ⟨a, _, _⟩ | ⟨_, b, _⟩
          · exact Finset.disjoint_left.mp hdisj_le h3.1 a
          · exact Finset.disjoint_left.mp hdisj_le h3.2.1 b
        · rcases h2 with ⟨a, _, _⟩ | ⟨_, b, _⟩
          · exact Finset.disjoint_left.mp hdisj_eg a h4.1
          · exact Finset.disjoint_left.mp hdisj_eg b h4.2.1
      have hcov : ∀ u v, G.Adj u v → Hcross.Adj u v ∨ Hrec.Adj u v := fun u v ⟨hu, hv, hxy⟩ ↦ by
        rcases lt_trichotomy (x u) M with hu1 | hu1 | hu1 <;>
        rcases lt_trichotomy (x v) M with hv1 | hv1 | hv1
        · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩,
            Finset.mem_filter.mpr ⟨hv, hv1⟩, hxy⟩)
        · have hy : y u < y v := by rcases hxy with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; linarith]
          exact Or.inl (Or.inl (Or.inl ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩,
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv1⟩), hy⟩))
        · have hy : y u < y v := by rcases hxy with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; linarith]
          exact Or.inl (Or.inl (Or.inl ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hv1⟩), hy⟩))
        · have hy : y v < y u := by rcases hxy with ⟨h, _⟩ | ⟨_, h⟩ <;> [linarith; exact h]
          exact Or.inl (Or.inl (Or.inr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu1⟩),
            Finset.mem_filter.mpr ⟨hv, hv1⟩, hy⟩))
        · exfalso; rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        · have hy : y u < y v := by rcases hxy with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; linarith]
          exact Or.inl (Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩,
            Finset.mem_filter.mpr ⟨hv, hv1⟩, hy⟩))
        · have hy : y v < y u := by rcases hxy with ⟨h, _⟩ | ⟨_, h⟩ <;> [linarith; exact h]
          exact Or.inl (Or.inl (Or.inr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hu1⟩),
            Finset.mem_filter.mpr ⟨hv, hv1⟩, hy⟩))
        · have hy : y v < y u := by rcases hxy with ⟨h, _⟩ | ⟨_, h⟩ <;> [linarith; exact h]
          exact Or.inl (Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩,
            Finset.mem_filter.mpr ⟨hv, hv1⟩, hy⟩))
        · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩,
            Finset.mem_filter.mpr ⟨hv, hv1⟩, hxy⟩)
      have hD1 := exists_bicliqueDecomp_bip1D true y y S_lt.card S_lt (S_eq ∪ S_gt)
        hdisj_l_eg le_rfl
      have hD2 := exists_bicliqueDecomp_bip1D true y y S_eq.card S_eq S_gt hdisj_eg le_rfl
      have hDcross := exists_bicliqueDecomp_union_disjoint (G := Hcross) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hcross_disj hD1 hD2
      have hD3 := ih S_lt.card (by omega) S_lt le_rfl
      have hD4 := ih S_gt.card (by omega) S_gt le_rfl
      have hDrec := exists_bicliqueDecomp_union_disjoint (G := Hrec) le_sup_left le_sup_right
        (fun _ _ h ↦ h) hrec_disj hD3 hD4
      obtain ⟨ℬ, hdec, hsize⟩ := exists_bicliqueDecomp_union_disjoint (G := G)
        (sup_le h1_le h2_le) (sup_le h3_le h4_le) hcov hcr_disj hDcross hDrec
      refine ⟨ℬ, hdec, hsize.trans ?_⟩
      have hc_lt : Nat.clog 2 S_lt.card + 1 ≤ Nat.clog 2 S.card :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hlt_c) 1).trans (clog_div_two_add_one_le hge2)
      have hc_gt : Nat.clog 2 S_gt.card + 1 ≤ Nat.clog 2 S.card :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 hgt_c) 1).trans (clog_half_add_one_le hge2)
      have hc_eq : Nat.clog 2 S_eq.card ≤ Nat.clog 2 S.card :=
        Nat.clog_mono_right 2 (Finset.card_le_card heq_sub)
      have hcross_bd :
          (S_lt.card + (S_eq ∪ S_gt).card) * (Nat.clog 2 S_lt.card + 1) +
          (S_eq.card + S_gt.card) * (Nat.clog 2 S_eq.card + 1) ≤
          2 * S.card * (Nat.clog 2 S.card + 1) := by
        have h1 : (S_lt.card + (S_eq ∪ S_gt).card) * (Nat.clog 2 S_lt.card + 1) ≤
            S.card * (Nat.clog 2 S.card + 1) := by
          rw [hcard_un]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : (S_eq.card + S_gt.card) * (Nat.clog 2 S_eq.card + 1) ≤
            S.card * (Nat.clog 2 S.card + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2m : S.card * (Nat.clog 2 S.card + 1) + S.card * (Nat.clog 2 S.card + 1) =
            2 * S.card * (Nat.clog 2 S.card + 1) := by ring
        omega
      have hrec_bd :
          2 * S_lt.card * (Nat.clog 2 S_lt.card + 1) ^ 2 +
          2 * S_gt.card * (Nat.clog 2 S_gt.card + 1) ^ 2 ≤
          2 * S.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by
        have hsq1 : (Nat.clog 2 S_lt.card + 1) ^ 2 ≤ Nat.clog 2 S.card * (Nat.clog 2 S.card + 1) :=
          by nlinarith
        have hsq2 : (Nat.clog 2 S_gt.card + 1) ^ 2 ≤ Nat.clog 2 S.card * (Nat.clog 2 S.card + 1) :=
          by nlinarith
        have hm1 : 2 * S_lt.card * (Nat.clog 2 S_lt.card + 1) ^ 2 ≤
            2 * S_lt.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) :=
          Nat.mul_le_mul_left _ hsq1
        have hm2 : 2 * S_gt.card * (Nat.clog 2 S_gt.card + 1) ^ 2 ≤
            2 * S_gt.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) :=
          Nat.mul_le_mul_left _ hsq2
        have hsum_lg : S_lt.card + S_gt.card ≤ S.card := by omega
        calc 2 * S_lt.card * (Nat.clog 2 S_lt.card + 1) ^ 2 +
              2 * S_gt.card * (Nat.clog 2 S_gt.card + 1) ^ 2
            ≤ 2 * S_lt.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) +
              2 * S_gt.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by omega
          _ = 2 * (S_lt.card + S_gt.card) * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by ring
          _ ≤ 2 * S.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsum_lg)
      calc _ ≤ 2 * S.card * (Nat.clog 2 S.card + 1) +
            2 * S.card * (Nat.clog 2 S.card * (Nat.clog 2 S.card + 1)) := by omega
        _ = 2 * S.card * (Nat.clog 2 S.card + 1) ^ 2 := by ring

end BicliqueBuildingBlocks

end

end Papers.arxiv_2606_09785
