module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2604_20752.Basic
public import Papers.arxiv_2604_20752.BasicGraphClasses
public import Papers.arxiv_2604_20752.BoundsAndEdgeDeletion

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Deletion Sharpness Family $\mathcal{H}$ and Spanning Subgraphs

This module formalizes the sharpness graph family $\mathcal{H}$ for `prop:G-e` (lower bound)
and the spanning-subgraph non-monotonicity examples (Dutch windmill / friendship graph $D_{3,m}$
and spanning star $K_{1,2m}$, and cycle $C_n$ inside $K_n$) from Section 2.2 of Csilla Bujtás,
Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"*
(`arXiv:2604.20752`).

## Main declarations

- `cyclePendantP5Graph`, `majorityCChromaticNum_cyclePendantP5Graph`,
  `majorityCChromaticNum_cyclePendantP5Graph_deleteEdge`:
  sharpness family $\mathcal{H}$ achieving
  $\overline{\chi}_{\geqslant}(H) = 2n + 1$ and $\overline{\chi}_{\geqslant}(H - v_1 v_2) = 2n - 1$.
- `majorityCChromaticNum_friendshipGraph`, `majorityCChromaticNum_windmillGraph`,
  `friendshipGraph_spanning_star_drop`, `cycle_spanning_complete_rise`:
  explicit spanning subgraph pairs on canonical `SimpleGraph.friendshipGraph` exhibiting both
  strict decrease ($K_{1,2m} \le D_{3,m}$) and strict increase ($C_n \le K_n$).

## Source correspondence

Corresponds to Section 2.2 (lines 417–446, excluding family $\mathcal{F}$) of `arXiv:2604.20752`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Sharpness Family $\mathcal{H}$ (`prop:G-e` Lower Bound) -/

section FamilyH

/-- The graph $H \in \mathcal{H}$ on `Fin n × Fin 5` obtained from a cycle $C_n$ on the vertices
`(i, 2)` by attaching a $P_5$ path `(i, 0) - (i, 1) - (i, 2) - (i, 3) - (i, 4)` at each vertex
`(i, 2)`. -/
def cyclePendantP5Graph (n : ℕ) : SimpleGraph (Fin n × Fin 5) where
  Adj u v :=
    (u.1 = v.1 ∧ ((u.2.val + 1 = v.2.val) ∨ (v.2.val + 1 = u.2.val))) ∨
      (u.2.val = 2 ∧ v.2.val = 2 ∧ (cycleGraph n).Adj u.1 v.1)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨hu, hv, hadj⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, _, hadj⟩
    · omega
    · exact (cycleGraph n).loopless.irrefl u.1 hadj⟩

/-- Adjacency characterization of `cyclePendantP5Graph`. -/
@[simp, grind =]
theorem cyclePendantP5Graph_adj {n : ℕ} {u v : Fin n × Fin 5} :
    (cyclePendantP5Graph n).Adj u v ↔
      (u.1 = v.1 ∧ ((u.2.val + 1 = v.2.val) ∨ (v.2.val + 1 = u.2.val))) ∨
        (u.2.val = 2 ∧ v.2.val = 2 ∧ (cycleGraph n).Adj u.1 v.1) :=
  Iff.rfl

/-- Decidable adjacency for `cyclePendantP5Graph`. -/
instance instDecidableRelCyclePendantP5GraphAdj (n : ℕ) :
    DecidableRel (cyclePendantP5Graph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma degree_cyclePendantP5Graph_pendant_leaf {n : ℕ} (i : Fin n) (j : Fin 5)
    (hj : j = 0 ∨ j = 4) : (cyclePendantP5Graph n).degree (i, j) = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  rcases hj with rfl | rfl
  · refine ⟨(i, 1), Or.inl ⟨rfl, Or.inl rfl⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h2, _⟩
    · refine Prod.ext h1.symm (Fin.ext ?_)
      change w.2.val = (1 : Fin 5).val
      dsimp at h2
      omega
    · simp at h2
  · refine ⟨(i, 3), Or.inl ⟨rfl, Or.inr rfl⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h2, _⟩
    · refine Prod.ext h1.symm (Fin.ext ?_)
      change w.2.val = (3 : Fin 5).val
      dsimp at h2
      omega
    · simp at h2

private lemma degree_cyclePendantP5Graph_mid {n : ℕ} (i : Fin n) (j : Fin 5)
    (hj : j = 1 ∨ j = 3) : (cyclePendantP5Graph n).degree (i, j) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases hj with rfl | rfl
  · have hset : (cyclePendantP5Graph n).neighborFinset (i, 1) = {(i, 0), (i, 2)} := by
      ext ⟨wi, wj⟩
      simp only [SimpleGraph.mem_neighborFinset, cyclePendantP5Graph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h2, _⟩)
        · dsimp at h1 h2
          rcases h2 with h2 | h2
          · right; exact ⟨h1.symm, Fin.ext (by change wj.val = 2; omega)⟩
          · left; exact ⟨h1.symm, Fin.ext (by change wj.val = 0; omega)⟩
        · simp at h2
      · rintro (⟨rfl, hwj⟩ | ⟨rfl, hwj⟩)
        · rw [hwj]; exact Or.inl ⟨rfl, Or.inr rfl⟩
        · rw [hwj]; exact Or.inl ⟨rfl, Or.inl rfl⟩
    rw [hset, Finset.card_pair]
    simp [Prod.ext_iff]
  · have hset : (cyclePendantP5Graph n).neighborFinset (i, 3) = {(i, 2), (i, 4)} := by
      ext ⟨wi, wj⟩
      simp only [SimpleGraph.mem_neighborFinset, cyclePendantP5Graph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h2, _⟩)
        · dsimp at h1 h2
          rcases h2 with h2 | h2
          · right; exact ⟨h1.symm, Fin.ext (by change wj.val = 4; omega)⟩
          · left; exact ⟨h1.symm, Fin.ext (by change wj.val = 2; omega)⟩
        · simp at h2
      · rintro (⟨rfl, hwj⟩ | ⟨rfl, hwj⟩)
        · rw [hwj]; exact Or.inl ⟨rfl, Or.inr rfl⟩
        · rw [hwj]; exact Or.inl ⟨rfl, Or.inl rfl⟩
    rw [hset, Finset.card_pair]
    simp [Prod.ext_iff]

private lemma neighborFinset_cyclePendantP5Graph_hub {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    let _ : NeZero n := ⟨by omega⟩
    (cyclePendantP5Graph n).neighborFinset (i, 2) =
      {(i, 1), (i, 3), (i - 1, 2), (i + 1, 2)} := by
  have _ : NeZero n := ⟨by omega⟩
  ext ⟨wi, wj⟩
  simp only [SimpleGraph.mem_neighborFinset, cyclePendantP5Graph_adj, Finset.mem_insert,
    Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, hwj, hadj⟩)
    · dsimp at h1 h2
      rcases h2 with h2 | h2
      · right; left; exact ⟨h1.symm, Fin.ext (by change wj.val = 3; omega)⟩
      · left; exact ⟨h1.symm, Fin.ext (by change wj.val = 1; omega)⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hprev
      · right; right; right; exact ⟨rfl, Fin.ext hwj⟩
      · right; right; left
        refine ⟨?_, Fin.ext hwj⟩
        calc wi = wi + 1 - 1 := by simp
          _ = i - 1 := by rw [hprev]
  · rintro (⟨rfl, hwj⟩ | ⟨rfl, hwj⟩ | ⟨rfl, hwj⟩ | ⟨rfl, hwj⟩)
    · rw [hwj]; exact Or.inl ⟨rfl, Or.inr rfl⟩
    · rw [hwj]; exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rw [hwj]
      refine Or.inr ⟨rfl, rfl, ?_⟩
      have hcyc := TauCeti.cycleGraph_adj_add_one hn (i - 1)
      rw [sub_add_cancel] at hcyc
      exact hcyc.symm
    · rw [hwj]; exact Or.inr ⟨rfl, rfl, TauCeti.cycleGraph_adj_add_one hn i⟩

private lemma degree_cyclePendantP5Graph_hub {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cyclePendantP5Graph n).degree (i, 2) = 4 := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cyclePendantP5Graph_hub hn i]
  have h12 : i - 1 ≠ i + 1 := by
    intro h
    have hadd2 : i + 1 = i - 1 := h.symm
    have h11 : (1 : Fin n) + 1 = 0 := by
      have hsub := congrArg (fun x ↦ x - (i - 1)) hadd2
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    have hval := congrArg Fin.val h11
    have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
    omega
  rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
    Finset.card_pair (by intro h; exact h12 (Prod.ext_iff.mp h).1)]

private lemma cyclePendantP5Graph_color_bound {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    {φ : Fin n × Fin 5 → Fin k} (hφ : IsMajorityCKColoring (cyclePendantP5Graph n) k φ) :
    k ≤ 2 * n + 1 := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  have hleaf : ∀ i : Fin n, φ (i, 0) = φ (i, 1) ∧ φ (i, 4) = φ (i, 3) := fun i ↦
    ⟨obs_basic_leaf hφ.2 (degree_cyclePendantP5Graph_pendant_leaf i 0 (Or.inl rfl))
      (Or.inl ⟨rfl, Or.inl rfl⟩),
     obs_basic_leaf hφ.2 (degree_cyclePendantP5Graph_pendant_leaf i 4 (Or.inr rfl))
      (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
  have hhub : ∀ i : Fin n,
      (φ (i, 1) = φ (i, 2) ∨ φ (i, 3) = φ (i, 2)) ∨
        (φ (i - 1, 2) = φ (i, 2) ∧ φ (i + 1, 2) = φ (i, 2)) := by
    intro i
    by_cases h13 : φ (i, 1) = φ (i, 2) ∨ φ (i, 3) = φ (i, 2)
    · exact Or.inl h13
    · push Not at h13
      right
      have hcard := isMajorityCColoring_iff_card.mp hφ.2 (i, 2)
      rw [degree_cyclePendantP5Graph_hub hn i, neighborFinset_cyclePendantP5Graph_hub hn i] at hcard
      have hsub : {w ∈ ({(i, 1), (i, 3), (i - 1, 2), (i + 1, 2)} : Finset (Fin n × Fin 5)) |
          φ w = φ (i, 2)} ⊆ {(i - 1, 2), (i + 1, 2)} := by
        intro w hw
        obtain ⟨hwm, hwc⟩ := Finset.mem_filter.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwm ⊢
        rcases hwm with rfl | rfl | rfl | rfl
        · exact absurd hwc h13.1
        · exact absurd hwc h13.2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq : {w ∈ ({(i, 1), (i, 3), (i - 1, 2), (i + 1, 2)} : Finset (Fin n × Fin 5)) |
          φ w = φ (i, 2)} = {(i - 1, 2), (i + 1, 2)} :=
        Finset.eq_of_subset_of_card_le hsub (by
          have hpair : #({((i - 1, 2) : Fin n × Fin 5), (i + 1, 2)} : Finset (Fin n × Fin 5)) ≤
              2 := Finset.card_le_two
          omega)
      have hmem1 : ((i - 1, 2) : Fin n × Fin 5) ∈
          ({((i - 1, 2) : Fin n × Fin 5), (i + 1, 2)} : Finset (Fin n × Fin 5)) :=
        Finset.mem_insert_self _ _
      have hmem2 : ((i + 1, 2) : Fin n × Fin 5) ∈
          ({((i - 1, 2) : Fin n × Fin 5), (i + 1, 2)} : Finset (Fin n × Fin 5)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [← heq, Finset.mem_filter] at hmem1 hmem2
      exact ⟨hmem1.2, hmem2.2⟩
  let S : Finset (Fin k) :=
    (Finset.univ.image (fun i : Fin n ↦ φ (i, 1))) ∪
      (Finset.univ.image (fun i : Fin n ↦ φ (i, 3)))
  have hS_card : #S ≤ 2 * n := by
    calc #S
        ≤ #(Finset.univ.image (fun i : Fin n ↦ φ (i, 1))) +
            #(Finset.univ.image (fun i : Fin n ↦ φ (i, 3))) := Finset.card_union_le _ _
      _ ≤ #(Finset.univ : Finset (Fin n)) + #(Finset.univ : Finset (Fin n)) :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by simp; omega
  by_cases hbad_all : ∀ i : Fin n, φ (i, 1) ≠ φ (i, 2) ∧ φ (i, 3) ≠ φ (i, 2)
  · have hconst_hub : ∀ d : ℕ, φ (Fin.ofNat n d, 2) = φ (0, 2) := fun d ↦ by
      induction d with
      | zero => simp [Fin.ofNat]
      | succ d ih =>
        have hstep := (hhub (Fin.ofNat n d)).resolve_left (by
          push Not; exact hbad_all (Fin.ofNat n d))
        have hfin : (Fin.ofNat n (d + 1) : Fin n) = Fin.ofNat n d + 1 := by
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [hfin, hstep.2, ih]
    have himg : (Finset.univ : Finset (Fin k)) ⊆ insert (φ (0, 2)) S := by
      intro c _
      obtain ⟨⟨i, j⟩, rfl⟩ := hφ.1 c
      fin_cases j
      · change φ (i, 0) ∈ insert (φ (0, 2)) S
        rw [(hleaf i).1]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · have hi : i = Fin.ofNat n i.val := by ext; simp
        change φ (i, 2) ∈ insert (φ (0, 2)) S
        rw [hi, hconst_hub i.val]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · change φ (i, 4) ∈ insert (φ (0, 2)) S
        rw [(hleaf i).2]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    calc k
        = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
      _ ≤ #(insert (φ (0, 2)) S) := Finset.card_le_card himg
      _ ≤ #S + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * n + 1 := Nat.add_le_add_right hS_card 1
  · push Not at hbad_all
    obtain ⟨j₀, hj₀⟩ := hbad_all
    have hgood_mem : ∀ j : Fin n, (φ (j, 1) = φ (j, 2) ∨ φ (j, 3) = φ (j, 2)) →
        φ (j, 2) ∈ S := fun j hj ↦ by
      rcases hj with h1 | h3
      · rw [← h1]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · rw [← h3]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hhub_in_S : ∀ d : ℕ, ∀ i : Fin n,
        (φ (i + Fin.ofNat n d, 1) = φ (i + Fin.ofNat n d, 2) ∨
          φ (i + Fin.ofNat n d, 3) = φ (i + Fin.ofNat n d, 2)) →
        φ (i, 2) ∈ S := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hi0 : i + Fin.ofNat n 0 = i := by simp
        rw [hi0] at hi
        exact hgood_mem i hi
      | succ d ih =>
        intro i hi
        by_cases hcur : φ (i, 1) = φ (i, 2) ∨ φ (i, 3) = φ (i, 2)
        · exact hgood_mem i hcur
        · have hstep := (hhub i).resolve_left hcur
          have heq : i + Fin.ofNat n (d + 1) = (i + 1) + Fin.ofNat n d := by
            ext
            simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod,
              Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
            rw [Nat.add_assoc, Nat.add_comm 1 d]
          rw [heq] at hi
          rw [← hstep.2]
          exact ih (i + 1) hi
    have hall_S : (Finset.univ : Finset (Fin k)) ⊆ S := by
      intro c _
      obtain ⟨⟨i, j⟩, rfl⟩ := hφ.1 c
      fin_cases j
      · change φ (i, 0) ∈ S
        rw [(hleaf i).1]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · refine hhub_in_S (j₀ - i).val i ?_
        have hfin : i + Fin.ofNat n (j₀ - i).val = j₀ := by
          have hof : Fin.ofNat n (j₀ - i).val = j₀ - i := by ext; simp
          rw [hof, add_sub_cancel]
        rw [hfin]
        by_cases h1 : φ (j₀, 1) = φ (j₀, 2)
        · exact Or.inl h1
        · exact Or.inr (hj₀ h1)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · change φ (i, 4) ∈ S
        rw [(hleaf i).2]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hk_le : k ≤ 2 * n := by
      calc k
          = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
        _ ≤ #S := Finset.card_le_card hall_S
        _ ≤ 2 * n := hS_card
    omega

/-- For `n ≥ 3`, `cyclePendantP5Graph n` achieves
`majorityCChromaticNum (cyclePendantP5Graph n) = 2 * n + 1`. -/
theorem majorityCChromaticNum_cyclePendantP5Graph {n : ℕ} (hn : 3 ≤ n) :
    majorityCChromaticNum (cyclePendantP5Graph n) = 2 * n + 1 := by
  have _ : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    exact cyclePendantP5Graph_color_bound hn hφ
  · let φ : Fin n × Fin 5 → Fin (2 * n + 1) := fun ⟨i, j⟩ ↦
      if j.val < 2 then ⟨2 * i.val, by omega⟩
      else if j.val = 2 then ⟨2 * n, by omega⟩
      else ⟨2 * i.val + 1, by omega⟩
    have hsurj : Function.Surjective φ := fun c ↦ by
      by_cases hc : c.val = 2 * n
      · refine ⟨(⟨0, by omega⟩, 2), ?_⟩
        ext; simp [φ, hc]
      · by_cases heven : c.val % 2 = 0
        · refine ⟨(⟨c.val / 2, by omega⟩, 0), ?_⟩
          ext; simp [φ]; omega
        · refine ⟨(⟨c.val / 2, by omega⟩, 3), ?_⟩
          ext; simp [φ]; omega
    have hmaj : IsMajorityCColoring (cyclePendantP5Graph n) φ := by
      rw [isMajorityCColoring_iff_card]
      rintro ⟨i, j⟩
      fin_cases j
      · change (cyclePendantP5Graph n).degree (i, 0) ≤
            2 * #{w ∈ (cyclePendantP5Graph n).neighborFinset (i, 0) | φ w = φ (i, 0)}
        rw [degree_cyclePendantP5Graph_pendant_leaf i 0 (Or.inl rfl)]
        have hmem : (i, 1) ∈ {w ∈ (cyclePendantP5Graph n).neighborFinset (i, 0) |
            φ w = φ (i, 0)} :=
          Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩), by simp [φ]⟩
        have hpos := Finset.card_pos.mpr ⟨(i, 1), hmem⟩
        omega
      · change (cyclePendantP5Graph n).degree (i, 1) ≤
            2 * #{w ∈ (cyclePendantP5Graph n).neighborFinset (i, 1) | φ w = φ (i, 1)}
        rw [degree_cyclePendantP5Graph_mid i 1 (Or.inl rfl)]
        have hmem : (i, 0) ∈ {w ∈ (cyclePendantP5Graph n).neighborFinset (i, 1) |
            φ w = φ (i, 1)} :=
          Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨rfl, Or.inr rfl⟩), by simp [φ]⟩
        have hpos := Finset.card_pos.mpr ⟨(i, 0), hmem⟩
        omega
      · change (cyclePendantP5Graph n).degree (i, 2) ≤
            2 * #{w ∈ (cyclePendantP5Graph n).neighborFinset (i, 2) | φ w = φ (i, 2)}
        rw [degree_cyclePendantP5Graph_hub hn i, neighborFinset_cyclePendantP5Graph_hub hn i]
        have hsub : {((i - 1, 2) : Fin n × Fin 5), (i + 1, 2)} ⊆
            {w ∈ ({(i, 1), (i, 3), (i - 1, 2), (i + 1, 2)} : Finset (Fin n × Fin 5)) |
              φ w = φ (i, 2)} := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨by simp, by simp [φ]⟩
        have h12 : (i - 1, (2 : Fin 5)) ≠ (i + 1, (2 : Fin 5)) := by
          intro h
          have hadd2 : i + 1 = i - 1 := (Prod.ext_iff.mp h).1.symm
          have h11 : (1 : Fin n) + 1 = 0 := by
            have hsub2 := congrArg (fun x ↦ x - (i - 1)) hadd2
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub2
          have hval := congrArg Fin.val h11
          have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
          omega
        have hcard2 := Finset.card_le_card hsub
        rw [Finset.card_pair h12] at hcard2
        omega
      · change (cyclePendantP5Graph n).degree (i, 3) ≤
            2 * #{w ∈ (cyclePendantP5Graph n).neighborFinset (i, 3) | φ w = φ (i, 3)}
        rw [degree_cyclePendantP5Graph_mid i 3 (Or.inr rfl)]
        have hmem : (i, 4) ∈ {w ∈ (cyclePendantP5Graph n).neighborFinset (i, 3) |
            φ w = φ (i, 3)} :=
          Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩), by simp [φ]⟩
        have hpos := Finset.card_pos.mpr ⟨(i, 4), hmem⟩
        omega
      · change (cyclePendantP5Graph n).degree (i, 4) ≤
            2 * #{w ∈ (cyclePendantP5Graph n).neighborFinset (i, 4) | φ w = φ (i, 4)}
        rw [degree_cyclePendantP5Graph_pendant_leaf i 4 (Or.inr rfl)]
        have hmem : (i, 3) ∈ {w ∈ (cyclePendantP5Graph n).neighborFinset (i, 4) |
            φ w = φ (i, 4)} :=
          Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨rfl, Or.inr rfl⟩), by simp [φ]⟩
        have hpos := Finset.card_pos.mpr ⟨(i, 3), hmem⟩
        omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

/-- Deleting one cycle edge `s((0, 2), (1, 2))` from `cyclePendantP5Graph n` drops the
majority $C$-chromatic number by `2`: `majorityCChromaticNum (H - e) = 2 * n - 1`, proving
sharpness of the lower bound in `prop:G-e`. -/
theorem majorityCChromaticNum_cyclePendantP5Graph_deleteEdge {n : ℕ} (hn : 3 ≤ n) :
    let H := cyclePendantP5Graph n
    let v₁ : Fin n × Fin 5 := (⟨0, by omega⟩, 2)
    let v₂ : Fin n × Fin 5 := (⟨1, by omega⟩, 2)
    majorityCChromaticNum (H.deleteEdges {s(v₁, v₂)}) = 2 * n - 1 := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  dsimp only
  let H := cyclePendantP5Graph n
  let v₁ : Fin n × Fin 5 := (⟨0, by omega⟩, 2)
  let v₂ : Fin n × Fin 5 := (⟨1, by omega⟩, 2)
  let H' := H.deleteEdges {s(v₁, v₂)}
  have hv1_zero : v₁ = (0, 2) := rfl
  have hv2_one : v₂ = (1, 2) := by
    ext
    · change (1 : ℕ) = (1 : Fin n).val
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    · rfl
  have hadj : H.Adj v₁ v₂ := by
    rw [hv1_zero, hv2_one]
    exact Or.inr ⟨rfl, rfl, by simpa using TauCeti.cycleGraph_adj_add_one hn 0⟩
  have hdeg_not_mem : ∀ u : Fin n × Fin 5, u ≠ v₁ → u ≠ v₂ → H'.degree u = H.degree u := by
    intro u hu1 hu2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, H']
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hu1 rfl
    · exact hu2 rfl
  have hdeg_v1 : H'.degree v₁ + 1 = H.degree v₁ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hinsert : insert v₂ (H'.neighborFinset v₁) = H.neighborFinset v₁ := by
      ext w
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, H']
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact hadj
        · exact h
      · intro h
        by_cases hw : w = v₂
        · exact Or.inl hw
        · refine Or.inr ⟨h, ?_⟩
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hw h2
          · exact hadj.ne h1
    have hnotMem : v₂ ∉ H'.neighborFinset v₁ := by
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, H']
    rw [← hinsert, Finset.card_insert_of_notMem hnotMem]
  have hdeg_v2 : H'.degree v₂ + 1 = H.degree v₂ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hinsert : insert v₁ (H'.neighborFinset v₂) = H.neighborFinset v₂ := by
      ext w
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, H']
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact hadj.symm
        · exact h
      · intro h
        by_cases hw : w = v₁
        · exact Or.inl hw
        · refine Or.inr ⟨h, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hadj.ne h1.symm
          · exact hw h2
    have hnotMem : v₁ ∉ H'.neighborFinset v₂ := by
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, H']
    rw [← hinsert, Finset.card_insert_of_notMem hnotMem]
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hleaf : ∀ i : Fin n, φ (i, 0) = φ (i, 1) ∧ φ (i, 4) = φ (i, 3) := fun i ↦ by
      have hd0 : H'.degree (i, 0) = 1 := by
        rw [hdeg_not_mem (i, 0) (by simp [v₁, Prod.ext_iff]) (by simp [v₂, Prod.ext_iff])]
        exact degree_cyclePendantP5Graph_pendant_leaf i 0 (Or.inl rfl)
      have hd4 : H'.degree (i, 4) = 1 := by
        rw [hdeg_not_mem (i, 4) (by simp [v₁, Prod.ext_iff]) (by simp [v₂, Prod.ext_iff])]
        exact degree_cyclePendantP5Graph_pendant_leaf i 4 (Or.inr rfl)
      have ha0 : H'.Adj (i, 0) (i, 1) := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Prod.snd h1; simp [v₁] at this
        · have := congrArg Prod.snd h2; simp [v₁] at this
      have ha4 : H'.Adj (i, 4) (i, 3) := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Prod.snd h1; simp [v₁] at this
        · have := congrArg Prod.snd h2; simp [v₁] at this
      exact ⟨obs_basic_leaf hφ.2 hd0 ha0, obs_basic_leaf hφ.2 hd4 ha4⟩
    have hv1_in : φ (0, 2) = φ (0, 1) ∨ φ (0, 2) = φ (0, 3) := by
      have hcard : H'.degree v₁ ≤ 2 * #{w ∈ H'.neighborFinset v₁ | φ w = φ v₁} :=
        isMajorityCColoring_iff_card.mp hφ.2 v₁
      have hd1 : H'.degree v₁ = 3 := by
        have h4 : H.degree v₁ = 4 := by
          rw [hv1_zero]; exact degree_cyclePendantP5Graph_hub hn (0 : Fin n)
        omega
      rw [hd1] at hcard
      by_contra hneither
      push Not at hneither
      have hsub : {w ∈ H'.neighborFinset v₁ | φ w = φ v₁} ⊆ {(0 - 1, 2)} := by
        intro w hw
        obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
        have hwH : w ∈ (cyclePendantP5Graph n).neighborFinset (0, 2) :=
          (H.mem_neighborFinset _ w).mpr (hv1_zero ▸ hw_adj.1)
        rw [neighborFinset_cyclePendantP5Graph_hub hn 0] at hwH
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with rfl | rfl | rfl | rfl
        · exact absurd (hv1_zero ▸ hw_col).symm hneither.1
        · exact absurd (hv1_zero ▸ hw_col).symm hneither.2
        · exact Finset.mem_singleton_self _
        · exfalso
          apply hw_adj.2
          have h1eq : ((0 : Fin n) + 1, (2 : Fin 5)) = v₂ := by
            rw [hv2_one]; simp
          rw [hv1_zero, h1eq, Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inl ⟨hv1_zero.symm, rfl⟩
      have hcard_le : #{w ∈ H'.neighborFinset v₁ | φ w = φ v₁} ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    have hv2_in : φ (1, 2) = φ (1, 1) ∨ φ (1, 2) = φ (1, 3) := by
      have hcard : H'.degree v₂ ≤ 2 * #{w ∈ H'.neighborFinset v₂ | φ w = φ v₂} :=
        isMajorityCColoring_iff_card.mp hφ.2 v₂
      have hd2 : H'.degree v₂ = 3 := by
        have h4 : H.degree v₂ = 4 := by
          rw [hv2_one]; exact degree_cyclePendantP5Graph_hub hn (1 : Fin n)
        omega
      rw [hd2] at hcard
      by_contra hneither
      push Not at hneither
      have hsub : {w ∈ H'.neighborFinset v₂ | φ w = φ v₂} ⊆ {(1 + 1, 2)} := by
        intro w hw
        obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
        have hwH : w ∈ (cyclePendantP5Graph n).neighborFinset (1, 2) :=
          (H.mem_neighborFinset _ w).mpr (hv2_one ▸ hw_adj.1)
        rw [neighborFinset_cyclePendantP5Graph_hub hn 1] at hwH
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with rfl | rfl | rfl | rfl
        · exact absurd (hv2_one ▸ hw_col).symm hneither.1
        · exact absurd (hv2_one ▸ hw_col).symm hneither.2
        · exfalso
          apply hw_adj.2
          have h0eq : ((1 : Fin n) - 1, (2 : Fin 5)) = v₁ := by
            rw [hv1_zero]; simp
          rw [hv2_one, h0eq, Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inr ⟨rfl, rfl⟩
        · exact Finset.mem_singleton_self _
      have hcard_le : #{w ∈ H'.neighborFinset v₂ | φ w = φ v₂} ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    have hhub_mid : ∀ i : Fin n, i ≠ 0 → i ≠ 1 →
        (φ (i, 1) = φ (i, 2) ∨ φ (i, 3) = φ (i, 2)) ∨
          (φ (i - 1, 2) = φ (i, 2) ∧ φ (i + 1, 2) = φ (i, 2)) := by
      intro i hi0 hi1
      by_cases h13 : φ (i, 1) = φ (i, 2) ∨ φ (i, 3) = φ (i, 2)
      · exact Or.inl h13
      · push Not at h13
        right
        have hcard : H'.degree (i, 2) ≤ 2 * #{w ∈ H'.neighborFinset (i, 2) | φ w = φ (i, 2)} :=
          isMajorityCColoring_iff_card.mp hφ.2 (i, 2)
        have hdi : H'.degree (i, 2) = 4 := by
          rw [hdeg_not_mem (i, 2)
            (by rw [hv1_zero]; intro h; exact hi0 (Prod.ext_iff.mp h).1)
            (by rw [hv2_one]; intro h; exact hi1 (Prod.ext_iff.mp h).1)]
          exact degree_cyclePendantP5Graph_hub hn i
        rw [hdi] at hcard
        have hsub : {w ∈ H'.neighborFinset (i, 2) | φ w = φ (i, 2)} ⊆
            {(i - 1, 2), (i + 1, 2)} := by
          intro w hw
          obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
          have hwH : w ∈ (cyclePendantP5Graph n).neighborFinset (i, 2) :=
            (H.mem_neighborFinset (i, 2) w).mpr hw_adj.1
          rw [neighborFinset_cyclePendantP5Graph_hub hn i] at hwH
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwH ⊢
          rcases hwH with rfl | rfl | rfl | rfl
          · exact absurd hw_col h13.1
          · exact absurd hw_col h13.2
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hcard_le : #({((i - 1, 2) : Fin n × Fin 5), (i + 1, 2)} :
            Finset (Fin n × Fin 5)) ≤ 2 := Finset.card_le_two
        have heq : {w ∈ H'.neighborFinset (i, 2) | φ w = φ (i, 2)} = {(i - 1, 2), (i + 1, 2)} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hm1 : (i - 1, (2 : Fin 5)) ∈ ({(i - 1, 2), (i + 1, 2)} : Finset (Fin n × Fin 5)) :=
          Finset.mem_insert_self _ _
        have hm2 : (i + 1, (2 : Fin 5)) ∈ ({(i - 1, 2), (i + 1, 2)} : Finset (Fin n × Fin 5)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [← heq, Finset.mem_filter] at hm1 hm2
        exact ⟨hm1.2, hm2.2⟩
    let S : Finset (Fin k) :=
      (Finset.univ.image (fun i : Fin n ↦ φ (i, 1))) ∪
        (Finset.univ.image (fun i : Fin n ↦ φ (i, 3)))
    have hhub_all_in_S : ∀ i : Fin n, φ (i, 2) ∈ S := by
      have hind : ∀ d : ℕ, ∀ i : Fin n, i.val + d = n → φ (i, 2) ∈ S := by
        intro d
        induction d with
        | zero =>
          intro i hi
          omega
        | succ d ih =>
          intro i hi
          by_cases hi0 : i = 0
          · rw [hi0]
            rcases hv1_in with h | h
            · rw [h]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
            · rw [h]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
          · by_cases hi1 : i = 1
            · rw [hi1]
              rcases hv2_in with h | h
              · rw [h]
                exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
              · rw [h]
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
            · rcases hhub_mid i hi0 hi1 with (h1 | h3) | hpair
              · rw [← h1]
                exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              · rw [← h3]
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              · by_cases hd0 : d = 0
                · have hin : i.val = n - 1 := by omega
                  have hi_succ : i + 1 = 0 := by
                    ext
                    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n), hin,
                      Fin.val_zero, show n - 1 + 1 = n by omega, Nat.mod_self]
                  rw [← hpair.2, hi_succ]
                  rcases hv1_in with h | h
                  · rw [h]
                    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
                  · rw [h]
                    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
                · have hiv : (i + 1).val = i.val + 1 := by
                    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
                      Nat.mod_eq_of_lt (by omega)]
                  rw [← hpair.2]
                  exact ih (i + 1) (by omega)
      intro i
      exact hind (n - i.val) i (by omega)
    have hall_S : (Finset.univ : Finset (Fin k)) ⊆ S := by
      intro c _
      obtain ⟨⟨i, j⟩, rfl⟩ := hφ.1 c
      fin_cases j
      · change φ (i, 0) ∈ S
        rw [(hleaf i).1]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact hhub_all_in_S i
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · change φ (i, 4) ∈ S
        rw [(hleaf i).2]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hS_le : #S ≤ 2 * n - 1 := by
      let P : Finset (Fin n × Bool) := Finset.univ
      let g : Fin n × Bool → Fin k := fun ⟨i, b⟩ ↦ if b then φ (i, 3) else φ (i, 1)
      have hS_eq : S = P.image g := by
        ext c
        simp only [S, P, g, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.exists, Bool.exists_bool, ite_true]
        constructor
        · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
          · exact ⟨a, Or.inl ha⟩
          · exact ⟨a, Or.inr ha⟩
        · rintro ⟨a, ha | ha⟩
          · exact Or.inl ⟨a, ha⟩
          · exact Or.inr ⟨a, ha⟩
      rw [hS_eq]
      have hcard_P : #P = 2 * n := by simp [P, Fintype.card_fin, mul_comm]
      suffices ∃ x y : Fin n × Bool, x ≠ y ∧ g x = g y by
        obtain ⟨x, y, hxy, hgeq⟩ := this
        have himg_eq : P.image g = (P.erase x).image g := by
          ext c
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨z, hz, rfl⟩
            by_cases hzx : z = x
            · subst hzx
              exact ⟨y, ⟨hxy.symm, Finset.mem_univ y⟩, hgeq.symm⟩
            · exact ⟨z, ⟨hzx, hz⟩, rfl⟩
          · rintro ⟨z, ⟨_, hz⟩, rfl⟩
            exact ⟨z, hz, rfl⟩
        rw [himg_eq]
        have hle := Finset.card_image_le (s := P.erase x) (f := g)
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), hcard_P] at hle
        exact hle
      by_cases h0eq : φ (0, 1) = φ (0, 3)
      · exact ⟨(0, false), (0, true), by simp, by simp [g, h0eq]⟩
      · have h0_prev : φ (0 - 1, 2) = φ (0, 2) := by
          have hcard : H'.degree v₁ ≤ 2 * #{w ∈ H'.neighborFinset v₁ | φ w = φ v₁} :=
            isMajorityCColoring_iff_card.mp hφ.2 v₁
          have hd1 : H'.degree v₁ = 3 := by
            have h4 : H.degree v₁ = 4 := by
              rw [hv1_zero]; exact degree_cyclePendantP5Graph_hub hn (0 : Fin n)
            omega
          rw [hd1] at hcard
          by_contra hne_prev
          have hsub : {w ∈ H'.neighborFinset v₁ | φ w = φ v₁} ⊆
              {w ∈ ({(0, 1), (0, 3)} : Finset (Fin n × Fin 5)) | φ w = φ v₁} := by
            intro w hw
            obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
            rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw_adj
            have hwH : w ∈ (cyclePendantP5Graph n).neighborFinset (0, 2) :=
              (H.mem_neighborFinset _ w).mpr (hv1_zero ▸ hw_adj.1)
            rw [neighborFinset_cyclePendantP5Graph_hub hn 0] at hwH
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwH
            rcases hwH with rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hw_col⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw_col⟩
            · exact absurd (hv1_zero ▸ hw_col) hne_prev
            · exfalso
              apply hw_adj.2
              have h1eq : ((0 : Fin n) + 1, (2 : Fin 5)) = v₂ := by rw [hv2_one]; simp
              rw [hv1_zero, h1eq, Set.mem_singleton_iff, Sym2.eq_iff]
              exact Or.inl ⟨hv1_zero.symm, rfl⟩
          have hle1 : #{w ∈ ({((0 : Fin n), (1 : Fin 5)), (0, 3)} : Finset (Fin n × Fin 5)) |
              φ w = φ v₁} ≤ 1 := by
            by_cases h1 : φ (0, 1) = φ v₁
            · have hnot3 : φ (0, 3) ≠ φ v₁ := fun h3 ↦ h0eq (h1.trans h3.symm)
              have hsub1 : {w ∈ ({((0 : Fin n), (1 : Fin 5)), (0, 3)} : Finset (Fin n × Fin 5)) |
                  φ w = φ v₁} ⊆ {(0, 1)} := by
                intro w hw
                obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact Finset.mem_singleton_self _
                · exact absurd hc hnot3
              exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
            · have hsub1 : {w ∈ ({((0 : Fin n), (1 : Fin 5)), (0, 3)} : Finset (Fin n × Fin 5)) |
                  φ w = φ v₁} ⊆ {(0, 3)} := by
                intro w hw
                obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact absurd hc h1
                · exact Finset.mem_singleton_self _
              exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
          have hle_fin := (Finset.card_le_card hsub).trans hle1
          omega
        have htrace : ∀ d : ℕ, d ≤ n - 2 →
            (∃ i : Fin n, i ≠ 0 ∧ (φ (i, 1) = φ (0, 2) ∨ φ (i, 3) = φ (0, 2))) ∨
              φ (⟨n - 1 - d, by omega⟩, 2) = φ (0, 2) := by
          intro d hd
          induction d with
          | zero =>
            right
            have heq : (⟨n - 1 - 0, by omega⟩ : Fin n) = 0 - 1 := by
              rw [zero_sub]
              have hadd : (⟨n - 1 - 0, by omega⟩ : Fin n) + 1 = 0 := by
                ext
                rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
                  Fin.val_zero, show n - 1 - 0 + 1 = n by omega, Nat.mod_self]
              exact eq_neg_of_add_eq_zero_left hadd
            rw [heq]
            exact h0_prev
          | succ d ih =>
            rcases ih (by omega) with hfound | heq_prev
            · exact Or.inl hfound
            · let cur : Fin n := ⟨n - 1 - d, by omega⟩
              have hcur0 : cur ≠ 0 := fun h ↦ by
                have := congrArg Fin.val h
                dsimp [cur] at this
                omega
              have hcur1 : cur ≠ 1 := fun h ↦ by
                have := congrArg Fin.val h
                dsimp [cur] at this
                change n - 1 - d = (1 : Fin n).val at this
                rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at this
                omega
              rcases hhub_mid cur hcur0 hcur1 with (h1 | h3) | hpair
              · left
                refine ⟨cur, hcur0, Or.inl (h1.trans heq_prev)⟩
              · left
                refine ⟨cur, hcur0, Or.inr (h3.trans heq_prev)⟩
              · right
                have hprev_eq : cur - 1 = ⟨n - 1 - (d + 1), by omega⟩ := by
                  ext
                  rw [Fin.val_sub_one_of_ne_zero hcur0]
                  dsimp [cur]
                  omega
                rw [← hprev_eq, hpair.1, heq_prev]
        have hex_i : ∃ i : Fin n, i ≠ 0 ∧ (φ (i, 1) = φ (0, 2) ∨ φ (i, 3) = φ (0, 2)) := by
          rcases htrace (n - 2) le_rfl with hfound | heq1
          · exact hfound
          · have h1eq : (⟨n - 1 - (n - 2), by omega⟩ : Fin n) = 1 := by
              ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]; omega
            rw [h1eq] at heq1
            rcases hv2_in with h1 | h3
            · exact ⟨1, by simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < n)],
                Or.inl (h1.symm.trans heq1)⟩
            · exact ⟨1, by simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < n)],
                Or.inr (h3.symm.trans heq1)⟩
        obtain ⟨i, hi0, hi_eq⟩ := hex_i
        rcases hv1_in with h01 | h03
        · rcases hi_eq with hi1 | hi3
          · exact ⟨(0, false), (i, false), by intro h; exact hi0 (Prod.ext_iff.mp h).1.symm,
              by simp [g, ← h01, hi1]⟩
          · exact ⟨(0, false), (i, true), by simp, by simp [g, ← h01, hi3]⟩
        · rcases hi_eq with hi1 | hi3
          · exact ⟨(0, true), (i, false), by simp, by simp [g, ← h03, hi1]⟩
          · exact ⟨(0, true), (i, true), by intro h; exact hi0 (Prod.ext_iff.mp h).1.symm,
              by simp [g, ← h03, hi3]⟩
    calc k
        = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
      _ ≤ #S := Finset.card_le_card hall_S
      _ ≤ 2 * n - 1 := hS_le
  · have hbound := le_majorityCChromaticNum_deleteEdge (cyclePendantP5Graph n) hadj
    rw [majorityCChromaticNum_cyclePendantP5Graph hn] at hbound
    exact hbound

end FamilyH

/-! ### Dutch Windmill / Friendship Graph $D_{3,m}$ and Spanning Subgraph Non-Monotonicity -/

section SpanningSubgraphs

/-- For every `m : ℕ`, the Dutch windmill (friendship) graph `SimpleGraph.friendshipGraph m`
($D_{3,m}$) satisfies `majorityCChromaticNum (friendshipGraph m) = m / 2 + 1`. -/
theorem majorityCChromaticNum_friendshipGraph (m : ℕ) :
    majorityCChromaticNum (friendshipGraph m) = m / 2 + 1 := by
  classical
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hpair_same : ∀ (i : Fin m) (a : Fin 2),
        φ (.inr ⟨i, a⟩) = φ (.inl 0) ∨ φ (.inr ⟨i, a⟩) = φ (.inr ⟨i, 1 - a⟩) := by
      intro i a
      have hmaj := isMajorityCColoring_iff_card.mp hφ.2 (.inr ⟨i, a⟩)
      rw [degree_friendshipGraph_inr m ⟨i, a⟩] at hmaj
      have hpos : 0 < #{w ∈ (friendshipGraph m).neighborFinset (.inr ⟨i, a⟩) |
          φ w = φ (.inr ⟨i, a⟩)} := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
      rcases w with u | ⟨j, b⟩
      · rw [Subsingleton.elim u 0] at hw_col
        exact Or.inl hw_col.symm
      · rw [SimpleGraph.mem_neighborFinset, friendshipGraph_adj_inr] at hw_adj
        obtain ⟨hne, hfst⟩ := hw_adj
        dsimp at hfst
        subst hfst
        have hba : b ≠ a := fun h ↦ hne (congrArg (Sigma.mk i) h.symm)
        have hb : b = 1 - a := by fin_cases a <;> fin_cases b <;> simp_all
        exact Or.inr (hb ▸ hw_col.symm)
    let diffBlades : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ φ (.inr ⟨i, 0⟩) ≠ φ (.inl 0)
    have hblade_eq : ∀ i : Fin m, i ∈ diffBlades →
        φ (.inr ⟨i, 1⟩) = φ (.inr ⟨i, 0⟩) := by
      intro i hi
      have hne0 := (Finset.mem_filter.mp hi).2
      rcases hpair_same i 0 with h0 | h1
      · exact absurd h0 hne0
      · exact h1.symm
    have hcenter := isMajorityCColoring_iff_compl_le.mp hφ.2 (.inl 0)
    let f0 : Fin m → Fin 1 ⊕ Σ _ : Fin m, Fin 2 := fun i ↦ .inr ⟨i, 0⟩
    let f1 : Fin m → Fin 1 ⊕ Σ _ : Fin m, Fin 2 := fun i ↦ .inr ⟨i, 1⟩
    have hf0_inj : Function.Injective f0 := fun i j h ↦
      (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
    have hf1_inj : Function.Injective f1 := fun i j h ↦
      (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
    have hdiff_sub : diffBlades.image f0 ∪ diffBlades.image f1 ⊆
        {u ∈ (friendshipGraph m).neighborFinset (.inl 0) | φ u ≠ φ (.inl 0)} := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu0 | hu1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu0
        exact Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (friendshipGraph_adj_inl_inr 0 _),
            (Finset.mem_filter.mp hi).2⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu1
        refine Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (friendshipGraph_adj_inl_inr 0 _), ?_⟩
        dsimp [f1]
        rw [hblade_eq i hi]
        exact (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint (diffBlades.image f0) (diffBlades.image f1) := by
      rw [Finset.disjoint_left]
      intro u h0 h1
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
      rcases Sigma.mk.inj_iff.mp (Sum.inr.inj hj) with ⟨rfl, h10⟩
      exact absurd (eq_of_heq h10) (by decide)
    have hcard_diff : 2 * #diffBlades ≤
        #{u ∈ (friendshipGraph m).neighborFinset (.inl 0) | φ u ≠ φ (.inl 0)} := by
      have hu := Finset.card_le_card hdiff_sub
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hf0_inj,
        Finset.card_image_of_injective _ hf1_inj] at hu
      omega
    have hsum_hub :
        #{u ∈ (friendshipGraph m).neighborFinset (.inl 0) | φ u ≠ φ (.inl 0)} +
          #{u ∈ (friendshipGraph m).neighborFinset (.inl 0) | φ u = φ (.inl 0)} = 2 * m := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (friendshipGraph m).neighborFinset (.inl 0))
        (fun u ↦ φ u ≠ φ (.inl 0))
      have hdeg := degree_friendshipGraph_inl m 0
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      simpa [not_not, hdeg] using hcard
    have hdiff_le : #diffBlades ≤ m / 2 := by omega
    have himg : (Finset.univ : Finset (Fin k)) ⊆
        insert (φ (.inl 0)) (diffBlades.image fun i : Fin m ↦ φ (.inr ⟨i, 0⟩)) := by
      intro c _
      obtain ⟨v, rfl⟩ := hφ.1 c
      rcases v with u | ⟨i, a⟩
      · rw [Subsingleton.elim u 0]
        exact Finset.mem_insert_self _ _
      · by_cases hEq : φ (.inr ⟨i, a⟩) = φ (.inl 0)
        · rw [hEq]
          exact Finset.mem_insert_self _ _
        · have ha0 : φ (.inr ⟨i, 0⟩) ≠ φ (.inl 0) := by
            fin_cases a
            · exact hEq
            · rcases hpair_same i 1 with h0 | h1
              · exact absurd h0 hEq
              · have h10 : (1 : Fin 2) - 1 = 0 := by decide
                rw [h10] at h1
                exact h1 ▸ hEq
          have hi_mem : i ∈ diffBlades := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩
          have hcol_eq : φ (.inr ⟨i, a⟩) = φ (.inr ⟨i, 0⟩) := by
            fin_cases a
            · rfl
            · exact hblade_eq i hi_mem
          rw [hcol_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi_mem)
    calc k
        = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
      _ ≤ #(insert (φ (.inl 0)) (diffBlades.image fun i : Fin m ↦ φ (.inr ⟨i, 0⟩))) :=
          Finset.card_le_card himg
      _ ≤ #(diffBlades.image fun i : Fin m ↦ φ (.inr ⟨i, 0⟩)) + 1 := Finset.card_insert_le _ _
      _ ≤ #diffBlades + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ m / 2 + 1 := Nat.add_le_add_right hdiff_le 1
  · let φ : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → Fin (m / 2 + 1)
      | .inl _ => 0
      | .inr ⟨i, _⟩ => if _ : i.val < m / 2 then ⟨i.val + 1, by omega⟩ else 0
    have hsurj : Function.Surjective φ := fun c ↦ by
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨.inl 0, rfl⟩
      · have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h)
        refine ⟨.inr ⟨⟨c.val - 1, by omega⟩, 0⟩, ?_⟩
        dsimp [φ]
        have hlt : c.val - 1 < m / 2 := by omega
        rw [dite_eq_left hlt]
        apply Fin.ext
        change (c.val - 1) + 1 = c.val
        omega
    have hmaj : IsMajorityCColoring (friendshipGraph m) φ := by
      rw [isMajorityCColoring_iff_card]
      rintro (u | ⟨i, a⟩)
      · rw [degree_friendshipGraph_inl m u]
        let g : Fin m × Fin 2 → Fin 1 ⊕ Σ _ : Fin m, Fin 2 := fun p ↦ .inr ⟨p.1, p.2⟩
        have hg_inj : Function.Injective g := fun p q h ↦ by
          rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨h1, h2⟩
          exact Prod.ext h1 (eq_of_heq h2)
        have hsub :
            ((Finset.univ.filter fun i : Fin m ↦ m / 2 ≤ i.val) ×ˢ
                (Finset.univ : Finset (Fin 2))).image g ⊆
              {w ∈ (friendshipGraph m).neighborFinset (.inl u) | φ w = φ (.inl u)} := by
          intro w hw
          obtain ⟨⟨j, b⟩, hj, rfl⟩ := Finset.mem_image.mp hw
          have hj_ge : m / 2 ≤ j.val := (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2
          have hnot : ¬ j.val < m / 2 := by omega
          exact Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (friendshipGraph_adj_inl_inr u _),
              by simp [φ, g, hnot]⟩
        have hfilt_card : #(Finset.univ.filter fun j : Fin m ↦ m / 2 ≤ j.val) = m - m / 2 := by
          have hcompl : (Finset.univ.filter fun j : Fin m ↦ j.val < m / 2) ∪
              (Finset.univ.filter fun j : Fin m ↦ m / 2 ≤ j.val) = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact lt_or_ge j.val (m / 2)
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < m / 2)
              (Finset.univ.filter fun j : Fin m ↦ m / 2 ≤ j.val) := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          have hlt_card : #(Finset.univ.filter fun j : Fin m ↦ j.val < m / 2) = m / 2 := by
            have hbij : #(Finset.univ.filter fun j : Fin m ↦ j.val < m / 2) =
                #(Finset.univ : Finset (Fin (m / 2))) := by
              refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun j _ ↦ ⟨⟨j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            rw [hbij, Finset.card_fin]
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hcompl, Finset.card_fin, hlt_card] at hsum
          omega
        have hge := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_product, Finset.card_univ,
          Fintype.card_fin, hfilt_card] at hge
        omega
      · rw [degree_friendshipGraph_inr m ⟨i, a⟩]
        have hadj_other : (friendshipGraph m).Adj (.inr ⟨i, a⟩) (.inr ⟨i, 1 - a⟩) := by
          rw [friendshipGraph_adj_inr]
          refine ⟨fun h ↦ ?_, rfl⟩
          have hab : a = 1 - a := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          fin_cases a <;> simp at hab
        have hmem : (.inr ⟨i, 1 - a⟩ : Fin 1 ⊕ Σ _ : Fin m, Fin 2) ∈
            {w ∈ (friendshipGraph m).neighborFinset (.inr ⟨i, a⟩) |
              φ w = φ (.inr ⟨i, a⟩)} :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_other, rfl⟩
        have hpos : 0 < #{w ∈ (friendshipGraph m).neighborFinset (.inr ⟨i, a⟩) |
            φ w = φ (.inr ⟨i, a⟩)} :=
          Finset.card_pos.mpr ⟨.inr ⟨i, 1 - a⟩, hmem⟩
        omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

/-- Via `SimpleGraph.friendshipGraphIsoWindmillGraph`, the odd-order windmill graph
`SimpleGraph.windmillGraph (2 * m + 1)` also has majority $C$-chromatic number `m / 2 + 1`. -/
theorem majorityCChromaticNum_windmillGraph (m : ℕ) :
    majorityCChromaticNum (windmillGraph (2 * m + 1)) = m / 2 + 1 := by
  rw [← Iso.majorityCChromaticNum_eq (friendshipGraphIsoWindmillGraph m),
    majorityCChromaticNum_friendshipGraph]

/-- For `m ≥ 2`, the spanning star `starGraph (.inl 0)` of `SimpleGraph.friendshipGraph m` drops in
majority $C$-chromatic number from `m / 2 + 1 ≥ 2` down to `1`. -/
theorem friendshipGraph_spanning_star_drop {m : ℕ} (hm : 2 ≤ m) :
    starGraph (.inl 0 : Fin 1 ⊕ Σ _ : Fin m, Fin 2) ≤ friendshipGraph m ∧
      majorityCChromaticNum (starGraph (.inl 0 : Fin 1 ⊕ Σ _ : Fin m, Fin 2)) = 1 ∧
      2 ≤ majorityCChromaticNum (friendshipGraph m) := by
  let hub : Fin 1 ⊕ Σ _ : Fin m, Fin 2 := .inl 0
  refine ⟨starGraph_le_iff.mpr ?_, majorityCChromaticNum_starGraph_gen hub, ?_⟩
  · rintro (u | x) hne
    · exact absurd (congrArg Sum.inl (Subsingleton.elim 0 u)) hne
    · exact friendshipGraph_adj_inl_inr 0 x
  · rw [majorityCChromaticNum_friendshipGraph]
    omega

/-- For `n ≥ 4`, the cycle graph `cycleGraph n` is a spanning subgraph of the complete graph `⊤`
whose majority $C$-chromatic number increases from `1` to `n / 2 ≥ 2`. -/
theorem cycle_spanning_complete_rise {n : ℕ} (hn : 4 ≤ n) :
    cycleGraph n ≤ (⊤ : SimpleGraph (Fin n)) ∧
      majorityCChromaticNum (⊤ : SimpleGraph (Fin n)) = 1 ∧
      2 ≤ majorityCChromaticNum (cycleGraph n) := by
  refine ⟨le_top, majorityCChromaticNum_completeGraph_fin (by omega), ?_⟩
  rw [majorityCChromaticNum_cycleGraph (by omega)]
  omega

end SpanningSubgraphs

end Papers.arxiv_2604_20752
