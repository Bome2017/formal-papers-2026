module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2606_27120.BasicClasses
public import Papers.arxiv_2606_27120.Game

/-!
# Trees and Complete Graph Lower Sabotage Numbers

Formalization of the tree and complete-graph parts of Section 3 of Jakovac,
Klavžar, Mikalački, and Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`), under
standard Lean axioms (see `Unicyclic.lean` for Theorem `\label{thm:unicyclic}`):

* **Complete binary subtrees & trees**: `IsCompleteBinarySubtreeIn`,
  `IsCompleteBinarySubtree`, `treeSabotageFormula`, and
  `sabotageNumber_eq_of_isTree : sabotageNumber T = treeSabotageFormula T` for trees with
  `3 ≤ Fintype.card V`.
* **Complete graphs**: `lowerSabotageNumber_top` and
  `lowerSabotageNumber_completeGraph`, proving $\mathrm{sab}^-(K_n) = \lfloor \log_2 n \rfloor + 1$
  for all $n \ge 2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Complete Binary Subtrees and Sabotage Number of Trees -/

section Trees

/-- `IsCompleteBinarySubtreeIn T S u h` holds when `S` contains a complete binary subtree of
height `h` in `T` rooted at `u`: for `h = 0`, `u ∈ S`; for `h + 1`, `u ∈ S` and `u` has two
distinct neighbors `c₁, c₂` in `T` whose disjoint vertex subsets `S₁, S₂ ⊆ S \ {u}` each contain
a complete binary subtree of height `h` rooted at `c₁` and `c₂`, respectively. -/
def IsCompleteBinarySubtreeIn {V : Type*} (T : SimpleGraph V) (S : Set V) (u : V) : ℕ → Prop
  | 0 => u ∈ S
  | h + 1 =>
      u ∈ S ∧ ∃ (c₁ c₂ : V) (S₁ S₂ : Set V),
        T.Adj u c₁ ∧ T.Adj u c₂ ∧ c₁ ≠ c₂ ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ ⊆ S \ {u} ∧
        IsCompleteBinarySubtreeIn T S₁ c₁ h ∧ IsCompleteBinarySubtreeIn T S₂ c₂ h

/-- `IsCompleteBinarySubtree T u h` holds when `T` contains a complete binary subtree of height `h`
rooted at `u`. -/
def IsCompleteBinarySubtree {V : Type*} (T : SimpleGraph V) (u : V) (h : ℕ) : Prop :=
  IsCompleteBinarySubtreeIn T Set.univ u h

theorem isCompleteBinarySubtree_def {V : Type*} (T : SimpleGraph V) (u : V) (h : ℕ) :
    IsCompleteBinarySubtree T u h ↔ IsCompleteBinarySubtreeIn T Set.univ u h :=
  Iff.rfl

theorem IsCompleteBinarySubtreeIn.mem_set {V : Type*} {T : SimpleGraph V} {S : Set V}
    {u : V} {h : ℕ} (ht : IsCompleteBinarySubtreeIn T S u h) : u ∈ S := by
  cases h with | zero => exact ht | succ _ => exact ht.1

theorem IsCompleteBinarySubtreeIn.mono_set {V : Type*} {T : SimpleGraph V} {S S' : Set V}
    {u : V} {h : ℕ} (ht : IsCompleteBinarySubtreeIn T S u h) (hS : S ⊆ S') :
    IsCompleteBinarySubtreeIn T S' u h := by
  cases h with
  | zero => exact hS ht
  | succ h =>
    obtain ⟨hu, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj, hsub, ht₁, ht₂⟩ := ht
    exact ⟨hS hu, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj,
      hsub.trans (Set.sdiff_subset_sdiff_left hS), ht₁, ht₂⟩

theorem IsCompleteBinarySubtreeIn.mono_graph {V : Type*} {T T' : SimpleGraph V} {S : Set V}
    {u : V} {h : ℕ} (hTT' : T ≤ T') (ht : IsCompleteBinarySubtreeIn T S u h) :
    IsCompleteBinarySubtreeIn T' S u h := by
  induction h generalizing S u with
  | zero => exact ht
  | succ h ih =>
    obtain ⟨hu, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj, hsub, ht₁, ht₂⟩ := ht
    exact ⟨hu, c₁, c₂, S₁, S₂, hTT' hadj₁, hTT' hadj₂, hne, hdisj, hsub, ih ht₁, ih ht₂⟩

theorem IsCompleteBinarySubtree.mono_graph {V : Type*} {T T' : SimpleGraph V}
    {u : V} {h : ℕ} (hTT' : T ≤ T') (ht : IsCompleteBinarySubtree T u h) :
    IsCompleteBinarySubtree T' u h :=
  IsCompleteBinarySubtreeIn.mono_graph hTT' ht

theorem IsCompleteBinarySubtreeIn.of_le_height {V : Type*} {T : SimpleGraph V} {S : Set V}
    {u : V} {d h : ℕ} (hdh : d ≤ h) (ht : IsCompleteBinarySubtreeIn T S u h) :
    IsCompleteBinarySubtreeIn T S u d := by
  induction d generalizing u S h with
  | zero => exact ht.mem_set
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨hu, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj, hsub, ht₁, ht₂⟩ := ht
      exact ⟨hu, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj, hsub,
        ih (Nat.succ_le_succ_iff.mp hdh) ht₁, ih (Nat.succ_le_succ_iff.mp hdh) ht₂⟩

/-- Every complete binary subtree of height `h` contained in a finite vertex set `S` requires at
least `2 ^ (h + 1) - 1` vertices. -/
theorem IsCompleteBinarySubtreeIn.two_pow_sub_one_le_finset_card {V : Type*} {T : SimpleGraph V}
    {S : Finset V} {u : V} {h : ℕ} (ht : IsCompleteBinarySubtreeIn T (S : Set V) u h) :
    2 ^ (h + 1) - 1 ≤ S.card := by
  classical
  induction h generalizing S u with
  | zero => have : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, Finset.mem_coe.mp ht⟩; omega
  | succ h ih =>
    obtain ⟨hu, c₁, c₂, S₁, S₂, _, _, _, hdisj, hsub, ht₁, ht₂⟩ := ht
    let F₁ : Finset V := S.filter fun x ↦ x ∈ S₁; let F₂ : Finset V := S.filter fun x ↦ x ∈ S₂
    have hF₁ : (F₁ : Set V) = S₁ := by
      ext x; simp only [F₁, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun hx ↦ (hsub (Set.mem_union_left _ hx)).1
    have hF₂ : (F₂ : Set V) = S₂ := by
      ext x; simp only [F₂, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun hx ↦ (hsub (Set.mem_union_right _ hx)).1
    have hc₁ := ih (hF₁.symm ▸ ht₁); have hc₂ := ih (hF₂.symm ▸ ht₂)
    have hdisjF : Disjoint F₁ F₂ := Finset.disjoint_coe.mp (by rw [hF₁, hF₂]; exact hdisj)
    have hunion_sub : F₁ ∪ F₂ ⊆ S.erase u := by
      intro x hx; rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact Finset.mem_erase.mpr ⟨(hsub (Set.mem_union_left _ (hF₁ ▸ hx₁))).2,
          (hsub (Set.mem_union_left _ (hF₁ ▸ hx₁))).1⟩
      · exact Finset.mem_erase.mpr ⟨(hsub (Set.mem_union_right _ (hF₂ ▸ hx₂))).2,
          (hsub (Set.mem_union_right _ (hF₂ ▸ hx₂))).1⟩
    have hcard_le : F₁.card + F₂.card ≤ S.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjF, ← Finset.card_erase_of_mem (Finset.mem_coe.mp hu)]
      exact Finset.card_le_card hunion_sub
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (h + 1 + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) := by rw [pow_succ]; omega
    omega

/-- Every complete binary subtree of height `h` in a finite graph requires `2 ^ (h + 1) - 1 ≤ |V|`.
-/
theorem IsCompleteBinarySubtreeIn.two_pow_sub_one_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} {S : Set V} {u : V} {h : ℕ} (ht : IsCompleteBinarySubtreeIn T S u h) :
    2 ^ (h + 1) - 1 ≤ Fintype.card V := by
  have ht' : IsCompleteBinarySubtreeIn T ((Finset.univ : Finset V) : Set V) u h := by
    simpa using ht.mono_set (Set.subset_univ S)
  simpa using ht'.two_pow_sub_one_le_finset_card

theorem IsCompleteBinarySubtree.two_pow_sub_one_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} {u : V} {h : ℕ} (ht : IsCompleteBinarySubtree T u h) :
    2 ^ (h + 1) - 1 ≤ Fintype.card V :=
  IsCompleteBinarySubtreeIn.two_pow_sub_one_le_card ht

/-- In a rooted tree `(T, r)`, any complete binary subtree rooted at a child `y` of `p` that avoids
`p` can be trimmed to a subset `S' ⊆ S ∩ hT.sector r y`. -/
theorem IsCompleteBinarySubtreeIn.exists_subset_sector {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r p y : V} (hp : hT.IsChild r p y) {S : Set V} {h : ℕ}
    (hpS : p ∉ S) (ht : IsCompleteBinarySubtreeIn T S y h) :
    ∃ S' ⊆ S ∩ hT.sector r y, IsCompleteBinarySubtreeIn T S' y h := by
  induction h generalizing p y S with
  | zero =>
    refine ⟨{y}, fun x hx ↦ ?_, Set.mem_singleton y⟩
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨ht, hT.self_mem_sector r y⟩
  | succ h ih =>
    obtain ⟨hyS, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj, hsub, ht₁, ht₂⟩ := ht
    have hchild₁ : hT.IsChild r y c₁ := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj₁ with hc | hup
      · exact hc
      · exact absurd (hsub (Set.mem_union_left _ (hp.unique_parent hup ▸ ht₁.mem_set))).1 hpS
    have hchild₂ : hT.IsChild r y c₂ := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj₂ with hc | hup
      · exact hc
      · exact absurd (hsub (Set.mem_union_right _ (hp.unique_parent hup ▸ ht₂.mem_set))).1 hpS
    obtain ⟨S'₁, hS'₁, ht'₁⟩ := ih hchild₁ (fun hy ↦ (hsub (Set.mem_union_left _ hy)).2 rfl) ht₁
    obtain ⟨S'₂, hS'₂, ht'₂⟩ := ih hchild₂ (fun hy ↦ (hsub (Set.mem_union_right _ hy)).2 rfl) ht₂
    refine ⟨insert y (S'₁ ∪ S'₂), ?_, Set.mem_insert y _, c₁, c₂, S'₁, S'₂, hadj₁, hadj₂, hne,
      hdisj.mono (hS'₁.trans Set.inter_subset_left) (hS'₂.trans Set.inter_subset_left), ?_,
      ht'₁, ht'₂⟩
    · intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx₁ | hx₂
      · exact ⟨hyS, hT.self_mem_sector r _⟩
      · exact ⟨(hsub (Set.mem_union_left _ (hS'₁ hx₁).1)).1,
          hT.isAncestor_trans hchild₁.isAncestor (hS'₁ hx₁).2⟩
      · exact ⟨(hsub (Set.mem_union_right _ (hS'₂ hx₂).1)).1,
          hT.isAncestor_trans hchild₂.isAncestor (hS'₂ hx₂).2⟩
    · rintro x (hx₁ | hx₂)
      · exact ⟨Set.mem_insert_of_mem _ (Or.inl hx₁), (hsub (Set.mem_union_left _ (hS'₁ hx₁).1)).2⟩
      · exact ⟨Set.mem_insert_of_mem _ (Or.inr hx₂), (hsub (Set.mem_union_right _ (hS'₂ hx₂).1)).2⟩

/-- If a tree `T` on `2 ^ (h + 1) - 1` vertices (`1 ≤ h`) contains a complete binary subtree of
height `h` rooted at `u`, then `T.degree u ≤ 2` since the height-`h` binary subtree already spans
all vertices of `T`. -/
theorem degree_le_two_of_isCompleteBinarySubtree_full {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u : V} {h : ℕ} (hh : 1 ≤ h)
    (hcard : Fintype.card V = 2 ^ (h + 1) - 1) (ht : IsCompleteBinarySubtree T u h) :
    T.degree u ≤ 2 := by
  classical
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨_, c₁, c₂, S₁, S₂, hadj₁, hadj₂, _, hdisj, hsub, ht₁, ht₂⟩ := ht
  obtain ⟨S'₁, hS'₁, ht'₁⟩ := ht₁.exists_subset_sector hT ⟨hadj₁, hT.isAncestor_root u c₁⟩
    (fun hu ↦ (hsub (Set.mem_union_left _ hu)).2 rfl)
  obtain ⟨S'₂, hS'₂, ht'₂⟩ := ht₂.exists_subset_sector hT ⟨hadj₂, hT.isAncestor_root u c₂⟩
    (fun hu ↦ (hsub (Set.mem_union_right _ hu)).2 rfl)
  let F₁ : Finset V := Finset.univ.filter fun x ↦ x ∈ S'₁
  let F₂ : Finset V := Finset.univ.filter fun x ↦ x ∈ S'₂
  have hF₁ : (F₁ : Set V) = S'₁ := by ext x; simp [F₁]
  have hF₂ : (F₂ : Set V) = S'₂ := by ext x; simp [F₂]
  have hc₁ := (hF₁.symm ▸ ht'₁).two_pow_sub_one_le_finset_card
  have hc₂ := (hF₂.symm ▸ ht'₂).two_pow_sub_one_le_finset_card
  have hdisjF : Disjoint F₁ F₂ := Finset.disjoint_coe.mp (by
    rw [hF₁, hF₂]; exact Disjoint.mono (hS'₁.trans Set.inter_subset_left)
      (hS'₂.trans Set.inter_subset_left) hdisj)
  have hunion_sub : F₁ ∪ F₂ ⊆ Finset.univ.erase u := by
    intro x hx; rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact Finset.mem_erase.mpr
        ⟨(hsub (Set.mem_union_left _ (hS'₁ (hF₁ ▸ hx₁)).1)).2, Finset.mem_univ x⟩
    · exact Finset.mem_erase.mpr
        ⟨(hsub (Set.mem_union_right _ (hS'₂ (hF₂ ▸ hx₂)).1)).2, Finset.mem_univ x⟩
  have hpow : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (h' + 1 + 1) = 2 ^ (h' + 1) + 2 ^ (h' + 1) := by
    rw [show h' + 1 + 1 = (h' + 1) + 1 from rfl, pow_succ]; omega
  have hcard_er : (Finset.univ.erase u).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hunion_eq : F₁ ∪ F₂ = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hunion_sub (by rw [Finset.card_union_of_disjoint hdisjF]; omega)
  rw [← card_neighborFinset_eq_degree]
  have hnb_sub : T.neighborFinset u ⊆ {c₁, c₂} := by
    intro w hw; have hadj_uw : T.Adj u w := (mem_neighborFinset T u w).mp hw
    have hw_mem : w ∈ F₁ ∪ F₂ := by
      rw [hunion_eq]; exact Finset.mem_erase.mpr ⟨hadj_uw.ne', Finset.mem_univ w⟩
    have h_eq_of_sec : ∀ {c : V}, T.Adj u c → w ∈ hT.sector u c → w = c := by
      intro c hadj_uc hw_sec
      have hdist := hT.isAncestor_iff_dist_add_dist_eq.mp hw_sec
      have huc1 : T.dist u c = 1 := dist_eq_one_iff_adj.mpr hadj_uc
      have huw1 : T.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj_uw
      exact (hT.connected.dist_eq_zero_iff.mp (by omega : T.dist c w = 0)).symm
    rcases Finset.mem_union.mp hw_mem with hw₁ | hw₂
    · simp [h_eq_of_sec hadj₁ (hS'₁ (hF₁ ▸ hw₁)).2]
    · simp [h_eq_of_sec hadj₂ (hS'₂ (hF₂ ▸ hw₂)).2]
  exact (Finset.card_le_card hnb_sub).trans (by simpa using Finset.card_insert_le c₁ {c₂})

/-- The closed-form expression for the sabotage number of a tree `T` of order at least `3`:
the maximum of `h + 1 + [2 < T.degree u]` over all complete binary subtrees of height `h`
rooted at `u` in `T`. -/
noncomputable def treeSabotageFormula {V : Type*} [Fintype V] (T : SimpleGraph V) : ℕ := by
  classical
  exact sSup { k : ℕ | ∃ (u : V) (h : ℕ), IsCompleteBinarySubtree T u h ∧
    k = h + 1 + if 2 < T.degree u then 1 else 0 }

theorem treeSabotageFormula_def {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    treeSabotageFormula T = sSup { k : ℕ | ∃ (u : V) (h : ℕ), IsCompleteBinarySubtree T u h ∧
      k = h + 1 + if 2 < T.degree u then 1 else 0 } := by
  unfold treeSabotageFormula; convert rfl

private lemma bddAbove_treeSabotageFormula_set {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] :
    BddAbove { k : ℕ | ∃ (u : V) (h : ℕ), IsCompleteBinarySubtree T u h ∧
      k = h + 1 + if 2 < T.degree u then 1 else 0 } := by
  refine ⟨Fintype.card V + 1, ?_⟩
  rintro _ ⟨u, h, ht, rfl⟩
  have hlin : ∀ k : ℕ, k + 1 ≤ 2 ^ (k + 1) - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hpow2 : 2 ^ ((k + 1) + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; omega
      omega
  have hle : h + 1 ≤ Fintype.card V := (hlin h).trans ht.two_pow_sub_one_le_card
  split_ifs <;> omega

theorem le_treeSabotageFormula {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {u : V} {h : ℕ} (ht : IsCompleteBinarySubtree T u h) :
    h + 1 + (if 2 < T.degree u then 1 else 0) ≤ treeSabotageFormula T := by
  rw [treeSabotageFormula_def]
  exact le_csSup (bddAbove_treeSabotageFormula_set T) ⟨u, h, ht, rfl⟩

theorem treeSabotageFormula_le_iff {V : Type*} [Fintype V] [Nonempty V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {B : ℕ} :
    treeSabotageFormula T ≤ B ↔
      ∀ (u : V) (h : ℕ), IsCompleteBinarySubtree T u h →
        h + 1 + (if 2 < T.degree u then 1 else 0) ≤ B := by
  refine ⟨fun hB u h ht ↦ (le_treeSabotageFormula ht).trans hB, fun hB ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : { k : ℕ | ∃ (u : V) (h : ℕ), IsCompleteBinarySubtree T u h ∧
      k = h + 1 + if 2 < T.degree u then 1 else 0 }.Nonempty :=
    ⟨0 + 1 + (if 2 < T.degree v₀ then 1 else 0), v₀, 0, Set.mem_univ v₀, rfl⟩
  rw [treeSabotageFormula_def]; exact csSup_le hne fun _ ⟨u, h, ht, hk⟩ ↦ hk ▸ hB u h ht

private lemma two_le_sabotageNumber_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) : 2 ≤ sabotageNumber T := by
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨p⟩ := hT.connected u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact two_le_sabotageNumber_of_adj hadj

/-- On Blocker's turn at `u`, if `S` contains a complete binary subtree of height `h` rooted at `u`
with `S ∩ vis ⊆ {u}` and all edges of `T` inside `S` available in `rem`, Runner guarantees at least
`h + vis.card` visited vertices. -/
private lemma add_card_le_sabotageBlockerVal_of_isCompleteBinarySubtreeIn {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} :
    ∀ h : ℕ, ∀ (S : Set V) (u : V) (vis : Finset V) (rem : Finset (Sym2 V)),
      IsCompleteBinarySubtreeIn T S u h →
      u ∈ vis →
      S ∩ (vis : Set V) ⊆ {u} →
      (∀ x ∈ S, ∀ y ∈ S, T.Adj x y → s(x, y) ∈ rem) →
      h + vis.card ≤ sabotageBlockerVal u vis rem
  | 0, _, u, vis, rem, _, _, _, _ => by simpa using card_le_sabotageBlockerVal u vis rem
  | h + 1, S, u, vis, rem, ht, _, hinter, hrem => by
    obtain ⟨huS, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hc12, hdisj, hsub, ht₁, ht₂⟩ := ht
    have hc₁_sub := hsub (Set.mem_union_left _ ht₁.mem_set)
    have hc₂_sub := hsub (Set.mem_union_right _ ht₂.mem_set)
    have hrem₁ : s(u, c₁) ∈ rem := hrem u huS c₁ hc₁_sub.1 hadj₁
    have hrem₂ : s(u, c₂) ∈ rem := hrem u huS c₂ hc₂_sub.1 hadj₂
    rw [le_sabotageBlockerVal_iff ⟨s(u, c₁), hrem₁⟩]
    intro e _
    let B₁ : Set (Sym2 V) :=
      insert s(u, c₁) { e' : Sym2 V | ∃ x ∈ S₁, ∃ y ∈ S₁, T.Adj x y ∧ e' = s(x, y) }
    let B₂ : Set (Sym2 V) :=
      insert s(u, c₂) { e' : Sym2 V | ∃ x ∈ S₂, ∃ y ∈ S₂, T.Adj x y ∧ e' = s(x, y) }
    have hdisjB : Disjoint B₁ B₂ := by
      rw [Set.disjoint_left]; intro e' he₁ he₂
      rcases he₁ with rfl | ⟨x₁, hx₁, y₁, hy₁, _, rfl⟩
      · rcases he₂ with heq | ⟨x₂, hx₂, y₂, hy₂, _, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨huc₂, _⟩
          · exact hc12 h12
          · exact hc₂_sub.2 huc₂.symm
        · rcases Sym2.eq_iff.mp heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact (hsub (Set.mem_union_right _ hx₂)).2 (Set.mem_singleton_iff.mpr hux.symm)
          · exact (hsub (Set.mem_union_right _ hy₂)).2 (Set.mem_singleton_iff.mpr huy.symm)
      · rcases he₂ with heq | ⟨x₂, hx₂, _, _, _, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hsub (Set.mem_union_left _ hx₁)).2 (by simp)
          · exact (hsub (Set.mem_union_left _ hy₁)).2 (by simp)
        · rcases Sym2.eq_iff.mp heq with ⟨hx12, _⟩ | ⟨_, hy12⟩
          · exact Set.disjoint_left.mp hdisj hx₁ (hx12 ▸ hx₂)
          · exact Set.disjoint_left.mp hdisj hy₁ (hy12 ▸ hx₂)
    have hstep : ∀ {c : V} {Sc : Set V},
        T.Adj u c → Sc ⊆ S \ {u} → IsCompleteBinarySubtreeIn T Sc c h →
        s(u, c) ∈ rem → e ≠ s(u, c) →
        (∀ x ∈ Sc, ∀ y ∈ Sc, T.Adj x y → e ≠ s(x, y)) →
        h + 1 + vis.card ≤ sabotageRunnerVal u vis (rem.erase e) := by
      intro c Sc hadjc hSc htc hremc he_uc he_Sc
      have hc_not_vis : c ∉ vis := fun hc_vis ↦
        (hSc htc.mem_set).2 (Set.mem_singleton_iff.mp (hinter ⟨(hSc htc.mem_set).1, hc_vis⟩))
      have hinter_c : Sc ∩ (insert c vis : Finset V) ⊆ {c} := by
        intro x ⟨hxSc, hxvis⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxvis) with rfl | hxvis₀
        · exact Set.mem_singleton _
        · exact absurd (Set.mem_singleton_iff.mp (hinter ⟨(hSc hxSc).1, hxvis₀⟩)) (hSc hxSc).2
      have hrem_c : ∀ x ∈ Sc, ∀ y ∈ Sc, T.Adj x y → s(x, y) ∈ (rem.erase e).erase s(u, c) := by
        intro x hxSc y hySc hadjxy
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(he_Sc x hxSc y hySc hadjxy).symm,
          hrem x (hSc hxSc).1 y (hSc hySc).1 hadjxy⟩⟩
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hSc hxSc).2 rfl
        · exact (hSc hySc).2 rfl
      have hih := add_card_le_sabotageBlockerVal_of_isCompleteBinarySubtreeIn h Sc c (insert c vis)
        ((rem.erase e).erase s(u, c)) htc (Finset.mem_insert_self c vis) hinter_c hrem_c
      rw [Finset.card_insert_of_notMem hc_not_vis] at hih
      exact (by omega : h + 1 + vis.card ≤ h + (vis.card + 1)).trans
        (hih.trans (le_sabotageRunnerVal_of_mem hadjc.ne'
          (Finset.mem_erase.mpr ⟨he_uc.symm, hremc⟩)))
    by_cases heB₁ : e ∈ B₁
    · have heB₂ : e ∉ B₂ := Set.disjoint_left.mp hdisjB heB₁
      exact hstep hadj₂ (Set.subset_union_right.trans hsub) ht₂ hrem₂ (fun h' ↦ heB₂ (Or.inl h'))
        (fun x hx y hy hadjxy h' ↦ heB₂ (Or.inr ⟨x, hx, y, hy, hadjxy, h'⟩))
    · exact hstep hadj₁ (Set.subset_union_left.trans hsub) ht₁ hrem₁ (fun h' ↦ heB₁ (Or.inl h'))
        (fun x hx y hy hadjxy h' ↦ heB₁ (Or.inr ⟨x, hx, y, hy, hadjxy, h'⟩))

/-- Lower bound of Theorem `\label{thm:trees}`: `treeSabotageFormula T ≤ sabotageNumber T`. -/
theorem treeSabotageFormula_le_sabotageNumber {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    treeSabotageFormula T ≤ sabotageNumber T := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [treeSabotageFormula_le_iff]
  intro u h ht
  split_ifs with hdeg
  · cases h with
    | zero => exact two_le_sabotageNumber_of_isTree hT hcard
    | succ h' =>
      obtain ⟨_, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hc12, hdisj, hsub, ht₁, ht₂⟩ := ht
      have huS₁ : u ∉ S₁ := fun hu ↦ (hsub (Set.mem_union_left _ hu)).2 rfl
      have huS₂ : u ∉ S₂ := fun hu ↦ (hsub (Set.mem_union_right _ hu)).2 rfl
      have hc₁_child : hT.IsChild u u c₁ := ⟨hadj₁, hT.isAncestor_root u c₁⟩
      have hc₂_child : hT.IsChild u u c₂ := ⟨hadj₂, hT.isAncestor_root u c₂⟩
      obtain ⟨S'₁, hS'₁, ht'₁⟩ := ht₁.exists_subset_sector hT hc₁_child huS₁
      obtain ⟨S'₂, hS'₂, ht'₂⟩ := ht₂.exists_subset_sector hT hc₂_child huS₂
      have h3 : 2 < (T.neighborFinset u).card := by rwa [card_neighborFinset_eq_degree]
      have hex_w : ∃ w ∈ T.neighborFinset u, w ∉ ({c₁, c₂} : Finset V) := by
        by_contra hno; push Not at hno
        have := Finset.card_le_card (s := T.neighborFinset u) (t := {c₁, c₂}) hno
        have := Finset.card_pair hc12; omega
      obtain ⟨w, hw_nb, hw_not⟩ := hex_w
      have hadj_uw : T.Adj u w := (mem_neighborFinset T u w).mp hw_nb
      have hw_child : hT.IsChild u u w := ⟨hadj_uw, hT.isAncestor_root u w⟩
      have hw_not_S'₁ : w ∉ S'₁ := fun hw ↦ Set.disjoint_left.mp
        (hT.disjoint_sector_of_isChild_ne hw_child hc₁_child fun h ↦ hw_not (by simp [h]))
        (hT.self_mem_sector u w) (hS'₁ hw).2
      have hw_not_S'₂ : w ∉ S'₂ := fun hw ↦ Set.disjoint_left.mp
        (hT.disjoint_sector_of_isChild_ne hw_child hc₂_child fun h ↦ hw_not (by simp [h]))
        (hT.self_mem_sector u w) (hS'₂ hw).2
      let S' : Set V := insert u (S'₁ ∪ S'₂)
      have hw_not_S' : w ∉ S' := by
        rintro (rfl | hw₁ | hw₂)
        · exact hadj_uw.ne rfl
        · exact hw_not_S'₁ hw₁
        · exact hw_not_S'₂ hw₂
      have htS' : IsCompleteBinarySubtreeIn T S' u (h' + 1) :=
        ⟨Set.mem_insert u _, c₁, c₂, S'₁, S'₂, hadj₁, hadj₂, hc12,
          hdisj.mono (hS'₁.trans Set.inter_subset_left) (hS'₂.trans Set.inter_subset_left),
          fun x hx ↦ ⟨Set.mem_insert_of_mem _ hx, fun hxu ↦ by
            rcases hxu ▸ hx with h1 | h2
            · exact huS₁ (hS'₁ h1).1
            · exact huS₂ (hS'₂ h2).1⟩, ht'₁, ht'₂⟩
      have hinter : S' ∩ ({w, u} : Finset V) ⊆ {u} := by
        intro x ⟨hxS', hxwu⟩; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxwu) with rfl | hxu
        · exact absurd hxS' hw_not_S'
        · exact Finset.mem_singleton.mp hxu
      have hrem : ∀ x ∈ S', ∀ y ∈ S', T.Adj x y → s(x, y) ∈ T.edgeFinset.erase s(w, u) := by
        intro x hxS' y hyS' hadjxy
        refine Finset.mem_erase.mpr ⟨?_, mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadjxy)⟩
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hw_not_S' ‹_›
      have hval := add_card_le_sabotageBlockerVal_of_isCompleteBinarySubtreeIn (h' + 1) S' u {w, u}
        (T.edgeFinset.erase s(w, u)) htS' (by simp) hinter hrem
      have := Finset.card_pair hadj_uw.ne'
      exact (by omega : h' + 1 + 1 + 1 ≤ h' + 1 + ({w, u} : Finset V).card).trans
        (hval.trans (le_sabotageNumber_of_adj hadj_uw.symm))
  · cases h with
    | zero => exact (by omega : 0 + 1 + 0 ≤ 2).trans (two_le_sabotageNumber_of_isTree hT hcard)
    | succ h' =>
      obtain ⟨_, c₁, c₂, S₁, S₂, hadj₁, _, _, _, hsub, ht₁, _⟩ := ht
      have huS₁ : u ∉ S₁ := fun hu ↦ (hsub (Set.mem_union_left _ hu)).2 rfl
      have hinter : S₁ ∩ ({u, c₁} : Finset V) ⊆ {c₁} := by
        intro x ⟨hxS₁, hxuc⟩; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxuc) with rfl | hxc
        · exact absurd hxS₁ huS₁
        · exact Finset.mem_singleton.mp hxc
      have hrem : ∀ x ∈ S₁, ∀ y ∈ S₁, T.Adj x y → s(x, y) ∈ T.edgeFinset.erase s(u, c₁) := by
        intro x hxS₁ y hyS₁ hadjxy
        refine Finset.mem_erase.mpr ⟨?_, mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadjxy)⟩
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact huS₁ ‹_›
      have hval := add_card_le_sabotageBlockerVal_of_isCompleteBinarySubtreeIn h' S₁ c₁ {u, c₁}
        (T.edgeFinset.erase s(u, c₁)) ht₁ (by simp) hinter hrem
      have := Finset.card_pair hadj₁.ne
      exact (by omega : h' + 1 + 1 + 0 ≤ h' + ({u, c₁} : Finset V).card).trans
        (hval.trans (le_sabotageNumber_of_adj hadj₁))

/-- Optimal number of additional edges Runner can guarantee to traverse inside the sector
`hT.sector x y` starting from `y` on Blocker's turn after entering along `x → y`. -/
noncomputable def branchVal {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x y : V) : ℕ := by
  classical
  let sec : Finset V := (hT.sector x y).toFinset
  exact sabotageBlockerVal y {y} (T.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ sec) - 1

private lemma sabotageBlockerVal_eq_branchVal_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {x y : V} (hadj : T.Adj x y) :
    sabotageBlockerVal y {x, y} (T.edgeFinset.erase s(x, y)) = branchVal hT x y + 2 := by
  classical
  let sec : Finset V := (hT.sector x y).toFinset
  have hy_sec : y ∈ sec := Set.mem_toFinset.mpr (hT.self_mem_sector x y)
  have hxy_child : hT.IsChild x x y := ⟨hadj, hT.isAncestor_root x y⟩
  have hx_not_sec : x ∉ sec :=
    fun hx ↦ hT.notMem_sector_of_isChild hxy_child (Set.mem_toFinset.mp hx)
  have hclosed : ∀ u ∈ sec, ∀ v ∉ sec, s(u, v) ∉ T.edgeFinset.erase s(x, y) := by
    intro u hu v hv hmem; obtain ⟨hne_xy, he_T⟩ := Finset.mem_erase.mp hmem
    have hu_anc : hT.IsAncestor x y u := Set.mem_toFinset.mp hu
    rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp
      (T.mem_edgeSet.mp (mem_edgeFinset.mp he_T)) with hchild | hup
    · exact hv (Set.mem_toFinset.mpr (hT.isAncestor_trans hu_anc hchild.isAncestor))
    · have hu_ne_x : u ≠ x := fun h ↦ hx_not_sec (h ▸ hu)
      have hv_par : hT.treeParent x u = v := hT.isAncestor_treeParent_of_isChild hup
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hu_ne_x).mp hu_anc with rfl | hanc_p
      · have hxv : x = v := by rw [← hv_par, hT.isAncestor_treeParent_of_isChild hxy_child]
        rw [← hxv] at hne_xy; exact hne_xy Sym2.eq_swap
      · exact hv (Set.mem_toFinset.mpr (hv_par ▸ hanc_p))
  have hinter : ({x, y} : Finset V) ∩ sec = {y} := by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hz⟩ ↦ h.elim (fun h1 ↦ absurd (h1 ▸ hz) hx_not_sec) id,
      fun h ↦ ⟨Or.inr h, h ▸ hy_sec⟩⟩
  have hsdiff : (({x, y} : Finset V) \ sec).card = 1 := by
    have heq : ({x, y} : Finset V) \ sec = {x} := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hz⟩ ↦ h.elim id (fun h2 ↦ absurd (h2 ▸ hy_sec) hz),
        fun h ↦ ⟨Or.inl h, h ▸ hx_not_sec⟩⟩
    rw [heq, Finset.card_singleton]
  have hfilt : ((T.edgeFinset.erase s(x, y)).filter fun e ↦ ∀ z ∈ e, z ∈ sec) =
      T.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ sec := by
    ext e; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, he⟩, hall⟩ ↦ ⟨he, hall⟩, fun ⟨he, hall⟩ ↦ ⟨⟨fun h ↦
      hx_not_sec (hall x (h ▸ Sym2.mem_mk_left x y)), he⟩, hall⟩⟩
  have hval := sabotageBlockerVal_closed_eq (vis := {x, y}) hy_sec hclosed
  rw [hinter, hsdiff, hfilt] at hval
  have h1 : 1 ≤ sabotageBlockerVal y {y} (T.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ sec) := by
    simpa using card_le_sabotageBlockerVal y {y} _
  have hbranch : branchVal hT x y =
      sabotageBlockerVal y {y} (T.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ sec) - 1 := by
    unfold branchVal; convert rfl
  omega

private lemma sector_eq_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y c : V} (hadj : T.Adj x y) (hc : hT.IsChild x y c) :
    hT.sector y c = hT.sector x c := by
  ext z; simp only [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
  have hxc : T.dist x c = T.dist x y + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
  have hyc : T.dist y c = 1 := dist_eq_one_iff_adj.mpr hc.adj
  constructor
  · intro hyz
    have hnot_x : x ∉ (hT.uniquePath y z).support := by
      intro hx_mem
      have hcx : c ≠ x := by
        rintro rfl; have := dist_eq_one_iff_adj.mpr hadj; rw [dist_self] at hxc; omega
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        ⟨hc.adj, hT.isAncestor_root y c⟩ ⟨hadj.symm, hT.isAncestor_root y x⟩ hcx)
        (hT.isAncestor_iff_dist_add_dist_eq.mpr hyz) hx_mem
    have heq : Walk.cons hadj (hT.uniquePath y z) = hT.uniquePath x z :=
      hT.uniquePath_eq_of_isPath (Walk.IsPath.cons (hT.uniquePath_isPath y z) hnot_x)
    have hc_mem : c ∈ (hT.uniquePath x z).support := by
      rw [← heq]
      exact List.mem_cons_of_mem _ ((hT.isAncestor_iff_dist_add_dist_eq (o := y)).mpr hyz)
    exact hT.isAncestor_iff_dist_add_dist_eq.mp hc_mem
  · intro hxz
    have hyz := hT.isAncestor_iff_dist_add_dist_eq.mp
      (hT.isAncestor_trans hc.isAncestor (hT.isAncestor_iff_dist_add_dist_eq.mpr hxz))
    omega

private lemma exists_two_children_branchVal_ge {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (hadj : T.Adj x y) {d : ℕ}
    (hd : d + 1 ≤ branchVal hT x y) :
    ∃ c₁ ∈ hT.children x y, ∃ c₂ ∈ hT.children x y,
      c₁ ≠ c₂ ∧ d ≤ branchVal hT y c₁ ∧ d ≤ branchVal hT y c₂ := by
  classical
  let sec : Finset V := (hT.sector x y).toFinset
  let remSec : Finset (Sym2 V) := T.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ sec
  have hbranch : branchVal hT x y = sabotageBlockerVal y {y} remSec - 1 := by
    unfold branchVal; convert rfl
  have hval : d + 2 ≤ sabotageBlockerVal y {y} remSec := by omega
  have hxy_child : hT.IsChild x x y := ⟨hadj, hT.isAncestor_root x y⟩
  have hx_not_sec : x ∉ sec :=
    fun hx ↦ hT.notMem_sector_of_isChild hxy_child (Set.mem_toFinset.mp hx)
  have hchild_of_mem : ∀ c : V, c ≠ y → s(y, c) ∈ remSec → hT.IsChild x y c := by
    intro c _ hmem; obtain ⟨heT, hall⟩ := Finset.mem_filter.mp hmem
    rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp
      (T.mem_edgeSet.mp (mem_edgeFinset.mp heT)) with hc | hup
    · exact hc
    · exact absurd (hup.unique_parent hxy_child ▸ hall c (Sym2.mem_mk_right y c)) hx_not_sec
  have hmem_of_child : ∀ c ∈ hT.children x y, s(y, c) ∈ remSec := by
    intro c hc; have hchild : hT.IsChild x y c := hc
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (T.mem_edgeSet.mpr hchild.adj), fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Set.mem_toFinset.mpr (hT.self_mem_sector x _)
    · exact Set.mem_toFinset.mpr hchild.isAncestor
  have hstep_other : ∀ c₀ ∈ hT.children x y,
      ∃ c ∈ hT.children x y, c ≠ c₀ ∧ d ≤ branchVal hT y c := by
    intro c₀ hc₀; have hc₀_rem : s(y, c₀) ∈ remSec := hmem_of_child c₀ hc₀
    have hrun : d + 2 ≤ sabotageRunnerVal y {y} (remSec.erase s(y, c₀)) :=
      (le_sabotageBlockerVal_iff ⟨s(y, c₀), hc₀_rem⟩).mp hval s(y, c₀) hc₀_rem
    rcases le_sabotageRunnerVal_iff.mp hrun with hcard1 | ⟨c, hcy, hmem_er, hblk⟩
    · simp at hcard1
    · obtain ⟨hne_c₀, hmem_sec⟩ := Finset.mem_erase.mp hmem_er
      have hc_child : hT.IsChild x y c := hchild_of_mem c hcy hmem_sec
      have hsub : (remSec.erase s(y, c₀)).erase s(y, c) ⊆ T.edgeFinset.erase s(y, c) :=
        fun e he ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1,
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))).1⟩
      have hmono := sabotageBlockerVal_mono_rem (v := c) (vis := {c, y}) hsub
      rw [Finset.pair_comm c y] at hblk hmono
      rw [sabotageBlockerVal_eq_branchVal_add_two hT hc_child.adj] at hmono
      exact ⟨c, hc_child, fun h ↦ hne_c₀ (by rw [h]), by omega⟩
  have hchildren_ne : (hT.children x y).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hno_move : ∀ w : V, w ≠ y → s(y, w) ∉ remSec := fun w hwy hmem ↦
      Set.eq_empty_iff_forall_notMem.mp hempty w (hchild_of_mem w hwy hmem)
    have hle1 : sabotageBlockerVal y {y} remSec ≤ 1 :=
      (sabotageBlockerVal_le_sabotageRunnerVal y {y} remSec).trans
        (by rw [sabotageRunnerVal_eq_card_of_forall hno_move]; simp)
    omega
  obtain ⟨c₀, hc₀⟩ := hchildren_ne; obtain ⟨c₂, hc₂, _, hd₂⟩ := hstep_other c₀ hc₀
  obtain ⟨c₁, hc₁, hc12, hd₁⟩ := hstep_other c₂ hc₂; exact ⟨c₁, hc₁, c₂, hc₂, hc12, hd₁, hd₂⟩

private lemma isCompleteBinarySubtreeIn_sector_of_le_branchVal {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ d : ℕ, ∀ {x y : V}, T.Adj x y → d ≤ branchVal hT x y →
      IsCompleteBinarySubtreeIn T (hT.sector x y) y d
  | 0, x, y, _, _ => hT.self_mem_sector x y
  | d + 1, x, y, hadj, hd => by
    classical
    obtain ⟨c₁, hchild₁, c₂, hchild₂, hc12, hd₁, hd₂⟩ := exists_two_children_branchVal_ge hT hadj hd
    have ht₁ := isCompleteBinarySubtreeIn_sector_of_le_branchVal hT d hchild₁.adj hd₁
    have ht₂ := isCompleteBinarySubtreeIn_sector_of_le_branchVal hT d hchild₂.adj hd₂
    rw [sector_eq_of_isChild hT hadj hchild₁] at ht₁
    rw [sector_eq_of_isChild hT hadj hchild₂] at ht₂
    refine ⟨hT.self_mem_sector x y, c₁, c₂, hT.sector x c₁, hT.sector x c₂,
      hchild₁.adj, hchild₂.adj, hc12, hT.disjoint_sector_of_isChild_ne hchild₁ hchild₂ hc12,
      ?_, ht₁, ht₂⟩
    rintro z (hz₁ | hz₂)
    · exact ⟨hT.isAncestor_trans hchild₁.isAncestor hz₁,
        fun hzy ↦ hT.notMem_sector_of_isChild hchild₁ (hzy ▸ hz₁)⟩
    · exact ⟨hT.isAncestor_trans hchild₂.isAncestor hz₂,
        fun hzy ↦ hT.notMem_sector_of_isChild hchild₂ (hzy ▸ hz₂)⟩

/-- Upper bound of Theorem `\label{thm:trees}`: `sabotageNumber T ≤ treeSabotageFormula T`. -/
theorem sabotageNumber_le_treeSabotageFormula {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    sabotageNumber T ≤ treeSabotageFormula T := by
  classical
  have h2_formula : 2 ≤ treeSabotageFormula T := by
    have hex_deg2 : ∃ u : V, 2 ≤ T.degree u := by
      by_contra hno; push Not at hno
      have hsum := T.sum_degrees_eq_twice_card_edges
      have hle : ∑ v : V, T.degree v ≤ ∑ _ : V, 1 :=
        Finset.sum_le_sum fun v _ ↦ Nat.lt_succ_iff.mp (hno v)
      have hcard_e := hT.card_edgeFinset
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle hcard_e; omega
    obtain ⟨u, hu2⟩ := hex_deg2; rw [← card_neighborFinset_eq_degree] at hu2
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (T.neighborFinset u).card)
    obtain ⟨c₂, hc₂, hc12'⟩ := Finset.exists_mem_ne (by omega : 1 < (T.neighborFinset u).card) c₁
    have hc12 : c₁ ≠ c₂ := hc12'.symm
    have ht1 : IsCompleteBinarySubtree T u 1 := ⟨Set.mem_univ u, c₁, c₂, {c₁}, {c₂},
      (mem_neighborFinset T u c₁).mp hc₁, (mem_neighborFinset T u c₂).mp hc₂, hc12,
      Set.disjoint_singleton.mpr hc12, fun x hx ↦ by
        rcases hx with hx1 | hx2
        · rw [hx1]; exact ⟨Set.mem_univ _, ((mem_neighborFinset T u c₁).mp hc₁).ne'⟩
        · rw [hx2]; exact ⟨Set.mem_univ _, ((mem_neighborFinset T u c₂).mp hc₂).ne'⟩,
      Set.mem_singleton c₁, Set.mem_singleton c₂⟩
    exact (by omega : 2 ≤ 1 + 1 + if 2 < T.degree u then 1 else 0).trans
      (le_treeSabotageFormula ht1)
  by_cases hk2 : sabotageNumber T ≤ 2
  · exact hk2.trans h2_formula
  · push Not at hk2
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hT.connected u v
    have hedge_ne : T.edgeSet.Nonempty := by
      cases p with | nil => exact absurd rfl huv | cons h _ => exact ⟨s(u, _), T.mem_edgeSet.mpr h⟩
    obtain ⟨v₁, v₂, hadj₁₂, hval_eq⟩ := exists_adj_sabotageBlockerVal_eq hedge_ne
    rw [sabotageBlockerVal_eq_branchVal_add_two hT hadj₁₂] at hval_eq
    have ht_sec := isCompleteBinarySubtreeIn_sector_of_le_branchVal hT (sabotageNumber T - 2)
      hadj₁₂ (by omega)
    obtain ⟨d', hd'_eq⟩ : ∃ d', sabotageNumber T - 2 = d' + 1 := ⟨sabotageNumber T - 3, by omega⟩
    obtain ⟨_, c₁, c₂, S₁, S₂, hadj_c₁, hadj_c₂, hc12, _, hsub_sec, ht₁, ht₂⟩ := hd'_eq ▸ ht_sec
    have hv₁_not := hT.notMem_sector_of_isChild (⟨hadj₁₂, hT.isAncestor_root v₁ v₂⟩ :
      hT.IsChild v₁ v₁ v₂)
    have hc₁_ne : c₁ ≠ v₁ := fun h ↦ hv₁_not (h ▸ (hsub_sec (Set.mem_union_left _ ht₁.mem_set)).1)
    have hc₂_ne : c₂ ≠ v₁ := fun h ↦ hv₁_not (h ▸ (hsub_sec (Set.mem_union_right _ ht₂.mem_set)).1)
    have hsub3 : ({v₁, c₁, c₂} : Finset V) ⊆ T.neighborFinset v₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl <;> [exact hadj₁₂.symm; exact hadj_c₁; exact hadj_c₂]
    have hcard3 : ({v₁, c₁, c₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hc12]; simp [hc₁_ne.symm, hc₂_ne.symm]
    have hdeg3 : 2 < T.degree v₂ := by
      rw [← card_neighborFinset_eq_degree]; have := Finset.card_le_card hsub3; omega
    have hform := le_treeSabotageFormula (ht_sec.mono_set (Set.subset_univ _))
    simp only [hdeg3, ↓reduceIte] at hform; omega

/-- **Theorem `\label{thm:trees}`**: for every finite tree `T` on at least `3` vertices,
`sabotageNumber T = treeSabotageFormula T`. -/
theorem sabotageNumber_eq_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    sabotageNumber T = treeSabotageFormula T :=
  le_antisymm (sabotageNumber_le_treeSabotageFormula hT hcard)
    (treeSabotageFormula_le_sabotageNumber hT hcard)

end Trees

/-! ### Lower Sabotage Number of Complete Graphs -/

section CompleteGraphsLower

/-- A graph on `Fin N` (`N > 0`) in which every positive vertex has a unique smaller neighbor is a
tree. -/
theorem isTree_of_unique_smaller_adj {N : ℕ} (hN : 0 < N) (G : SimpleGraph (Fin N))
    (hex : ∀ v : Fin N, 0 < v.1 → ∃ w : Fin N, w.1 < v.1 ∧ G.Adj v w)
    (huniq : ∀ v a b : Fin N, G.Adj v a → G.Adj v b → a.1 < v.1 → b.1 < v.1 → a = b) :
    G.IsTree := by
  classical
  have hreach0 : ∀ k : ℕ, ∀ v : Fin N, v.1 ≤ k → G.Reachable v ⟨0, hN⟩ := by
    intro k; induction k with
    | zero => intro v hv; exact (Fin.ext (by dsimp; omega) : v = ⟨0, hN⟩) ▸ Reachable.refl _
    | succ k ih =>
      intro v hv; rcases Nat.eq_zero_or_pos v.1 with h0 | hpos
      · exact (Fin.ext (by dsimp; omega) : v = ⟨0, hN⟩) ▸ Reachable.refl _
      · obtain ⟨w, hwv, hadj⟩ := hex v hpos; exact hadj.reachable.trans (ih w (by omega))
  have hconn : G.Connected :=
    { preconnected := fun u v ↦ (hreach0 u.1 u le_rfl).trans (hreach0 v.1 v le_rfl).symm
      nonempty := ⟨⟨0, hN⟩⟩ }
  obtain ⟨T₀, hT₀G, hT₀⟩ := hconn.exists_spanning_tree
  have hle_edge : N - 1 ≤ G.edgeFinset.card := by
    have h1 := hT₀.card_edgeFinset
    have h2 : T₀.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hT₀G)
    simp only [Fintype.card_fin] at h1; omega
  let maxEnd : Sym2 (Fin N) → Fin N := Sym2.lift ⟨fun a b ↦ max a b, fun a b ↦ max_comm a b⟩
  have hmap : Set.MapsTo maxEnd (G.edgeFinset : Set (Sym2 (Fin N)))
      ((Finset.univ.erase (⟨0, hN⟩ : Fin N) : Finset (Fin N)) : Set (Fin N)) := by
    intro e he; induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]; intro h0
      have hmax0 : (max a b).1 = 0 := congrArg Fin.val h0
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle] at hmax0
        have : a.1 < b.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hab.ne); omega
      · rw [max_eq_left hle] at hmax0
        have : b.1 < a.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hab.ne'); omega
  have hinj : Set.InjOn maxEnd (G.edgeFinset : Set (Sym2 (Fin N))) := by
    intro e₁ he₁ e₂ he₂ heq; induction e₁ using Sym2.ind with
    | _ a₁ b₁ => induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1 : G.Adj a₁ b₁ := G.mem_edgeSet.mp (mem_edgeFinset.mp he₁)
        have h2 : G.Adj a₂ b₂ := G.mem_edgeSet.mp (mem_edgeFinset.mp he₂)
        have hnorm : ∀ {x y : Fin N}, G.Adj x y →
            s(x, y) = s(max x y, min x y) ∧ (min x y).1 < (max x y).1 ∧
              G.Adj (max x y) (min x y) := fun {x y} hxy ↦ by
          rcases le_total x y with hle | hle
          · rw [max_eq_right hle, min_eq_left hle]
            exact ⟨Sym2.eq_swap, lt_of_le_of_ne hle (Fin.val_ne_of_ne hxy.ne), hxy.symm⟩
          · rw [max_eq_left hle, min_eq_right hle]
            exact ⟨rfl, lt_of_le_of_ne hle (Fin.val_ne_of_ne hxy.ne'), hxy⟩
        simp only [maxEnd, Sym2.lift_mk] at heq
        have hmin_eq : min a₁ b₁ = min a₂ b₂ :=
          huniq (max a₁ b₁) (min a₁ b₁) (min a₂ b₂) (hnorm h1).2.2
            (heq ▸ (hnorm h2).2.2) (hnorm h1).2.1 (heq ▸ (hnorm h2).2.1)
        rw [(hnorm h1).1, (hnorm h2).1, heq, hmin_eq]
  have hge_edge : G.edgeFinset.card ≤ N - 1 :=
    (Finset.card_le_card_of_injOn maxEnd hmap hinj).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
  refine isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Fintype.card_fin]; omega

/-- Heap-indexed binary adjacency on `ℕ`: `j` is `2 * i + 1` or `2 * i + 2` (or vice versa). -/
private def binTreeAdj (i j : ℕ) : Prop :=
  j = 2 * i + 1 ∨ j = 2 * i + 2 ∨ i = 2 * j + 1 ∨ i = 2 * j + 2

/-- The canonical complete binary tree on `Fin m`. -/
private def binTreeGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := binTreeAdj i.1 j.1
  symm := Std.Symm.mk fun _ _ (h : binTreeAdj _ _) ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  loopless := ⟨fun i h ↦ by rcases h with h | h | h | h <;> omega⟩

private lemma isTree_binTreeGraph {m : ℕ} (hm : 1 ≤ m) : (binTreeGraph m).IsTree := by
  refine isTree_of_unique_smaller_adj hm (binTreeGraph m)
    (fun v hv ↦ ?_) (fun v a b ha hb hav hbv ↦ ?_)
  · have hv_lt : v.1 < m := v.2
    refine ⟨⟨(v.1 - 1) / 2, by omega⟩, by dsimp; omega, ?_⟩
    change binTreeAdj v.1 ((v.1 - 1) / 2)
    rcases Nat.mod_two_eq_zero_or_one v.1 with hmod | hmod
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · change binTreeAdj v.1 a.1 at ha; change binTreeAdj v.1 b.1 at hb; apply Fin.ext
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> omega

private def binSubtreeSet (m i d : ℕ) : Set (Fin m) :=
  { x : Fin m | ∃ k ≤ d, 2 ^ k * (i + 1) - 1 ≤ x.1 ∧ x.1 < 2 ^ k * (i + 2) - 1 }

private lemma isCompleteBinarySubtreeIn_binTreeGraph {m : ℕ} :
    ∀ d i : ℕ, (hi : 2 ^ d * (i + 2) - 1 ≤ m) →
      IsCompleteBinarySubtreeIn (binTreeGraph m) (binSubtreeSet m i d) ⟨i, by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have : i + 2 ≤ 2 ^ d * (i + 2) := Nat.le_mul_of_pos_left _ h1; omega⟩ d
  | 0, i, _ => ⟨0, le_rfl, by simp, by simp⟩
  | d + 1, i, hi => by
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hmul_eq : 2 ^ d * (2 * i + 4) = 2 ^ (d + 1) * (i + 2) := by rw [hpow_succ]; ring
    have hmul_le1 : 2 ^ d * (2 * i + 3) ≤ 2 ^ d * (2 * i + 4) := Nat.mul_le_mul_left _ (by omega)
    have hmul_le : 2 ^ d * (2 * i + 3) ≤ 2 ^ (d + 1) * (i + 2) := hmul_le1.trans_eq hmul_eq
    have hi_lt : i < m := by
      have : i + 2 ≤ 2 ^ (d + 1) * (i + 2) := Nat.le_mul_of_pos_left _ (by omega); omega
    have hc₁_lt : 2 * i + 1 < m := by
      have : 2 * i + 3 ≤ 2 ^ d * (2 * i + 3) := Nat.le_mul_of_pos_left _ (by omega); omega
    have hc₂_lt : 2 * i + 2 < m := by
      have : 2 * i + 4 ≤ 2 ^ d * (2 * i + 4) := Nat.le_mul_of_pos_left _ (by omega); omega
    refine ⟨⟨0, Nat.zero_le _, by simp, by simp⟩, ⟨2 * i + 1, hc₁_lt⟩, ⟨2 * i + 2, hc₂_lt⟩,
      binSubtreeSet m (2 * i + 1) d, binSubtreeSet m (2 * i + 2) d,
      Or.inl rfl, Or.inr (Or.inl rfl), Fin.ne_of_val_ne (by dsimp; omega), ?_, ?_,
      isCompleteBinarySubtreeIn_binTreeGraph d (2 * i + 1)
        ((Nat.sub_le_sub_right hmul_le 1).trans hi),
      isCompleteBinarySubtreeIn_binTreeGraph d (2 * i + 2)
        ((Nat.sub_le_sub_right hmul_eq.le 1).trans hi)⟩
    · rw [Set.disjoint_left]; rintro x ⟨k₁, _, hlo₁, hhi₁⟩ ⟨k₂, _, hlo₂, hhi₂⟩
      rw [show 2 * i + 1 + 1 = 2 * i + 2 from rfl] at hlo₁
      rw [show 2 * i + 1 + 2 = 2 * i + 3 from rfl] at hhi₁
      rw [show 2 * i + 2 + 1 = 2 * i + 3 from rfl] at hlo₂
      rw [show 2 * i + 2 + 2 = 2 * i + 4 from rfl] at hhi₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hp := Nat.mul_le_mul_right (2 * i + 3)
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlt.le)
        have hpos1 : 1 ≤ 2 ^ k₁ := Nat.one_le_two_pow
        have hpos2 : 2 ^ k₁ ≤ 2 ^ k₁ * (2 * i + 3) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · omega
      · have hp : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt
        have hcalc : 2 ^ k₂ * (2 * i + 4) ≤ 2 ^ k₁ * (2 * i + 2) := calc
          2 ^ k₂ * (2 * i + 4) = 2 ^ (k₂ + 1) * (i + 2) := by rw [pow_succ]; ring
          _ ≤ 2 ^ k₁ * (i + 2) := Nat.mul_le_mul_right _ hp
          _ ≤ 2 ^ k₁ * (2 * i + 2) := Nat.mul_le_mul_left _ (by omega)
        omega
    · rintro x (⟨k, hk, hlo, hhi⟩ | ⟨k, hk, hlo, hhi⟩)
      · rw [show 2 * i + 1 + 1 = 2 * i + 2 from rfl] at hlo
        rw [show 2 * i + 1 + 2 = 2 * i + 3 from rfl] at hhi
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hr1 : 2 ^ (k + 1) * (i + 1) = 2 ^ k * (2 * i + 2) := by rw [pow_succ]; ring
        have hr2 : 2 ^ (k + 1) * (i + 2) = 2 ^ k * (2 * i + 3) + 2 ^ k := by rw [pow_succ]; ring
        have hne : x.1 ≠ i := by
          have : 2 * i + 2 ≤ 2 ^ k * (2 * i + 2) := Nat.le_mul_of_pos_left _ (by omega); omega
        exact ⟨⟨k + 1, Nat.succ_le_succ hk, by omega, by omega⟩, fun h ↦ hne (congrArg Fin.val h)⟩
      · rw [show 2 * i + 2 + 1 = 2 * i + 3 from rfl] at hlo
        rw [show 2 * i + 2 + 2 = 2 * i + 4 from rfl] at hhi
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hr1 : 2 ^ (k + 1) * (i + 1) + 2 ^ k = 2 ^ k * (2 * i + 3) := by rw [pow_succ]; ring
        have hr2 : 2 ^ (k + 1) * (i + 2) = 2 ^ k * (2 * i + 4) := by rw [pow_succ]; ring
        have hne : x.1 ≠ i := by
          have : 2 * i + 3 ≤ 2 ^ k * (2 * i + 3) := Nat.le_mul_of_pos_left _ (by omega); omega
        exact ⟨⟨k + 1, Nat.succ_le_succ hk, by omega, by omega⟩, fun h ↦ hne (congrArg Fin.val h)⟩

private lemma isCompleteBinarySubtree_binTreeGraph_zero (h : ℕ) :
    IsCompleteBinarySubtree (binTreeGraph (2 ^ (h + 1) - 1))
      ⟨0, by have : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (by omega) 2; omega⟩ h := by
  have hi : 2 ^ h * (0 + 2) - 1 ≤ 2 ^ (h + 1) - 1 := by rw [pow_succ]
  exact (isCompleteBinarySubtreeIn_binTreeGraph h 0 hi).mono_set (Set.subset_univ _)

/-- Spanning tree on `Fin n` for `2 ^ L ≤ n < 2 ^ (L + 1) - 1` (`L ≥ 2`): a complete binary
subtree of height `L - 1` on `{0, ..., 2^L - 2}` rooted at `0`, vertex `2^L - 1` attached to `0`,
and all remaining vertices `j > 2^L - 1` attached as leaves to `2^L - 1`. -/
private def augBinTreeGraph (L n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ let m := 2 ^ L - 1; ((i.1 < m ∧ j.1 < m ∧ binTreeAdj i.1 j.1) ∨
    (i.1 = 0 ∧ j.1 = m) ∨ (i.1 = m ∧ j.1 = 0) ∨ (i.1 = m ∧ m < j.1) ∨ (m < i.1 ∧ j.1 = m))
  symm := Std.Symm.mk fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨hi, hj, hbin⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨hj, hi, ?_⟩
      rcases hbin with h | h | h | h <;> simp only [binTreeAdj] <;> tauto
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma isTree_augBinTreeGraph {L n : ℕ} (hL : 2 ≤ L) (hlo : 2 ^ L ≤ n) :
    (augBinTreeGraph L n).IsTree := by
  let m := 2 ^ L - 1
  have hm4 : 4 ≤ 2 ^ L := (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by omega) hL
  refine isTree_of_unique_smaller_adj (by omega) (augBinTreeGraph L n)
    (fun v hv ↦ ?_) (fun v a b ha hb hav hbv ↦ ?_)
  · have hv_lt : v.1 < n := v.2
    by_cases hvm : v.1 < m
    · refine ⟨⟨(v.1 - 1) / 2, by omega⟩, by dsimp; omega,
        ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inl ⟨hvm, by dsimp; omega, ?_⟩⟩⟩
      dsimp only; rcases Nat.mod_two_eq_zero_or_one v.1 with hmod | hmod
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases hveq : v.1 = m
      · exact ⟨⟨0, by omega⟩, by dsimp; omega,
          ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inr (Or.inl ⟨hveq, rfl⟩))⟩⟩
      · exact ⟨⟨m, by omega⟩, by dsimp; omega,
          ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))⟩⟩
  · apply Fin.ext
    rcases ha.2 with ⟨hva, ha_m, hbin_a⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hb.2 with ⟨hvb, hb_m, hbin_b⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
      try omega
    rcases hbin_a with h1 | h1 | h1 | h1 <;> rcases hbin_b with h2 | h2 | h2 | h2 <;> omega

private lemma sabotageNumber_augBinTreeGraph_ge {L n : ℕ} (hL : 2 ≤ L) (hlo : 2 ^ L ≤ n) :
    L + 1 ≤ sabotageNumber (augBinTreeGraph L n) := by
  classical
  let m := 2 ^ ((L - 1) + 1) - 1
  have hm_eq : 2 ^ L - 1 = m := by change 2 ^ L - 1 = 2 ^ ((L - 1) + 1) - 1; congr 2; omega
  have hm4 : 4 ≤ 2 ^ L := (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by omega) hL
  have hm_ge3 : 3 ≤ m := by omega
  have hm_lt_n : m < n := by omega
  let emb : Fin m ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hmap : ∀ d (S : Set (Fin m)) (u : Fin m),
      IsCompleteBinarySubtreeIn (binTreeGraph m) S u d →
      IsCompleteBinarySubtreeIn (augBinTreeGraph L n) (emb '' S) (emb u) d := by
    intro d; induction d with
    | zero => intro S u hu; exact Set.mem_image_of_mem emb hu
    | succ d ih =>
      intro S u ⟨hu, c₁, c₂, S₁, S₂, hadj₁, hadj₂, hne, hdisj, hsub, ht₁, ht₂⟩
      refine ⟨Set.mem_image_of_mem emb hu, emb c₁, emb c₂, emb '' S₁, emb '' S₂,
        ⟨emb.injective.ne hadj₁.ne, Or.inl ⟨hm_eq.symm ▸ u.2, hm_eq.symm ▸ c₁.2, hadj₁⟩⟩,
        ⟨emb.injective.ne hadj₂.ne, Or.inl ⟨hm_eq.symm ▸ u.2, hm_eq.symm ▸ c₂.2, hadj₂⟩⟩,
        emb.injective.ne hne, ?_, ?_, ih S₁ c₁ ht₁, ih S₂ c₂ ht₂⟩
      · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        exact Set.disjoint_left.mp hdisj hx ((emb.injective heq) ▸ hy)
      · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨Set.mem_image_of_mem emb (hsub (Set.mem_union_left _ hx)).1,
            fun h' ↦ (hsub (Set.mem_union_left _ hx)).2 (emb.injective h')⟩
        · exact ⟨Set.mem_image_of_mem emb (hsub (Set.mem_union_right _ hx)).1,
            fun h' ↦ (hsub (Set.mem_union_right _ hx)).2 (emb.injective h')⟩
  have ht_aug : IsCompleteBinarySubtree (augBinTreeGraph L n) ⟨0, by omega⟩ (L - 1) :=
    (hmap (L - 1) Set.univ ⟨0, by omega⟩
      (isCompleteBinarySubtree_binTreeGraph_zero (L - 1))).mono_set (Set.subset_univ _)
  have hsub3 : ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨m, hm_lt_n⟩} : Finset (Fin n)) ⊆
      (augBinTreeGraph L n).neighborFinset ⟨0, by omega⟩ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩⟩
    · exact ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inl ⟨rfl, hm_eq.symm⟩)⟩
  have hcard3 : ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨m, hm_lt_n⟩} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := Fin.mk.inj h; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hdeg3 : 2 < (augBinTreeGraph L n).degree ⟨0, by omega⟩ := by
    rw [← card_neighborFinset_eq_degree]; have := Finset.card_le_card hsub3; omega
  rw [sabotageNumber_eq_of_isTree (isTree_augBinTreeGraph hL hlo) (by simp; omega)]
  have hform := le_treeSabotageFormula ht_aug; simp only [hdeg3, ↓reduceIte] at hform; omega

/-- **Proposition `\label{prp:complete-graphs-lower}`**: on any finite vertex type `V` with
`2 ≤ Fintype.card V`, the lower sabotage number of the complete graph `(⊤ : SimpleGraph V)` equals
`Nat.log 2 (Fintype.card V) + 1`. -/
theorem lowerSabotageNumber_top {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    lowerSabotageNumber (⊤ : SimpleGraph V) = Nat.log 2 (Fintype.card V) + 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card V; set L := Nat.log 2 n
  have hL_pos : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by simpa using hcard)
  have hpow_lo : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_hi : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) n
  apply le_antisymm
  · rw [lowerSabotageNumber_le_iff]; intro T _ hT
    rcases eq_or_lt_of_le hcard with hn2 | hn3
    · exact (sabotageNumber_le_card T).trans (by omega)
    · rw [sabotageNumber_eq_of_isTree hT hn3, treeSabotageFormula_le_iff]; intro u h ht
      have hsub_n : 2 ^ (h + 1) - 1 ≤ n := ht.two_pow_sub_one_le_card
      have hh_le_L : h ≤ L := by
        have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
          (by omega : 2 ^ (h + 1) ≤ 2 ^ (L + 1))
        omega
      rcases lt_or_eq_of_le hh_le_L with hlt | rfl
      · split_ifs <;> omega
      · have hdeg_le2 := degree_le_two_of_isCompleteBinarySubtree_full hT hL_pos (by omega) ht
        have hnot3 : ¬2 < T.degree u := by omega
        simp only [hnot3, ↓reduceIte]; omega
  · let e : V ≃ Fin n := Fintype.equivFinOfCardEq rfl
    have htransport : ∀ T_fin : SimpleGraph (Fin n), T_fin.IsTree →
        sabotageNumber T_fin ≤ lowerSabotageNumber (⊤ : SimpleGraph V) := by
      intro T_fin hT_fin
      have hiso : T_fin ≃g T_fin.map e.symm.toEmbedding := Iso.map e.symm T_fin
      rw [iso_sabotageNumber_eq hiso]
      exact le_lowerSabotageNumber_of_isTree le_top (hiso.isTree_iff.mp hT_fin)
    rcases eq_or_lt_of_le (by omega : n ≤ 2 ^ (L + 1) - 1) with hn_eq | hn_lt
    · have htree := isTree_binTreeGraph (by omega : 1 ≤ n)
      have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : 0 < a),
          IsCompleteBinarySubtree (binTreeGraph a) ⟨0, ha⟩ L →
          IsCompleteBinarySubtree (binTreeGraph b) ⟨0, hab ▸ ha⟩ L := by
        rintro a b rfl _ h; exact h
      have ht0 : IsCompleteBinarySubtree (binTreeGraph n) ⟨0, by omega⟩ L :=
        hcast hn_eq.symm _ (isCompleteBinarySubtree_binTreeGraph_zero L)
      have hge : L + 1 ≤ sabotageNumber (binTreeGraph n) := by
        rcases eq_or_lt_of_le hcard with hn2 | hn3
        · have hL1 : L = 1 := Nat.le_antisymm
            (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega : n < 2 ^ 2))) hL_pos
          simpa [hL1] using two_le_sabotageNumber_of_adj
            (show (binTreeGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ from Or.inl rfl)
        · rw [sabotageNumber_eq_of_isTree htree (by simp; omega)]
          have := le_treeSabotageFormula ht0; omega
      exact hge.trans (htransport (binTreeGraph n) htree)
    · by_cases hn3 : 3 ≤ n
      · have hL2 : 2 ≤ L := by
          by_contra hL1; have hLeq1 : L = 1 := by omega
          have h_lt : n < 3 := by have h' : n < 2 ^ (L + 1) - 1 := hn_lt; rw [hLeq1] at h'; exact h'
          exact absurd (hn3.trans_lt h_lt) (Nat.lt_irrefl 3)
        exact (sabotageNumber_augBinTreeGraph_ge hL2 hpow_lo).trans
          (htransport (augBinTreeGraph L n) (isTree_augBinTreeGraph hL2 hpow_lo))
      · have hn2 : n = 2 := by dsimp only [n] at hn3; omega
        have hL1 : L = 1 := by
          have : L = Nat.log 2 2 := by dsimp only [L]; rw [hn2]
          rw [this]; decide
        have htree := isTree_binTreeGraph (by omega : 1 ≤ n)
        have hge : L + 1 ≤ sabotageNumber (binTreeGraph n) := by
          simpa [hL1] using two_le_sabotageNumber_of_adj
            (show (binTreeGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ from Or.inl rfl)
        exact hge.trans (htransport (binTreeGraph n) htree)

/-- **Proposition `\label{prp:complete-graphs-lower}`** on `completeGraph (Fin n)`:
for every `n ≥ 2`, `lowerSabotageNumber (completeGraph (Fin n)) = Nat.log 2 n + 1`. -/
theorem lowerSabotageNumber_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    lowerSabotageNumber (completeGraph (Fin n)) = Nat.log 2 n + 1 := by
  simpa using lowerSabotageNumber_top (V := Fin n) (by simpa using hn)

end CompleteGraphsLower

end Papers.arxiv_2606_27120
