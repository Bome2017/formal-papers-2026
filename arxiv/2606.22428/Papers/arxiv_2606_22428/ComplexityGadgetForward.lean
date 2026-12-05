module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Limited
public import Papers.arxiv_2606_22428.ComplexityEdge

/-!
# Gadget Forcing & Forward Direction of Tepeh's Edge-Gadget Reduction

Degree bounds, local slot-forcing inequalities, canonical `(k + 2)`-vertex gadget selections, and
the forward direction (`Papers.arxiv_2606_22428.tepehReduction_forward`) of Tepeh's edge-gadget
reduction for `k`-limited domination, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_22428.gadSet`, `Papers.arxiv_2606_22428.gadDOnly`,
  `Papers.arxiv_2606_22428.gadChoice`.
- `Papers.arxiv_2606_22428.tepeh_gadget_forcing`,
  `Papers.arxiv_2606_22428.tepeh_gadget_forcing_extra`.
- `Papers.arxiv_2606_22428.tepehReduction_forward`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 3, Proposition `\label{NP:k>1}`, lines
391–426).
-/

public section

namespace Papers.arxiv_2606_22428

open Computability

/-! ### 1. Degree & Gadget-Forcing Lemmas -/

private lemma tepeh_deg_y_le {k : ℕ} (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (t : Fin k) :
    ∀ u : Fin (tepehGraph k G).1,
      (tepehGraph k G).2.Adj (gadVert k G e (2 * k + 2 + t.1) (by omega)) u →
        u = gadVert k G e (k + 2 + t.1) (by omega) := by
  intro u hadj
  rcases tepeh_classify u with ⟨v, rfl⟩ | ⟨e', s, hs, rfl⟩
  · have h := ((tepeh_adj_orig_gad_iff v e (2 * k + 2 + t.1) (by omega)).mp hadj.symm).1
    omega
  · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' (2 * k + 2 + t.1) s _ hs).mp hadj
    rw [gadSlotAdj_y_iff t.2] at hg
    subst hg; rfl

private lemma tepeh_deg_a_le {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) :
    ∀ u : Fin (tepehGraph k G).1,
      (tepehGraph k G).2.Adj (gadVert k G e 2 (by omega)) u →
        u = gadVert k G e 1 (by omega) := by
  intro u hadj
  rcases tepeh_classify u with ⟨v, rfl⟩ | ⟨e', s, hs, rfl⟩
  · have h := ((tepeh_adj_orig_gad_iff v e 2 (by omega)).mp hadj.symm).1
    omega
  · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' 2 s _ hs).mp hadj
    rw [gadSlotAdj_two_iff] at hg
    subst hg; rfl

/-- The `(3 * k + 2)`-vertex finset of gadget `S^e` inside `tepehGraph k G`. -/
noncomputable def gadSet {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    Finset (Fin (tepehGraph k G).1) :=
  (Finset.univ : Finset (Fin (3 * k + 2))).image fun s ↦ gadVert k G e s.1 s.2

lemma gadSet_def {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    gadSet (k := k) G e =
      (Finset.univ : Finset (Fin (3 * k + 2))).image fun s ↦ gadVert k G e s.1 s.2 := by rfl

@[simp, grind =]
lemma mem_gadSet_iff {k : ℕ} {G : SimpleGraph.FinGraph} {e : Fin (edgeCount G)}
    {u : Fin (tepehGraph k G).1} :
    u ∈ gadSet (k := k) G e ↔ ∃ s : Fin (3 * k + 2), gadVert k G e s.1 s.2 = u := by
  rw [gadSet_def, Finset.mem_image]; simp

lemma gadVert_mem_gadSet {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    (s : ℕ) (hs : s < 3 * k + 2) :
    gadVert k G e s hs ∈ gadSet (k := k) G e :=
  mem_gadSet_iff.mpr ⟨⟨s, hs⟩, rfl⟩

/-- The `(k - 1)`-vertex clique slice `{d^e_1, ..., d^e_{k-1}}` (slots `3 .. k + 1`) of `S^e`. -/
noncomputable def gadDOnly {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    Finset (Fin (tepehGraph k G).1) :=
  (Finset.univ : Finset (Fin (k - 1))).image fun j ↦ gadVert k G e (3 + j.1) (by omega)

lemma gadDOnly_def {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    gadDOnly (k := k) G e =
      (Finset.univ : Finset (Fin (k - 1))).image fun j ↦ gadVert k G e (3 + j.1) (by omega) := by
  rfl

lemma card_gadDOnly {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    (gadDOnly (k := k) G e).card = k - 1 := by
  rw [gadDOnly_def, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
    obtain ⟨_, hs⟩ := gadVert_inj h; exact Fin.ext (by omega), Finset.card_fin]

lemma gadVert_mem_gadDOnly {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    {s : ℕ} (hs : s < 3 * k + 2) (hs3 : 3 ≤ s) (hsk : s < k + 2) :
    gadVert k G e s hs ∈ gadDOnly (k := k) G e := by
  rw [gadDOnly_def]
  exact Finset.mem_image.mpr
    ⟨⟨s - 3, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only [gadVert_val]; omega)⟩

lemma gadSet_disjoint_orig {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    (v : Fin G.1) : origVert k G v ∉ gadSet (k := k) G e := by
  intro h
  rcases mem_gadSet_iff.mp h with ⟨s, hs⟩
  exact origVert_ne_gadVert v e s.1 s.2 hs.symm

lemma gadSet_pairwiseDisjoint (k : ℕ) (G : SimpleGraph.FinGraph) :
    ((Finset.univ : Finset (Fin (edgeCount G))) : Set (Fin (edgeCount G))).PairwiseDisjoint
      (gadSet (k := k) G) := by
  intro e₁ _ e₂ _ hne
  refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
  rcases mem_gadSet_iff.mp hu1 with ⟨s₁, rfl⟩
  rcases mem_gadSet_iff.mp hu2 with ⟨s₂, hs2⟩
  obtain ⟨he, _⟩ := gadVert_inj hs2
  exact hne he.symm

private noncomputable def gadSlotSet {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    (S : Finset (Fin (3 * k + 2))) : Finset (Fin (tepehGraph k G).1) :=
  S.image fun s ↦ gadVert k G e s.1 s.2

private lemma gadSlotSet_sub_gadSet {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    (S : Finset (Fin (3 * k + 2))) : gadSlotSet G e S ⊆ gadSet G e :=
  Finset.image_subset_image (Finset.subset_univ S)

private lemma gadSlotSet_inj {k : ℕ} (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    Function.Injective (fun s : Fin (3 * k + 2) ↦ gadVert k G e s.1 s.2) := by
  intro s₁ s₂ h
  exact Fin.ext (gadVert_inj h).2

private lemma tepeh_forcing_via_slots {k : ℕ} {G : SimpleGraph.FinGraph}
    {D' : Finset (Fin (tepehGraph k G).1)} (e : Fin (edgeCount G))
    (m : ℕ) (B : Fin m → Finset (Fin (3 * k + 2)))
    (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hB_hit : ∀ i : Fin m, ∃ s ∈ B i, gadVert k G e s.1 s.2 ∈ D') :
    m ≤ (D' ∩ gadSet G e).card := by
  classical
  let part (i : Fin m) : Finset (Fin (tepehGraph k G).1) := D' ∩ gadSlotSet G e (B i)
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint part := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun u hui huj ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hui).2 with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp huj).2 with ⟨s₂, hs₂, hs⟩
    obtain rfl := gadSlotSet_inj G e hs
    exact Finset.disjoint_left.mp (hB_disj i j hne) hs₁ hs₂
  have hsub : (Finset.univ : Finset (Fin m)).biUnion part ⊆ D' ∩ gadSet G e := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hui).1, gadSlotSet_sub_gadSet G e (B i) (Finset.mem_inter.mp hui).2⟩
  have hpos : ∀ i : Fin m, 1 ≤ (part i).card := fun i ↦ by
    obtain ⟨s, hs, hsD⟩ := hB_hit i
    exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨hsD, Finset.mem_image_of_mem _ hs⟩⟩
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (part i).card := Finset.sum_le_sum fun i _ ↦ hpos i
    _ = ((Finset.univ : Finset (Fin m)).biUnion part).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (D' ∩ gadSet G e).card := Finset.card_le_card hsub

private lemma tepeh_gadget_slots_hit {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph.FinGraph}
    {D' : Finset (Fin (tepehGraph k G).1)}
    (hD' : (tepehGraph k G).2.IsKLimitedDominatingSet k (D' : Set (Fin (tepehGraph k G).1)))
    (e : Fin (edgeCount G)) :
    (∀ t : Fin k, ∃ s ∈ ({⟨k + 2 + t.1, by omega⟩, ⟨2 * k + 2 + t.1, by omega⟩} :
        Finset (Fin (3 * k + 2))), gadVert k G e s.1 s.2 ∈ D') ∧
      (∃ s ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (3 * k + 2))),
        gadVert k G e s.1 s.2 ∈ D') := by
  have hdom := (SimpleGraph.isDominatingSet_iff _ (D' : Set (Fin (tepehGraph k G).1))).mp hD'.1
  refine ⟨fun t ↦ ?_, ?_⟩
  · let y := gadVert k G e (2 * k + 2 + t.1) (by omega)
    by_cases hy : y ∈ D'
    · exact ⟨⟨2 * k + 2 + t.1, by omega⟩, by simp, hy⟩
    · obtain ⟨w, hwD, hadj⟩ := hdom y (fun hm ↦ hy (Finset.mem_coe.mp hm))
      have hweq := tepeh_deg_y_le G e t w hadj
      exact ⟨⟨k + 2 + t.1, by omega⟩, by simp, hweq ▸ hwD⟩
  · let a := gadVert k G e 2 (by omega)
    by_cases ha : a ∈ D'
    · exact ⟨⟨2, by omega⟩, by simp, ha⟩
    · obtain ⟨w, hwD, hadj⟩ := hdom a (fun hm ↦ ha (Finset.mem_coe.mp hm))
      have hweq := tepeh_deg_a_le hk G e w hadj
      exact ⟨⟨1, by omega⟩, by simp, hweq ▸ hwD⟩

/-- Every `k`-limited dominating set `D'` of `tepehGraph k G` (`k ≥ 2`) contains at least `k + 2`
vertices in each edge gadget `gadSet G e`. -/
lemma tepeh_gadget_forcing {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph.FinGraph}
    {D' : Finset (Fin (tepehGraph k G).1)}
    (hD' : (tepehGraph k G).2.IsKLimitedDominatingSet k (D' : Set (Fin (tepehGraph k G).1)))
    (e : Fin (edgeCount G)) :
    k + 2 ≤ (D' ∩ gadSet G e).card := by
  classical
  have hdom := (SimpleGraph.isDominatingSet_iff _ (D' : Set (Fin (tepehGraph k G).1))).mp hD'.1
  obtain ⟨hxy, hab⟩ := tepeh_gadget_slots_hit hk hD' e
  let B (i : Fin (k + 2)) : Finset (Fin (3 * k + 2)) :=
    if hi : i.1 < k then {⟨k + 2 + i.1, by omega⟩, ⟨2 * k + 2 + i.1, by omega⟩}
    else if i.1 = k then {⟨1, by omega⟩, ⟨2, by omega⟩}
    else insert ⟨0, by omega⟩
      ((Finset.univ : Finset (Fin (k - 1))).image fun j ↦ ⟨3 + j.1, by omega⟩)
  refine tepeh_forcing_via_slots (D' := D') e (k + 2) B (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · refine Finset.disjoint_left.mpr fun s hsi hsj ↦ ?_
    have hsi' : (i.1 < k ∧ (s.1 = k + 2 + i.1 ∨ s.1 = 2 * k + 2 + i.1)) ∨
        (i.1 = k ∧ (s.1 = 1 ∨ s.1 = 2)) ∨
        (k < i.1 ∧ i.1 ≠ k ∧ (s.1 = 0 ∨ (3 ≤ s.1 ∧ s.1 < k + 2))) := by
      dsimp only [B] at hsi; split_ifs at hsi with h1 h2
      · rcases Finset.mem_insert.mp hsi with h | h
        · exact Or.inl ⟨h1, Or.inl (congrArg Fin.val h)⟩
        · exact Or.inl ⟨h1, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩
      · rcases Finset.mem_insert.mp hsi with h | h
        · exact Or.inr (Or.inl ⟨h2, Or.inl (congrArg Fin.val h)⟩)
        · exact Or.inr (Or.inl ⟨h2, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩)
      · rcases Finset.mem_insert.mp hsi with h | h
        · exact Or.inr (Or.inr ⟨by omega, h2, Or.inl (congrArg Fin.val h)⟩)
        · rcases Finset.mem_image.mp h with ⟨r, _, hr⟩
          have hv := congrArg Fin.val hr; dsimp at hv
          exact Or.inr (Or.inr ⟨by omega, h2, Or.inr ⟨by omega, by omega⟩⟩)
    have hsj' : (j.1 < k ∧ (s.1 = k + 2 + j.1 ∨ s.1 = 2 * k + 2 + j.1)) ∨
        (j.1 = k ∧ (s.1 = 1 ∨ s.1 = 2)) ∨
        (k < j.1 ∧ j.1 ≠ k ∧ (s.1 = 0 ∨ (3 ≤ s.1 ∧ s.1 < k + 2))) := by
      dsimp only [B] at hsj; split_ifs at hsj with h1 h2
      · rcases Finset.mem_insert.mp hsj with h | h
        · exact Or.inl ⟨h1, Or.inl (congrArg Fin.val h)⟩
        · exact Or.inl ⟨h1, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩
      · rcases Finset.mem_insert.mp hsj with h | h
        · exact Or.inr (Or.inl ⟨h2, Or.inl (congrArg Fin.val h)⟩)
        · exact Or.inr (Or.inl ⟨h2, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩)
      · rcases Finset.mem_insert.mp hsj with h | h
        · exact Or.inr (Or.inr ⟨by omega, h2, Or.inl (congrArg Fin.val h)⟩)
        · rcases Finset.mem_image.mp h with ⟨r, _, hr⟩
          have hv := congrArg Fin.val hr; dsimp at hv
          exact Or.inr (Or.inr ⟨by omega, h2, Or.inr ⟨by omega, by omega⟩⟩)
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    omega
  · dsimp only [B]
    split_ifs with hi1 hi2
    · exact hxy ⟨i.1, hi1⟩
    · exact hab
    · let d1 := gadVert k G e 3 (by omega)
      by_cases hd1 : d1 ∈ D'
      · exact ⟨⟨3, by omega⟩, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), hd1⟩
      · obtain ⟨w, hwD, hadj⟩ := hdom d1 (fun hm ↦ hd1 (Finset.mem_coe.mp hm))
        rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s, hs, rfl⟩
        · exact absurd ((tepeh_adj_orig_gad_iff v e 3 (by omega)).mp hadj.symm).1 (by omega)
        · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' 3 s _ hs).mp hadj
          rw [gadSlotAdj_clique_iff (Or.inr ⟨by omega, by omega⟩)] at hg
          rcases hg with ⟨_, rfl | ⟨hs3, hsk⟩⟩ | ⟨h0, _⟩
          · exact ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, hwD⟩
          · exact ⟨⟨s, hs⟩, Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨⟨s - 3, by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp; omega)⟩), hwD⟩
          · omega

/-- If `c^e ∈ D'` while neither original endpoint of `e` belongs to `D'`, then `D'` must contain
at least `k + 3` vertices in `gadSet G e`. -/
lemma tepeh_gadget_forcing_extra {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph.FinGraph}
    {D' : Finset (Fin (tepehGraph k G).1)}
    (hD' : (tepehGraph k G).2.IsKLimitedDominatingSet k (D' : Set (Fin (tepehGraph k G).1)))
    (e : Fin (edgeCount G)) (hc : gadVert k G e 0 (by omega) ∈ D')
    (hvi : origVert k G (edgeFst G e) ∉ D') (hvj : origVert k G (edgeSnd G e) ∉ D') :
    k + 3 ≤ (D' ∩ gadSet G e).card := by
  classical
  have hlim := ((tepehGraph k G).2.isKLimitedDominatingSet_coe_iff k D').mp hD' |>.2
  let c := gadVert k G e 0 (by omega)
  have hc_lim : ((tepehGraph k G).2.neighborFinset c \ D').card ≤ k := hlim c hc
  have hD_exists : ∃ j : Fin (k - 1), gadVert k G e (3 + j.1) (by omega) ∈ D' := by
    by_contra hno; push Not at hno
    have hb_not : gadVert k G e 1 (by omega) ∉ D' := by
      intro hb
      have hsub : insert (origVert k G (edgeFst G e))
          (insert (origVert k G (edgeSnd G e)) (gadDOnly (k := k) G e)) ⊆
          (tepehGraph k G).2.neighborFinset c \ D' := by
        intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hw with rfl | hw1
        · exact ⟨((tepeh_adj_orig_gad_iff _ e 0 (by omega)).mpr ⟨rfl, Or.inl rfl⟩).symm, hvi⟩
        · rcases Finset.mem_insert.mp hw1 with rfl | hw2
          · exact ⟨((tepeh_adj_orig_gad_iff _ e 0 (by omega)).mpr ⟨rfl, Or.inr rfl⟩).symm, hvj⟩
          · rcases Finset.mem_image.mp hw2 with ⟨j, _, rfl⟩
            refine ⟨(tepeh_adj_gad_gad_iff e e 0 (3 + j.1) _ _).mpr ⟨rfl, ?_⟩, hno j⟩
            rw [gadSlotAdj_clique_iff (Or.inl rfl)]
            exact Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      have h1 : origVert k G (edgeFst G e) ∉
          insert (origVert k G (edgeSnd G e)) (gadDOnly (k := k) G e) := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h1
        · have := edgeFst_lt_edgeSnd G e
          have hv := congrArg Fin.val h1; rw [origVert_val, origVert_val] at hv; omega
        · rcases Finset.mem_image.mp h1 with ⟨j, _, h3⟩; exact origVert_ne_gadVert _ _ _ _ h3.symm
      have h2 : origVert k G (edgeSnd G e) ∉ gadDOnly (k := k) G e := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨j, _, h3⟩; exact origVert_ne_gadVert _ _ _ _ h3.symm
      have hcs := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, card_gadDOnly] at hcs
      omega
    have hsub : insert (origVert k G (edgeFst G e))
        (insert (origVert k G (edgeSnd G e))
          (insert (gadVert k G e 1 (by omega)) (gadDOnly (k := k) G e))) ⊆
        (tepehGraph k G).2.neighborFinset c \ D' := by
      intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw1
      · exact ⟨((tepeh_adj_orig_gad_iff _ e 0 (by omega)).mpr ⟨rfl, Or.inl rfl⟩).symm, hvi⟩
      · rcases Finset.mem_insert.mp hw1 with rfl | hw2
        · exact ⟨((tepeh_adj_orig_gad_iff _ e 0 (by omega)).mpr ⟨rfl, Or.inr rfl⟩).symm, hvj⟩
        · rcases Finset.mem_insert.mp hw2 with rfl | hw3
          · refine ⟨(tepeh_adj_gad_gad_iff e e 0 1 _ _).mpr ⟨rfl, ?_⟩, hb_not⟩
            rw [gadSlotAdj_clique_iff (Or.inl rfl)]
            exact Or.inr ⟨rfl, rfl⟩
          · rcases Finset.mem_image.mp hw3 with ⟨j, _, rfl⟩
            refine ⟨(tepeh_adj_gad_gad_iff e e 0 (3 + j.1) _ _).mpr ⟨rfl, ?_⟩, hno j⟩
            rw [gadSlotAdj_clique_iff (Or.inl rfl)]
            exact Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    have h1 : origVert k G (edgeFst G e) ∉ insert (origVert k G (edgeSnd G e))
        (insert (gadVert k G e 1 (by omega)) (gadDOnly (k := k) G e)) := by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h1
      · have hlt := edgeFst_lt_edgeSnd G e
        have hv := congrArg Fin.val h1; rw [origVert_val, origVert_val] at hv; omega
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact origVert_ne_gadVert _ _ _ _ h2
        · rcases Finset.mem_image.mp h2 with ⟨j, _, h3⟩
          exact origVert_ne_gadVert _ _ _ _ h3.symm
    have h2 : origVert k G (edgeSnd G e) ∉
        insert (gadVert k G e 1 (by omega)) (gadDOnly (k := k) G e) := by
      intro h
      rcases Finset.mem_insert.mp h with h2 | h2
      · exact origVert_ne_gadVert _ _ _ _ h2
      · rcases Finset.mem_image.mp h2 with ⟨j, _, h3⟩
        exact origVert_ne_gadVert _ _ _ _ h3.symm
    have h3 : gadVert k G e 1 (by omega) ∉ gadDOnly (k := k) G e := by
      intro h; rcases Finset.mem_image.mp h with ⟨j, _, h3⟩
      obtain ⟨_, hs⟩ := gadVert_inj h3; omega
    have hcs := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, card_gadDOnly] at hcs
    omega
  obtain ⟨jd, hjd⟩ := hD_exists
  obtain ⟨hxy, hab⟩ := tepeh_gadget_slots_hit hk hD' e
  let B (i : Fin (k + 3)) : Finset (Fin (3 * k + 2)) :=
    if hi : i.1 < k then {⟨k + 2 + i.1, by omega⟩, ⟨2 * k + 2 + i.1, by omega⟩}
    else if i.1 = k then {⟨1, by omega⟩, ⟨2, by omega⟩}
    else if i.1 = k + 1 then {⟨0, by omega⟩}
    else {⟨3 + jd.1, by omega⟩}
  refine tepeh_forcing_via_slots (D' := D') e (k + 3) B (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · refine Finset.disjoint_left.mpr fun s hsi hsj ↦ ?_
    have hsi' : (i.1 < k ∧ (s.1 = k + 2 + i.1 ∨ s.1 = 2 * k + 2 + i.1)) ∨
        (i.1 = k ∧ (s.1 = 1 ∨ s.1 = 2)) ∨
        (i.1 = k + 1 ∧ s.1 = 0) ∨ (i.1 = k + 2 ∧ s.1 = 3 + jd.1) := by
      have hi_lt := i.2
      dsimp only [B] at hsi; split_ifs at hsi with h1 h2 h3
      · rcases Finset.mem_insert.mp hsi with h | h
        · exact Or.inl ⟨h1, Or.inl (congrArg Fin.val h)⟩
        · exact Or.inl ⟨h1, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩
      · rcases Finset.mem_insert.mp hsi with h | h
        · exact Or.inr (Or.inl ⟨h2, Or.inl (congrArg Fin.val h)⟩)
        · exact Or.inr (Or.inl ⟨h2, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3, congrArg Fin.val (Finset.mem_singleton.mp hsi)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, congrArg Fin.val (Finset.mem_singleton.mp hsi)⟩))
    have hsj' : (j.1 < k ∧ (s.1 = k + 2 + j.1 ∨ s.1 = 2 * k + 2 + j.1)) ∨
        (j.1 = k ∧ (s.1 = 1 ∨ s.1 = 2)) ∨
        (j.1 = k + 1 ∧ s.1 = 0) ∨ (j.1 = k + 2 ∧ s.1 = 3 + jd.1) := by
      have hj_lt := j.2
      dsimp only [B] at hsj; split_ifs at hsj with h1 h2 h3
      · rcases Finset.mem_insert.mp hsj with h | h
        · exact Or.inl ⟨h1, Or.inl (congrArg Fin.val h)⟩
        · exact Or.inl ⟨h1, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩
      · rcases Finset.mem_insert.mp hsj with h | h
        · exact Or.inr (Or.inl ⟨h2, Or.inl (congrArg Fin.val h)⟩)
        · exact Or.inr (Or.inl ⟨h2, Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3, congrArg Fin.val (Finset.mem_singleton.mp hsj)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, congrArg Fin.val (Finset.mem_singleton.mp hsj)⟩))
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hjd_lt := jd.2
    omega
  · dsimp only [B]
    split_ifs with hi1 hi2 hi3
    · exact hxy ⟨i.1, hi1⟩
    · exact hab
    · exact ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, hc⟩
    · exact ⟨⟨3 + jd.1, by omega⟩, Finset.mem_singleton_self _, hjd⟩

/-! ### 2. Canonical `(k + 2)`-Vertex Gadget Selections & Forward Reduction -/

/-- Canonical `(k + 2)`-vertex subset `{z, b^e, x^e_1, ..., x^e_k}` inside gadget `S^e`. -/
noncomputable def gadChoice (k : ℕ) (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (z : Fin (3 * k + 2)) : Finset (Fin (tepehGraph k G).1) :=
  insert (gadVert k G e z.1 z.2)
    (insert (gadVert k G e 1 (by omega))
      ((Finset.univ : Finset (Fin k)).image fun t ↦ gadVert k G e (k + 2 + t.1) (by omega)))

lemma gadChoice_def (k : ℕ) (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (z : Fin (3 * k + 2)) :
    gadChoice k G e z =
      insert (gadVert k G e z.1 z.2)
        (insert (gadVert k G e 1 (by omega))
          ((Finset.univ : Finset (Fin k)).image
            fun t ↦ gadVert k G e (k + 2 + t.1) (by omega))) := by rfl

lemma gadVert_z_mem_gadChoice {k : ℕ} (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (z : Fin (3 * k + 2)) :
    gadVert k G e z.1 z.2 ∈ gadChoice k G e z := by
  rw [gadChoice_def]; exact Finset.mem_insert_self _ _

lemma gadVert_one_mem_gadChoice {k : ℕ} (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (z : Fin (3 * k + 2)) :
    gadVert k G e 1 (by omega) ∈ gadChoice k G e z := by
  rw [gadChoice_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma gadVert_x_mem_gadChoice {k : ℕ} (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (z : Fin (3 * k + 2)) (t : Fin k) :
    gadVert k G e (k + 2 + t.1) (by omega) ∈ gadChoice k G e z := by
  rw [gadChoice_def]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))

lemma slot_of_gadVert_mem_gadChoice {k : ℕ} {G : SimpleGraph.FinGraph}
    {e : Fin (edgeCount G)} {z : Fin (3 * k + 2)} {s : ℕ} {hs : s < 3 * k + 2}
    (hmem : gadVert k G e s hs ∈ gadChoice k G e z) :
    s = z.1 ∨ s = 1 ∨ (k + 2 ≤ s ∧ s < 2 * k + 2) := by
  rw [gadChoice_def] at hmem
  rcases Finset.mem_insert.mp hmem with h0 | h0
  · exact Or.inl (gadVert_inj h0).2
  · rcases Finset.mem_insert.mp h0 with h1 | h1
    · exact Or.inr (Or.inl (gadVert_inj h1).2)
    · rcases Finset.mem_image.mp h1 with ⟨t, _, ht⟩
      have hss := (gadVert_inj ht).2
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)

lemma gadChoice_card {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) {z : Fin (3 * k + 2)} (hz : z.1 = 0 ∨ z.1 = 3) :
    (gadChoice k G e z).card = k + 2 := by
  have h1 : gadVert k G e z.1 z.2 ∉ insert (gadVert k G e 1 (by omega))
      ((Finset.univ : Finset (Fin k)).image fun t ↦ gadVert k G e (k + 2 + t.1) (by omega)) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · obtain ⟨_, hs⟩ := gadVert_inj h1; omega
    · rcases Finset.mem_image.mp h1 with ⟨t, _, ht⟩
      obtain ⟨_, hs⟩ := gadVert_inj ht; omega
  have h2 : gadVert k G e 1 (by omega) ∉
      ((Finset.univ : Finset (Fin k)).image fun t ↦ gadVert k G e (k + 2 + t.1) (by omega)) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨t, _, ht⟩
    obtain ⟨_, hs⟩ := gadVert_inj ht; omega
  have hinj : Function.Injective (fun t : Fin k ↦ gadVert k G e (k + 2 + t.1) (by omega)) := by
    intro t₁ t₂ heq
    obtain ⟨_, hs⟩ := gadVert_inj heq
    exact Fin.ext (by omega)
  rw [gadChoice_def, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_image_of_injective _ hinj, Finset.card_fin]

lemma gadChoice_sub_gadSet {k : ℕ} (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) (z : Fin (3 * k + 2)) : gadChoice k G e z ⊆ gadSet G e := by
  intro u hu
  rw [gadChoice_def] at hu
  rcases Finset.mem_insert.mp hu with rfl | hu1
  · exact gadVert_mem_gadSet G e z.1 z.2
  · rcases Finset.mem_insert.mp hu1 with rfl | hu2
    · exact gadVert_mem_gadSet G e 1 (by omega)
    · rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
      exact gadVert_mem_gadSet G e (k + 2 + t.1) (by omega)

lemma gadChoice_dom {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph.FinGraph)
    (e : Fin (edgeCount G)) {z : Fin (3 * k + 2)} (hz : z.1 = 0 ∨ z.1 = 3)
    (s : ℕ) (hs : s < 3 * k + 2) (hnot : gadVert k G e s hs ∉ gadChoice k G e z) :
    ∃ u ∈ gadChoice k G e z, (tepehGraph k G).2.Adj (gadVert k G e s hs) u := by
  have hz_mem := gadVert_z_mem_gadChoice G e z
  have hb_mem := gadVert_one_mem_gadChoice G e z
  have hx_mem := gadVert_x_mem_gadChoice G e z
  by_cases hs1 : s = 1
  · subst hs1; exact (hnot hb_mem).elim
  · by_cases hs2 : s = 2
    · subst hs2
      refine ⟨gadVert k G e 1 (by omega), hb_mem,
        (tepeh_adj_gad_gad_iff e e 2 1 _ _).mpr ⟨rfl, ?_⟩⟩
      rw [gadSlotAdj_two_iff]
    · by_cases hsc : s = 0 ∨ (3 ≤ s ∧ s < k + 2)
      · have hsne : s ≠ z.1 := by
          intro h; subst h
          exact hnot hz_mem
        refine ⟨gadVert k G e z.1 z.2, hz_mem,
          (tepeh_adj_gad_gad_iff e e s z.1 _ _).mpr ⟨rfl, ?_⟩⟩
        rw [gadSlotAdj_clique_iff hsc]
        exact Or.inl ⟨hsne,
          by rcases hz with h | h <;> [exact Or.inl h; exact Or.inr ⟨by omega, by omega⟩]⟩
      · by_cases hsx : k + 2 ≤ s ∧ s < 2 * k + 2
        · have heq : gadVert k G e s hs = gadVert k G e (k + 2 + (s - (k + 2))) (by omega) :=
            Fin.ext (by simp only [gadVert_val]; omega)
          exact (hnot (heq ▸ hx_mem ⟨s - (k + 2), by omega⟩)).elim
        · have hsy : 2 * k + 2 ≤ s := by omega
          let t : Fin k := ⟨s - (2 * k + 2), by omega⟩
          refine ⟨gadVert k G e (k + 2 + t.1) (by omega), hx_mem t,
            (tepeh_adj_gad_gad_iff e e s (k + 2 + t.1) _ _).mpr ⟨rfl, ?_⟩⟩
          have hseq : s = 2 * k + 2 + t.1 := by dsimp [t]; omega
          rw [hseq, gadSlotAdj_y_iff t.2]

lemma gadChoice_kLimited_one {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph.FinGraph}
    {D : Finset (Fin (tepehGraph k G).1)} (e : Fin (edgeCount G))
    (hc : gadVert k G e 0 (by omega) ∈ D)
    (hx : ∀ t : Fin k, gadVert k G e (k + 2 + t.1) (by omega) ∈ D) :
    let _ := Classical.decRel (tepehGraph k G).2.Adj
    ((tepehGraph k G).2.neighborFinset (gadVert k G e 1 (by omega)) \ D).card ≤ k := by
  classical
  have hsub : (tepehGraph k G).2.neighborFinset (gadVert k G e 1 (by omega)) \ D ⊆
      {gadVert k G e 2 (by omega)} := by
    intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
    · exact absurd ((tepeh_adj_orig_gad_iff v e 1 (by omega)).mp hw.1.symm).1 (by omega)
    · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' 1 s' _ hs').mp hw.1
      rw [gadSlotAdj_one_iff] at hg
      rcases hg with rfl | rfl | ⟨hsx1, hsx2⟩
      · exact (hw.2 hc).elim
      · exact Finset.mem_singleton_self _
      · have heq : gadVert k G e s' hs' = gadVert k G e (k + 2 + (s' - (k + 2))) (by omega) :=
          Fin.ext (by simp only [gadVert_val]; omega)
        exact (hw.2 (heq ▸ hx ⟨s' - (k + 2), by omega⟩)).elim
  exact (Finset.card_le_card hsub).trans ((Finset.card_singleton _).le.trans (by omega))

lemma gadChoice_kLimited_x {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph.FinGraph}
    {D : Finset (Fin (tepehGraph k G).1)} (e : Fin (edgeCount G)) (t : Fin k)
    (hb : gadVert k G e 1 (by omega) ∈ D) :
    let _ := Classical.decRel (tepehGraph k G).2.Adj
    ((tepehGraph k G).2.neighborFinset (gadVert k G e (k + 2 + t.1) (by omega)) \ D).card ≤ k := by
  classical
  have hsub : (tepehGraph k G).2.neighborFinset (gadVert k G e (k + 2 + t.1) (by omega)) \ D ⊆
      {gadVert k G e (2 * k + 2 + t.1) (by omega)} := by
    intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
    · exact absurd ((tepeh_adj_orig_gad_iff v e (k + 2 + t.1) (by omega)).mp hw.1.symm).1
        (by omega)
    · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' (k + 2 + t.1) s' _ hs').mp hw.1
      rw [gadSlotAdj_x_iff t.2] at hg
      rcases hg with rfl | rfl
      · exact (hw.2 hb).elim
      · exact Finset.mem_singleton_self _
  exact (Finset.card_le_card hsub).trans ((Finset.card_singleton _).le.trans (by omega))

lemma gadChoice_kLimited_zero {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph.FinGraph}
    {D : Finset (Fin (tepehGraph k G).1)} (e : Fin (edgeCount G))
    (hb : gadVert k G e 1 (by omega) ∈ D)
    {v₀ : Fin G.1} (hv₀ : ∀ v : Fin G.1, (v = edgeFst G e ∨ v = edgeSnd G e) →
      origVert k G v ∉ D → v = v₀) :
    let _ := Classical.decRel (tepehGraph k G).2.Adj
    ((tepehGraph k G).2.neighborFinset (gadVert k G e 0 (by omega)) \ D).card ≤ k := by
  classical
  have hsub : (tepehGraph k G).2.neighborFinset (gadVert k G e 0 (by omega)) \ D ⊆
      insert (origVert k G v₀) (gadDOnly (k := k) G e) := by
    intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
    · obtain ⟨_, hve⟩ := (tepeh_adj_orig_gad_iff v e 0 (by omega)).mp hw.1.symm
      rw [hv₀ v hve hw.2]
      exact Finset.mem_insert_self _ _
    · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' 0 s' _ hs').mp hw.1
      rw [gadSlotAdj_clique_iff (Or.inl rfl)] at hg
      rcases hg with ⟨hne, rfl | ⟨hs3, hsk⟩⟩ | ⟨_, rfl⟩
      · exact (hne rfl).elim
      · exact Finset.mem_insert_of_mem (gadVert_mem_gadDOnly G e hs' hs3 hsk)
      · exact (hw.2 hb).elim
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (by rw [card_gadDOnly]; omega))

/-- Forward direction of Tepeh's gadget reduction: for every `k ≥ 2`, if `G` admits a dominating
set of size at most `l`, then `tepehGraph k G` admits a `k`-limited dominating set of size at
most `l + (k + 2) * edgeCount G`. -/
theorem tepehReduction_forward {k l : ℕ} (hk : 2 ≤ k) (G : SimpleGraph.FinGraph)
    (h : ∃ D : Finset (Fin G.1), G.2.IsDominatingSet (D : Set (Fin G.1)) ∧ D.card ≤ l) :
    ∃ D' : Finset (Fin (tepehGraph k G).1),
      (tepehGraph k G).2.IsKLimitedDominatingSet k (D' : Set (Fin (tepehGraph k G).1)) ∧
      D'.card ≤ l + (k + 2) * edgeCount G := by
  classical
  rcases h with ⟨D, hD, hcard⟩
  let zOf (e : Fin (edgeCount G)) : Fin (3 * k + 2) :=
    if edgeFst G e ∈ D ∨ edgeSnd G e ∈ D then ⟨0, by omega⟩ else ⟨3, by omega⟩
  have hz_ok : ∀ e, (zOf e).1 = 0 ∨ (zOf e).1 = 3 := fun e ↦ by
    dsimp only [zOf]; split_ifs <;> simp
  let gadPiece (e : Fin (edgeCount G)) : Finset (Fin (tepehGraph k G).1) :=
    gadChoice k G e (zOf e)
  let D' : Finset (Fin (tepehGraph k G).1) :=
    D.image (origVert k G) ∪ (Finset.univ : Finset (Fin (edgeCount G))).biUnion gadPiece
  have hdisj_pieces : ((Finset.univ : Finset (Fin (edgeCount G))) :
      Set (Fin (edgeCount G))).PairwiseDisjoint gadPiece := fun e₁ _ e₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Finset.disjoint_left.mp
      (gadSet_pairwiseDisjoint k G (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne)
      (gadChoice_sub_gadSet G e₁ (zOf e₁) hu1) (gadChoice_sub_gadSet G e₂ (zOf e₂) hu2)
  have hdisj_og : Disjoint (D.image (origVert k G))
      ((Finset.univ : Finset (Fin (edgeCount G))).biUnion gadPiece) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      rcases Finset.mem_image.mp hu1 with ⟨v, _, rfl⟩
      rcases Finset.mem_biUnion.mp hu2 with ⟨e, _, he⟩
      exact gadSet_disjoint_orig G e v (gadChoice_sub_gadSet G e (zOf e) he)
  have hD'_card : D'.card ≤ l + (k + 2) * edgeCount G := by
    rw [Finset.card_union_of_disjoint hdisj_og, Finset.card_image_of_injective _ origVert_inj,
      Finset.card_biUnion hdisj_pieces]
    have hsum : ∑ e : Fin (edgeCount G), (gadPiece e).card = (k + 2) * edgeCount G := by
      simp_rw [show ∀ e, (gadPiece e).card = k + 2 from fun e ↦ gadChoice_card hk G e (hz_ok e)]
      simp [mul_comm]
    omega
  have hpiece_mem : ∀ {e s hs}, gadVert k G e s hs ∈ D' → gadVert k G e s hs ∈ gadPiece e := by
    intro e s hs hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩
      exact (origVert_ne_gadVert v e s hs hv).elim
    · rcases Finset.mem_biUnion.mp h2 with ⟨e', _, he'⟩
      by_cases heq : e = e'
      · subst heq; exact he'
      · exact (Finset.disjoint_left.mp
          (gadSet_pairwiseDisjoint k G (Finset.mem_univ e) (Finset.mem_univ e') heq)
          (gadVert_mem_gadSet G e s hs)
          (gadChoice_sub_gadSet G e' (zOf e') he')).elim
  have hc_in_of : ∀ {e}, (edgeFst G e ∈ D ∨ edgeSnd G e ∈ D) →
      gadVert k G e 0 (by omega) ∈ D' := fun {e} hor ↦ by
    have hz0 : zOf e = ⟨0, by omega⟩ := by
      dsimp [zOf]; rw [ite_eq_left_iff]; exact fun h ↦ (h hor).elim
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩)
    change gadVert k G e 0 (by omega) ∈ gadChoice k G e (zOf e)
    rw [hz0]; exact gadVert_z_mem_gadChoice G e _
  refine ⟨D', ((tepehGraph k G).2.isKLimitedDominatingSet_coe_iff k D').mpr ⟨?_, ?_⟩, hD'_card⟩
  · rw [SimpleGraph.isDominatingSet_iff]
    intro u hu
    rcases tepeh_classify u with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
    · have hvD : v ∉ D := fun hv ↦ hu (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hv)))
      obtain ⟨w, hwD, hadj⟩ := (G.2.isDominatingSet_iff (D : Set (Fin G.1))).mp hD v hvD
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edge_of_adj hadj
      · exact ⟨gadVert k G e 0 (by omega), hc_in_of (Or.inr hwD),
          (tepeh_adj_orig_gad_iff (edgeFst G e) e 0 (by omega)).mpr ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨gadVert k G e 0 (by omega), hc_in_of (Or.inl hwD),
          (tepeh_adj_orig_gad_iff (edgeSnd G e) e 0 (by omega)).mpr ⟨rfl, Or.inr rfl⟩⟩
    · have hnot : gadVert k G e s hs ∉ gadChoice k G e (zOf e) := fun hm ↦
        hu (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hm⟩)))
      obtain ⟨w, hw, hadj⟩ := gadChoice_dom hk G e (hz_ok e) s hs hnot
      exact ⟨w, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hw⟩), hadj⟩
  · intro u huD'
    rcases tepeh_classify u with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
    · have hnil : (tepehGraph k G).2.neighborFinset (origVert k G v) \ D' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        rcases tepeh_classify w with ⟨v', rfl⟩ | ⟨e, s, hs, rfl⟩
        · exact tepeh_adj_orig_orig v v' hw.1
        · obtain ⟨rfl, hve⟩ := (tepeh_adj_orig_gad_iff v e s hs).mp hw.1
          have hvD : v ∈ D := by
            rcases Finset.mem_union.mp huD' with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨v', hv', heq⟩
              exact origVert_inj heq ▸ hv'
            · rcases Finset.mem_biUnion.mp h2 with ⟨e', _, he'⟩
              exact (gadSet_disjoint_orig G e' v
                (gadChoice_sub_gadSet G e' (zOf e') he')).elim
          exact hw.2 (hc_in_of (by rcases hve with rfl | rfl <;> tauto))
      simp only [hnil, Finset.card_empty, Nat.zero_le]
    · have hmem := hpiece_mem huD'
      have hb_mem : gadVert k G e 1 (by omega) ∈ D' := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, gadVert_one_mem_gadChoice G e (zOf e)⟩)
      by_cases hs0 : s = 0
      · subst hs0
        have hz0 : zOf e = ⟨0, by omega⟩ := by
          by_contra hne
          have hz3 : zOf e = ⟨3, by omega⟩ := by
            dsimp [zOf] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
          have hslot := slot_of_gadVert_mem_gadChoice hmem
          rw [hz3] at hslot; dsimp at hslot; omega
        have hor : edgeFst G e ∈ D ∨ edgeSnd G e ∈ D := by
          dsimp [zOf] at hz0; split_ifs at hz0 with h
          · exact h
          · simp at hz0
        exact gadChoice_kLimited_zero hk e hb_mem
          (v₀ := if edgeFst G e ∈ D then edgeSnd G e else edgeFst G e) fun v hve hvD' ↦ by
          have hvD : v ∉ D := fun h ↦ hvD' (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
          by_cases hf : edgeFst G e ∈ D
          · rw [ite_eq_left_iff.mpr fun hno ↦ (hno hf).elim]
            rcases hve with rfl | rfl <;> [exact (hvD hf).elim; rfl]
          · rw [ite_eq_right_iff.mpr fun hyes ↦ (hf hyes).elim]
            rcases hve with rfl | rfl <;> [rfl; exact (hvD (hor.resolve_left hf)).elim]
      · by_cases hs1 : s = 1
        · subst hs1
          have hsub : (tepehGraph k G).2.neighborFinset (gadVert k G e 1 hs) \ D' ⊆
              {gadVert k G e 0 (by omega), gadVert k G e 2 (by omega)} := by
            intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
            rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
            · exact absurd ((tepeh_adj_orig_gad_iff v e 1 hs).mp hw.1.symm).1 (by omega)
            · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' 1 s' hs hs').mp hw.1
              rw [gadSlotAdj_one_iff] at hg
              rcases hg with rfl | rfl | ⟨hsx1, hsx2⟩
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · have hx_in := gadVert_x_mem_gadChoice G e (zOf e) ⟨s' - (k + 2), by omega⟩
                have heq : gadVert k G e (k + 2 + (s' - (k + 2))) (by omega) =
                    gadVert k G e s' hs' := Fin.ext (by simp only [gadVert_val]; omega)
                exact (hw.2 (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, heq ▸ hx_in⟩))).elim
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans hk)
        · by_cases hs3 : s = 3
          · subst hs3
            have hsub : (tepehGraph k G).2.neighborFinset (gadVert k G e 3 hs) \ D' ⊆
                (insert (gadVert k G e 0 (by omega)) (gadDOnly (k := k) G e)).erase
                  (gadVert k G e 3 hs) := by
              refine Finset.subset_erase.mpr
                ⟨fun w hw ↦ ?_, fun hm ↦ (Finset.mem_sdiff.mp hm).2 huD'⟩
              rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
              rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
              · exact absurd ((tepeh_adj_orig_gad_iff v e 3 hs).mp hw.1.symm).1 (by omega)
              · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff e e' 3 s' hs hs').mp hw.1
                rw [gadSlotAdj_clique_iff (Or.inr ⟨by omega, by omega⟩)] at hg
                rcases hg with ⟨_, rfl | ⟨hs3', hsk⟩⟩ | ⟨h0, _⟩
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (gadVert_mem_gadDOnly G e hs' hs3' hsk)
                · omega
            have h3_in : gadVert k G e 3 hs ∈
                insert (gadVert k G e 0 (by omega)) (gadDOnly (k := k) G e) :=
              Finset.mem_insert_of_mem (gadVert_mem_gadDOnly G e hs le_rfl (by omega))
            have hcard_er := Finset.card_erase_lt_of_mem h3_in
            have hcard_ins :
                (insert (gadVert k G e 0 (by omega)) (gadDOnly (k := k) G e)).card ≤ k :=
              (Finset.card_insert_le _ _).trans (by rw [card_gadDOnly]; omega)
            exact (Finset.card_le_card hsub).trans (by omega)
          · have hsx : k + 2 ≤ s ∧ s < 2 * k + 2 := by
              have hslot := slot_of_gadVert_mem_gadChoice hmem
              have := hz_ok e; omega
            let t : Fin k := ⟨s - (k + 2), by omega⟩
            have heq : gadVert k G e s hs = gadVert k G e (k + 2 + t.1) (by omega) :=
              Fin.ext (by simp only [gadVert_val, t]; omega)
            rw [heq]
            exact gadChoice_kLimited_x hk e t hb_mem

end Papers.arxiv_2606_22428
