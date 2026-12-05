module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.MinimalCounterexample
public import Papers.arxiv_2608_15257.Replacements

/-!
# Edgeless Deletion and Replacement-Graph Core Pruning

This module proves the edgeless deletion colorability lemma, defines `survivingLinks`, `linkEnds`,
and `linkDeg`, and proves core pruning (`exists_core_of_le_induce_replacementGraph`) and surviving
link completion (`core_linkVert_mem_and_adj`) for replacement graphs from Sections 2 and 4 of
Qi Wu and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Edgeless deletion**: `threePlusCount_induce_compl_removedVerts_lt`,
  `induce_compl_removedVerts_colorable_of_minimal`.
- **Surviving links & core pruning**: `survivingLinks`, `survivingLinks_def`,
  `mem_survivingLinks`, `linkEnds`, `linkEnds_def`, `mem_linkEnds`, `linkDeg`, `linkDeg_def`,
  `one_le_linkDeg_of_mem_linkEnds`, `exists_core_of_le_induce_replacementGraph`,
  `core_linkVert_mem_and_adj`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 2 (, , , lines
  321--328): pruning degree-`≤ 1` fresh internal vertices and full-link completion in the core.
- Section 4 (, lines 712--716): edgeless deletion colorability.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Edgeless Deletion -/

section EdgelessDeletion

private lemma degree_induce_le_ambient {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : ((G.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset x.1 := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

/-- Deleting `v` and all internal vertices of its incident strong maximal threads strictly
decreases `threePlusCount`. -/
theorem threePlusCount_induce_compl_removedVerts_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected)
    (hmin : ∀ w, 2 ≤ G₀.degree w) (hthree : ∃ w, 3 ≤ G₀.degree w)
    (hnocyc : ¬ HasPendentCycle G₀) {v : V} (hv : 3 ≤ G₀.degree v) :
    threePlusCount (G₀.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv}) <
      threePlusCount G₀ := by
  classical
  let S : Set V := {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv}
  rw [threePlusCount_eq_card_filter, threePlusCount_eq_card_filter]
  have hv_mem : v ∈ Finset.univ.filter fun w : V ↦ 3 ≤ G₀.degree w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_rem : v ∈ removedVerts hconn hmin hthree hnocyc hv := by
    rw [removedVerts_def, mem_deletedSubVerts]; exact Or.inl rfl
  have hsub : (Finset.univ.filter fun x : S ↦ 3 ≤ (G₀.induce S).degree x).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (Finset.univ.filter fun w : V ↦ 3 ≤ G₀.degree w).erase v := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
    refine Finset.mem_erase.mpr ⟨fun hxv ↦ by
      change x.1 = v at hxv
      exact x.2 (by rw [hxv]; exact hv_rem), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans (degree_induce_le_ambient G₀ S x)⟩⟩
  calc
    (Finset.univ.filter fun x : S ↦ 3 ≤ (G₀.induce S).degree x).card
      = ((Finset.univ.filter fun x : S ↦ 3 ≤ (G₀.induce S).degree x).map
          ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
    _ ≤ ((Finset.univ.filter fun w : V ↦ 3 ≤ G₀.degree w).erase v).card :=
        Finset.card_le_card hsub
    _ < (Finset.univ.filter fun w : V ↦ 3 ≤ G₀.degree w).card :=
        Finset.card_erase_lt_of_mem hv_mem

/-- **Edgeless deletion**: in a four-stage optimal counterexample `G₀`, deleting a `3⁺`-vertex `v`
and all internal vertices of its incident strong maximal threads leaves a `(2k + 1 : k)`-colorable
induced subgraph. -/
theorem induce_compl_removedVerts_colorable_of_minimal {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {k : ℕ}
    (hopt : IsFourStageOptimalCounterexample k G₀)
    (hconn : G₀.Connected) (hmin : ∀ w, 2 ≤ G₀.degree w)
    (hthree : ∃ w, 3 ≤ G₀.degree w) (hnocyc : ¬ HasPendentCycle G₀)
    {v : V} (hv : 3 ≤ G₀.degree v) :
    Nonempty (G₀.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} →g
      kneserGraph (Fin (2 * k + 1)) k) := by
  classical
  let S : Set V := {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv}
  let R := G₀.induce S
  have hce := (isCRCounterexample_iff.mp (isFourStageOptimalCounterexample_iff.mp hopt).1)
  exact nonempty_hom_kneserGraph_of_threePlusCount_lt hopt R
    (hce.1.trans (IsContained.eoddGirth_le ⟨Copy.induce G₀ S⟩))
    ((G₀.maxAverageDegree_induce_le S).trans_lt hce.2.1)
    (threePlusCount_induce_compl_removedVerts_lt hconn hmin hthree hnocyc hv)

end EdgelessDeletion

/-! ### 2. Surviving-Link Definitions, Pruning, and Link Completion -/

section CorePruningAndCompletion

/-- The finset of links `ℓ : LinkIdx Λ` having at least one fresh internal vertex in `S_K`. -/
noncomputable def survivingLinks {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
    (hnocyc : ¬ HasPendentCycle G) {v : V} (hv : 3 ≤ G.degree v)
    {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) {Λ : SimpleGraph (Fin d)}
    (S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)) : Finset (LinkIdx Λ) :=
  let := Classical.decPred fun ℓ : LinkIdx Λ ↦
    ∃ m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1), Sum.inr ⟨ℓ, m⟩ ∈ S_K
  Finset.univ.filter fun ℓ : LinkIdx Λ ↦
    ∃ m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1), Sum.inr ⟨ℓ, m⟩ ∈ S_K

/-- Definitional expansion of `survivingLinks`. -/
theorem survivingLinks_def {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
    (hnocyc : ¬ HasPendentCycle G) {v : V} (hv : 3 ≤ G.degree v)
    {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) {Λ : SimpleGraph (Fin d)}
    (S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)) :
    survivingLinks hconn hmin hthree hnocyc hv idx S_K =
      @Finset.filter (LinkIdx Λ)
        (fun ℓ ↦ ∃ m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1),
          Sum.inr ⟨ℓ, m⟩ ∈ S_K)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_survivingLinks {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {hconn : G.Connected} {hmin : ∀ w, 2 ≤ G.degree w} {hthree : ∃ w, 3 ≤ G.degree w}
    {hnocyc : ¬ HasPendentCycle G} {v : V} {hv : 3 ≤ G.degree v}
    {d : ℕ} {idx : Fin d ≃ G.neighborFinset v} {Λ : SimpleGraph (Fin d)}
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)} {ℓ : LinkIdx Λ} :
    ℓ ∈ survivingLinks hconn hmin hthree hnocyc hv idx S_K ↔
      ∃ m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1), Sum.inr ⟨ℓ, m⟩ ∈ S_K := by
  classical
  rw [survivingLinks_def, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The finset of incident-thread indices `i : Fin d` touched by at least one link in `E`. -/
def linkEnds {d : ℕ} {Λ : SimpleGraph (Fin d)} (E : Finset (LinkIdx Λ)) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ ∃ ℓ ∈ E, i = ℓ.1.1 ∨ i = ℓ.1.2

/-- Definitional expansion of `linkEnds`. -/
theorem linkEnds_def {d : ℕ} {Λ : SimpleGraph (Fin d)} (E : Finset (LinkIdx Λ)) :
    linkEnds E = Finset.univ.filter fun i ↦ ∃ ℓ ∈ E, i = ℓ.1.1 ∨ i = ℓ.1.2 := by
  rfl

@[simp, grind =]
theorem mem_linkEnds {d : ℕ} {Λ : SimpleGraph (Fin d)} {E : Finset (LinkIdx Λ)} {i : Fin d} :
    i ∈ linkEnds E ↔ ∃ ℓ ∈ E, i = ℓ.1.1 ∨ i = ℓ.1.2 := by
  rw [linkEnds_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The number of links in `E` incident with `i : Fin d`. -/
def linkDeg {d : ℕ} {Λ : SimpleGraph (Fin d)} (E : Finset (LinkIdx Λ)) (i : Fin d) : ℕ :=
  (E.filter fun ℓ ↦ i = ℓ.1.1 ∨ i = ℓ.1.2).card

/-- Definitional expansion of `linkDeg`. -/
theorem linkDeg_def {d : ℕ} {Λ : SimpleGraph (Fin d)} (E : Finset (LinkIdx Λ)) (i : Fin d) :
    linkDeg E i = (E.filter fun ℓ ↦ i = ℓ.1.1 ∨ i = ℓ.1.2).card := by
  rfl

/-- Any endpoint index appearing in `linkEnds E` has positive link degree `1 ≤ linkDeg E i`. -/
theorem one_le_linkDeg_of_mem_linkEnds {d : ℕ} {Λ : SimpleGraph (Fin d)}
    {E : Finset (LinkIdx Λ)} {i : Fin d} (hi : i ∈ linkEnds E) : 1 ≤ linkDeg E i := by
  obtain ⟨ℓ, hℓ, hinc⟩ := mem_linkEnds.mp hi
  rw [linkDeg_def]
  exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hinc⟩⟩

private lemma card_edgeFinset_erase_le {α : Type*} [DecidableEq α]
    {S : Finset α} {z₀ : (S : Set α)} {F : SimpleGraph (S : Set α)} [DecidableRel F.Adj]
    (hz : F.degree z₀ ≤ 1)
    {F' : SimpleGraph ((S.erase z₀.1 : Finset α) : Set α)} [DecidableRel F'.Adj]
    (hF' : F' = F.comap fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩) :
    F.edgeFinset.card ≤ F'.edgeFinset.card + 1 := by
  classical
  let ι : ((S.erase z₀.1 : Finset α) : Set α) ↪ (S : Set α) :=
    ⟨fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let fMap : Sym2 ((S.erase z₀.1 : Finset α) : Set α) ↪ Sym2 (S : Set α) :=
    ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
  have hsub : F.edgeFinset ⊆
      F'.edgeFinset.map fMap ∪ (F.neighborFinset z₀).image (fun w ↦ s(z₀, w)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : F.Adj a b := mem_edgeFinset.mp he
      by_cases ha : a = z₀
      · subst ha; exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b, (mem_neighborFinset F a b).mpr hadj, rfl⟩)
      · by_cases hb : b = z₀
        · subst hb; exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, (mem_neighborFinset F b a).mpr hadj.symm, Sym2.eq_swap⟩)
        · have ha' : a.1 ∈ S.erase z₀.1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ ha (Subtype.ext h), a.2⟩
          have hb' : b.1 ∈ S.erase z₀.1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ hb (Subtype.ext h), b.2⟩
          refine Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨s(⟨a.1, ha'⟩, ⟨b.1, hb'⟩), ?_, rfl⟩)
          rw [mem_edgeFinset, hF']; exact hadj
  calc
    F.edgeFinset.card
      ≤ (F'.edgeFinset.map fMap ∪ (F.neighborFinset z₀).image (fun w ↦ s(z₀, w))).card :=
        Finset.card_le_card hsub
    _ ≤ (F'.edgeFinset.map fMap).card + ((F.neighborFinset z₀).image (fun w ↦ s(z₀, w))).card :=
        Finset.card_union_le _ _
    _ ≤ F'.edgeFinset.card + (F.neighborFinset z₀).card := by
        rw [Finset.card_map]; exact Nat.add_le_add_left Finset.card_image_le _
    _ = F'.edgeFinset.card + F.degree z₀ := by rw [card_neighborFinset_eq_degree]
    _ ≤ F'.edgeFinset.card + 1 := Nat.add_le_add_left hz _

section CorePruningSection

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
  (hnocyc : ¬ HasPendentCycle G) {v : V} (hv : 3 ≤ G.degree v)
  {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) {Λ : SimpleGraph (Fin d)}

/-- Core pruning lemma: repeatedly deleting degree-`≤ 1` fresh internal vertices from a
nonempty subgraph `F ≤ (replacementGraph ...).induce S` either proves `1 ≤ graphPotential F k`
directly or yields a nonempty core subgraph `F_K` of at most the same potential in which every
surviving fresh internal vertex has degree at least `2`. -/
theorem exists_core_of_le_induce_replacementGraph (k : ℕ) :
    ∀ (n : ℕ) (S : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)),
      S.card = n → S.Nonempty →
      ∀ (F : SimpleGraph (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
        [DecidableRel F.Adj],
        F ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
          (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) →
        1 ≤ graphPotential F k ∨
          ∃ (S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)),
            S_K.Nonempty ∧ S_K ⊆ S ∧
              ∃ (F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
                (_ : DecidableRel F_K.Adj),
                F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
                  (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) ∧
                graphPotential F_K k ≤ graphPotential F k ∧
                ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
                  2 ≤ F_K.degree ⟨Sum.inr z, hz⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hnS hS F instF hFR
    by_cases hall : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S),
        2 ≤ F.degree ⟨Sum.inr z, hz⟩
    · exact Or.inr ⟨S, hS, Finset.Subset.rfl, F, instF, hFR, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨z, hz, hdeg_lt⟩ := hall
      have hdeg1 : F.degree ⟨Sum.inr z, hz⟩ ≤ 1 := by omega
      let S' := S.erase (Sum.inr z)
      rcases S'.eq_empty_or_nonempty with hS'_empty | hS'_ne
      · have hcard1 : S.card = 1 := by
          have h := Finset.card_erase_add_one hz
          change S'.card + 1 = S.card at h
          rw [hS'_empty, Finset.card_empty] at h; omega
        have hcardS : Fintype.card (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) =
            S.card := Fintype.card_coe S
        have hcard_S : Fintype.card (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) = 1 := by
          rw [hcardS, hcard1]
        have hsub : Subsingleton (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) :=
          Fintype.card_le_one_iff_subsingleton.mp hcard_S.le
        have hE_empty : F.edgeFinset = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeFinset, Finset.notMem_empty, iff_false]
            intro hadj; exact F.ne_of_adj hadj (Subsingleton.elim a b)
        have hpot : graphPotential F k = 2 * (k : ℤ) + 1 := by
          rw [graphPotential_def, hcard_S, hE_empty, Finset.card_empty]; ring
        exact Or.inl (by omega)
      · have hlt : S'.card < n := by rw [← hnS]; exact Finset.card_erase_lt_of_mem hz
        let F' : SimpleGraph (S' : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) :=
          F.comap fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
        let instF' : DecidableRel F'.Adj := fun a b ↦ instF _ _
        have hF'R : F' ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
            (S' : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) :=
          fun {a b} hab ↦ hFR hab
        have hedge_le : F.edgeFinset.card ≤ F'.edgeFinset.card + 1 :=
          card_edgeFinset_erase_le (z₀ := ⟨Sum.inr z, hz⟩) hdeg1 rfl
        have hcardS : Fintype.card (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) =
            S.card := Fintype.card_coe S
        have hcardS' : Fintype.card (S' : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) =
            S'.card := Fintype.card_coe S'
        have hcard_S : Fintype.card (S : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) =
            Fintype.card (S' : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) + 1 := by
          rw [hcardS, hcardS', Finset.card_erase_add_one hz]
        have hpot_lt : graphPotential F' k ≤ graphPotential F k := by
          rw [graphPotential_def, graphPotential_def, hcard_S]
          have hedge_int : (F.edgeFinset.card : ℤ) ≤ (F'.edgeFinset.card : ℤ) + 1 := by
            exact_mod_cast hedge_le
          have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
          have hmul : 2 * (k : ℤ) * (F.edgeFinset.card : ℤ) ≤
              2 * (k : ℤ) * ((F'.edgeFinset.card : ℤ) + 1) :=
            mul_le_mul_of_nonneg_left hedge_int hk0
          push_cast; linarith
        rcases ih S'.card hlt S' rfl hS'_ne F' hF'R with hpot1 | hcore
        · exact Or.inl (hpot1.trans hpot_lt)
        · obtain ⟨S_K, hS_K_ne, hS_K_sub, F_K, instF_K, hF_KR, hpot_K, hdeg2_K⟩ := hcore
          exact Or.inr ⟨S_K, hS_K_ne, hS_K_sub.trans (Finset.erase_subset _ _),
            F_K, instF_K, hF_KR, hpot_K.trans hpot_lt, hdeg2_K⟩

private lemma core_adj_of_replacementGraph_adj_inr
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)}
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hdeg2 : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
      2 ≤ F_K.degree ⟨Sum.inr z, hz⟩)
    {z : FreshVert hconn hmin hthree hnocyc hv idx Λ} (hz : Sum.inr z ∈ S_K)
    {w : ReplVert hconn hmin hthree hnocyc hv idx Λ}
    (hadj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr z) w) :
    ∃ hw : w ∈ S_K, F_K.Adj ⟨Sum.inr z, hz⟩ ⟨w, hw⟩ := by
  classical
  let R := replacementGraph hconn hmin hthree hnocyc hv idx Λ
  have hsub : (F_K.neighborFinset ⟨Sum.inr z, hz⟩).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆ R.neighborFinset (Sum.inr z) := by
    intro u hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    rw [mem_neighborFinset] at hy ⊢; exact hF_KR hy
  have hcard_ge : (R.neighborFinset (Sum.inr z)).card ≤
      ((F_K.neighborFinset ⟨Sum.inr z, hz⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩).card := by
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      replacementGraph_degree_inr_eq_two]
    exact hdeg2 z hz
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_ge
  have hw_R : w ∈ R.neighborFinset (Sum.inr z) := (mem_neighborFinset R _ _).mpr hadj
  rw [← heq, Finset.mem_map] at hw_R
  obtain ⟨⟨u, hu⟩, hy, rfl⟩ := hw_R
  exact ⟨hu, (mem_neighborFinset F_K _ _).mp hy⟩

private lemma core_fresh_mem_down
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)}
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hdeg2 : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
      2 ≤ F_K.degree ⟨Sum.inr z, hz⟩)
    (ℓ : LinkIdx Λ) :
    ∀ (k_step a : ℕ) (ha : a < linkLen hconn hmin hthree hnocyc hv idx ℓ - 1),
      Sum.inr ⟨ℓ, ⟨a, ha⟩⟩ ∈ S_K → k_step ≤ a →
      Sum.inr ⟨ℓ, ⟨a - k_step, by omega⟩⟩ ∈ S_K
  | 0, _, _, hmem, _ => by simpa using hmem
  | s + 1, a, ha, hmem, hs => by
    have hcur := core_fresh_mem_down hF_KR hdeg2 ℓ s a ha hmem (by omega)
    have hadj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
        (Sum.inr ⟨ℓ, ⟨a - s, by omega⟩⟩) (linkVert hconn hmin hthree hnocyc hv idx ℓ (a - s)) :=
      (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ ⟨a - s, by omega⟩ _).mpr
        (Or.inl rfl)
    obtain ⟨hw, _⟩ := core_adj_of_replacementGraph_adj_inr hconn hmin hthree hnocyc hv idx
      hF_KR hdeg2 hcur hadj
    have hlv : linkVert hconn hmin hthree hnocyc hv idx ℓ (a - s) =
        Sum.inr ⟨ℓ, ⟨a - (s + 1), by omega⟩⟩ := by
      rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]; rfl
    rwa [hlv] at hw

private lemma core_fresh_mem_up
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)}
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hdeg2 : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
      2 ≤ F_K.degree ⟨Sum.inr z, hz⟩)
    (ℓ : LinkIdx Λ) :
    ∀ (k_step a : ℕ) (ha : a + k_step < linkLen hconn hmin hthree hnocyc hv idx ℓ - 1),
      Sum.inr ⟨ℓ, ⟨a, by omega⟩⟩ ∈ S_K → Sum.inr ⟨ℓ, ⟨a + k_step, ha⟩⟩ ∈ S_K
  | 0, _, _, hmem => by simpa using hmem
  | s + 1, a, ha, hmem => by
    have hcur := core_fresh_mem_up hF_KR hdeg2 ℓ s a (by omega) hmem
    have hadj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
        (Sum.inr ⟨ℓ, ⟨a + s, by omega⟩⟩)
        (linkVert hconn hmin hthree hnocyc hv idx ℓ (a + s + 2)) :=
      (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ ⟨a + s, by omega⟩ _).mpr
        (Or.inr rfl)
    obtain ⟨hw, _⟩ := core_adj_of_replacementGraph_adj_inr hconn hmin hthree hnocyc hv idx
      hF_KR hdeg2 hcur hadj
    have hlv : linkVert hconn hmin hthree hnocyc hv idx ℓ (a + s + 2) =
        Sum.inr ⟨ℓ, ⟨a + (s + 1), ha⟩⟩ := by
      rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
      rfl
    rwa [hlv] at hw

/-- Link completion lemma: every surviving link of a core subgraph `F_K` occurs in full in
`F_K` (all fresh internal vertices and endpoints in `S_K`, and all consecutive pairs adjacent). -/
theorem core_linkVert_mem_and_adj
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)}
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hdeg2 : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
      2 ≤ F_K.degree ⟨Sum.inr z, hz⟩)
    {ℓ : LinkIdx Λ} (hℓ : ℓ ∈ survivingLinks hconn hmin hthree hnocyc hv idx S_K) :
    (∀ m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1), Sum.inr ⟨ℓ, m⟩ ∈ S_K) ∧
      (∀ r ≤ linkLen hconn hmin hthree hnocyc hv idx ℓ,
        linkVert hconn hmin hthree hnocyc hv idx ℓ r ∈ S_K) ∧
      (∀ (r : ℕ) (hr1 : linkVert hconn hmin hthree hnocyc hv idx ℓ r ∈ S_K)
        (hr2 : linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1) ∈ S_K),
        r < linkLen hconn hmin hthree hnocyc hv idx ℓ →
        F_K.Adj ⟨linkVert hconn hmin hthree hnocyc hv idx ℓ r, hr1⟩
          ⟨linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1), hr2⟩) := by
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
  obtain ⟨m₀, hm₀⟩ := mem_survivingLinks.mp hℓ
  have hzero : Sum.inr ⟨ℓ, ⟨0, by omega⟩⟩ ∈ S_K := by
    simpa only [Nat.sub_self] using core_fresh_mem_down hconn hmin hthree hnocyc hv idx
      hF_KR hdeg2 ℓ m₀.1 m₀.1 m₀.isLt hm₀ le_rfl
  have hall_fin : ∀ m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1),
      Sum.inr ⟨ℓ, m⟩ ∈ S_K := fun m ↦ by
    simpa only [zero_add] using core_fresh_mem_up hconn hmin hthree hnocyc hv idx
      hF_KR hdeg2 ℓ m.1 0 (by rw [zero_add]; exact m.isLt) hzero
  have hleft : linkVert hconn hmin hthree hnocyc hv idx ℓ 0 ∈ S_K :=
    (core_adj_of_replacementGraph_adj_inr hconn hmin hthree hnocyc hv idx hF_KR hdeg2 hzero
      ((adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ ⟨0, by omega⟩ _).mpr
        (Or.inl rfl))).1
  have hright :
      linkVert hconn hmin hthree hnocyc hv idx ℓ (linkLen hconn hmin hthree hnocyc hv idx ℓ) ∈
        S_K := by
    let lm : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1) :=
      ⟨linkLen hconn hmin hthree hnocyc hv idx ℓ - 2, by omega⟩
    have hadj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr ⟨ℓ, lm⟩)
        (linkVert hconn hmin hthree hnocyc hv idx ℓ
          (linkLen hconn hmin hthree hnocyc hv idx ℓ)) := by
      rw [show linkLen hconn hmin hthree hnocyc hv idx ℓ = lm.1 + 2 by dsimp [lm]; omega]
      exact (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ lm _).mpr (Or.inr rfl)
    exact (core_adj_of_replacementGraph_adj_inr hconn hmin hthree hnocyc hv idx hF_KR hdeg2
      (hall_fin lm) hadj).1
  have hall_vert : ∀ r ≤ linkLen hconn hmin hthree hnocyc hv idx ℓ,
      linkVert hconn hmin hthree hnocyc hv idx ℓ r ∈ S_K := fun r hr ↦ by
    by_cases hr0 : r = 0
    · exact hr0 ▸ hleft
    · by_cases hrl : r = linkLen hconn hmin hthree hnocyc hv idx ℓ
      · exact hrl ▸ hright
      · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
        exact hall_fin ⟨r - 1, by omega⟩
  refine ⟨hall_fin, hall_vert, fun r hr1 hr2 hr_lt ↦ ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    have h1 : linkVert hconn hmin hthree hnocyc hv idx ℓ 1 = Sum.inr ⟨ℓ, ⟨0, by omega⟩⟩ :=
      linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ ⟨0, by omega⟩
    obtain ⟨hw, hadjK⟩ := core_adj_of_replacementGraph_adj_inr hconn hmin hthree hnocyc hv idx
      hF_KR hdeg2 hzero
      ((adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ ⟨0, by omega⟩ _).mpr
        (Or.inl rfl))
    have ha : (⟨linkVert hconn hmin hthree hnocyc hv idx ℓ 0, hr1⟩ :
        (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))) =
        ⟨linkVert hconn hmin hthree hnocyc hv idx ℓ 0, hw⟩ := rfl
    have hb : (⟨linkVert hconn hmin hthree hnocyc hv idx ℓ (0 + 1), hr2⟩ :
        (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))) =
        ⟨Sum.inr ⟨ℓ, ⟨0, by omega⟩⟩, hzero⟩ := Subtype.ext h1
    rw [ha, hb]; exact hadjK.symm
  · let m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1) := ⟨r - 1, by omega⟩
    have hm_val : linkVert hconn hmin hthree hnocyc hv idx ℓ r = Sum.inr ⟨ℓ, m⟩ := by
      rw [← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m]
      congr 1; dsimp [m]; omega
    have hadj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
        (Sum.inr ⟨ℓ, m⟩) (linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1)) := by
      rw [show r + 1 = m.1 + 2 by dsimp [m]; omega]
      exact (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ m _).mpr (Or.inr rfl)
    obtain ⟨hw, hadjK⟩ := core_adj_of_replacementGraph_adj_inr hconn hmin hthree hnocyc hv idx
      hF_KR hdeg2 (hall_fin m) hadj
    have ha : (⟨linkVert hconn hmin hthree hnocyc hv idx ℓ r, hr1⟩ :
        (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))) =
        ⟨Sum.inr ⟨ℓ, m⟩, hall_fin m⟩ := Subtype.ext hm_val
    have hb : (⟨linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1), hr2⟩ :
        (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))) =
        ⟨linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1), hw⟩ := rfl
    rw [ha, hb]; exact hadjK

end CorePruningSection

end CorePruningAndCompletion

end Papers.arxiv_2608_15257
