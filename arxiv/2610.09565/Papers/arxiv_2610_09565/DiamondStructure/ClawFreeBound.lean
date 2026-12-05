module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure.Lifting
public import Papers.arxiv_2610_09565.DiamondStructure.Oum
public import Papers.arxiv_2610_09565.ExceptionalGraphs
public import Papers.arxiv_2610_09565.IncidenceChoosability

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Upper Bound $\chi_3^d(G) \le 6$ for Claw-Free Cubic Graphs

This module proves Theorem 5 of Gutierrez and Ugarte
(`arXiv:2610.09565`): every finite claw-free `3`-regular simple graph `G` satisfies
$\chi_3^d(G) \le 6$ (equivalently $\chi(G^2) \le 6$), and this bound is tight as witnessed by the
triangular prism $C_3 \square K_2$.

## Main declarations

- `dynamicColorable_six_of_isClawFree_of_isRegularOfDegree_three`:
  every finite claw-free `3`-regular simple graph is `(3, 6)`-dynamic colorable.
- `dynamicChromaticNumber_le_six_of_isClawFree_of_isRegularOfDegree_three`:
  Theorem 5, $\chi_3^d(G) \le 6$ for every finite claw-free
  `3`-regular simple graph.
- `chromaticNumber_square_le_six_of_isClawFree_of_isRegularOfDegree_three`:
  square-chromatic form $\chi(G^2) \le 6$.
- `exists_clawFree_cubic_dynamicChromaticNumber_eq_six`: tightness of the
  bound `6` witnessed by `triangularPrism`.

## Source correspondence

Corresponds to `sections/cubic.tex` (lines 222--274).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

section ClawFreeUpperBound

/-- Given two excluded colors `c₁, c₂ : Fin 6`, chooses two distinct colors in `Fin 6` both
different from `c₁` and `c₂`. -/
private def twoDistinctColorsAvoiding (c₁ c₂ : Fin 6) : Fin 6 × Fin 6 :=
  let S : Finset (Fin 6) := (Finset.univ.erase c₁).erase c₂
  have hcard : 4 ≤ S.card := by
    have h1 : (Finset.univ.erase c₁).card = 5 := by simp
    have h3 : (Finset.univ.erase c₁).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
    omega
  let a := S.min' (Finset.card_pos.mp (by omega))
  let S' := S.erase a
  have hcard' : 3 ≤ S'.card := by
    rw [Finset.card_erase_of_mem (Finset.min'_mem S _)]
    omega
  let b := S'.min' (Finset.card_pos.mp (by omega))
  (a, b)

private lemma twoDistinctColorsAvoiding_spec (c₁ c₂ : Fin 6) :
    let p := twoDistinctColorsAvoiding c₁ c₂
    p.1 ≠ p.2 ∧ p.1 ≠ c₁ ∧ p.1 ≠ c₂ ∧ p.2 ≠ c₁ ∧ p.2 ≠ c₂ := by
  dsimp only [twoDistinctColorsAvoiding]
  let S : Finset (Fin 6) := (Finset.univ.erase c₁).erase c₂
  have hcard : 4 ≤ S.card := by
    have h1 : (Finset.univ.erase c₁).card = 5 := by simp
    have h3 : (Finset.univ.erase c₁).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
    omega
  have ha_mem : S.min' (Finset.card_pos.mp (by omega)) ∈ S := Finset.min'_mem S _
  let a := S.min' (Finset.card_pos.mp (by omega))
  let S' := S.erase a
  have hcard' : 3 ≤ S'.card := by
    rw [Finset.card_erase_of_mem ha_mem]; omega
  have hb_mem : S'.min' (Finset.card_pos.mp (by omega)) ∈ S' := Finset.min'_mem S' _
  obtain ⟨hba, hb_S⟩ := Finset.mem_erase.mp hb_mem
  obtain ⟨hac₂, ha_u⟩ := Finset.mem_erase.mp ha_mem
  obtain ⟨hac₁, _⟩ := Finset.mem_erase.mp ha_u
  obtain ⟨hbc₂, hb_u⟩ := Finset.mem_erase.mp hb_S
  obtain ⟨hbc₁, _⟩ := Finset.mem_erase.mp hb_u
  exact ⟨hba.symm, hac₁, hac₂, hbc₁, hbc₂⟩

private lemma encard_triple_le_image {γ δ : Type*} {s : Set γ} {f : γ → δ} (c₁ c₂ c₃ : δ)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hm1 : c₁ ∈ f '' s) (hm2 : c₂ ∈ f '' s) (hm3 : c₃ ∈ f '' s) :
    (3 : ℕ∞) ≤ (f '' s).encard := by
  have hsub : ({c₁, c₂, c₃} : Set δ) ⊆ f '' s := by
    rintro c (rfl | rfl | rfl); exacts [hm1, hm2, hm3]
  have hc3 : ({c₁, c₂, c₃} : Set δ).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_pair h23]
    · norm_num
    · simp [h12, h13]
  exact hc3 ▸ Set.encard_mono hsub

private lemma no_fpf_involution_fin3 (g : Fin 3 → Fin 3) (hne : ∀ i, g i ≠ i)
    (hinv : ∀ i, g (g i) = i) : False := by
  have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
  have hi0 := hinv 0; have hi1 := hinv 1; have hi2 := hinv 2
  revert g h0 h1 h2 hi0 hi1 hi2; decide

/-- Given a finite `3`-regular multigraph `H` with port maps `(srcPort, tgtPort)` and
`diamondCount`, `triangleDiamondGraph H srcPort tgtPort diamondCount` has `3`-dynamic chromatic
number at most `6`. -/
private lemma dynamicChromaticNumber_triangleDiamondGraph_le_six {α β : Type*}
    {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {srcPort tgtPort : E(H) → V(H) × Fin 3}
    (hdeg : ∀ x ∈ V(H), H.degree x = 3)
    (hlink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    (hsrc_ne_tgt : ∀ e : E(H), srcPort e ≠ tgtPort e)
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂)
    (diamondCount : E(H) → ℕ)
    (hloop_ne : ∀ e : E(H), (srcPort e).1 = (tgtPort e).1 → 1 ≤ diamondCount e) :
    dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort diamondCount) 3 ≤ 6 := by
  classical
  by_cases hV_empty : IsEmpty V(H)
  · have hE_empty : IsEmpty E(H) := ⟨fun e ↦ hV_empty.false (srcPort e).1⟩
    have hTG_empty : IsEmpty ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) :=
      ⟨fun z ↦ z.elim (fun p ↦ hV_empty.false p.1) (fun n ↦ hE_empty.false n.edge)⟩
    rw [dynamicChromaticNumber_le_iff_dynamicColorable]
    exact DynamicColorable.of_isEmpty _ 3 6
  let L : Set β := {b | ∃ x : α, H.IsLoopAt b x}
  let Hhat : Graph α β := H.deleteEdges L
  have hHhat_loopless : Hhat.Loopless := by
    refine ⟨fun b x hb ↦ ?_⟩
    rw [← Graph.isLink_self_iff, Graph.deleteEdges_isLink] at hb
    exact hb.2 ⟨x, hb.1⟩
  have fin3_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by
    intro a; fin_cases a <;> simp
  have hHhat_fin : Finite E(Hhat) :=
    Finite.of_injective
      (fun e : E(Hhat) ↦ (⟨e.1, H.deleteEdges_le.edgeSet_mono e.2⟩ : E(H)))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E(H) → β) h)
  have hHhat_deg : ∀ x ∈ V(Hhat), Hhat.degree x ≤ 3 := by
    intro x hx
    have hdegH : H.degree x = 3 := hdeg x hx
    have heqH := H.degree_eq_nonloopIncidenceCount_add_two_mul (H.finite_incidenceSet x)
    have heqHhat := Hhat.degree_eq_nonloopIncidenceCount_add_two_mul (Hhat.finite_incidenceSet x)
    rw [Hhat.loopSet_eq_empty x, Set.ncard_empty, mul_zero, add_zero] at heqHhat
    have hnl_eq : Hhat.nonloopIncidenceCount x = H.nonloopIncidenceCount x := by
      dsimp only [Hhat]
      rw [H.nonloopIncidenceCount_deleteEdges L x, Graph.nonloopIncidenceCount_def]
      congr 1; ext b
      simp only [Set.mem_sdiff, Graph.mem_incidenceSet, Graph.mem_loopSet, L, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.1, fun ⟨hinc, hnloop⟩ ↦ ⟨⟨hinc, hnloop⟩, ?_⟩⟩
      rintro ⟨y, hy⟩
      exact hnloop ((hy.eq_of_inc hinc) ▸ hy)
    omega
  obtain ⟨φ, hφ⟩ := exists_incidenceColoring_fin_six hHhat_loopless hHhat_deg
  let pEdge : V(H) × Fin 3 → E(H) := fun p ↦
    (exists_unique_port_edge_of_cubic hdeg hlink hsrc_inj htgt_inj hsrc_ne_tgt2 p).choose
  have hpEdge_spec : ∀ p, p = srcPort (pEdge p) ∨ p = tgtPort (pEdge p) := fun p ↦
    (exists_unique_port_edge_of_cubic hdeg hlink hsrc_inj htgt_inj hsrc_ne_tgt2 p).choose_spec.1
  have hpEdge_uniq : ∀ p e, (p = srcPort e ∨ p = tgtPort e) → e = pEdge p := fun p e he ↦
    (exists_unique_port_edge_of_cubic hdeg hlink hsrc_inj htgt_inj hsrc_ne_tgt2 p).choose_spec.2
      e he
  let otherPort : V(H) × Fin 3 → V(H) × Fin 3 := fun p ↦
    if p = srcPort (pEdge p) then tgtPort (pEdge p) else srcPort (pEdge p)
  have hother_of_src : ∀ {p : V(H) × Fin 3}, p = srcPort (pEdge p) →
      otherPort p = tgtPort (pEdge p) := by
    intro p hp; dsimp only [otherPort]; simp only [← hp, ↓reduceIte]
  have hother_of_tgt : ∀ {p : V(H) × Fin 3}, p = tgtPort (pEdge p) →
      otherPort p = srcPort (pEdge p) := by
    intro p hp
    have hns : p ≠ srcPort (pEdge p) := fun h ↦ hsrc_ne_tgt (pEdge p) (h.symm.trans hp)
    dsimp only [otherPort]; simp only [hns, ↓reduceIte]
  have hother_invol : ∀ p, pEdge (otherPort p) = pEdge p ∧ otherPort (otherPort p) = p ∧
      otherPort p ≠ p := fun p ↦ by
    rcases hpEdge_spec p with hp | hp
    · have ho : otherPort p = tgtPort (pEdge p) := hother_of_src hp
      have heo : pEdge (otherPort p) = pEdge p :=
        (hpEdge_uniq _ (pEdge p) (Or.inr ho)).symm
      have hne : otherPort p ≠ p := by
        rw [ho]; exact fun h ↦ hsrc_ne_tgt (pEdge p) (hp.symm.trans h.symm)
      refine ⟨heo, ?_, hne⟩
      rw [hother_of_tgt (ho.trans (congrArg tgtPort heo.symm)), heo]
      exact hp.symm
    · have ho : otherPort p = srcPort (pEdge p) := hother_of_tgt hp
      have heo : pEdge (otherPort p) = pEdge p :=
        (hpEdge_uniq _ (pEdge p) (Or.inl ho)).symm
      have hne : otherPort p ≠ p := by
        rw [ho]; exact fun h ↦ hsrc_ne_tgt (pEdge p) (h.trans hp)
      refine ⟨heo, ?_, hne⟩
      rw [hother_of_src (ho.trans (congrArg srcPort heo.symm)), heo]
      exact hp.symm
  have hnloop_inc : ∀ p : V(H) × Fin 3, (otherPort p).1 ≠ p.1 →
      Hhat.Inc (pEdge p).1 p.1.1 := by
    intro p hne1
    have he_nloop : (srcPort (pEdge p)).1 ≠ (tgtPort (pEdge p)).1 := by
      rcases hpEdge_spec p with hp | hp
      · have ho := hother_of_src hp
        intro heq; apply hne1
        exact (congrArg Prod.fst ho).trans (heq.symm.trans (congrArg Prod.fst hp).symm)
      · have ho := hother_of_tgt hp
        intro heq; apply hne1
        exact (congrArg Prod.fst ho).trans (heq.trans (congrArg Prod.fst hp).symm)
    have he_notL : (pEdge p).1 ∉ L := by
      rintro ⟨y, hy⟩
      have hs : (srcPort (pEdge p)).1.1 = y := (hy.eq_of_inc (hlink (pEdge p)).inc_left).symm
      have ht : (tgtPort (pEdge p)).1.1 = y := (hy.eq_of_inc (hlink (pEdge p)).inc_right).symm
      exact he_nloop (Subtype.ext (hs.trans ht.symm))
    have hincH : H.Inc (pEdge p).1 p.1.1 := by
      rcases hpEdge_spec p with hp | hp
      · have hp1 : p.1.1 = (srcPort (pEdge p)).1.1 := congrArg (Subtype.val ∘ Prod.fst) hp
        rw [hp1]; exact (hlink (pEdge p)).inc_left
      · have hp1 : p.1.1 = (tgtPort (pEdge p)).1.1 := congrArg (Subtype.val ∘ Prod.fst) hp
        rw [hp1]; exact (hlink (pEdge p)).inc_right
    obtain ⟨z, hz⟩ := hincH
    have hz' : Hhat.IsLink (pEdge p).1 p.1.1 z := by
      dsimp only [Hhat]; rw [Graph.deleteEdges_isLink]; exact ⟨hz, he_notL⟩
    exact hz'.inc_left
  have hex_nonloop_port : ∀ x : V(H), ∃ i : Fin 3, (otherPort (x, i)).1 ≠ x := by
    intro x
    by_contra hall; push Not at hall
    let g : Fin 3 → Fin 3 := fun i ↦ (otherPort (x, i)).2
    have hg_pair : ∀ i : Fin 3, otherPort (x, i) = (x, g i) := fun i ↦
      Prod.ext (hall i) rfl
    have hg_ne : ∀ i : Fin 3, g i ≠ i := fun i hi ↦
      (hother_invol (x, i)).2.2 (by rw [hg_pair i, hi])
    have hg_inv : ∀ i : Fin 3, g (g i) = i := fun i ↦ by
      have h := (hother_invol (x, i)).2.1
      rw [hg_pair i, hg_pair (g i)] at h
      exact (Prod.mk.inj h).2
    exact no_fpf_involution_fin3 g hg_ne hg_inv
  let thirdPort : V(H) → Fin 3 := fun x ↦ (hex_nonloop_port x).choose
  have hthird_spec : ∀ x : V(H), (otherPort (x, thirdPort x)).1 ≠ x :=
    fun x ↦ (hex_nonloop_port x).choose_spec
  let pairAt : V(H) → Fin 6 × Fin 6 := fun x ↦
    let w : V(H) × Fin 3 := (x, thirdPort x)
    let z : V(H) × Fin 3 := otherPort w
    have hw : (otherPort w).1 ≠ w.1 := hthird_spec x
    have hz : (otherPort z).1 ≠ z.1 := by
      rw [(hother_invol w).2.1]; exact hw.symm
    twoDistinctColorsAvoiding
      (φ ⟨w.1.1, (pEdge w).1, hnloop_inc w hw⟩)
      (φ ⟨z.1.1, (pEdge z).1, hnloop_inc z hz⟩)
  let φhat : V(H) × Fin 3 → Fin 6 := fun p ↦
    if h : (otherPort p).1 ≠ p.1 then
      φ ⟨p.1.1, (pEdge p).1, hnloop_inc p h⟩
    else
      if p.2 < (otherPort p).2 then (pairAt p.1).1 else (pairAt p.1).2
  let c0 : E(H) → ℕ := fun _ ↦ 0
  let Ghat := triangleDiamondGraph H srcPort tgtPort c0
  have hGhat_le6 : dynamicChromaticNumber Ghat 3 ≤ 6 := by
    rw [dynamicChromaticNumber_le_iff_dynamicColorable]
    let ψ0 : (V(H) × Fin 3) ⊕ TriangleDiamondNode H c0 → Fin 6 :=
      Sum.elim φhat (fun n ↦ False.elim (Nat.not_lt_zero _ n.idx_lt))
    have hadj_Ghat_iff : ∀ p q : V(H) × Fin 3,
        Ghat.Adj (.inl p) (.inl q) ↔
          (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (q = otherPort p ∧ (otherPort p).1 ≠ p.1) := by
      intro p q
      rw [triangleDiamondGraph_adj_inl_inl]
      constructor
      · rintro ⟨hpq, h1 | ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
        · exact Or.inl h1
        · by_cases hl : (srcPort e).1 = (tgtPort e).1
          · exact Or.inl ⟨hl, fun h2 ↦ hpq (Prod.ext hl h2)⟩
          · have he_eq : pEdge (srcPort e) = e :=
              (hpEdge_uniq (srcPort e) e (Or.inl rfl)).symm
            have ho : otherPort (srcPort e) = tgtPort e := by
              rw [hother_of_src (congrArg srcPort he_eq.symm), he_eq]
            exact Or.inr ⟨ho.symm, by rw [ho]; exact Ne.symm hl⟩
        · by_cases hl : (tgtPort e).1 = (srcPort e).1
          · exact Or.inl ⟨hl, fun h2 ↦ hpq (Prod.ext hl h2)⟩
          · have he_eq : pEdge (tgtPort e) = e :=
              (hpEdge_uniq (tgtPort e) e (Or.inr rfl)).symm
            have ho : otherPort (tgtPort e) = srcPort e := by
              rw [hother_of_tgt (congrArg tgtPort he_eq.symm), he_eq]
            exact Or.inr ⟨ho.symm, by rw [ho]; exact Ne.symm hl⟩
      · rintro (⟨h1, h2⟩ | ⟨rfl, _⟩)
        · exact ⟨fun h ↦ h2 (congrArg Prod.snd h), Or.inl ⟨h1, h2⟩⟩
        · refine ⟨(hother_invol p).2.2.symm, Or.inr ⟨pEdge p, rfl, ?_⟩⟩
          rcases hpEdge_spec p with hp | hp
          · exact Or.inl ⟨hp, hother_of_src hp⟩
          · exact Or.inr ⟨hp, hother_of_tgt hp⟩
    have hφhat_pos : ∀ (p : V(H) × Fin 3) (hp : (otherPort p).1 ≠ p.1),
        φhat p = φ ⟨p.1.1, (pEdge p).1, hnloop_inc p hp⟩ := fun _ hp ↦ dite_eq_left hp
    have hφhat_neg : ∀ (p : V(H) × Fin 3), ¬ ((otherPort p).1 ≠ p.1) →
        φhat p = if p.2 < (otherPort p).2 then (pairAt p.1).1 else (pairAt p.1).2 := fun _ hp ↦
      dite_eq_right hp
    have hinc_adj_same_v : ∀ (p q : V(H) × Fin 3) (hp : (otherPort p).1 ≠ p.1)
        (hq : (otherPort q).1 ≠ q.1), p.1 = q.1 → p.2 ≠ q.2 →
        φhat p ≠ φhat q := by
      intro p q hp hq hv h2
      rw [hφhat_pos p hp, hφhat_pos q hq]
      apply hφ
      refine ⟨fun hinc_eq ↦ ?_, Or.inl (congrArg Subtype.val hv)⟩
      have he_eq : pEdge p = pEdge q := Subtype.ext (congrArg Incidence.edge hinc_eq)
      rcases hpEdge_spec p with hps | hpt <;> rcases hpEdge_spec q with hqs | hqt
      · exact h2 (congrArg Prod.snd ((hps.trans (congrArg srcPort he_eq)).trans hqs.symm))
      · have hs1 : (srcPort (pEdge q)).1 = (tgtPort (pEdge q)).1 :=
          (congrArg Prod.fst (hps.trans (congrArg srcPort he_eq))).symm.trans
            (hv.trans (congrArg Prod.fst hqt))
        have ho := hother_of_tgt hqt
        exact hq ((congrArg Prod.fst ho).trans (hs1.trans (congrArg Prod.fst hqt).symm))
      · have hs1 : (tgtPort (pEdge q)).1 = (srcPort (pEdge q)).1 :=
          (congrArg Prod.fst (hpt.trans (congrArg tgtPort he_eq))).symm.trans
            (hv.trans (congrArg Prod.fst hqs))
        have ho := hother_of_src hqs
        exact hq ((congrArg Prod.fst ho).trans (hs1.trans (congrArg Prod.fst hqs).symm))
      · exact h2 (congrArg Prod.snd ((hpt.trans (congrArg tgtPort he_eq)).trans hqt.symm))
    have hinc_adj_edge : ∀ (p : V(H) × Fin 3) (hp : (otherPort p).1 ≠ p.1),
        φhat p ≠ φhat (otherPort p) := by
      intro p hp
      have hq : (otherPort (otherPort p)).1 ≠ (otherPort p).1 := by
        rw [(hother_invol p).2.1]; exact hp.symm
      rw [hφhat_pos p hp, hφhat_pos (otherPort p) hq]
      apply hφ
      exact ⟨fun hinc_eq ↦ hp (Subtype.ext (congrArg Incidence.vertex hinc_eq)).symm,
        Or.inr (Or.inl (congrArg Subtype.val (hother_invol p).1.symm))⟩
    have hinc_adj_step : ∀ (p q : V(H) × Fin 3) (hp : (otherPort p).1 ≠ p.1)
        (hq : (otherPort q).1 ≠ q.1) (r : V(H) × Fin 3),
        r.1 = p.1 → r.2 ≠ p.2 → q = otherPort r → (otherPort r).1 ≠ r.1 →
        φhat p ≠ φhat q := by
      intro p q hp hq r hrv _ hqr hr
      subst hqr
      rw [hφhat_pos p hp, hφhat_pos (otherPort r) hq]
      apply hφ
      have he_or : (pEdge (otherPort r)).1 = (pEdge r).1 := congrArg Subtype.val (hother_invol r).1
      have hlink_Hhat : Hhat.IsLink (pEdge r).1 p.1.1 (otherPort r).1.1 := by
        have he_notL : (pEdge r).1 ∉ L := by
          rintro ⟨y, hy⟩
          have hs := (hy.eq_of_inc (hlink (pEdge r)).inc_left).symm
          have ht := (hy.eq_of_inc (hlink (pEdge r)).inc_right).symm
          rcases hpEdge_spec r with hrs | hrt
          · have ho := hother_of_src hrs
            exact hr (Subtype.ext ((congrArg (Subtype.val ∘ Prod.fst) ho).trans
              (ht.trans (hs.symm.trans (congrArg (Subtype.val ∘ Prod.fst) hrs).symm))))
          · have ho := hother_of_tgt hrt
            exact hr (Subtype.ext ((congrArg (Subtype.val ∘ Prod.fst) ho).trans
              (hs.trans (ht.symm.trans (congrArg (Subtype.val ∘ Prod.fst) hrt).symm))))
        dsimp only [Hhat]; rw [Graph.deleteEdges_isLink]
        refine ⟨?_, he_notL⟩
        rw [← congrArg Subtype.val hrv]
        rcases hpEdge_spec r with hrs | hrt
        · have ho := hother_of_src hrs
          have h1 : r.1.1 = (srcPort (pEdge r)).1.1 := congrArg (Subtype.val ∘ Prod.fst) hrs
          have h2 : (otherPort r).1.1 = (tgtPort (pEdge r)).1.1 :=
            congrArg (Subtype.val ∘ Prod.fst) ho
          rw [h1, h2]; exact hlink (pEdge r)
        · have ho := hother_of_tgt hrt
          have h1 : r.1.1 = (tgtPort (pEdge r)).1.1 := congrArg (Subtype.val ∘ Prod.fst) hrt
          have h2 : (otherPort r).1.1 = (srcPort (pEdge r)).1.1 :=
            congrArg (Subtype.val ∘ Prod.fst) ho
          rw [h1, h2]; exact (hlink (pEdge r)).symm
      have hlink_or : Hhat.IsLink (pEdge (otherPort r)).1 p.1.1 (otherPort r).1.1 := by
        rwa [he_or]
      refine ⟨fun hinc_eq ↦ ?_, Or.inr (Or.inr (Or.inr hlink_or))⟩
      have hv_eq : p.1.1 = (otherPort r).1.1 := congrArg Incidence.vertex hinc_eq
      exact hr (Subtype.ext hv_eq.symm |>.trans hrv.symm)
    have hloop_ports_at : ∀ p : V(H) × Fin 3, ¬ ((otherPort p).1 ≠ p.1) →
        otherPort p = (p.1, (otherPort p).2) ∧ (otherPort p).2 ≠ p.2 ∧
        ∀ i : Fin 3, i ≠ p.2 → i ≠ (otherPort p).2 → i = thirdPort p.1 := by
      intro p hp_not
      push Not at hp_not
      have ho_eq : otherPort p = (p.1, (otherPort p).2) := Prod.ext hp_not rfl
      have ho2_ne : (otherPort p).2 ≠ p.2 := fun h2 ↦
        (hother_invol p).2.2 (ho_eq.trans (Prod.ext rfl h2))
      refine ⟨ho_eq, ho2_ne, fun i hi1 hi2 ↦ ?_⟩
      have ht_ne1 : thirdPort p.1 ≠ p.2 := fun ht ↦ by
        have h := hthird_spec p.1
        have hp' : (p.1, thirdPort p.1) = p := Prod.ext rfl ht
        rw [hp'] at h; exact h hp_not
      have ht_ne2 : thirdPort p.1 ≠ (otherPort p).2 := fun ht ↦ by
        have h := hthird_spec p.1
        have hp' : (p.1, thirdPort p.1) = otherPort p := by
          rw [ho_eq, ht]
        rw [hp', (hother_invol p).2.1] at h
        exact h rfl
      omega
    have hpairAt_spec : ∀ x : V(H),
        let w : V(H) × Fin 3 := (x, thirdPort x)
        let z : V(H) × Fin 3 := otherPort w
        (pairAt x).1 ≠ (pairAt x).2 ∧
        (pairAt x).1 ≠ φhat w ∧ (pairAt x).1 ≠ φhat z ∧
        (pairAt x).2 ≠ φhat w ∧ (pairAt x).2 ≠ φhat z := by
      intro x
      let w : V(H) × Fin 3 := (x, thirdPort x)
      let z : V(H) × Fin 3 := otherPort w
      have hw : (otherPort w).1 ≠ w.1 := hthird_spec x
      have hz : (otherPort z).1 ≠ z.1 := by rw [(hother_invol w).2.1]; exact hw.symm
      have hspec := twoDistinctColorsAvoiding_spec
        (φ ⟨w.1.1, (pEdge w).1, hnloop_inc w hw⟩)
        (φ ⟨z.1.1, (pEdge z).1, hnloop_inc z hz⟩)
      dsimp only [pairAt]
      rw [hφhat_pos w hw, hφhat_pos z hz]
      exact hspec
    refine ⟨ψ0, fun u v huv ↦ ?_, fun u ↦ ?_⟩
    · rcases u with p | n <;> rcases v with q | m
      · obtain h1 | ⟨rfl, hne1⟩ := (hadj_Ghat_iff p q).mp huv
        · by_cases hp : (otherPort p).1 ≠ p.1 <;> by_cases hq : (otherPort q).1 ≠ q.1
          · exact hinc_adj_same_v p q hp hq h1.1 h1.2
          · obtain ⟨hoq, _, huniq3⟩ := hloop_ports_at q hq
            have hp_eq_w : p = (q.1, thirdPort q.1) := by
              refine Prod.ext h1.1 (huniq3 p.2 h1.2 fun hp_oq ↦ hp ?_)
              have hp_eq_oq : p = otherPort q := by
                rw [hoq]; exact Prod.ext h1.1 hp_oq
              rw [hp_eq_oq, (hother_invol q).2.1]
              exact (not_not.mp hq).symm
            have hsp := hpairAt_spec q.1
            change φhat p ≠ φhat q
            rw [hp_eq_w, hφhat_neg q hq]
            by_cases hlt : q.2 < (otherPort q).2
            · simp only [hlt, ↓reduceIte]; exact hsp.2.1.symm
            · simp only [hlt, ↓reduceIte]; exact hsp.2.2.2.1.symm
          · obtain ⟨hop, _, huniq3⟩ := hloop_ports_at p hp
            have hq_eq_w : q = (p.1, thirdPort p.1) := by
              refine Prod.ext h1.1.symm (huniq3 q.2 h1.2.symm fun hq_op ↦ hq ?_)
              have hq_eq_op : q = otherPort p := by
                rw [hop]; exact Prod.ext h1.1.symm hq_op
              rw [hq_eq_op, (hother_invol p).2.1]
              exact (not_not.mp hp).symm
            have hsp := hpairAt_spec p.1
            change φhat p ≠ φhat q
            rw [hq_eq_w, hφhat_neg p hp]
            by_cases hlt : p.2 < (otherPort p).2
            · simp only [hlt, ↓reduceIte]; exact hsp.2.1
            · simp only [hlt, ↓reduceIte]; exact hsp.2.2.2.1
          · obtain ⟨hop, hop2, huniq3⟩ := hloop_ports_at p hp
            have hq_op : q = otherPort p := by
              by_contra hne_op
              have hq2_ne : q.2 ≠ (otherPort p).2 := fun h2 ↦
                hne_op (by rw [hop]; exact Prod.ext h1.1.symm h2)
              have hq_eq_w : q = (p.1, thirdPort p.1) :=
                Prod.ext h1.1.symm (huniq3 q.2 h1.2.symm hq2_ne)
              exact hq (hq_eq_w ▸ hthird_spec p.1)
            subst hq_op
            have hsp := hpairAt_spec p.1
            change φhat p ≠ φhat (otherPort p)
            have hp_val := hφhat_neg p hp
            have hq_val : φhat (otherPort p) =
                if (otherPort p).2 < p.2 then (pairAt p.1).1 else (pairAt p.1).2 := by
              rw [hφhat_neg (otherPort p) hq]
              have hp1 : (otherPort p).1 = p.1 := not_not.mp hp
              have hinv2 : (otherPort (otherPort p)).2 = p.2 :=
                congrArg Prod.snd (hother_invol p).2.1
              rw [hp1, hinv2]
            rw [hp_val, hq_val]
            rcases lt_trichotomy p.2 (otherPort p).2 with hlt | heq2 | hgt
            · have hng : ¬ (otherPort p).2 < p.2 := not_lt_of_gt hlt
              simp only [hlt, hng, ↓reduceIte]; exact hsp.1
            · exact absurd heq2.symm hop2
            · have hnl : ¬ p.2 < (otherPort p).2 := not_lt_of_gt hgt
              simp only [hnl, hgt, ↓reduceIte]; exact hsp.1.symm
        · exact hinc_adj_edge p hne1
      · exact False.elim (Nat.not_lt_zero _ m.idx_lt)
      · exact False.elim (Nat.not_lt_zero _ n.idx_lt)
      · exact False.elim (Nat.not_lt_zero _ n.idx_lt)
    · rcases u with p | n
      · let x := p.1
        by_cases hall_nl : ∀ j : Fin 3, (otherPort (x, j)).1 ≠ x
        · let j1 : Fin 3 := p.2 + 1
          let j2 : Fin 3 := p.2 + 2
          have hj01 : p.2 ≠ j1 := by
            rcases fin3_cases p.2 with h | h | h <;> dsimp only [j1] <;> rw [h] <;> decide
          have hj02 : p.2 ≠ j2 := by
            rcases fin3_cases p.2 with h | h | h <;> dsimp only [j2] <;> rw [h] <;> decide
          have hj12 : j1 ≠ j2 := by
            rcases fin3_cases p.2 with h | h | h <;> dsimp only [j1, j2] <;> rw [h] <;> decide
          let q1 : V(H) × Fin 3 := (x, j1)
          let q2 : V(H) × Fin 3 := (x, j2)
          let q3 : V(H) × Fin 3 := otherPort p
          have hp_nl : (otherPort p).1 ≠ p.1 := hall_nl p.2
          have hq1_nl : (otherPort q1).1 ≠ q1.1 := hall_nl j1
          have hq2_nl : (otherPort q2).1 ≠ q2.1 := hall_nl j2
          have hq3_nl : (otherPort q3).1 ≠ q3.1 := by
            dsimp only [q3]; rw [(hother_invol p).2.1]; exact hp_nl.symm
          have hadj1 : Ghat.Adj (.inl p) (.inl q1) := (hadj_Ghat_iff p q1).mpr (Or.inl ⟨rfl, hj01⟩)
          have hadj2 : Ghat.Adj (.inl p) (.inl q2) := (hadj_Ghat_iff p q2).mpr (Or.inl ⟨rfl, hj02⟩)
          have hadj3 : Ghat.Adj (.inl p) (.inl q3) :=
            (hadj_Ghat_iff p q3).mpr (Or.inr ⟨rfl, hp_nl⟩)
          have hc12 : ψ0 (.inl q1) ≠ ψ0 (.inl q2) :=
            hinc_adj_same_v q1 q2 hq1_nl hq2_nl rfl hj12
          have hc13 : ψ0 (.inl q1) ≠ ψ0 (.inl q3) :=
            hinc_adj_step q1 q3 hq1_nl hq3_nl p rfl hj01 rfl hp_nl
          have hc23 : ψ0 (.inl q2) ≠ ψ0 (.inl q3) :=
            hinc_adj_step q2 q3 hq2_nl hq3_nl p rfl hj02 rfl hp_nl
          exact (min_le_left _ _).trans (encard_triple_le_image (ψ0 (.inl q1)) (ψ0 (.inl q2))
            (ψ0 (.inl q3)) hc12 hc13 hc23 ⟨.inl q1, hadj1, rfl⟩ ⟨.inl q2, hadj2, rfl⟩
            ⟨.inl q3, hadj3, rfl⟩)
        · push Not at hall_nl
          obtain ⟨j₀, hj₀⟩ := hall_nl
          let r₀ : V(H) × Fin 3 := (x, j₀)
          have hr₀_not : ¬ ((otherPort r₀).1 ≠ r₀.1) := not_not.mpr hj₀
          obtain ⟨hor₀, hor₀2, huniq3⟩ := hloop_ports_at r₀ hr₀_not
          let r₁ : V(H) × Fin 3 := otherPort r₀
          have hr₁_eq : r₁ = (x, r₁.2) := hor₀
          have hr₁_1 : r₁.1 = x := hj₀
          let w : V(H) × Fin 3 := (x, thirdPort x)
          let z : V(H) × Fin 3 := otherPort w
          have hw_nl : (otherPort w).1 ≠ w.1 := hthird_spec x
          have hr₁_not : ¬ ((otherPort r₁).1 ≠ r₁.1) := by
            dsimp only [r₁]; rw [(hother_invol r₀).2.1, hor₀]; exact not_not.mpr rfl
          have hsp := hpairAt_spec x
          have hr₀_val : ψ0 (.inl r₀) = if j₀ < r₁.2 then (pairAt x).1 else (pairAt x).2 :=
            hφhat_neg r₀ hr₀_not
          have hr₁_val : ψ0 (.inl r₁) = if r₁.2 < j₀ then (pairAt x).1 else (pairAt x).2 := by
            change φhat r₁ = _
            rw [hφhat_neg r₁ hr₁_not]
            have hinv2 : (otherPort r₁).2 = j₀ := congrArg Prod.snd (hother_invol r₀).2.1
            rw [hr₁_1, hinv2]
          have hr₀_ne_w : ψ0 (.inl r₀) ≠ ψ0 (.inl w) := by
            rw [hr₀_val]; by_cases hlt : j₀ < r₁.2 <;> simp only [hlt, ↓reduceIte]
            exacts [hsp.2.1, hsp.2.2.2.1]
          have hr₀_ne_z : ψ0 (.inl r₀) ≠ ψ0 (.inl z) := by
            rw [hr₀_val]; by_cases hlt : j₀ < r₁.2 <;> simp only [hlt, ↓reduceIte]
            exacts [hsp.2.2.1, hsp.2.2.2.2]
          have hr₁_ne_w : ψ0 (.inl r₁) ≠ ψ0 (.inl w) := by
            rw [hr₁_val]; by_cases hlt : r₁.2 < j₀ <;> simp only [hlt, ↓reduceIte]
            exacts [hsp.2.1, hsp.2.2.2.1]
          have hr₁_ne_z : ψ0 (.inl r₁) ≠ ψ0 (.inl z) := by
            rw [hr₁_val]; by_cases hlt : r₁.2 < j₀ <;> simp only [hlt, ↓reduceIte]
            exacts [hsp.2.2.1, hsp.2.2.2.2]
          have hr₀1_ne : ψ0 (.inl r₀) ≠ ψ0 (.inl r₁) := by
            rw [hr₀_val, hr₁_val]
            rcases lt_trichotomy j₀ r₁.2 with hlt | heq2 | hgt
            · have hng : ¬ r₁.2 < j₀ := not_lt_of_gt hlt
              simp only [hlt, hng, ↓reduceIte]; exact hsp.1
            · exact absurd heq2.symm hor₀2
            · have hnl : ¬ j₀ < r₁.2 := not_lt_of_gt hgt
              simp only [hnl, hgt, ↓reduceIte]; exact hsp.1.symm
          have hr₀_ne_w2 : j₀ ≠ thirdPort x := fun h ↦ by
            apply hw_nl
            have h' : w = r₀ := Prod.ext rfl h.symm
            rw [h']; exact hj₀
          have hr₁_ne_w2 : r₁.2 ≠ thirdPort x := fun h ↦ by
            apply hw_nl
            have h' : w = r₁ := by rw [hr₁_eq]; exact Prod.ext rfl h.symm
            rw [h']; exact not_not.mp hr₁_not
          have hpair_encard_le2 : ∀ a b : (V(H) × Fin 3) ⊕ TriangleDiamondNode H c0,
              ({a, b} : Set _).encard ≤ 2 := fun a b ↦ by
            by_cases hab : a = b
            · subst hab; simp
            · rw [Set.encard_pair hab]
          by_cases hp_r0 : p.2 = j₀
          · have hp_eq : p = r₀ := Prod.ext rfl hp_r0
            rw [hp_eq]
            have hN_sub : Ghat.neighborSet (.inl r₀) ⊆ {.inl r₁, .inl w} := by
              intro y hy
              rcases y with q | m
              · obtain ⟨hq1, hq2⟩ | ⟨rfl, hne1⟩ := (hadj_Ghat_iff r₀ q).mp hy
                · by_cases hq_r1 : q.2 = r₁.2
                  · exact Or.inl (congrArg Sum.inl (by rw [hr₁_eq]; exact Prod.ext hq1.symm hq_r1))
                  · exact Or.inr (congrArg Sum.inl
                      (Prod.ext hq1.symm (huniq3 q.2 hq2.symm hq_r1)))
                · exact absurd hne1 hr₀_not
              · exact False.elim (Nat.not_lt_zero _ m.idx_lt)
            have hle2 : (Ghat.neighborSet (.inl r₀)).encard ≤ 2 :=
              (Set.encard_mono hN_sub).trans (hpair_encard_le2 _ _)
            have him2 : (2 : ℕ∞) ≤ (ψ0 '' Ghat.neighborSet (.inl r₀)).encard := by
              have hsub2 : ({ψ0 (.inl r₁), ψ0 (.inl w)} : Set (Fin 6)) ⊆
                  ψ0 '' Ghat.neighborSet (.inl r₀) := by
                rintro c (rfl | rfl)
                · exact ⟨.inl r₁, (hadj_Ghat_iff r₀ r₁).mpr
                    (Or.inl ⟨hr₁_1.symm, hor₀2.symm⟩), rfl⟩
                · exact ⟨.inl w, (hadj_Ghat_iff r₀ w).mpr (Or.inl ⟨rfl, hr₀_ne_w2⟩), rfl⟩
              rw [← Set.encard_pair hr₁_ne_w]
              exact Set.encard_mono hsub2
            exact (min_le_right _ _).trans (hle2.trans him2)
          · by_cases hp_r1 : p.2 = r₁.2
            · have hp_eq : p = r₁ := by rw [hr₁_eq]; exact Prod.ext rfl hp_r1
              rw [hp_eq]
              have hN_sub : Ghat.neighborSet (.inl r₁) ⊆ {.inl r₀, .inl w} := by
                intro y hy
                rcases y with q | m
                · obtain ⟨hq1, hq2⟩ | ⟨rfl, hne1⟩ := (hadj_Ghat_iff r₁ q).mp hy
                  · have hqx : q.1 = x := hq1.symm.trans hr₁_1
                    by_cases hq_r0 : q.2 = j₀
                    · exact Or.inl (congrArg Sum.inl (Prod.ext hqx hq_r0))
                    · exact Or.inr (congrArg Sum.inl
                        (Prod.ext hqx (huniq3 q.2 hq_r0 hq2.symm)))
                  · exact absurd hne1 hr₁_not
                · exact False.elim (Nat.not_lt_zero _ m.idx_lt)
              have hle2 : (Ghat.neighborSet (.inl r₁)).encard ≤ 2 :=
                (Set.encard_mono hN_sub).trans (hpair_encard_le2 _ _)
              have him2 : (2 : ℕ∞) ≤ (ψ0 '' Ghat.neighborSet (.inl r₁)).encard := by
                have hsub2 : ({ψ0 (.inl r₀), ψ0 (.inl w)} : Set (Fin 6)) ⊆
                    ψ0 '' Ghat.neighborSet (.inl r₁) := by
                  rintro c (rfl | rfl)
                  · exact ⟨.inl r₀, (hadj_Ghat_iff r₁ r₀).mpr
                      (Or.inl ⟨hr₁_1, hor₀2⟩), rfl⟩
                  · exact ⟨.inl w, (hadj_Ghat_iff r₁ w).mpr
                      (Or.inl ⟨hr₁_1, hr₁_ne_w2⟩), rfl⟩
                rw [← Set.encard_pair hr₀_ne_w]
                exact Set.encard_mono hsub2
              exact (min_le_right _ _).trans (hle2.trans him2)
            · have hp_eq : p = w := Prod.ext rfl (huniq3 p.2 hp_r0 hp_r1)
              rw [hp_eq]
              have hadj_wr0 : Ghat.Adj (.inl w) (.inl r₀) :=
                (hadj_Ghat_iff w r₀).mpr (Or.inl ⟨rfl, hr₀_ne_w2.symm⟩)
              have hadj_wr1 : Ghat.Adj (.inl w) (.inl r₁) :=
                (hadj_Ghat_iff w r₁).mpr
                  (Or.inl ⟨hr₁_1.symm, hr₁_ne_w2.symm⟩)
              have hadj_wz : Ghat.Adj (.inl w) (.inl z) :=
                (hadj_Ghat_iff w z).mpr (Or.inr ⟨rfl, hw_nl⟩)
              exact (min_le_left _ _).trans (encard_triple_le_image (ψ0 (.inl r₀)) (ψ0 (.inl r₁))
                (ψ0 (.inl z)) hr₀1_ne hr₀_ne_z hr₁_ne_z
                ⟨.inl r₀, hadj_wr0, rfl⟩ ⟨.inl r₁, hadj_wr1, rfl⟩ ⟨.inl z, hadj_wz, rfl⟩)
      · exact False.elim (Nat.not_lt_zero _ n.idx_lt)
  let c_loops : E(H) → ℕ := fun e ↦ if (srcPort e).1 = (tgtPort e).1 then diamondCount e else 0
  have hc_loops_le6 :
      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c_loops) 3 ≤ 6 := by
    suffices ∀ (n : ℕ) (c : E(H) → ℕ),
        {e | c e ≠ c_loops e}.ncard = n →
        (∀ e : E(H), c e ≠ c_loops e → c e = 0 ∧ (srcPort e).1 = (tgtPort e).1) →
        dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c) 3 ≤ 6 →
        dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c_loops) 3 ≤ 6 from
      this {e | c0 e ≠ c_loops e}.ncard c0 rfl
        (fun e he ↦ ⟨rfl, by by_contra hnl; exact he (by simp [c0, c_loops, hnl])⟩) hGhat_le6
    intro n
    induction n with
    | zero =>
      intro c hnc _ hle6
      have hempty : {e | c e ≠ c_loops e} = ∅ :=
        (Set.ncard_eq_zero (s := {e | c e ≠ c_loops e}) (Set.toFinite _)).mp hnc
      have hc_eq : c = c_loops := by
        funext e; by_contra hne
        have : e ∈ ({e' | c e' ≠ c_loops e'} : Set E(H)) := hne
        rw [hempty] at this; exact this
      subst hc_eq; exact hle6
    | succ m ih =>
      intro c hnc hdiff hle6
      have hpos : 0 < {e | c e ≠ c_loops e}.ncard := by omega
      obtain ⟨e₀, he₀_ne⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      obtain ⟨he₀_zero, he₀_loop⟩ := hdiff e₀ he₀_ne
      have hk1 : 1 ≤ c_loops e₀ := by
        simp only [c_loops, he₀_loop, ↓reduceIte]
        exact hloop_ne e₀ he₀_loop
      let c' := Function.update c e₀ (c_loops e₀)
      let x := (srcPort e₀).1
      have hs2_ne_t2 : (srcPort e₀).2 ≠ (tgtPort e₀).2 := fun h2 ↦
        hsrc_ne_tgt e₀ (Prod.ext he₀_loop h2)
      obtain ⟨j_w, hjw_s, hjw_t⟩ : ∃ j_w : Fin 3, j_w ≠ (srcPort e₀).2 ∧ j_w ≠ (tgtPort e₀).2 := by
        rcases fin3_cases (srcPort e₀).2 with es | es | es <;>
          rcases fin3_cases (tgtPort e₀).2 with et | et | et
        · exact absurd (es.trans et.symm) hs2_ne_t2
        · exact ⟨2, by rw [es]; decide, by rw [et]; decide⟩
        · exact ⟨1, by rw [es]; decide, by rw [et]; decide⟩
        · exact ⟨2, by rw [es]; decide, by rw [et]; decide⟩
        · exact absurd (es.trans et.symm) hs2_ne_t2
        · exact ⟨0, by rw [es]; decide, by rw [et]; decide⟩
        · exact ⟨1, by rw [es]; decide, by rw [et]; decide⟩
        · exact ⟨0, by rw [es]; decide, by rw [et]; decide⟩
        · exact absurd (es.trans et.symm) hs2_ne_t2
      let TGc := triangleDiamondGraph H srcPort tgtPort c
      have huv : TGc.Adj (.inl (srcPort e₀)) (.inl (tgtPort e₀)) :=
        ⟨hsrc_ne_tgt e₀, Or.inl ⟨he₀_loop, hs2_ne_t2⟩⟩
      have huw : TGc.Adj (.inl (srcPort e₀)) (.inl (x, j_w)) :=
        ⟨fun h ↦ hjw_s (congrArg Prod.snd h).symm, Or.inl ⟨rfl, hjw_s.symm⟩⟩
      have hvw : TGc.Adj (.inl (tgtPort e₀)) (.inl (x, j_w)) :=
        ⟨fun h ↦ hjw_t (congrArg Prod.snd h).symm,
          Or.inl ⟨he₀_loop.symm, hjw_t.symm⟩⟩
      have hiso := addLoopTriangleDiamondIso H srcPort tgtPort c hsrc_ne_tgt e₀
        he₀_zero he₀_loop (c_loops e₀) hk1
      have hc'_le6 : dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c') 3 ≤ 6 := by
        rw [← dynamicChromaticNumber_congr hiso 3]
        exact
          (dynamicChromaticNumber_addDiamondString_le_max_six huv huw hvw (c_loops e₀) hk1).trans
            (max_le hle6 le_rfl)
      have hset_eq : {e | c' e ≠ c_loops e} = {e | c e ≠ c_loops e} \ {e₀} := by
        ext e; by_cases hee : e = e₀ <;> [subst hee; skip] <;> simp [c', *]
      have hnc' : {e | c' e ≠ c_loops e}.ncard = m := by
        rw [hset_eq, Set.ncard_sdiff_singleton_of_mem he₀_ne, hnc]; rfl
      have hdiff' : ∀ e : E(H), c' e ≠ c_loops e → c' e = 0 ∧ (srcPort e).1 = (tgtPort e).1 := by
        intro e he'
        have hee : e ≠ e₀ := fun h ↦ he' (by subst h; simp [c'])
        have hce : c' e = c e := Function.update_of_ne hee _ _
        rw [hce] at he' ⊢
        exact hdiff e he'
      exact ih c' hnc' hdiff' hc'_le6
  have hc_loops_ge4 :
      4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c_loops) 3 := by
    obtain ⟨x₀⟩ := not_isEmpty_iff.mp hV_empty
    let p₀ : V(H) × Fin 3 := (x₀, 0)
    let TG_L := triangleDiamondGraph H srcPort tgtPort c_loops
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hadj01 : TG_L.Adj (.inl p₀) (.inl (x₀, 1)) :=
      ⟨fun h ↦ h01 (congrArg Prod.snd h), Or.inl ⟨rfl, h01⟩⟩
    have hadj02 : TG_L.Adj (.inl p₀) (.inl (x₀, 2)) :=
      ⟨fun h ↦ h02 (congrArg Prod.snd h), Or.inl ⟨rfl, h02⟩⟩
    obtain ⟨z₃, hadj03, hz3_ne1, hz3_ne2⟩ :
        ∃ z₃, TG_L.Adj (.inl p₀) z₃ ∧ z₃ ≠ .inl (x₀, 1) ∧ z₃ ≠ .inl (x₀, 2) := by
      let e := pEdge p₀
      by_cases hl : (srcPort e).1 = (tgtPort e).1
      · have hk1 : 1 ≤ c_loops e := by
          simp only [c_loops, hl, ↓reduceIte]; exact hloop_ne e hl
        rcases hpEdge_spec p₀ with hp | hp
        · refine ⟨.inr ⟨e, 0, 0, hk1⟩, Or.inl ⟨hp, rfl, rfl⟩, by simp, by simp⟩
        · refine ⟨.inr ⟨e, c_loops e - 1, 3, by omega⟩,
            Or.inr ⟨hp, by dsimp only; omega, rfl⟩, by simp, by simp⟩
      · have hc0 : c_loops e = 0 := by simp [c_loops, hl]
        rcases hpEdge_spec p₀ with hp | hp
        · have hx_s : (srcPort e).1 = x₀ := (congrArg Prod.fst hp).symm
          refine ⟨.inl (tgtPort e), ⟨fun h ↦ hsrc_ne_tgt e (hp ▸ h),
              Or.inr ⟨e, hc0, Or.inl ⟨hp, rfl⟩⟩⟩,
            fun h ↦ hl (hx_s.trans (congrArg Prod.fst (Sum.inl.inj h)).symm),
            fun h ↦ hl (hx_s.trans (congrArg Prod.fst (Sum.inl.inj h)).symm)⟩
        · have hx_t : x₀ = (tgtPort e).1 := congrArg Prod.fst hp
          refine ⟨.inl (srcPort e), ⟨fun h ↦ (hsrc_ne_tgt e).symm (hp ▸ h),
              Or.inr ⟨e, hc0, Or.inr ⟨hp, rfl⟩⟩⟩,
            fun h ↦ hl ((congrArg Prod.fst (Sum.inl.inj h)).trans hx_t),
            fun h ↦ hl ((congrArg Prod.fst (Sum.inl.inj h)).trans hx_t)⟩
    obtain ⟨ψ, hψ⟩ := exists_isDynamicColoring_dynamicChromaticNumber TG_L 3
    have h3_le : ((3 : ℕ) : ℕ∞) ≤ (TG_L.neighborSet (.inl p₀)).encard := by
      have hsub : ({.inl (x₀, 1), .inl (x₀, 2), z₃} : Set _) ⊆ TG_L.neighborSet (.inl p₀) := by
        rintro y (rfl | rfl | rfl); exacts [hadj01, hadj02, hadj03]
      have hcard3 : ({.inl (x₀, 1), .inl (x₀, 2), z₃} : Set _).encard = 3 := by
        rw [Set.encard_insert_of_notMem, Set.encard_pair hz3_ne2.symm]
        · norm_num
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, not_or]
          exact ⟨fun h ↦ h12 (congrArg Prod.snd h), hz3_ne1.symm⟩
      exact (show ((3 : ℕ) : ℕ∞) = 3 from rfl) ▸ hcard3 ▸ Set.encard_mono hsub
    have hdyn := hψ.2 (.inl p₀)
    rw [min_eq_left h3_le] at hdyn
    have hnot_mem : ψ (.inl p₀) ∉ ψ '' TG_L.neighborSet (.inl p₀) := by
      rintro ⟨y, hy, hψy⟩; exact hψ.adj_ne hy hψy.symm
    have h4_enat : ((4 : ℕ) : ℕ∞) ≤
        (Set.univ : Set (Fin (dynamicChromaticNumber TG_L 3))).encard := by
      calc ((4 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 := rfl
        _ ≤ (ψ '' TG_L.neighborSet (.inl p₀)).encard + 1 := add_le_add_left hdyn 1
        _ = (insert (ψ (.inl p₀)) (ψ '' TG_L.neighborSet (.inl p₀))).encard :=
            (Set.encard_insert_of_notMem hnot_mem).symm
        _ ≤ (Set.univ : Set _).encard := Set.encard_mono (Set.subset_univ _)
    simpa using h4_enat
  exact (dynamicChromaticNumber_triangleDiamondGraph_le_of_zero_to_diamonds
    srcPort tgtPort c_loops diamondCount hsrc_ne_tgt hsrc_inj htgt_inj hsrc_ne_tgt2
    (fun e he ↦ by
      by_cases hl : (srcPort e).1 = (tgtPort e).1
      · exact absurd (by simp [c_loops, hl]) he
      · exact ⟨by simp [c_loops, hl], hl⟩)
    hc_loops_ge4).trans hc_loops_le6

/-- Connected case of Theorem 5: every finite connected claw-free `3`-regular simple graph `G`
is `(3, 6)`-dynamic colorable. -/
private lemma dynamicColorable_six_of_connected_clawFree_cubic {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) :
    DynamicColorable G 3 6 := by
  rw [← dynamicChromaticNumber_le_iff_dynamicColorable]
  rcases connected_clawFree_cubic_structure hconn hcf hreg with hK4 | hRing | hexp
  · obtain ⟨isoK4⟩ := hK4
    rw [dynamicChromaticNumber_congr isoK4 3]
    change dynamicChromaticNumber (completeGraph (Fin 4)) 3 ≤ 6
    rw [dynamicChromaticNumber_completeGraph_fin_four_three]
    omega
  · exact (dynamicChromaticNumber_le_five_of_isRingOfDiamonds hRing).trans (by omega)
  · obtain ⟨α, β, H, srcPort, tgtPort, diamondCount, _, _, _, hHdeg,
      hlink, hsrc_ne_tgt, hsrc_inj, htgt_inj, hsrc_ne_tgt2, hloop_ne, ⟨isoG⟩⟩ := hexp
    rw [dynamicChromaticNumber_congr isoG 3]
    exact dynamicChromaticNumber_triangleDiamondGraph_le_six hHdeg hlink hsrc_ne_tgt
      hsrc_inj htgt_inj hsrc_ne_tgt2 diamondCount hloop_ne

/-- Every finite claw-free `3`-regular simple graph is `(3, 6)`-dynamic colorable. -/
theorem dynamicColorable_six_of_isClawFree_of_isRegularOfDegree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    DynamicColorable G 3 6 := by
  classical
  cases nonempty_fintype V
  rw [dynamicColorable_iff_forall_connectedComponent]
  intro C
  have hC_cf : C.toSimpleGraph.IsClawFree := by
    intro u t ht_sub ⟨ht_indep, ht_card⟩
    let tV : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have htV_sub : (tV : Set V) ⊆ G.neighborSet u.1 := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ht_sub hz
    refine hcf u.1 htV_sub ⟨?_, by simpa [tV] using ht_card⟩
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_map] at ha hb
    obtain ⟨za, hza, rfl⟩ := ha
    obtain ⟨zb, hzb, rfl⟩ := hb
    exact ht_indep hza hzb (fun h ↦ hab (congrArg Subtype.val h))
  have hC_reg : C.toSimpleGraph.IsRegularOfDegree 3 := fun v ↦ by
    rw [← C.toSimpleGraph.card_neighborSet_eq_degree, ← hreg v.1, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr ⟨fun w ↦ ⟨w.1.1, w.2⟩,
      fun w ↦ ⟨⟨w.1, C.mem_supp_of_adj_mem_supp v.2 w.2⟩, w.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact dynamicColorable_six_of_connected_clawFree_cubic C.connected_toSimpleGraph hC_cf hC_reg

/-- Theorem 5: every finite claw-free `3`-regular simple graph `G`
satisfies $\chi_3^d(G) \le 6$. -/
theorem dynamicChromaticNumber_le_six_of_isClawFree_of_isRegularOfDegree_three {V : Type*}
    [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    dynamicChromaticNumber G 3 ≤ 6 := by
  rw [dynamicChromaticNumber_le_iff_dynamicColorable]
  exact dynamicColorable_six_of_isClawFree_of_isRegularOfDegree_three hcf hreg

/-- Square-coloring reformulation of Theorem 5: every finite claw-free `3`-regular simple graph `G`
satisfies $\chi(G^2) \le 6$. -/
theorem chromaticNumber_square_le_six_of_isClawFree_of_isRegularOfDegree_three {V : Type*}
    [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    G.square.chromaticNumber ≤ 6 := by
  rw [← IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber hreg]
  exact (dynamicChromaticNumberENat_le_iff_dynamicColorable G 3 6).mpr
    (dynamicColorable_six_of_isClawFree_of_isRegularOfDegree_three hcf hreg)

/-- Tightness part of Theorem 5: the triangular prism
$C_3 \square K_2$ (`triangularPrism`) is finite, claw-free, and `3`-regular with
$\chi_3^d(C_3 \square K_2) = 6$. -/
theorem exists_clawFree_cubic_dynamicChromaticNumber_eq_six :
    triangularPrism.IsClawFree ∧
      triangularPrism.IsRegularOfDegree 3 ∧
      dynamicChromaticNumber triangularPrism 3 = 6 :=
  ⟨isClawFree_triangularPrism, isRegularOfDegree_three_triangularPrism,
    dynamicChromaticNumber_triangularPrism⟩

end ClawFreeUpperBound

end Papers.arxiv_2610_09565
