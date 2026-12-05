module

public import Papers.arxiv_2608_07319.StrongComponents
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
public import TauCeti.KnotTheory.PDCode.Trefoil

import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
import TauCeti.KnotTheory.GaussCode.PDCode.Kink
import TauCeti.KnotTheory.PDCode.Oriented.ClaspInsertion
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Earlier Indegree Formula Comparison and Low-Crossing Knot Shadows ($s = 1, 2, 3$)

This module formalizes Remark 3.2 (comparison with the earlier indegree formula of Cheng, Liao, and
Song, illustrated on `KnotShadow.figureEight`) and Remark 3.6 (`\label{rem:low-crossings}`, complete
classification of classical knot shadows with $s = 1, 2, 3$ crossings) from Bo Chen, Jinbo Geng, and
Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`):

1. **Remark 3.2 (Earlier indegree formula)**: for each selected arc starting at $u \in
   \mathrm{Sel}(\alpha)$, let $n_a$ (`KnotShadow.arcOvercrossingCount`) count the overcrossing
   positions on that arc. Then $\sum_a \binom{n_a}{2} \le \deg^-(\alpha)$
   (`KnotShadow.sum_choose_arcOvercrossingCount_le_inDegree`), with strict inequality on
   `KnotShadow.figureEight` at $\alpha = (1, 0, 0, 0)$ where the arc counts are $0, 0, 1, 3$, giving
   sum $3 < 4 = \deg^-(\alpha)$.
2. **Low-crossing cases $s = 1, 2$**: every classical shadow with $1$ or $2$ crossings fails to be
   R1-reduced (`KnotShadow.not_isR1Reduced_one`, `KnotShadow.not_isR1Reduced_two`,
   `KnotShadow.exists_r1Curl_one`, `KnotShadow.exists_r1Curl_two`), and every diagram on it is
   Reidemeister equivalent to the unknot (`KnotShadow.reidemeisterEquiv_unknot_of_one`,
   `KnotShadow.reidemeisterEquiv_unknot_of_two`).
3. **Low-crossing case $s = 3$ (trefoil shadow)**: the R1-reduced classical shadow
   `KnotShadow.trefoilShadow` with occurrence word $012012$ is unique up to crossing relabeling
   (`KnotShadow.exists_relabel_word_eq_trefoilShadow`,
   `KnotShadow.nonempty_iso_arcStateDigraph_trefoilShadow`). Its two alternating states represent
   the right- and left-handed trefoils
   (`KnotShadow.reidemeisterEquiv_trefoilShadow_evenUnderAltState`,
   `KnotShadow.reidemeisterEquiv_trefoilShadow_oddUnderAltState`), while the remaining six states
   represent the unknot (`KnotShadow.reidemeisterEquiv_trefoilShadow_nonAlt_unknot`). It has no
   source states (`KnotShadow.sourceFinset_trefoilShadow_eq_empty`), and each parity class forms a
   strongly connected component of size $4$ (`KnotShadow.card_scc_trefoilShadow`,
   `KnotShadow.card_finset_scc_trefoilShadow`).

## Main declarations

Under `Papers.arxiv_2608_07319.KnotShadow`:

* `arcOvercrossingFinset`, `arcOvercrossingCount`,
  `sum_choose_arcOvercrossingCount_le_inDegree`, `sum_choose_arcOvercrossingCount_figureEight`,
  `sum_choose_arcOvercrossingCount_figureEight_lt_inDegree`.
* `not_isR1Reduced_one`, `not_isR1Reduced_two`, `exists_r1Curl_one`, `exists_r1Curl_two`,
  `reidemeisterEquiv_unknot_of_one`, `reidemeisterEquiv_unknot_of_two`.
* `trefoilShadow`, `isR1Reduced_trefoilShadow`, `partner_eq_trefoilShadow_of_isR1Reduced`,
  `exists_relabel_word_eq_trefoilShadow`, `nonempty_iso_arcStateDigraph_trefoilShadow`.
* `reidemeisterEquiv_trefoilShadow_evenUnderAltState`,
  `reidemeisterEquiv_trefoilShadow_oddUnderAltState`,
  `not_reidemeisterEquiv_trefoilShadow_evenUnderAltState_unknot`,
  `not_reidemeisterEquiv_trefoilShadow_oddUnderAltState_unknot`,
  `not_reidemeisterEquiv_trefoilShadow_even_odd`, `reidemeisterEquiv_trefoilShadow_nonAlt_unknot`.
* `hasForbiddenFiveBlock_trefoilShadow_even`, `hasForbiddenFiveBlock_trefoilShadow_odd`,
  `sourceFinset_trefoilShadow_eq_empty`, `isStronglyConnected_induce_parityStates_trefoilShadow`,
  `card_scc_trefoilShadow`, `card_finset_scc_trefoilShadow`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 495–509 and 769–778):
  * Remark 3.2 (lines 495–509): `KnotShadow.arcOvercrossingFinset`,
    `KnotShadow.arcOvercrossingCount`, `KnotShadow.sum_choose_arcOvercrossingCount_le_inDegree`,
    `KnotShadow.sum_choose_arcOvercrossingCount_figureEight`,
    `KnotShadow.sum_choose_arcOvercrossingCount_figureEight_lt_inDegree`.
  * `\label{rem:low-crossings}` (lines 769–778): `KnotShadow.not_isR1Reduced_one`,
    `KnotShadow.not_isR1Reduced_two`, `KnotShadow.exists_r1Curl_one`,
    `KnotShadow.exists_r1Curl_two`, `KnotShadow.reidemeisterEquiv_unknot_of_one`,
    `KnotShadow.reidemeisterEquiv_unknot_of_two`, `KnotShadow.trefoilShadow`,
    `KnotShadow.isR1Reduced_trefoilShadow`, `KnotShadow.partner_eq_trefoilShadow_of_isR1Reduced`,
    `KnotShadow.exists_relabel_word_eq_trefoilShadow`,
    `KnotShadow.nonempty_iso_arcStateDigraph_trefoilShadow`,
    `KnotShadow.reidemeisterEquiv_trefoilShadow_evenUnderAltState`,
    `KnotShadow.reidemeisterEquiv_trefoilShadow_oddUnderAltState`,
    `KnotShadow.not_reidemeisterEquiv_trefoilShadow_evenUnderAltState_unknot`,
    `KnotShadow.not_reidemeisterEquiv_trefoilShadow_oddUnderAltState_unknot`,
    `KnotShadow.not_reidemeisterEquiv_trefoilShadow_even_odd`,
    `KnotShadow.reidemeisterEquiv_trefoilShadow_nonAlt_unknot`,
    `KnotShadow.hasForbiddenFiveBlock_trefoilShadow_even`,
    `KnotShadow.hasForbiddenFiveBlock_trefoilShadow_odd`,
    `KnotShadow.sourceFinset_trefoilShadow_eq_empty`,
    `KnotShadow.isStronglyConnected_induce_parityStates_trefoilShadow`,
    `KnotShadow.card_scc_trefoilShadow`, `KnotShadow.card_finset_scc_trefoilShadow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one''' (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_one_add_one' : (1 : ZMod 2) + 1 = 0 := by decide

namespace KnotShadow

/-! ### Part 1: Remark 3.2 — Earlier Indegree Formula Comparison -/

section ArcOvercrossingComparison
variable {s : ℕ}

/-- The finite set of overcrossing occurrence positions lying in the open cyclic arc of
`G.selectedSet α` beginning at `u : Fin (2 * s)`. Empty when `u ∉ G.selectedSet α`. -/
noncomputable def arcOvercrossingFinset (G : KnotShadow s) (α : Fin s → ZMod 2)
    (u : Fin (2 * s)) : Finset (Fin (2 * s)) :=
  Finset.univ.filter fun x ↦ ∃ v, IsCyclicArc (G.selectedSet α) u v ∧ x ∈ openCyclicInterval u v

theorem arcOvercrossingFinset_def (G : KnotShadow s) (α : Fin s → ZMod 2) (u : Fin (2 * s)) :
    G.arcOvercrossingFinset α u =
      Finset.univ.filter fun x ↦
        ∃ v, IsCyclicArc (G.selectedSet α) u v ∧ x ∈ openCyclicInterval u v := by rfl

@[simp, grind =] theorem mem_arcOvercrossingFinset_iff (G : KnotShadow s) (α : Fin s → ZMod 2)
    (u x : Fin (2 * s)) :
    x ∈ G.arcOvercrossingFinset α u ↔
      ∃ v, IsCyclicArc (G.selectedSet α) u v ∧ x ∈ openCyclicInterval u v := by
  rw [arcOvercrossingFinset_def, Finset.mem_filter]; simp

/-- When `(u, v)` is a cyclic arc of `G.selectedSet α`, `G.arcOvercrossingFinset α u` equals
`openCyclicInterval u v`. -/
theorem arcOvercrossingFinset_eq_openCyclicInterval {G : KnotShadow s} {α : Fin s → ZMod 2}
    {u v : Fin (2 * s)} (h : IsCyclicArc (G.selectedSet α) u v) :
    G.arcOvercrossingFinset α u = openCyclicInterval u v := by
  ext x; rw [mem_arcOvercrossingFinset_iff]
  exact ⟨fun ⟨w, hw, hx⟩ ↦ hw.eq_of_left h ▸ hx, fun hx ↦ ⟨v, h, hx⟩⟩

/-- When `u ∉ G.selectedSet α`, `G.arcOvercrossingFinset α u` is empty. -/
theorem arcOvercrossingFinset_eq_empty_of_notMem (G : KnotShadow s) (α : Fin s → ZMod 2)
    {u : Fin (2 * s)} (hu : u ∉ G.selectedSet α) :
    G.arcOvercrossingFinset α u = ∅ := by
  ext x; simp only [mem_arcOvercrossingFinset_iff, Finset.notMem_empty, iff_false]
  rintro ⟨v, hv, _⟩; exact hu hv.left_mem

/-- The number $n_a$ of overcrossing occurrences on the cyclic arc of `G.selectedSet α` starting
at `u : Fin (2 * s)`. -/
noncomputable def arcOvercrossingCount (G : KnotShadow s) (α : Fin s → ZMod 2)
    (u : Fin (2 * s)) : ℕ :=
  (G.arcOvercrossingFinset α u).card

theorem arcOvercrossingCount_def (G : KnotShadow s) (α : Fin s → ZMod 2) (u : Fin (2 * s)) :
    G.arcOvercrossingCount α u = (G.arcOvercrossingFinset α u).card := by rfl

private lemma left_eq_of_mem_openCyclicInterval_of_isCyclicArc {m : ℕ} {S : Finset (Fin m)}
    (hS : 2 ≤ S.card) {u₁ v₁ u₂ v₂ x : Fin m}
    (h₁ : IsCyclicArc S u₁ v₁) (h₂ : IsCyclicArc S u₂ v₂)
    (hx₁ : x ∈ openCyclicInterval u₁ v₁) (hx₂ : x ∈ openCyclicInterval u₂ v₂) :
    u₁ = u₂ := by
  by_contra hne
  have hx_not_S : x ∉ S := fun hxS ↦ Finset.disjoint_left.mp h₁.disjoint hxS hx₁
  have hxu₁ : u₁ ≠ x := fun h ↦ hx_not_S (h ▸ h₁.left_mem)
  have hxu₂ : u₂ ≠ x := fun h ↦ hx_not_S (h ▸ h₂.left_mem)
  have half (a b c : Fin m) (ha : a ∈ S) (hc : c ∈ S) (hac : a ≠ c) (hca : c ≠ x)
      (hdisj : Disjoint S (openCyclicInterval a b)) (hab : a ≠ b)
      (hxa : x ∈ openCyclicInterval a b) : x ∈ openCyclicInterval a c := by
    have hsub := openCyclicInterval_subset_left_of_mem hab hxa
    have hax : a ≠ x := fun h ↦ (Finset.disjoint_left.mp hdisj (h ▸ ha) hxa).elim
    have hc_not : c ∉ openCyclicInterval a x := fun hcx ↦
      Finset.disjoint_left.mp hdisj hc (hsub hcx)
    rw [mem_openCyclicInterval_iff_cyclicForwardDist hax, not_and, not_lt] at hc_not
    have hle : cyclicForwardDist a x ≤ cyclicForwardDist a c :=
      hc_not (cyclicForwardDist_pos_iff.mpr hac.symm)
    have hne_dist : cyclicForwardDist a x ≠ cyclicForwardDist a c := fun heq ↦
      hca (cyclicForwardDist_injective a heq).symm
    exact (mem_openCyclicInterval_iff_cyclicForwardDist hac).mpr
      ⟨cyclicForwardDist_pos_iff.mpr hax.symm, lt_of_le_of_ne hle hne_dist⟩
  have hmem₁ := half u₁ v₁ u₂ h₁.left_mem h₂.left_mem hne hxu₂ h₁.disjoint
    (h₁.ne_of_two_le_card hS) hx₁
  have hmem₂ := half u₂ v₂ u₁ h₂.left_mem h₁.left_mem (fun h ↦ hne h.symm) hxu₁ h₂.disjoint
    (h₂.ne_of_two_le_card hS) hx₂
  exact Finset.disjoint_left.mp (disjoint_openCyclicInterval_symm hne) hmem₁ hmem₂

/-- **Remark 3.2 (Comparison with earlier indegree formula)**: summing $\binom{n_a}{2}$ over all
cyclic arcs $a$ of $\mathrm{Sel}(\alpha)$ counts only predecessor pairs $(o_i, o_j)$ lying on the
same arc, and is therefore bounded above by $\deg^-(\alpha)$ in `G.arcStateDigraph`. -/
theorem sum_choose_arcOvercrossingCount_le_inDegree (G : KnotShadow s) (α : Fin s → ZMod 2) :
    ∑ u ∈ G.selectedSet α, Nat.choose (G.arcOvercrossingCount α u) 2 ≤
      G.arcStateDigraph.inDegree α := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [Finset.card_eq_zero.mp (G.card_selectedSet α)]
  rcases eq_or_ne s 1 with rfl | hs1
  · suffices hzero : ∑ u ∈ G.selectedSet α, Nat.choose (G.arcOvercrossingCount α u) 2 = 0 by
      rw [hzero]; exact Nat.zero_le _
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    obtain ⟨v, hv, _⟩ := existsUnique_isCyclicArc_right hu
    have huv : v = u := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (G.card_selectedSet α)
      have huw : u = w := by simpa [hw] using hu
      have hvw : v = w := by simpa [hw] using hv.right_mem
      exact hvw.trans huw.symm
    subst huv
    rw [arcOvercrossingCount_def, G.arcOvercrossingFinset_eq_openCyclicInterval hv,
      openCyclicInterval_self, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    decide
  · have hs2 : 2 ≤ s := by omega
    have hS2 : 2 ≤ (G.selectedSet α).card := by rw [G.card_selectedSet α]; exact hs2
    let T : Finset (Σ _ : Fin (2 * s), Finset (Fin (2 * s))) :=
      (G.selectedSet α).sigma fun u ↦ (G.arcOvercrossingFinset α u).powersetCard 2
    have hT_card : T.card = ∑ u ∈ G.selectedSet α, Nat.choose (G.arcOvercrossingCount α u) 2 := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_powersetCard, arcOvercrossingCount_def]
    rw [← hT_card, Digraph.inDegree_eq_card_filter]
    let f : (Σ _ : Fin (2 * s), Finset (Fin (2 * s))) → (Fin s → ZMod 2) := fun p ↦
      if h : p.2.Nonempty then
        arcChangeState α (G.word (p.2.min' h)) (G.word (p.2.max' h))
      else α
    have hf_val (p : Σ _ : Fin (2 * s), Finset (Fin (2 * s))) (hp : p.2.Nonempty) :
        f p = arcChangeState α (G.word (p.2.min' hp)) (G.word (p.2.max' hp)) := by
      dsimp only [f]; split_ifs; rfl
    have hne_pair (P : Finset (Fin (2 * s))) (hP : P.card = 2) (hPne : P.Nonempty) :
        P.min' hPne ≠ P.max' hPne := by
      intro h
      have hsub : P ⊆ {P.min' hPne} := fun z hz ↦ Finset.mem_singleton.mpr <|
        le_antisymm ((Finset.le_max' _ _ hz).trans_eq h.symm) (Finset.min'_le _ _ hz)
      have hle : P.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    have hover_eq (x v u : Fin (2 * s)) (hv : IsCyclicArc (G.selectedSet α) u v)
        (hx : x ∈ openCyclicInterval u v) : x = G.overOcc α (G.word x) :=
      ((G.word_eq_iff_eq_underOcc_or_overOcc α x (G.word x)).mp rfl).resolve_left
        fun h ↦ Finset.disjoint_left.mp hv.disjoint (h ▸ G.underOcc_mem_selectedSet α _) hx
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rcases hp with ⟨huS, hPsub, hPcard⟩
      have hne : p.2.Nonempty := Finset.card_pos.mp (by omega)
      let x := p.2.min' hne
      let y := p.2.max' hne
      have hxy_ne : x ≠ y := hne_pair p.2 hPcard hne
      obtain ⟨v, hv_arc, _⟩ := existsUnique_isCyclicArc_right huS
      have hInt := G.arcOvercrossingFinset_eq_openCyclicInterval hv_arc
      have hxI : x ∈ openCyclicInterval p.1 v := hInt ▸ hPsub (Finset.min'_mem _ hne)
      have hyI : y ∈ openCyclicInterval p.1 v := hInt ▸ hPsub (Finset.max'_mem _ hne)
      have hx_over := hover_eq x v p.1 hv_arc hxI
      have hy_over := hover_eq y v p.1 hv_arc hyI
      have hij : G.word x ≠ G.word y := fun h ↦
        hxy_ne (hx_over.trans ((congrArg (G.overOcc α) h).trans hy_over.symm))
      have hpv : p.1 ≠ v := hv_arc.ne_of_two_le_card hS2
      obtain ⟨hx0, _⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist hpv).mp hxI
      obtain ⟨hy0, _⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist hpv).mp hyI
      have hdx_ne_y : cyclicForwardDist p.1 x ≠ cyclicForwardDist p.1 y := fun h ↦
        hxy_ne (cyclicForwardDist_injective p.1 h)
      have hsub_disj {a b : Fin (2 * s)} (hsub : openCyclicInterval a b ⊆ openCyclicInterval p.1 v)
          (hpair : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
          Disjoint (G.selectedSet (arcChangeState α (G.word x) (G.word y)))
            (openCyclicInterval a b) := by
        rw [Finset.disjoint_left]; intro z hzS hzI
        rw [G.mem_selectedSet_arcChangeState_iff α hij] at hzS
        rcases hzS with ⟨hzα, -⟩ | hzx | hzy
        · exact Finset.disjoint_left.mp hv_arc.disjoint hzα (hsub hzI)
        · rw [← hx_over] at hzx; subst hzx
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact left_notMem_openCyclicInterval _ _ hzI
          · exact right_notMem_openCyclicInterval _ _ hzI
        · rw [← hy_over] at hzy; subst hzy
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact right_notMem_openCyclicInterval _ _ hzI
          · exact left_notMem_openCyclicInterval _ _ hzI
      have hconsec : AreCyclicallyConsecutive
          (G.selectedSet (arcChangeState α (G.word x) (G.word y)))
          (G.overOcc α (G.word x)) (G.overOcc α (G.word y)) := by
        rw [areCyclicallyConsecutive_def]
        rcases lt_or_gt_of_ne hdx_ne_y with hlt | hgt
        · left
          have hpy : p.1 ≠ y := fun h ↦ left_notMem_openCyclicInterval p.1 v (h ▸ hyI)
          have hx_py : x ∈ openCyclicInterval p.1 y :=
            (mem_openCyclicInterval_iff_cyclicForwardDist hpy).mpr ⟨hx0, hlt⟩
          have hsub := (openCyclicInterval_subset_right_of_mem hpy hx_py).trans
            (openCyclicInterval_subset_left_of_mem hpv hyI)
          refine ⟨G.overOcc_mem_selectedSet_arcChangeState_left α hij,
            G.overOcc_mem_selectedSet_arcChangeState_right α hij, ?_⟩
          rw [← hx_over, ← hy_over]
          exact hsub_disj hsub (.inl ⟨rfl, rfl⟩)
        · right
          have hpx : p.1 ≠ x := fun h ↦ left_notMem_openCyclicInterval p.1 v (h ▸ hxI)
          have hy_px : y ∈ openCyclicInterval p.1 x :=
            (mem_openCyclicInterval_iff_cyclicForwardDist hpx).mpr ⟨hy0, hgt⟩
          have hsub := (openCyclicInterval_subset_right_of_mem hpx hy_px).trans
            (openCyclicInterval_subset_left_of_mem hpv hxI)
          refine ⟨G.overOcc_mem_selectedSet_arcChangeState_right α hij,
            G.overOcc_mem_selectedSet_arcChangeState_left α hij, ?_⟩
          rw [← hx_over, ← hy_over]
          exact hsub_disj hsub (.inr ⟨rfl, rfl⟩)
      have hadj := (G.adj_arcChangeState_iff α hij).mpr hconsec
      simpa [f, hne, x, y] using hadj
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
      rcases hp₁ with ⟨hu₁, hsub₁, hcard₁⟩
      rcases hp₂ with ⟨hu₂, hsub₂, hcard₂⟩
      have hne₁ : p₁.2.Nonempty := Finset.card_pos.mp (by omega)
      have hne₂ : p₂.2.Nonempty := Finset.card_pos.mp (by omega)
      let x₁ := p₁.2.min' hne₁; let y₁ := p₁.2.max' hne₁
      let x₂ := p₂.2.min' hne₂; let y₂ := p₂.2.max' hne₂
      obtain ⟨v₁, hv₁, _⟩ := existsUnique_isCyclicArc_right hu₁
      obtain ⟨v₂, hv₂, _⟩ := existsUnique_isCyclicArc_right hu₂
      have hInt₁ := G.arcOvercrossingFinset_eq_openCyclicInterval hv₁
      have hInt₂ := G.arcOvercrossingFinset_eq_openCyclicInterval hv₂
      have hx₁I : x₁ ∈ openCyclicInterval p₁.1 v₁ := hInt₁ ▸ hsub₁ (Finset.min'_mem _ hne₁)
      have hy₁I : y₁ ∈ openCyclicInterval p₁.1 v₁ := hInt₁ ▸ hsub₁ (Finset.max'_mem _ hne₁)
      have hx₂I : x₂ ∈ openCyclicInterval p₂.1 v₂ := hInt₂ ▸ hsub₂ (Finset.min'_mem _ hne₂)
      have hy₂I : y₂ ∈ openCyclicInterval p₂.1 v₂ := hInt₂ ▸ hsub₂ (Finset.max'_mem _ hne₂)
      have hxy₁ := hne_pair p₁.2 hcard₁ hne₁
      have hxy₂ := hne_pair p₂.2 hcard₂ hne₂
      have hx₁_o := hover_eq x₁ v₁ p₁.1 hv₁ hx₁I
      have hy₁_o := hover_eq y₁ v₁ p₁.1 hv₁ hy₁I
      have hx₂_o := hover_eq x₂ v₂ p₂.1 hv₂ hx₂I
      have hy₂_o := hover_eq y₂ v₂ p₂.1 hv₂ hy₂I
      have hij₁ : G.word x₁ ≠ G.word y₁ := fun h ↦
        hxy₁ (hx₁_o.trans ((congrArg (G.overOcc α) h).trans hy₁_o.symm))
      have hij₂ : G.word x₂ ≠ G.word y₂ := fun h ↦
        hxy₂ (hx₂_o.trans ((congrArg (G.overOcc α) h).trans hy₂_o.symm))
      rw [hf_val p₁ hne₁, hf_val p₂ hne₂] at heq
      have hw_pair := (arcChangeState_eq_arcChangeState_iff hij₁ hij₂).mp heq
      have him_pair : ({x₁, y₁} : Finset (Fin (2 * s))) = {x₂, y₂} := by
        have h := congrArg (Finset.image (G.overOcc α)) hw_pair
        simpa [Finset.image_insert, Finset.image_singleton, ← hx₁_o, ← hy₁_o, ← hx₂_o, ← hy₂_o]
          using h
      have hP_eq (P : Finset (Fin (2 * s))) (hP : P.card = 2) (hPne : P.Nonempty)
          (hne : P.min' hPne ≠ P.max' hPne) : P = {P.min' hPne, P.max' hPne} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> [exact Finset.min'_mem _ hPne; exact Finset.max'_mem _ hPne]
        · rw [Finset.card_pair hne, hP]
      have hP12 : p₁.2 = p₂.2 :=
        (hP_eq p₁.2 hcard₁ hne₁ hxy₁).trans (him_pair.trans (hP_eq p₂.2 hcard₂ hne₂ hxy₂).symm)
      have hx₁_p2 : x₁ ∈ openCyclicInterval p₂.1 v₂ :=
        hInt₂ ▸ hsub₂ (hP12 ▸ Finset.min'_mem _ hne₁)
      have hu12 : p₁.1 = p₂.1 :=
        left_eq_of_mem_openCyclicInterval_of_isCyclicArc hS2 hv₁ hv₂ hx₁I hx₁_p2
      cases p₁; cases p₂; dsimp only at hu12 hP12; subst hu12; subst hP12; rfl

end ArcOvercrossingComparison

section FigureEightOvercrossingBenchmark

private lemma figureEight_underOcc_benchmark :
    figureEight.underOcc ![1, 0, 0, 0] = ![5, 1, 2, 3] := by
  funext i; rw [underOcc_def, figureEight_firstOcc, figureEight_secondOcc]; fin_cases i <;> decide

private lemma figureEight_selectedSet_benchmark :
    figureEight.selectedSet ![1, 0, 0, 0] = {5, 1, 2, 3} := by
  rw [selectedSet_def, figureEight_underOcc_benchmark]; decide

private lemma figureEight_arcOvercrossingFinset_of_isCyclicArc {u v : Fin 8}
    (h : IsCyclicArc ({5, 1, 2, 3} : Finset (Fin 8)) u v) :
    figureEight.arcOvercrossingFinset ![1, 0, 0, 0] u = openCyclicInterval u v :=
  figureEight.arcOvercrossingFinset_eq_openCyclicInterval (figureEight_selectedSet_benchmark ▸ h)

/-- On `figureEight` at $\alpha = (1, 0, 0, 0)$, the arc starting at $u = 1$ carries `0`
overcrossings. -/
theorem arcOvercrossingCount_figureEight_one :
    figureEight.arcOvercrossingCount ![1, 0, 0, 0] 1 = 0 := by
  rw [arcOvercrossingCount_def,
    figureEight_arcOvercrossingFinset_of_isCyclicArc (v := 2) (by decide)]
  decide

/-- On `figureEight` at $\alpha = (1, 0, 0, 0)$, the arc starting at $u = 2$ carries `0`
overcrossings. -/
theorem arcOvercrossingCount_figureEight_two :
    figureEight.arcOvercrossingCount ![1, 0, 0, 0] 2 = 0 := by
  rw [arcOvercrossingCount_def,
    figureEight_arcOvercrossingFinset_of_isCyclicArc (v := 3) (by decide)]
  decide

/-- On `figureEight` at $\alpha = (1, 0, 0, 0)$, the arc starting at $u = 3$ carries `1`
overcrossing. -/
theorem arcOvercrossingCount_figureEight_three :
    figureEight.arcOvercrossingCount ![1, 0, 0, 0] 3 = 1 := by
  rw [arcOvercrossingCount_def,
    figureEight_arcOvercrossingFinset_of_isCyclicArc (v := 5) (by decide)]
  decide

/-- On `figureEight` at $\alpha = (1, 0, 0, 0)$, the arc starting at $u = 5$ carries `3`
overcrossings. -/
theorem arcOvercrossingCount_figureEight_five :
    figureEight.arcOvercrossingCount ![1, 0, 0, 0] 5 = 3 := by
  rw [arcOvercrossingCount_def,
    figureEight_arcOvercrossingFinset_of_isCyclicArc (v := 1) (by decide)]
  decide

/-- On `figureEight` at $\alpha = (1, 0, 0, 0)$, the Cheng–Liao–Song expression
$\sum_a \binom{n_a}{2}$ evaluates to $3$. -/
theorem sum_choose_arcOvercrossingCount_figureEight :
    ∑ u ∈ figureEight.selectedSet ![1, 0, 0, 0],
      Nat.choose (figureEight.arcOvercrossingCount ![1, 0, 0, 0] u) 2 = 3 := by
  rw [figureEight_selectedSet_benchmark]
  simp [Finset.sum_insert, Finset.sum_singleton, arcOvercrossingCount_figureEight_one,
    arcOvercrossingCount_figureEight_two, arcOvercrossingCount_figureEight_three,
    arcOvercrossingCount_figureEight_five]

/-- On `figureEight` at $\alpha = (1, 0, 0, 0)$, the Cheng–Liao–Song expression $3$ is strictly
less than $\deg^-(1, 0, 0, 0) = 4$. -/
theorem sum_choose_arcOvercrossingCount_figureEight_lt_inDegree :
    ∑ u ∈ figureEight.selectedSet ![1, 0, 0, 0],
      Nat.choose (figureEight.arcOvercrossingCount ![1, 0, 0, 0] u) 2 <
        figureEight.arcStateDigraph.inDegree ![1, 0, 0, 0] := by
  rw [sum_choose_arcOvercrossingCount_figureEight, inDegree_figureEight_one_zero_zero_zero]
  decide

end FigureEightOvercrossingBenchmark

/-! ### Part 2: Remark 3.6 — Low-Crossing Shadows for `s = 1` and `s = 2` -/

section LowCrossingsOneAndTwo

/-- No $1$-crossing classical knot shadow is R1-reduced. -/
theorem not_isR1Reduced_one (G : KnotShadow 1) : ¬ G.IsR1Reduced :=
  fun h ↦ absurd (h.three_le_of_pos Nat.one_pos) (by decide)

/-- No $2$-crossing classical knot shadow is R1-reduced. -/
theorem not_isR1Reduced_two (G : KnotShadow 2) : ¬ G.IsR1Reduced :=
  fun h ↦ absurd (h.three_le_of_pos (by decide)) (by decide)

/-- Every $1$-crossing classical knot shadow contains an R1 curl. -/
theorem exists_r1Curl_one (G : KnotShadow 1) : ∃ r : Fin 2, G.word r = G.word (finRotate 2 r) := by
  by_contra hall; push Not at hall
  exact not_isR1Reduced_one G ((G.isR1Reduced_iff).mpr hall)

/-- Every $2$-crossing classical knot shadow contains an R1 curl. -/
theorem exists_r1Curl_two (G : KnotShadow 2) : ∃ r : Fin 4, G.word r = G.word (finRotate 4 r) := by
  by_contra hall; push Not at hall
  exact not_isR1Reduced_two G ((G.isR1Reduced_iff).mpr hall)

private lemma kinkVisitEquiv_zero_inr (t : Fin 2) :
    BasedOrientedGaussCode.kinkVisitEquiv 0 0 (.inr t) = t := by
  rw [Fin.ext_iff, BasedOrientedGaussCode.kinkVisitEquiv_apply_inr_val]
  simp

private lemma kinkVisitEquiv_one_inr_zero :
    BasedOrientedGaussCode.kinkVisitEquiv 1 0 (.inr 0) = 0 := by
  rw [Fin.ext_iff, BasedOrientedGaussCode.kinkVisitEquiv_apply_inr_val]
  simp

private lemma kinkVisitEquiv_one_inr_one :
    BasedOrientedGaussCode.kinkVisitEquiv 1 0 (.inr 1) = 1 := by
  rw [Fin.ext_iff, BasedOrientedGaussCode.kinkVisitEquiv_apply_inr_val]
  simp

private lemma kinkVisitEquiv_one_inl_zero :
    BasedOrientedGaussCode.kinkVisitEquiv 1 0 (.inl 0) = 2 := by
  rw [Fin.ext_iff, BasedOrientedGaussCode.kinkVisitEquiv_apply_inl_val]
  simp

private lemma kinkVisitEquiv_one_inl_one :
    BasedOrientedGaussCode.kinkVisitEquiv 1 0 (.inl 1) = 3 := by
  rw [Fin.ext_iff, BasedOrientedGaussCode.kinkVisitEquiv_apply_inl_val]
  simp

/-- Every knot diagram supported on a $1$-crossing classical knot shadow is Reidemeister equivalent
to the unknot. -/
theorem reidemeisterEquiv_unknot_of_one (G : KnotShadow 1) (α : Fin 1 → ZMod 2) :
    OrientedPDCode.ReidemeisterEquiv
      (G.diagram α).toOrientedPDCode (OrientedPDCode.unknot true) := by
  let D := G.diagram α
  let E := BasedOrientedGaussCode.empty.insertKink 0 (D.over 0) (D.sign 0)
  have hp0 : D.partner.val 0 = 1 := by
    have h01 : ∀ p : Fin 2, p ≠ 0 → p = 1 := by decide
    exact h01 _ (D.partner.apply_ne 0)
  have hover1 : D.over 1 = !D.over 0 := by
    have hp := D.over_partner 0; rwa [hp0] at hp
  have hDE : G.diagram α = E := by
    apply BasedOrientedGaussCode.ext
    · funext r; exact Subsingleton.elim _ _
    · funext r
      have hk0 : E.over 0 = D.over 0 := by
        have h := BasedOrientedGaussCode.over_insertKink_inr_zero
          (D := BasedOrientedGaussCode.empty) 0 (D.over 0) (D.sign 0)
        rwa [kinkVisitEquiv_zero_inr 0] at h
      have hk1 : E.over 1 = !D.over 0 := by
        have h := BasedOrientedGaussCode.over_insertKink_inr_one
          (D := BasedOrientedGaussCode.empty) 0 (D.over 0) (D.sign 0)
        rwa [kinkVisitEquiv_zero_inr 1] at h
      match r with
      | 0 => exact hk0.symm
      | 1 => exact hover1.trans hk1.symm
    · funext c
      match c with
      | 0 =>
        exact (BasedOrientedGaussCode.sign_insertKink_last (D := BasedOrientedGaussCode.empty)
          0 (D.over 0) (D.sign 0)).symm
  rw [hDE, ← BasedOrientedGaussCode.toOrientedPDCode_empty]
  exact (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_insertKink
    BasedOrientedGaussCode.empty 0 (D.over 0) (D.sign 0)).symm

private lemma reidemeisterEquiv_unknot_of_two_partner_zero_eq_one
    {E : BasedOrientedGaussCode 2} (hEp : E.partner.val 0 = 1) :
    OrientedPDCode.ReidemeisterEquiv E.toOrientedPDCode (OrientedPDCode.unknot true) := by
  have hp1 : E.partner.val 1 = 0 := by rw [← hEp, E.partner.apply_apply]
  have hp2 : E.partner.val 2 = 3 := by
    have hne0 : E.partner.val 2 ≠ 0 := fun h ↦
      absurd (E.partner.val.injective (h.trans hp1.symm)) (by decide)
    have hne1 : E.partner.val 2 ≠ 1 := fun h ↦
      absurd (E.partner.val.injective (h.trans hEp.symm)) (by decide)
    exact (by decide : ∀ p : Fin 4, p ≠ 0 → p ≠ 1 → p ≠ 2 → p = 3) _
      hne0 hne1 (E.partner.apply_ne 2)
  have hv01 : E.visit 0 = E.visit 1 := by rw [← hEp, E.visit_partner]
  have hv23 : E.visit 2 = E.visit 3 := by rw [← hp2, E.visit_partner]
  have hv02 : E.visit 0 ≠ E.visit 2 := fun h ↦ by
    rcases (E.visit_eq_iff 0 2).mp h with h' | h'
    · exact absurd h' (by decide)
    · rw [hEp] at h'; exact absurd h' (by decide)
  have hover1 : E.over 1 = !E.over 0 := by have h := E.over_partner 0; rwa [hEp] at h
  have hover3 : E.over 3 = !E.over 2 := by have h := E.over_partner 2; rwa [hp2] at h
  let o₀ := E.over 0; let s₀ := E.sign (E.visit 0)
  let o₂ := E.over 2; let s₂ := E.sign (E.visit 2)
  let K₁ : BasedOrientedGaussCode 1 := BasedOrientedGaussCode.empty.insertKink 0 o₂ s₂
  let K₂ : BasedOrientedGaussCode 2 := K₁.insertKink 0 o₀ s₀
  let e : Equiv.Perm (Fin 2) := if E.visit 2 = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
  have he0 : e 0 = E.visit 2 := by
    dsimp only [e]; split_ifs with h
    · exact h.symm
    · rw [Equiv.swap_apply_left]; exact ((by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) _ h).symm
  have he1 : e 1 = E.visit 0 := by
    dsimp only [e]; split_ifs with h
    · simp only [Equiv.refl_apply]
      exact ((by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) _ (h ▸ hv02)).symm
    · rw [Equiv.swap_apply_right]
      exact ((by decide : ∀ x y : Fin 2, x ≠ 0 → y ≠ x → y = 0) _ _ h hv02).symm
  have hK1_v (j : Fin 2) : K₁.visit j = 0 := by
    have h := BasedOrientedGaussCode.visit_insertKink_inr
      (D := BasedOrientedGaussCode.empty) 0 o₂ s₂ j
    rwa [kinkVisitEquiv_zero_inr j] at h
  have hK2_v : ∀ r : Fin 4, (K₂.relabel e).visit r = E.visit r := by
    intro r; rw [BasedOrientedGaussCode.visit_relabel]
    match r with
    | 0 => have h := BasedOrientedGaussCode.visit_insertKink_inr K₁ 0 o₀ s₀ 0
           rw [kinkVisitEquiv_one_inr_zero, (by decide : Fin.last 1 = 1)] at h; rw [h, he1]
    | 1 => have h := BasedOrientedGaussCode.visit_insertKink_inr K₁ 0 o₀ s₀ 1
           rw [kinkVisitEquiv_one_inr_one, (by decide : Fin.last 1 = 1)] at h; rw [h, he1, hv01]
    | 2 => have h := BasedOrientedGaussCode.visit_insertKink_inl K₁ 0 o₀ s₀ 0
           rw [kinkVisitEquiv_one_inl_zero, hK1_v 0, (by decide : (0 : Fin 1).castSucc = 0)] at h
           rw [h, he0]
    | 3 => have h := BasedOrientedGaussCode.visit_insertKink_inl K₁ 0 o₀ s₀ 1
           rw [kinkVisitEquiv_one_inl_one, hK1_v 1, (by decide : (0 : Fin 1).castSucc = 0)] at h
           rw [h, he0, hv23]
  have hK2_o : ∀ r : Fin 4, (K₂.relabel e).over r = E.over r := by
    intro r; rw [BasedOrientedGaussCode.over_relabel]
    match r with
    | 0 => have h := BasedOrientedGaussCode.over_insertKink_inr_zero K₁ 0 o₀ s₀
           rwa [kinkVisitEquiv_one_inr_zero] at h
    | 1 => have h := BasedOrientedGaussCode.over_insertKink_inr_one K₁ 0 o₀ s₀
           rw [kinkVisitEquiv_one_inr_one] at h; rw [hover1, h]
    | 2 => have h := BasedOrientedGaussCode.over_insertKink_inl K₁ 0 o₀ s₀ 0
           rw [kinkVisitEquiv_one_inl_zero] at h
           have h' := BasedOrientedGaussCode.over_insertKink_inr_zero
             (D := BasedOrientedGaussCode.empty) 0 o₂ s₂
           rw [kinkVisitEquiv_zero_inr 0] at h'; exact h.trans h'
    | 3 => have h := BasedOrientedGaussCode.over_insertKink_inl K₁ 0 o₀ s₀ 1
           rw [kinkVisitEquiv_one_inl_one] at h
           have h' := BasedOrientedGaussCode.over_insertKink_inr_one
             (D := BasedOrientedGaussCode.empty) 0 o₂ s₂
           rw [kinkVisitEquiv_zero_inr 1] at h'; rw [hover3]; exact h.trans h'
  have hK2_s : ∀ c : Fin 2, (K₂.relabel e).sign c = E.sign c := by
    intro c; rw [BasedOrientedGaussCode.sign_relabel]
    set y := e.symm c; have hc : c = e y := (e.apply_symm_apply c).symm
    match y with
    | 0 => rw [hc, he0]
           exact (BasedOrientedGaussCode.sign_insertKink_castSucc (D := K₁) 0 o₀ s₀ 0).trans
             (BasedOrientedGaussCode.sign_insertKink_last (D := BasedOrientedGaussCode.empty)
               0 o₂ s₂)
    | 1 => rw [hc, he1]; exact BasedOrientedGaussCode.sign_insertKink_last (D := K₁) 0 o₀ s₀
  have hE : E = K₂.relabel e :=
    (BasedOrientedGaussCode.ext (funext hK2_v) (funext hK2_o) (funext hK2_s)).symm
  rw [hE]
  have h1 := BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_relabel K₂ e
  have h2 := (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_insertKink K₁ 0 o₀ s₀).symm
  have h3 := (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_insertKink
    BasedOrientedGaussCode.empty 0 o₂ s₂).symm
  rw [BasedOrientedGaussCode.toOrientedPDCode_empty] at h3
  exact h1.trans (h2.trans h3)

/-- Every knot diagram supported on a $2$-crossing classical knot shadow is Reidemeister equivalent
to the unknot. -/
theorem reidemeisterEquiv_unknot_of_two (G : KnotShadow 2) (α : Fin 2 → ZMod 2) :
    OrientedPDCode.ReidemeisterEquiv
      (G.diagram α).toOrientedPDCode (OrientedPDCode.unknot true) := by
  let D := G.diagram α
  have hmod : (D.partner.val 0).val % 2 ≠ (0 : Fin 4).val % 2 := by
    simpa [D] using G.val_mod_two_partner_ne 0
  have hcases : D.partner.val 0 = 1 ∨ D.partner.val 0 = 3 := by
    have hfin : ∀ p : Fin 4, p.val % 2 ≠ 0 → p = 1 ∨ p = 3 := by decide
    exact hfin _ hmod
  rcases hcases with h1 | h3
  · exact reidemeisterEquiv_unknot_of_two_partner_zero_eq_one h1
  · let E := BasedOrientedGaussCode.rotateBasepoint 2 D
    have hp3 : D.partner.val 3 = 0 := by rw [← h3, D.partner.apply_apply]
    have hmod1 : (D.partner.val 1).val % 2 ≠ (1 : Fin 4).val % 2 := by
      simpa [D] using G.val_mod_two_partner_ne 1
    have hp1 : D.partner.val 1 = 2 := by
      have hne0 : D.partner.val 1 ≠ 0 := fun h ↦
        absurd (D.partner.val.injective (h.trans hp3.symm)) (by decide)
      have hfin : ∀ p : Fin 4, p.val % 2 ≠ 1 → p ≠ 0 → p = 2 := by decide
      exact hfin _ hmod1 hne0
    have hEp0 : E.partner.val 0 = 1 := by
      dsimp only [E]
      rw [BasedOrientedGaussCode.partner_rotateBasepoint, PerfectMatching.congr_val_apply,
        Equiv.symm_symm, (show finRotate 4 0 = 1 by decide), hp1]
      decide
    exact (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_forgetBasepoint_eq
      (BasedOrientedGaussCode.forgetBasepoint_rotateBasepoint D).symm).trans
      (reidemeisterEquiv_unknot_of_two_partner_zero_eq_one hEp0)

end LowCrossingsOneAndTwo

/-! ### Part 3: Remark 3.6 — The Unique R1-Reduced 3-Crossing Trefoil Shadow -/

section TrefoilShadow

private def trefoilWord : Fin (2 * 3) → Fin 3 := ![0, 1, 2, 0, 1, 2]

private def trefoilPartnerPerm : Equiv.Perm (Fin (2 * 3)) where
  toFun := ![3, 4, 5, 0, 1, 2]
  invFun := ![3, 4, 5, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

private def trefoilFaceLab (p : Fin 6 × Bool) : Fin 5 :=
  if p = (0, false) ∨ p = (4, false) ∨ p = (2, false) then 0
  else if p = (1, false) ∨ p = (3, true) then 1
  else if p = (3, false) ∨ p = (5, true) then 2
  else if p = (5, false) ∨ p = (1, true) then 3
  else 4

private def trefoilFaceRep : Fin 5 → Fin 6 × Bool :=
  ![(0, false), (1, false), (3, false), (5, false), (0, true)]

/-- The unique R1-reduced classical $3$-crossing knot shadow, with occurrence word $W = 012012$. -/
def trefoilShadow : KnotShadow 3 where
  word := trefoilWord
  partner := ⟨trefoilPartnerPerm, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  baseSign := ![1, -1, 1]
  word_eq_iff := by decide
  isPlanar_base := BasedOrientedGaussCode.isPlanar_of_visitFaceColoring (by decide)
    trefoilFaceLab trefoilFaceRep (B := 3) (by decide) (by decide) (by decide)

@[simp, grind =] theorem trefoilShadow_word_apply (r : Fin 6) :
    trefoilShadow.word r = (![0, 1, 2, 0, 1, 2] : Fin 6 → Fin 3) r := by rfl

@[simp, grind =] theorem trefoilShadow_partner_apply (r : Fin 6) :
    trefoilShadow.partner.val r = (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) r := by rfl

@[simp, grind =] theorem trefoilShadow_baseSign_apply (i : Fin 3) :
    trefoilShadow.baseSign i = (![1, -1, 1] : Fin 3 → ℤˣ) i := by rfl

@[simp, grind =] theorem trefoilShadow_firstOcc (i : Fin 3) :
    trefoilShadow.firstOcc i = ⟨i.val, by omega⟩ := by
  apply trefoilShadow.baseDiagram.visitDataEquiv.injective
  rw [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visitDataEquiv_apply,
    baseDiagram_visit, word_firstOcc, baseDiagram_over_firstOcc, baseDiagram_over]
  fin_cases i <;> decide

@[simp, grind =] theorem trefoilShadow_secondOcc (i : Fin 3) :
    trefoilShadow.secondOcc i = ⟨i.val + 3, by omega⟩ := by
  rw [← trefoilShadow.partner_firstOcc i, trefoilShadow_firstOcc i]; fin_cases i <;> decide

/-- The trefoil knot shadow $W = 012012$ is R1-reduced. -/
theorem isR1Reduced_trefoilShadow : trefoilShadow.IsR1Reduced := by
  rw [isR1Reduced_iff]; intro r; simp only [trefoilShadow_word_apply]; revert r; decide

/-- Every R1-reduced $3$-crossing classical knot shadow has the same partner matching
$(0, 3)(1, 4)(2, 5)$ as `trefoilShadow`. -/
theorem partner_eq_trefoilShadow_of_isR1Reduced {G : KnotShadow 3} (hR1 : G.IsR1Reduced) :
    G.partner = trefoilShadow.partner := by
  have hp0 : G.partner.val 0 = 3 := by
    have hmod := G.val_mod_two_partner_ne 0
    have hne1 : G.partner.val 0 ≠ 1 := fun h ↦ by
      have hw := G.word_partner 0; rw [h] at hw; exact hR1.word_ne_finRotate 0 hw.symm
    have hne5 : G.partner.val 0 ≠ 5 := fun h ↦ by
      have hw := G.word_partner 0; rw [h] at hw
      exact hR1.word_ne_finRotate 5 (by simpa using hw)
    exact (by decide : ∀ p : Fin 6, p.val % 2 ≠ 0 → p ≠ 1 → p ≠ 5 → p = 3) _ hmod hne1 hne5
  have hp3 : G.partner.val 3 = 0 := by rw [← hp0, G.partner.apply_apply]
  have hp1 : G.partner.val 1 = 4 := by
    have hmod := G.val_mod_two_partner_ne 1
    have hne0 : G.partner.val 1 ≠ 0 := fun h ↦
      absurd (G.partner.val.injective (h.trans hp3.symm)) (by decide)
    have hne2 : G.partner.val 1 ≠ 2 := fun h ↦ by
      have hw := G.word_partner 1; rw [h] at hw; exact hR1.word_ne_finRotate 1 hw.symm
    exact (by decide : ∀ p : Fin 6, p.val % 2 ≠ 1 → p ≠ 0 → p ≠ 2 → p = 4) _ hmod hne0 hne2
  have hp4 : G.partner.val 4 = 1 := by rw [← hp1, G.partner.apply_apply]
  have hp2 : G.partner.val 2 = 5 := by
    have hmod := G.val_mod_two_partner_ne 2
    have hne1 : G.partner.val 2 ≠ 1 := fun h ↦
      absurd (G.partner.val.injective (h.trans hp4.symm)) (by decide)
    have hne3 : G.partner.val 2 ≠ 3 := fun h ↦
      absurd (G.partner.val.injective (h.trans hp0.symm)) (by decide)
    exact (by decide : ∀ p : Fin 6, p.val % 2 ≠ 0 → p ≠ 1 → p ≠ 3 → p = 5) _ hmod hne1 hne3
  have hp5 : G.partner.val 5 = 2 := by rw [← hp2, G.partner.apply_apply]
  apply Subtype.ext; apply Equiv.ext; intro r
  rw [trefoilShadow_partner_apply]
  fin_cases r <;> first | exact hp0 | exact hp1 | exact hp2 | exact hp3 | exact hp4 | exact hp5

/-- Every R1-reduced $3$-crossing classical knot shadow has occurrence word equal to a crossing
relabeling of `trefoilShadow`. -/
theorem exists_relabel_word_eq_trefoilShadow {G : KnotShadow 3} (hR1 : G.IsR1Reduced) :
    ∃ σ : Equiv.Perm (Fin 3), G.word = (trefoilShadow.relabel σ).word := by
  have hp := partner_eq_trefoilShadow_of_isR1Reduced hR1
  let f : Fin 3 → Fin 3 := fun i ↦ G.word ⟨i.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hiff := (G.word_eq_iff ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).mp hij
    rw [hp] at hiff
    rcases hiff with h | h
    · exact Fin.ext (by simpa using congrArg Fin.val h.symm)
    · rw [trefoilShadow_partner_apply] at h
      exfalso; fin_cases i <;> fin_cases j <;> simp at h
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, funext fun r ↦ ?_⟩
  rw [relabel_word]
  have hw (a : Fin 3) : σ a = G.word ⟨a.val, by omega⟩ := rfl
  have hpart (x y : Fin 6) (hy : trefoilShadow.partner.val x = y) : G.word y = G.word x := by
    have h := G.word_partner x; rw [hp, hy] at h; exact h
  match r with
  | 0 => exact (hw 0).symm
  | 1 => exact (hw 1).symm
  | 2 => exact (hw 2).symm
  | 3 => rw [hpart 0 3 (by rw [trefoilShadow_partner_apply]; decide)]; exact (hw 0).symm
  | 4 => rw [hpart 1 4 (by rw [trefoilShadow_partner_apply]; decide)]; exact (hw 1).symm
  | 5 => rw [hpart 2 5 (by rw [trefoilShadow_partner_apply]; decide)]; exact (hw 2).symm

private lemma arcStateDigraph_eq_of_word_eq {s : ℕ} {G₁ G₂ : KnotShadow s}
    (hw : G₁.word = G₂.word) : G₁.arcStateDigraph = G₂.arcStateDigraph := by
  have hp : G₁.partner = G₂.partner := by
    apply Subtype.ext; apply Equiv.ext; intro r
    have hsame : G₁.word r = G₁.word (G₂.partner.val r) := by
      rw [hw]; exact (G₂.word_eq_iff r (G₂.partner.val r)).mpr (Or.inr rfl)
    rcases (G₁.word_eq_iff r (G₂.partner.val r)).mp hsame with h | h
    exacts [(G₂.partner.apply_ne r h).elim, h.symm]
  have hfirst : G₁.firstOcc = G₂.firstOcc := by
    funext i
    have hw2 : G₁.word (G₂.firstOcc i) = i := by rw [hw]; exact G₂.word_firstOcc i
    rcases (G₁.word_eq_iff_eq_firstOcc_or_secondOcc (G₂.firstOcc i) i).mp hw2 with h | h
    · exact h.symm
    · exfalso
      have hlt₁ := G₁.firstOcc_lt_secondOcc i
      have hlt₂ := G₂.firstOcc_lt_secondOcc i
      have hp2 : G₂.secondOcc i = G₁.firstOcc i := by
        rw [← G₂.partner_firstOcc, ← hp, h, G₁.partner_secondOcc]
      rw [h, hp2] at hlt₂
      exact lt_asymm hlt₁ hlt₂
  have hsecond : G₁.secondOcc = G₂.secondOcc := by
    funext i; rw [← G₁.partner_firstOcc, ← G₂.partner_firstOcc, hp, hfirst]
  have hsel : ∀ α : Fin s → ZMod 2, G₁.selectedSet α = G₂.selectedSet α := by
    intro α; ext r; simp only [selectedSet_def, Finset.mem_image, Finset.mem_univ, true_and,
      underOcc_def, hfirst, hsecond]
  ext α α'; simp only [arcStateDigraph_adj, hw, hsel]

/-- Every R1-reduced $3$-crossing classical knot shadow has arc-crossing state digraph isomorphic
to `trefoilShadow.arcStateDigraph`. -/
theorem nonempty_iso_arcStateDigraph_trefoilShadow {G : KnotShadow 3} (hR1 : G.IsR1Reduced) :
    Nonempty (G.arcStateDigraph.Iso trefoilShadow.arcStateDigraph) := by
  obtain ⟨σ, hword⟩ := exists_relabel_word_eq_trefoilShadow hR1
  rw [arcStateDigraph_eq_of_word_eq hword]
  exact ⟨trefoilShadow.relabelArcStateDigraphIso σ⟩

end TrefoilShadow

/-! ### Part 4: Remark 3.6 — Alternating and Non-Alternating Diagrams on `trefoilShadow` -/

section TrefoilKnotTypes

/-- Explicit coordinate formula for `trefoilShadow.evenUnderAltState`. -/
theorem trefoilShadow_evenUnderAltState :
    trefoilShadow.evenUnderAltState = ![0, 1, 0] := by
  funext i; rw [evenUnderAltState_def]; dsimp only
  rw [trefoilShadow_firstOcc]; fin_cases i <;> decide

/-- Explicit coordinate formula for `trefoilShadow.oddUnderAltState`. -/
theorem trefoilShadow_oddUnderAltState :
    trefoilShadow.oddUnderAltState = ![1, 0, 1] := by
  funext i; rw [oddUnderAltState_def, Pi.add_apply, allOnesState_apply,
    trefoilShadow_evenUnderAltState]
  fin_cases i <;> decide

private lemma trefoilShadow_diagram_over_eval (α : Fin 3 → ZMod 2) :
    (trefoilShadow.diagram α).over =
      ![decide (α 0 = 1), decide (α 1 = 1), decide (α 2 = 1),
        decide (α 0 = 0), decide (α 1 = 0), decide (α 2 = 0)] := by
  funext r
  match r with
  | 0 => simpa using trefoilShadow.diagram_over_firstOcc α 0
  | 1 => simpa using trefoilShadow.diagram_over_firstOcc α 1
  | 2 => simpa using trefoilShadow.diagram_over_firstOcc α 2
  | 3 => simpa using trefoilShadow.diagram_over_secondOcc α 0
  | 4 => simpa using trefoilShadow.diagram_over_secondOcc α 1
  | 5 => simpa using trefoilShadow.diagram_over_secondOcc α 2

private def trefoilRightPhi : Fin 6 × Bool ≃ Fin 12 where
  toFun p :=
    if p.2 then ![2, 7, 10, 3, 6, 11] p.1 else ![0, 5, 8, 1, 4, 9] p.1
  invFun h :=
    (![0, 3, 0, 3, 4, 1, 4, 1, 2, 5, 2, 5] h,
      ![false, false, true, true, false, false, true, true, false, false, true, true] h)
  left_inv := by intro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  right_inv := by intro h; fin_cases h <;> decide

private lemma crossingSlot3_eq (c : Fin 3) (slot : Fin 4) :
    PDCode.crossingSlotEquiv 3 (c, slot) = ⟨slot.val + 4 * c.val, by omega⟩ :=
  Fin.ext (PDCode.crossingSlotEquiv_apply_val c slot)

/-- The alternating state `trefoilShadow.evenUnderAltState` represents the right-handed trefoil
`rightHandedTrefoilPDCode`. -/
theorem reidemeisterEquiv_trefoilShadow_evenUnderAltState :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram trefoilShadow.evenUnderAltState).toOrientedPDCode
      rightHandedTrefoilPDCode := by
  let D := trefoilShadow.diagram trefoilShadow.evenUnderAltState
  let T := (BasedOrientedGaussCode.rotateBasepoint 3 ^ 3) D
  have hpow (r : Fin 6) : (finRotate 6 ^ 3) r = ⟨(r.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases r <;> decide
  have hT_visit : ∀ r : Fin 6, T.visit r = (![0, 1, 2, 0, 1, 2] : Fin 6 → Fin 3) r := by
    intro r; dsimp only [T]
    rw [BasedOrientedGaussCode.visit_rotateBasepoint_pow, hpow]
    simp only [D, diagram_visit, trefoilShadow_word_apply]
    fin_cases r <;> decide
  have hT_over : ∀ r : Fin 6, T.over r = decide (Even r.val) := by
    intro r; dsimp only [T]
    rw [BasedOrientedGaussCode.over_rotateBasepoint_pow, hpow]
    simp only [D, trefoilShadow_evenUnderAltState, trefoilShadow_diagram_over_eval]
    fin_cases r <;> decide
  have hT_sign : ∀ c : Fin 3, T.sign c = 1 := by
    intro c; dsimp only [T]
    rw [BasedOrientedGaussCode.sign_rotateBasepoint_pow]
    simp only [D, diagram_sign, trefoilShadow_evenUnderAltState, trefoilShadow_baseSign_apply]
    fin_cases c <;> decide
  have hT_cvisit : ∀ (c : Fin 3) (slot : Fin 4),
      T.crossingVisit c slot =
        (![![0, 3, 0, 3], ![4, 1, 4, 1], ![2, 5, 2, 5]] : Fin 3 → Fin 4 → Fin 6) c slot := by
    intro c slot
    apply T.visitDataEquiv.injective
    rw [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visitDataEquiv_apply,
      T.visit_crossingVisit, T.over_crossingVisit, hT_visit, hT_over]
    fin_cases c <;> fin_cases slot <;> decide
  have hT_cout : ∀ (c : Fin 3) (slot : Fin 4),
      T.crossingOutgoing c slot = decide (slot = 2 ∨ slot = 3) := by
    intro c slot; rw [BasedOrientedGaussCode.crossingOutgoing_def, hT_sign c]; simp
  have hedge : ∀ i : Fin 6,
      rightHandedTrefoilPDCode.edgePair.val (trefoilRightPhi (i, true)) =
        trefoilRightPhi (finRotate 6 i, false) := by
    have hpairs := rightHandedTrefoilArcPair_pairs
    have hpair (i : Fin 6) (c₁ : Fin 3) (s₁ : Fin 4) (c₂ : Fin 3) (s₂ : Fin 4)
        (hL : trefoilRightPhi (i, true) = ⟨s₁.val + 4 * c₁.val, by omega⟩)
        (hR : trefoilRightPhi (finRotate 6 i, false) = ⟨s₂.val + 4 * c₂.val, by omega⟩)
        (hp : rightHandedTrefoilArcPair.val (c₁, s₁) = (c₂, s₂)) :
        rightHandedTrefoilPDCode.edgePair.val (trefoilRightPhi (i, true)) =
          trefoilRightPhi (finRotate 6 i, false) := by
      rw [hL, ← crossingSlot3_eq c₁ s₁, rightHandedTrefoilPDCode_edgePair_apply, hp,
        crossingSlot3_eq c₂ s₂, ← hR]
    intro i; match i with
    | 0 => exact hpair 0 0 2 1 1 (by decide) (by decide) hpairs.1
    | 1 => exact hpair 1 1 3 2 0 (by decide) (by decide) hpairs.2.2.1
    | 2 => exact hpair 2 2 2 0 1 (by decide) (by decide) hpairs.2.2.2.2.1
    | 3 => exact hpair 3 0 3 1 0 (by decide) (by decide) hpairs.2.2.2.2.2.2.1
    | 4 => exact hpair 4 1 2 2 1 (by decide) (by decide) hpairs.2.2.2.2.2.2.2.2.1
    | 5 => exact hpair 5 2 3 0 0 (by decide) (by decide) hpairs.2.2.2.2.2.2.2.2.2.2.1
  have horient : ∀ (i : Fin 6) (b : Bool),
      rightHandedTrefoilPDCode.orientation (trefoilRightPhi (i, b)) = b := by
    have h_all (x : Fin 12) :
        rightHandedTrefoilPDCode.orientation x = decide (2 ≤ x.val % 4) := by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
      rw [rightHandedTrefoilPDCode_orientation_crossing,
        PDCode.crossingSlotEquiv_apply_val_mod_four]
    intro i b; rw [h_all]; fin_cases i <;> cases b <;> decide
  have hrel_eq :
      T.toOrientedPDCode.relabel ((visitHalfEdgeEquiv 3).symm.trans trefoilRightPhi)
        (Equiv.refl (Fin 3)) = rightHandedTrefoilPDCode := by
    refine BasedOrientedGaussCode.relabel_toOrientedPDCode_eq (by decide) T rightHandedTrefoilPDCode
      trefoilRightPhi hedge horient ?_ rightHandedTrefoilPDCode_overPair (by simp)
    intro c slot
    rw [rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply, crossingSlot3_eq, hT_cvisit,
      hT_cout]
    fin_cases c <;> fin_cases slot <;> decide
  have h1 : OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode T.toOrientedPDCode :=
    BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_forgetBasepoint_eq
      (BasedOrientedGaussCode.forgetBasepoint_rotateBasepoint_pow D 3).symm
  have h2 : OrientedPDCode.ReidemeisterEquiv T.toOrientedPDCode rightHandedTrefoilPDCode := by
    rw [← hrel_eq]; exact OrientedPDCode.reidemeisterEquiv_relabel _ _ _
  exact h1.trans h2

/-- The alternating state `trefoilShadow.oddUnderAltState` represents the left-handed trefoil
`rightHandedTrefoilPDCode.mirror`. -/
theorem reidemeisterEquiv_trefoilShadow_oddUnderAltState :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram trefoilShadow.oddUnderAltState).toOrientedPDCode
      rightHandedTrefoilPDCode.mirror := by
  have hdiag : trefoilShadow.diagram trefoilShadow.oddUnderAltState =
      (trefoilShadow.diagram trefoilShadow.evenUnderAltState).switchAll := by
    rw [oddUnderAltState_def, diagram_add_allOnesState]
  rw [hdiag]
  exact (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_switchAll _).trans
    reidemeisterEquiv_trefoilShadow_evenUnderAltState.mirror

/-- The diagram at `trefoilShadow.evenUnderAltState` is not Reidemeister equivalent to any
oriented unknot. -/
theorem not_reidemeisterEquiv_trefoilShadow_evenUnderAltState_unknot (o : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram trefoilShadow.evenUnderAltState).toOrientedPDCode
      (OrientedPDCode.unknot o) := fun h ↦
  OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_unknot o
    (reidemeisterEquiv_trefoilShadow_evenUnderAltState.symm.trans h)

/-- The diagram at `trefoilShadow.oddUnderAltState` is not Reidemeister equivalent to any
oriented unknot. -/
theorem not_reidemeisterEquiv_trefoilShadow_oddUnderAltState_unknot (o : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram trefoilShadow.oddUnderAltState).toOrientedPDCode
      (OrientedPDCode.unknot o) := by
  intro h
  have h' : OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode.mirror
      (OrientedPDCode.unknot o) :=
    reidemeisterEquiv_trefoilShadow_oddUnderAltState.symm.trans h
  have hm := h'.mirror
  rw [OrientedPDCode.mirror_mirror, OrientedPDCode.mirror_eq_self_of_zero_crossings] at hm
  exact OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_unknot o hm

/-- The two alternating trefoil diagrams on `trefoilShadow` are chiral opposites and are not
Reidemeister equivalent to each other. -/
theorem not_reidemeisterEquiv_trefoilShadow_even_odd :
    ¬ OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram trefoilShadow.evenUnderAltState).toOrientedPDCode
      (trefoilShadow.diagram trefoilShadow.oddUnderAltState).toOrientedPDCode := fun h ↦
  OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror
    (reidemeisterEquiv_trefoilShadow_evenUnderAltState.symm.trans
      (h.trans reidemeisterEquiv_trefoilShadow_oddUnderAltState))

private lemma positiveKink_edgePair_apply (t : Fin 4) :
    OrientedPDCode.positiveKink.edgePair.val t = PDCode.slotSmoothing true t := by
  have ht : t = PDCode.crossingSlotEquiv 1 (0, t) :=
    Fin.ext (by rw [PDCode.crossingSlotEquiv_apply_val]; simp)
  conv_lhs => rw [ht]
  rw [OrientedPDCode.toPDCode_positiveKink, PDCode.kink_edgePair_apply]
  exact Fin.ext (by rw [PDCode.crossingSlotEquiv_apply_val]; simp)

private lemma positiveKink_edgePair_two_ne_one :
    (1 : Fin 4) ≠ OrientedPDCode.positiveKink.edgePair.val 2 := by
  rw [positiveKink_edgePair_apply 2, PDCode.slotSmoothing_true]; decide

private def trefoilClaspRaw : OrientedPDCode 3 :=
  OrientedPDCode.positiveKink.insertClasp 2 1 false (by decide) positiveKink_edgePair_two_ne_one

private def trefoilClaspBase : OrientedPDCode 3 :=
  (((trefoilClaspRaw.rotateCrossing 0).rotateCrossing 0).rotateCrossing 0).rotateCrossing 2

private lemma oriented_rotateCrossing_overPair_self {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (D.rotateCrossing i).overPair i = !D.overPair i := by
  rw [show (D.rotateCrossing i).overPair i = (D.rotateCrossing i).toPDCode.overPair i from rfl,
    OrientedPDCode.toPDCode_rotateCrossing, PDCode.rotateCrossing_overPair_self]

private lemma oriented_rotateCrossing_overPair_of_ne {n : ℕ} (D : OrientedPDCode n)
    {i j : Fin n} (hij : j ≠ i) : (D.rotateCrossing i).overPair j = D.overPair j := by
  rw [show (D.rotateCrossing i).overPair j = (D.rotateCrossing i).toPDCode.overPair j from rfl,
    OrientedPDCode.toPDCode_rotateCrossing, PDCode.rotateCrossing_overPair_of_ne _ _ hij]

private lemma oriented_rotateCrossing_halfEdge_self {n : ℕ} (D : OrientedPDCode n) (i : Fin n)
    (s : Fin 4) : (D.rotateCrossing i).halfEdge (PDCode.crossingSlotEquiv n (i, s)) =
      D.halfEdge (PDCode.crossingSlotEquiv n (i, s + 1)) := by
  rw [show (D.rotateCrossing i).halfEdge (PDCode.crossingSlotEquiv n (i, s)) =
    (D.rotateCrossing i).toPDCode.halfEdge (PDCode.crossingSlotEquiv n (i, s)) from rfl,
    OrientedPDCode.toPDCode_rotateCrossing, PDCode.rotateCrossing_crossing_self]

private lemma oriented_rotateCrossing_halfEdge_of_ne {n : ℕ} (D : OrientedPDCode n)
    {i j : Fin n} (hij : j ≠ i) (s : Fin 4) :
    (D.rotateCrossing i).halfEdge (PDCode.crossingSlotEquiv n (j, s)) =
      D.halfEdge (PDCode.crossingSlotEquiv n (j, s)) := by
  rw [show (D.rotateCrossing i).halfEdge (PDCode.crossingSlotEquiv n (j, s)) =
    (D.rotateCrossing i).toPDCode.halfEdge (PDCode.crossingSlotEquiv n (j, s)) from rfl,
    OrientedPDCode.toPDCode_rotateCrossing, PDCode.rotateCrossing_crossing_of_ne _ _ hij]

private lemma reidemeisterEquiv_trefoilClaspBase_unknot :
    OrientedPDCode.ReidemeisterEquiv trefoilClaspBase (OrientedPDCode.unknot true) := by
  have hface : OrientedPDCode.positiveKink.toPDCode.face
      (OrientedPDCode.positiveKink.edgePair.val 2) =
      OrientedPDCode.positiveKink.toPDCode.face 1 := by
    have h2 : OrientedPDCode.positiveKink.edgePair.val 2 = 3 := by
      rw [positiveKink_edgePair_apply 2, PDCode.slotSmoothing_true]; decide
    rw [h2, OrientedPDCode.toPDCode_positiveKink, PDCode.face_eq_face_iff]
    refine ⟨1, ?_⟩
    have hrot : PDCode.kink.crossingRotation 3 = 0 := by
      have h3 : (3 : Fin 4) = PDCode.kink.halfEdge (PDCode.crossingSlotEquiv 1 (0, 3)) := by
        rw [PDCode.kink_halfEdge, Equiv.Perm.one_apply]
        exact Fin.ext (by rw [PDCode.crossingSlotEquiv_apply_val]; simp)
      rw [h3, PDCode.kink.crossingRotation_crossing 0 3, PDCode.kink_crossing]
      exact Fin.ext (by rw [PDCode.crossingSlotEquiv_apply_val]; simp)
    have h0 : PDCode.kink.edgePair.val 0 = 1 := by
      rw [← OrientedPDCode.toPDCode_positiveKink, positiveKink_edgePair_apply 0,
        PDCode.slotSmoothing_true]
      decide
    rw [zpow_one, PDCode.facePerm_apply, hrot, h0]
  have h1 := OrientedPDCode.reidemeisterEquiv_insertClasp OrientedPDCode.positiveKink 2 1 false
    (by decide) positiveKink_edgePair_two_ne_one (Or.inl hface)
  have h2 := OrientedPDCode.reidemeisterEquiv_rotateCrossing trefoilClaspRaw 0
  have h3 := OrientedPDCode.reidemeisterEquiv_rotateCrossing (trefoilClaspRaw.rotateCrossing 0) 0
  have h4 := OrientedPDCode.reidemeisterEquiv_rotateCrossing
    ((trefoilClaspRaw.rotateCrossing 0).rotateCrossing 0) 0
  have h5 := OrientedPDCode.reidemeisterEquiv_rotateCrossing
    (((trefoilClaspRaw.rotateCrossing 0).rotateCrossing 0).rotateCrossing 0) 2
  exact ((h1.trans (h2.trans (h3.trans (h4.trans h5)))).symm).trans
    OrientedPDCode.reidemeisterEquiv_positiveKink_unknot

private def trefoilClaspPhi : Fin 6 × Bool ≃ Fin 12 where
  toFun p := if p.2 then ![1, 7, 10, 2, 6, 11] p.1 else ![3, 5, 8, 0, 4, 9] p.1
  invFun h :=
    (![3, 0, 3, 0, 4, 1, 4, 1, 2, 5, 2, 5] h,
      ![false, true, true, false, false, false, true, true, false, false, true, true] h)
  left_inv := by intro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  right_inv := by intro h; fin_cases h <;> decide

private lemma he2_inl_inl (k : Fin 4) :
    PDCode.halfEdgeSuccEquiv 2 (.inl (PDCode.halfEdgeSuccEquiv 1 (.inl k))) =
      ⟨k.val, by omega⟩ :=
  Fin.ext (by rw [PDCode.halfEdgeSuccEquiv_apply_inl_val, PDCode.halfEdgeSuccEquiv_apply_inl_val])

private lemma he2_inl_inr (s : Fin 4) :
    PDCode.halfEdgeSuccEquiv 2 (.inl (PDCode.halfEdgeSuccEquiv 1 (.inr s))) =
      ⟨s.val + 4, by omega⟩ :=
  Fin.ext (by rw [PDCode.halfEdgeSuccEquiv_apply_inl_val, PDCode.halfEdgeSuccEquiv_apply_inr_val])

private lemma he2_inr (s : Fin 4) :
    PDCode.halfEdgeSuccEquiv 2 (.inr s) = ⟨s.val + 8, by omega⟩ :=
  Fin.ext (by rw [PDCode.halfEdgeSuccEquiv_apply_inr_val])

private lemma reidemeisterEquiv_trefoilShadow_011_unknot :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram ![0, 1, 1]).toOrientedPDCode (OrientedPDCode.unknot true) := by
  let D := trefoilShadow.diagram ![0, 1, 1]
  let G₃ := (BasedOrientedGaussCode.rotateBasepoint 3 ^ 3) D
  have hpow (r : Fin 6) : (finRotate 6 ^ 3) r = ⟨(r.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases r <;> decide
  have hG_visit : ∀ r : Fin 6, G₃.visit r = (![0, 1, 2, 0, 1, 2] : Fin 6 → Fin 3) r := by
    intro r; dsimp only [G₃]
    rw [BasedOrientedGaussCode.visit_rotateBasepoint_pow, hpow]
    simp only [D, diagram_visit, trefoilShadow_word_apply]; fin_cases r <;> decide
  have hG_over : ∀ r : Fin 6,
      G₃.over r = (![true, false, false, false, true, true] : Fin 6 → Bool) r := by
    intro r; dsimp only [G₃]
    rw [BasedOrientedGaussCode.over_rotateBasepoint_pow, hpow, trefoilShadow_diagram_over_eval]
    fin_cases r <;> decide
  have hG_sign : ∀ c : Fin 3, G₃.sign c = (![1, 1, -1] : Fin 3 → ℤˣ) c := by
    intro c; dsimp only [G₃]
    rw [BasedOrientedGaussCode.sign_rotateBasepoint_pow]
    simp only [D, diagram_sign, trefoilShadow_baseSign_apply]; fin_cases c <;> decide
  have hG_cvisit : ∀ (c : Fin 3) (slot : Fin 4),
      G₃.crossingVisit c slot =
        (![![0, 3, 0, 3], ![4, 1, 4, 1], ![5, 2, 5, 2]] : Fin 3 → Fin 4 → Fin 6) c slot := by
    intro c slot; apply G₃.visitDataEquiv.injective
    rw [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visitDataEquiv_apply,
      G₃.visit_crossingVisit, G₃.over_crossingVisit, hG_visit, hG_over]
    fin_cases c <;> fin_cases slot <;> decide
  have hG_cout : ∀ (c : Fin 3) (slot : Fin 4),
      G₃.crossingOutgoing c slot =
        (![![false, false, true, true], ![false, false, true, true],
          ![false, true, true, false]] : Fin 3 → Fin 4 → Bool) c slot := by
    intro c slot; rw [BasedOrientedGaussCode.crossingOutgoing_def, hG_sign c]
    fin_cases c <;> fin_cases slot <;> decide
  have hedge : ∀ i : Fin 6,
      trefoilClaspBase.edgePair.val (trefoilClaspPhi (i, true)) =
        trefoilClaspPhi (finRotate 6 i, false) := by
    have heq : trefoilClaspBase.edgePair = trefoilClaspRaw.edgePair := by simp [trefoilClaspBase]
    have hk1 : PDCode.kink.edgePair.val 1 = 0 := by
      rw [← OrientedPDCode.toPDCode_positiveKink, positiveKink_edgePair_apply 1,
        PDCode.slotSmoothing_true]; decide
    have hk2 : PDCode.kink.edgePair.val 2 = 3 := by
      rw [← OrientedPDCode.toPDCode_positiveKink, positiveKink_edgePair_apply 2,
        PDCode.slotSmoothing_true]; decide
    have hne : (1 : Fin 4) ≠ PDCode.kink.edgePair.val 2 := by rw [hk2]; decide
    rw [heq]; intro i; match i with
    | 0 => simpa [trefoilClaspPhi, trefoilClaspRaw, he2_inl_inl 1, he2_inl_inr 1] using
        PDCode.insertClasp_edgePair_inl_inl_right PDCode.kink 2 1 false (by decide) hne
    | 1 => simpa [trefoilClaspPhi, trefoilClaspRaw, he2_inl_inr 3, he2_inr 0] using
        PDCode.insertClasp_edgePair_inl_inr_three PDCode.kink 2 1 false (by decide) hne
    | 2 => simpa [trefoilClaspPhi, trefoilClaspRaw, hk1, he2_inr 2, he2_inl_inl 0] using
        PDCode.insertClasp_edgePair_inr_two PDCode.kink 2 1 false (by decide) hne
    | 3 => simpa [trefoilClaspPhi, trefoilClaspRaw, he2_inl_inl 2, he2_inl_inr 0] using
        PDCode.insertClasp_edgePair_inl_inl_self PDCode.kink 2 1 false (by decide) hne
    | 4 => simpa [trefoilClaspPhi, trefoilClaspRaw, he2_inl_inr 2, he2_inr 1] using
        PDCode.insertClasp_edgePair_inl_inr_two PDCode.kink 2 1 false (by decide) hne
    | 5 => simpa [trefoilClaspPhi, trefoilClaspRaw, hk2, he2_inr 3, he2_inl_inl 3] using
        PDCode.insertClasp_edgePair_inr_three PDCode.kink 2 1 false (by decide) hne
  have horient : ∀ (i : Fin 6) (b : Bool),
      trefoilClaspBase.orientation (trefoilClaspPhi (i, b)) = b := by
    have hor : trefoilClaspBase.orientation = trefoilClaspRaw.orientation := by
      simp [trefoilClaspBase]
    rw [hor]
    have h_inl_inl (k : Fin 4) : trefoilClaspRaw.orientation ⟨k.val, by omega⟩ =
        decide (k = 1 ∨ k = 2) := by
      rw [← he2_inl_inl k]
      exact (OrientedPDCode.orientation_insertClasp_inl_inl OrientedPDCode.positiveKink 2 1 false
        (by decide) positiveKink_edgePair_two_ne_one k).trans
        (OrientedPDCode.orientation_positiveKink k)
    have h_inl_inr (s : Fin 4) : trefoilClaspRaw.orientation ⟨s.val + 4, by omega⟩ =
        ![!OrientedPDCode.positiveKink.orientation 2, !OrientedPDCode.positiveKink.orientation 1,
          OrientedPDCode.positiveKink.orientation 2,
          OrientedPDCode.positiveKink.orientation 1] s := by
      rw [← he2_inl_inr s]
      exact OrientedPDCode.orientation_insertClasp_inl_inr OrientedPDCode.positiveKink 2 1 false
        (by decide) positiveKink_edgePair_two_ne_one s
    have h_inr (s : Fin 4) : trefoilClaspRaw.orientation ⟨s.val + 8, by omega⟩ =
        ![!OrientedPDCode.positiveKink.orientation 1, !OrientedPDCode.positiveKink.orientation 2,
          OrientedPDCode.positiveKink.orientation 1,
          OrientedPDCode.positiveKink.orientation 2] s := by
      rw [← he2_inr s]
      exact OrientedPDCode.orientation_insertClasp_inr OrientedPDCode.positiveKink 2 1 false
        (by decide) positiveKink_edgePair_two_ne_one s
    simp only [OrientedPDCode.orientation_positiveKink] at h_inl_inr h_inr
    intro i b; fin_cases i <;> cases b <;> first
      | exact (h_inl_inl 0).trans (by decide) | exact (h_inl_inl 1).trans (by decide)
      | exact (h_inl_inl 2).trans (by decide) | exact (h_inl_inl 3).trans (by decide)
      | exact (h_inl_inr 0).trans (by decide) | exact (h_inl_inr 1).trans (by decide)
      | exact (h_inl_inr 2).trans (by decide) | exact (h_inl_inr 3).trans (by decide)
      | exact (h_inr 0).trans (by decide) | exact (h_inr 1).trans (by decide)
      | exact (h_inr 2).trans (by decide) | exact (h_inr 3).trans (by decide)
  have hcross : ∀ (c : Fin 3) (slot : Fin 4),
      trefoilClaspBase.halfEdge (PDCode.crossingSlotEquiv 3 (c, slot)) =
        trefoilClaspPhi (G₃.crossingVisit c slot, G₃.crossingOutgoing c slot) := by
    have hc0 (slot : Fin 4) :
        trefoilClaspBase.halfEdge (PDCode.crossingSlotEquiv 3 (0, slot)) =
          ⟨(slot + 3 : Fin 4).val, by omega⟩ := by
      have h00 : (0 : Fin 3) = (0 : Fin 1).castSucc.castSucc := rfl
      have hslot : slot + 1 + 1 + 1 = slot + 3 := by fin_cases slot <;> decide
      rw [trefoilClaspBase, oriented_rotateCrossing_halfEdge_of_ne _ (by decide),
        oriented_rotateCrossing_halfEdge_self, oriented_rotateCrossing_halfEdge_self,
        oriented_rotateCrossing_halfEdge_self, hslot]
      change trefoilClaspRaw.toPDCode.halfEdge (PDCode.crossingSlotEquiv 3 (0, slot + 3)) = _
      rw [h00, PDCode.crossingSlotEquiv_succ_castSucc, PDCode.crossingSlotEquiv_succ_castSucc,
        trefoilClaspRaw, OrientedPDCode.toPDCode_insertClasp,
        PDCode.insertClasp_crossing_castSucc_castSucc]
      have hk : OrientedPDCode.positiveKink.toPDCode.crossing 0 (slot + 3) = slot + 3 := by
        rw [OrientedPDCode.toPDCode_positiveKink, PDCode.kink_crossing]
        exact Fin.ext (by rw [PDCode.crossingSlotEquiv_apply_val]; simp)
      rw [hk, he2_inl_inl]
    have hc1 (slot : Fin 4) :
        trefoilClaspBase.halfEdge (PDCode.crossingSlotEquiv 3 (1, slot)) =
          ⟨slot.val + 4, by omega⟩ := by
      have h11 : (1 : Fin 3) = (Fin.last 1).castSucc := rfl
      rw [trefoilClaspBase, oriented_rotateCrossing_halfEdge_of_ne _ (by decide),
        oriented_rotateCrossing_halfEdge_of_ne _ (by decide),
        oriented_rotateCrossing_halfEdge_of_ne _ (by decide),
        oriented_rotateCrossing_halfEdge_of_ne _ (by decide)]
      change trefoilClaspRaw.toPDCode.halfEdge (PDCode.crossingSlotEquiv 3 (1, slot)) = _
      rw [h11, PDCode.crossingSlotEquiv_succ_castSucc, PDCode.crossingSlotEquiv_succ_last,
        trefoilClaspRaw, OrientedPDCode.toPDCode_insertClasp,
        PDCode.insertClasp_crossing_castSucc_last, he2_inl_inr]
    have hc2 (slot : Fin 4) :
        trefoilClaspBase.halfEdge (PDCode.crossingSlotEquiv 3 (2, slot)) =
          ⟨(slot + 1 : Fin 4).val + 8, by omega⟩ := by
      have h22 : (2 : Fin 3) = Fin.last 2 := rfl
      rw [trefoilClaspBase, oriented_rotateCrossing_halfEdge_self,
        oriented_rotateCrossing_halfEdge_of_ne _ (by decide),
        oriented_rotateCrossing_halfEdge_of_ne _ (by decide),
        oriented_rotateCrossing_halfEdge_of_ne _ (by decide)]
      change trefoilClaspRaw.toPDCode.halfEdge (PDCode.crossingSlotEquiv 3 (2, slot + 1)) = _
      rw [h22, PDCode.crossingSlotEquiv_succ_last, trefoilClaspRaw,
        OrientedPDCode.toPDCode_insertClasp, PDCode.insertClasp_crossing_last, he2_inr]
    intro c slot; rw [hG_cvisit, hG_cout]
    match c with
    | 0 => rw [hc0 slot]; fin_cases slot <;> decide
    | 1 => rw [hc1 slot]; fin_cases slot <;> decide
    | 2 => rw [hc2 slot]; fin_cases slot <;> decide
  have hover : ∀ c : Fin 3, trefoilClaspBase.overPair c = false := by
    have hr0 : trefoilClaspRaw.overPair 0 = true := by
      have h00 : (0 : Fin 3) = (0 : Fin 1).castSucc.castSucc := rfl
      change trefoilClaspRaw.toPDCode.overPair 0 = true
      rw [h00, trefoilClaspRaw, OrientedPDCode.toPDCode_insertClasp,
        PDCode.insertClasp_overPair_castSucc_castSucc, OrientedPDCode.toPDCode_positiveKink,
        PDCode.kink_overPair]
    have hr1 : trefoilClaspRaw.overPair 1 = false := by
      have h11 : (1 : Fin 3) = (Fin.last 1).castSucc := rfl
      change trefoilClaspRaw.toPDCode.overPair 1 = false
      rw [h11, trefoilClaspRaw, OrientedPDCode.toPDCode_insertClasp,
        PDCode.insertClasp_overPair_castSucc_last]
    have hr2 : trefoilClaspRaw.overPair 2 = true := by
      have h22 : (2 : Fin 3) = Fin.last 2 := rfl
      change trefoilClaspRaw.toPDCode.overPair 2 = true
      rw [h22, trefoilClaspRaw, OrientedPDCode.toPDCode_insertClasp,
        PDCode.insertClasp_overPair_last]; rfl
    intro c; dsimp only [trefoilClaspBase]
    match c with
    | 0 => rw [oriented_rotateCrossing_overPair_of_ne _ (by decide),
        oriented_rotateCrossing_overPair_self, oriented_rotateCrossing_overPair_self,
        oriented_rotateCrossing_overPair_self, hr0]; rfl
    | 1 => rw [oriented_rotateCrossing_overPair_of_ne _ (by decide),
        oriented_rotateCrossing_overPair_of_ne _ (by decide),
        oriented_rotateCrossing_overPair_of_ne _ (by decide),
        oriented_rotateCrossing_overPair_of_ne _ (by decide), hr1]
    | 2 => rw [oriented_rotateCrossing_overPair_self,
        oriented_rotateCrossing_overPair_of_ne _ (by decide),
        oriented_rotateCrossing_overPair_of_ne _ (by decide),
        oriented_rotateCrossing_overPair_of_ne _ (by decide), hr2]; rfl
  have hcount : trefoilClaspBase.crossinglessComponentCount = 0 := by
    simp [trefoilClaspBase, trefoilClaspRaw]
  have hrel_eq :
      G₃.toOrientedPDCode.relabel ((visitHalfEdgeEquiv 3).symm.trans trefoilClaspPhi)
        (Equiv.refl (Fin 3)) = trefoilClaspBase :=
    BasedOrientedGaussCode.relabel_toOrientedPDCode_eq (by decide) G₃ trefoilClaspBase
      trefoilClaspPhi hedge horient hcross hover hcount
  have h1 : OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode G₃.toOrientedPDCode :=
    BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_forgetBasepoint_eq
      (BasedOrientedGaussCode.forgetBasepoint_rotateBasepoint_pow D 3).symm
  have h2 : OrientedPDCode.ReidemeisterEquiv G₃.toOrientedPDCode trefoilClaspBase := by
    rw [← hrel_eq]; exact OrientedPDCode.reidemeisterEquiv_relabel _ _ _
  exact h1.trans (h2.trans reidemeisterEquiv_trefoilClaspBase_unknot)

private lemma reidemeisterEquiv_trefoilShadow_rot_011 (α : Fin 3 → ZMod 2) (k : ℕ)
    (σ : Equiv.Perm (Fin 3))
    (hrot : ((BasedOrientedGaussCode.rotateBasepoint 3 ^ k)
      (trefoilShadow.diagram α)).relabel σ = trefoilShadow.diagram ![0, 1, 1]) :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram α).toOrientedPDCode (OrientedPDCode.unknot true) := by
  have h1 := BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_forgetBasepoint_eq
    (BasedOrientedGaussCode.forgetBasepoint_rotateBasepoint_pow (trefoilShadow.diagram α) k).symm
  have h2 := (BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_relabel
    ((BasedOrientedGaussCode.rotateBasepoint 3 ^ k) (trefoilShadow.diagram α)) σ).symm
  rw [hrot] at h2; exact h1.trans (h2.trans reidemeisterEquiv_trefoilShadow_011_unknot)

private lemma reidemeisterEquiv_trefoilShadow_110_unknot :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram ![1, 1, 0]).toOrientedPDCode (OrientedPDCode.unknot true) := by
  refine reidemeisterEquiv_trefoilShadow_rot_011 ![1, 1, 0] 4 (finRotate 3).symm ?_
  have hpow (r : Fin 6) : (finRotate 6 ^ 4) r = ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases r <;> decide
  apply BasedOrientedGaussCode.ext
  · funext r
    rw [BasedOrientedGaussCode.visit_relabel, BasedOrientedGaussCode.visit_rotateBasepoint_pow,
      hpow]
    simp only [diagram_visit, trefoilShadow_word_apply]; fin_cases r <;> decide
  · funext r
    rw [BasedOrientedGaussCode.over_relabel, BasedOrientedGaussCode.over_rotateBasepoint_pow,
      hpow, trefoilShadow_diagram_over_eval, trefoilShadow_diagram_over_eval]
    fin_cases r <;> decide
  · funext c
    rw [BasedOrientedGaussCode.sign_relabel, BasedOrientedGaussCode.sign_rotateBasepoint_pow,
      Equiv.symm_symm]
    simp only [diagram_sign, trefoilShadow_baseSign_apply]; fin_cases c <;> decide

private lemma reidemeisterEquiv_trefoilShadow_000_unknot :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram ![0, 0, 0]).toOrientedPDCode (OrientedPDCode.unknot true) := by
  refine reidemeisterEquiv_trefoilShadow_rot_011 ![0, 0, 0] 2 (finRotate 3) ?_
  have hpow (r : Fin 6) : (finRotate 6 ^ 2) r = ⟨(r.val + 2) % 6, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases r <;> decide
  apply BasedOrientedGaussCode.ext
  · funext r
    rw [BasedOrientedGaussCode.visit_relabel, BasedOrientedGaussCode.visit_rotateBasepoint_pow,
      hpow]
    simp only [diagram_visit, trefoilShadow_word_apply]; fin_cases r <;> decide
  · funext r
    rw [BasedOrientedGaussCode.over_relabel, BasedOrientedGaussCode.over_rotateBasepoint_pow,
      hpow, trefoilShadow_diagram_over_eval, trefoilShadow_diagram_over_eval]
    fin_cases r <;> decide
  · funext c
    rw [BasedOrientedGaussCode.sign_relabel, BasedOrientedGaussCode.sign_rotateBasepoint_pow]
    simp only [diagram_sign, trefoilShadow_baseSign_apply]; fin_cases c <;> decide

private lemma reidemeisterEquiv_add_allOnesState_unknot {α : Fin 3 → ZMod 2}
    (h : OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram α).toOrientedPDCode (OrientedPDCode.unknot true)) :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram (α + allOnesState 3)).toOrientedPDCode
      (OrientedPDCode.unknot true) := by
  rw [diagram_add_allOnesState]
  have hsw := BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_switchAll
    (trefoilShadow.diagram α)
  have hm := h.mirror
  rw [OrientedPDCode.mirror_eq_self_of_zero_crossings] at hm
  exact hsw.trans hm

/-- All six non-alternating states on `trefoilShadow` represent the unknot. -/
theorem reidemeisterEquiv_trefoilShadow_nonAlt_unknot {α : Fin 3 → ZMod 2}
    (hnot : ¬ trefoilShadow.IsAlternatingState α) :
    OrientedPDCode.ReidemeisterEquiv
      (trefoilShadow.diagram α).toOrientedPDCode (OrientedPDCode.unknot true) := by
  have hne : α ≠ ![0, 1, 0] ∧ α ≠ ![1, 0, 1] := by
    rw [← trefoilShadow_evenUnderAltState, ← trefoilShadow_oddUnderAltState]
    exact ⟨fun h ↦ hnot (h ▸ trefoilShadow.isAlternatingState_evenUnderAltState),
      fun h ↦ hnot (h ▸ trefoilShadow.isAlternatingState_oddUnderAltState)⟩
  have hα : α = ![α 0, α 1, α 2] := by funext i; fin_cases i <;> rfl
  rcases zmod2_eq_zero_or_one''' (α 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one''' (α 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one''' (α 2) with h2 | h2
  · rw [show α = ![0, 0, 0] by rw [hα, h0, h1, h2]]
    exact reidemeisterEquiv_trefoilShadow_000_unknot
  · rw [show α = ![1, 1, 0] + allOnesState 3 by
      rw [hα, h0, h1, h2]; funext i; fin_cases i <;> decide]
    exact reidemeisterEquiv_add_allOnesState_unknot reidemeisterEquiv_trefoilShadow_110_unknot
  · exact absurd (by rw [hα, h0, h1, h2]) hne.1
  · rw [show α = ![0, 1, 1] by rw [hα, h0, h1, h2]]
    exact reidemeisterEquiv_trefoilShadow_011_unknot
  · rw [show α = ![0, 1, 1] + allOnesState 3 by
      rw [hα, h0, h1, h2]; funext i; fin_cases i <;> decide]
    exact reidemeisterEquiv_add_allOnesState_unknot reidemeisterEquiv_trefoilShadow_011_unknot
  · exact absurd (by rw [hα, h0, h1, h2]) hne.2
  · rw [show α = ![1, 1, 0] by rw [hα, h0, h1, h2]]
    exact reidemeisterEquiv_trefoilShadow_110_unknot
  · rw [show α = ![0, 0, 0] + allOnesState 3 by
      rw [hα, h0, h1, h2]; funext i; fin_cases i <;> decide]
    exact reidemeisterEquiv_add_allOnesState_unknot reidemeisterEquiv_trefoilShadow_000_unknot

end TrefoilKnotTypes

/-! ### Part 5: Remark 3.6 — Source Absence and SCC Decomposition of `trefoilShadow` -/

section TrefoilSCCStructure

/-- The alternating state `trefoilShadow.evenUnderAltState` contains a forbidden five-occurrence
block $\mathrm{O}_1\,\mathrm{U}_2\,\mathrm{O}_0\,\mathrm{U}_1\,\mathrm{O}_2$. -/
theorem hasForbiddenFiveBlock_trefoilShadow_even :
    trefoilShadow.HasForbiddenFiveBlock trefoilShadow.evenUnderAltState := by
  rw [hasForbiddenFiveBlock_def]
  refine ⟨1, 1, 2, 0, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [markedWord_eq_O_iff, markedWord_eq_U_iff, mem_selectedSet_evenUnderAltState,
      trefoilShadow_word_apply] <;> decide

/-- The alternating state `trefoilShadow.oddUnderAltState` contains a forbidden five-occurrence
block $\mathrm{O}_0\,\mathrm{U}_1\,\mathrm{O}_2\,\mathrm{U}_0\,\mathrm{O}_1$. -/
theorem hasForbiddenFiveBlock_trefoilShadow_odd :
    trefoilShadow.HasForbiddenFiveBlock trefoilShadow.oddUnderAltState := by
  rw [hasForbiddenFiveBlock_def]
  refine ⟨0, 0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [markedWord_eq_O_iff, markedWord_eq_U_iff, mem_selectedSet_oddUnderAltState,
      trefoilShadow_word_apply] <;> decide

/-- `trefoilShadow.arcStateDigraph` has no source states. -/
theorem sourceFinset_trefoilShadow_eq_empty : trefoilShadow.sourceFinset = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  have hsrc := (trefoilShadow.isSource_arcStateDigraph_iff isR1Reduced_trefoilShadow α).mp
    (trefoilShadow.mem_sourceFinset_iff.mp hα)
  rcases (trefoilShadow.isAlternatingState_iff_eq_even_or_odd (by decide) α).mp hsrc.1 with
    rfl | rfl
  · exact hsrc.2 hasForbiddenFiveBlock_trefoilShadow_even
  · exact hsrc.2 hasForbiddenFiveBlock_trefoilShadow_odd

private lemma adj_of_ne_of_stateParity_eq_three {G : KnotShadow 3} {α β : Fin 3 → ZMod 2}
    (hne : α ≠ β) (hpar : stateParity α = stateParity β) : G.arcStateDigraph.Adj α β := by
  let D : Finset (Fin 3) := Finset.univ.filter fun i ↦ α i ≠ β i
  have hD_pos : 0 < D.card := Finset.card_pos.mpr (by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hne (funext fun i ↦ by
      have hni : i ∉ D := hempty ▸ Finset.notMem_empty i
      simpa [D] using hni))
  have hD_le : D.card ≤ 3 := (Finset.card_le_univ D).trans_eq (Fintype.card_fin 3)
  have hsum : ∑ i : Fin 3, (α i + β i) = 0 := by
    rw [Finset.sum_add_distrib, ← stateParity_def, ← stateParity_def, hpar]
    rcases zmod2_eq_zero_or_one''' (stateParity β) with h | h <;> rw [h] <;> decide
  have hcard_mod : (D.card : ZMod 2) = 0 := by
    rw [Finset.card_filter, Nat.cast_sum, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one''' (α i) with ha | ha <;>
      rcases zmod2_eq_zero_or_one''' (β i) with hb | hb <;> simp [ha, hb, zmod2_one_add_one']
  have hD_even : Even D.card := by
    have hv := congrArg ZMod.val hcard_mod
    rw [ZMod.val_natCast, ZMod.val_zero] at hv; exact Nat.even_iff.mpr hv
  have hD_two : D.card = 2 := by rcases Nat.even_iff.mp hD_even with hm; omega
  obtain ⟨i, j, hij, hDij⟩ := Finset.card_eq_two.mp hD_two
  have add1_eq {a b : ZMod 2} (hab : a ≠ b) : a + 1 = b := by
    rcases zmod2_eq_zero_or_one''' a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one''' b with rfl | rfl <;> first | contradiction | decide
  have hβ_eq : β = arcChangeState α i j := by
    funext k; rw [arcChangeState_apply]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, hij, add_zero]
      exact (add1_eq (Finset.mem_filter.mp (show k ∈ D by rw [hDij]; simp)).2).symm
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte, add_zero]
        exact (add1_eq (Finset.mem_filter.mp (show k ∈ D by rw [hDij]; simp)).2).symm
      · have hnot : k ∉ D := by rw [hDij]; simp [hki, hkj]
        simp [hki, hkj, show α k = β k by simpa [D] using hnot]
  let S := G.selectedSet α
  let u := G.underOcc α i
  let v := G.underOcc α j
  have huS : u ∈ S := G.underOcc_mem_selectedSet α i
  have hvS : v ∈ S := G.underOcc_mem_selectedSet α j
  have huv : u ≠ v := (G.underOcc_injective α).ne hij
  have hrem_card : (S \ {u, v}).card = 1 := by
    have hsub : ({u, v} : Finset (Fin 6)) ⊆ S := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, G.card_selectedSet α, Finset.card_pair huv]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hS_sub : ∀ z ∈ S, z = u ∨ z = v ∨ z = w := fun z hz ↦ by
    by_cases hzu : z = u; · exact .inl hzu
    · by_cases hzv : z = v; · exact .inr (.inl hzv)
      · have hmem : z ∈ S \ {u, v} := Finset.mem_sdiff.mpr ⟨hz, by simp [hzu, hzv]⟩
        rw [hw_eq, Finset.mem_singleton] at hmem; exact .inr (.inr hmem)
  have harc_or : IsCyclicArc S u v ∨ IsCyclicArc S v u := by
    by_cases hwI : w ∈ openCyclicInterval u v
    · right
      have hwI' : w ∉ openCyclicInterval v u := fun h ↦
        Finset.disjoint_left.mp (disjoint_openCyclicInterval_symm huv) hwI h
      refine ⟨hvS, huS, Finset.disjoint_left.mpr fun z hzS hzI ↦ ?_⟩
      rcases hS_sub z hzS with rfl | rfl | rfl <;> first
        | exact right_notMem_openCyclicInterval v u hzI
        | exact left_notMem_openCyclicInterval v u hzI | exact hwI' hzI
    · left
      refine ⟨huS, hvS, Finset.disjoint_left.mpr fun z hzS hzI ↦ ?_⟩
      rcases hS_sub z hzS with rfl | rfl | rfl <;> first
        | exact left_notMem_openCyclicInterval u v hzI
        | exact right_notMem_openCyclicInterval u v hzI | exact hwI hzI
  rw [G.arcStateDigraph_adj]
  rcases harc_or with harc | harc
  · refine ⟨u, v, huv, harc, ?_⟩; rw [G.word_underOcc, G.word_underOcc, hβ_eq]
  · refine ⟨v, u, huv.symm, harc, ?_⟩
    rw [G.word_underOcc, G.word_underOcc, arcChangeState_comm, hβ_eq]

/-- Each parity class $V_\varepsilon$ of `trefoilShadow.arcStateDigraph` induces a strongly
connected subdigraph. -/
theorem isStronglyConnected_induce_parityStates_trefoilShadow (ε : ZMod 2) :
    (trefoilShadow.arcStateDigraph.induce (parityStates 3 ε)).IsStronglyConnected := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact .refl
  · have hu : stateParity u.1 = ε := mem_parityStates_iff.mp u.2
    have hv : stateParity v.1 = ε := mem_parityStates_iff.mp v.2
    exact .single (Digraph.induce_adj.mpr (adj_of_ne_of_stateParity_eq_three
      (fun h ↦ huv (Subtype.ext h)) (hu.trans hv.symm)))

private lemma carrier_toSCC_trefoilShadow (α : Fin 3 → ZMod 2) :
    (trefoilShadow.arcStateDigraph.toSCC α).carrier = parityStates 3 (stateParity α) := by
  have hstrong : ∀ u ∈ parityStates 3 (stateParity α), ∀ w ∈ parityStates 3 (stateParity α),
      Relation.ReflTransGen trefoilShadow.arcStateDigraph.Adj u w := fun u hu w hw ↦ by
    by_cases huw : u = w
    · subst huw; exact .refl
    · exact .single (adj_of_ne_of_stateParity_eq_three huw
        ((mem_parityStates_iff.mp hu).trans (mem_parityStates_iff.mp hw).symm))
  have hclosed : ∀ u ∈ parityStates 3 (stateParity α), ∀ w,
      trefoilShadow.arcStateDigraph.Adj u w → w ∈ parityStates 3 (stateParity α) := by
    intro u hu w huw; rw [mem_parityStates_iff, ← stateParity_eq_of_adj huw]
    exact mem_parityStates_iff.mp hu
  exact (Digraph.isSink_of_closed_adj hstrong hclosed (mem_parityStates_iff.mpr rfl)).1

/-- `trefoilShadow.arcStateDigraph` has exactly `2` strongly connected components. -/
theorem card_scc_trefoilShadow :
    Fintype.card trefoilShadow.arcStateDigraph.SCC = 2 := by
  have hpar_mem (α x : Fin 3 → ZMod 2)
      (hx : x ∈ (trefoilShadow.arcStateDigraph.toSCC α).carrier) :
      stateParity x = stateParity α := by
    rw [carrier_toSCC_trefoilShadow, mem_parityStates_iff] at hx
    exact hx
  let e : trefoilShadow.arcStateDigraph.SCC ≃ ZMod 2 :=
    { toFun := fun C ↦ stateParity C.carrier_nonempty.some
      invFun := fun ε ↦ trefoilShadow.arcStateDigraph.toSCC (Pi.single 0 ε)
      left_inv := fun C ↦ by
        obtain ⟨α, rfl⟩ := trefoilShadow.arcStateDigraph.toSCC_surjective C
        have hmem := hpar_mem α _
          (trefoilShadow.arcStateDigraph.toSCC α).carrier_nonempty.some_mem
        apply Digraph.SCC.carrier_injective
        dsimp only
        rw [hmem, carrier_toSCC_trefoilShadow, carrier_toSCC_trefoilShadow, stateParity_single]
      right_inv := fun ε ↦ by
        have hmem := hpar_mem _ _
          (trefoilShadow.arcStateDigraph.toSCC (Pi.single 0 ε)).carrier_nonempty.some_mem
        simpa [stateParity_single] using hmem }
  rw [Fintype.card_congr e, ZMod.card]

/-- Every strongly connected component of `trefoilShadow.arcStateDigraph` has size `4`. -/
theorem card_finset_scc_trefoilShadow (C : trefoilShadow.arcStateDigraph.SCC) :
    C.finset.card = 4 := by
  obtain ⟨α, rfl⟩ := trefoilShadow.arcStateDigraph.toSCC_surjective C
  have hfin : (trefoilShadow.arcStateDigraph.toSCC α).finset = parityFinset 3 (stateParity α) := by
    rw [← Finset.coe_inj, Digraph.SCC.coe_finset, carrier_toSCC_trefoilShadow, coe_parityFinset]
  rw [hfin, card_parityFinset (by decide) (stateParity α)]
  decide

end TrefoilSCCStructure

end KnotShadow
end Papers.arxiv_2608_07319
