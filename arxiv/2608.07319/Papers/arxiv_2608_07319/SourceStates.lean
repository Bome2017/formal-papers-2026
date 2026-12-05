module

public import Papers.arxiv_2608_07319.StateParityAndPredecessors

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
# Source States, Forbidden Five-Occurrence Blocks, and Source Diagrams

This module formalizes the local word characterization of source states and source diagrams from
Subsection 3.2 and the source classification theorem of Bo Chen, Jinbo Geng, and Zerui Wu,
*Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`):

1. **Every source state is alternating**: if a binary state
   $\alpha$ has indegree $0$ in $A_G$, then $\alpha$ is alternating
   (`KnotShadow.isAlternatingState_of_isSource`,
   `KnotShadow.isAlternatingState_of_inDegree_eq_zero`), together with the lower bound $3 \le s$
   for nonempty R1-reduced classical knot shadows (`KnotShadow.IsR1Reduced.three_le_of_pos`).
2. **Alternating predecessor pattern**: for an alternating state $\alpha$ on an R1-reduced
shadow $G$,
   $\deg^-(\alpha) > 0$ if and only if the marked occurrence word $W_\alpha$ contains a cyclic
   five-occurrence block $\mathrm{O}_i\,\mathrm{U}_j\,\mathrm{O}_k\,\mathrm{U}_i\,\mathrm{O}_j$ with
   $i, j, k$ pairwise distinct (`KnotShadow.HasForbiddenFiveBlock`,
   `KnotShadow.inDegree_pos_iff_hasForbiddenFiveBlock`), and every incoming arrow into $\alpha$ is
   reversible (`KnotShadow.adj_symm_of_isAlternatingState`).
3. **Classification of source states and source diagrams**:
   characterization of source states (`KnotShadow.isSource_arcStateDigraph_iff`,
   `KnotShadow.inDegree_eq_zero_iff`) and source diagrams (`KnotShadow.IsSourceDiagram`,
   `KnotShadow.DiagramHasForbiddenFiveBlock`, `KnotShadow.isSourceDiagram_iff`), together with
   the sharp upper bound of at most $2$ sources (`KnotShadow.card_sourceFinset_le_two`,
   `KnotShadow.card_sourceDiagrams_le_two`).

## Main declarations

* `Papers.arxiv_2608_07319.KnotShadow.isAlternatingState_of_isSource`,
  `Papers.arxiv_2608_07319.KnotShadow.isAlternatingState_of_inDegree_eq_zero`,
  `Papers.arxiv_2608_07319.KnotShadow.IsR1Reduced.three_le_of_pos`.
* `Papers.arxiv_2608_07319.KnotShadow.HasForbiddenFiveBlock`,
  `Papers.arxiv_2608_07319.KnotShadow.hasForbiddenFiveBlock_iff_exists_pos`,
  `Papers.arxiv_2608_07319.KnotShadow.hasForbiddenFiveBlock_iff_diagram`,
  `Papers.arxiv_2608_07319.KnotShadow.instDecidablePredHasForbiddenFiveBlock`,
  `Papers.arxiv_2608_07319.KnotShadow.inDegree_pos_iff_hasForbiddenFiveBlock`,
  `Papers.arxiv_2608_07319.KnotShadow.adj_symm_of_isAlternatingState`.
* `Papers.arxiv_2608_07319.KnotShadow.isSource_arcStateDigraph_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.inDegree_eq_zero_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceFinset_subset_alternatingStates`,
  `Papers.arxiv_2608_07319.KnotShadow.card_sourceFinset_le_two`,
  `Papers.arxiv_2608_07319.KnotShadow.IsSourceDiagram`,
  `Papers.arxiv_2608_07319.KnotShadow.DiagramHasForbiddenFiveBlock`,
  `Papers.arxiv_2608_07319.KnotShadow.isSourceDiagram_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.card_sourceDiagrams_eq_card_sourceFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.card_sourceDiagrams_le_two`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 159–171 and 533–588):
  * `\label{lem:source-alternating}` (lines 537–547):
    `KnotShadow.isAlternatingState_of_isSource`,
    `KnotShadow.isAlternatingState_of_inDegree_eq_zero`.
  * `\label{lem:alternating-pattern}`, `\label{eq:five-occurrence}` (lines 552–582):
    `KnotShadow.HasForbiddenFiveBlock`, `KnotShadow.hasForbiddenFiveBlock_iff_exists_pos`,
    `KnotShadow.hasForbiddenFiveBlock_iff_diagram`,
    `KnotShadow.instDecidablePredHasForbiddenFiveBlock`,
    `KnotShadow.inDegree_pos_iff_hasForbiddenFiveBlock`,
    `KnotShadow.adj_symm_of_isAlternatingState`.
  * `\label{thm:intro-source}` (lines 159–171 and 584–588):
    `KnotShadow.isSource_arcStateDigraph_iff`, `KnotShadow.inDegree_eq_zero_iff`,
    `KnotShadow.sourceFinset_subset_alternatingStates`, `KnotShadow.card_sourceFinset_le_two`,
    `KnotShadow.IsSourceDiagram`, `KnotShadow.DiagramHasForbiddenFiveBlock`,
    `KnotShadow.isSourceDiagram_iff`, `KnotShadow.card_sourceDiagrams_eq_card_sourceFinset`,
    `KnotShadow.card_sourceDiagrams_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

namespace KnotShadow
section SourceStatesAndDiagrams
variable {s : ℕ}

private lemma cyclicForwardDist_finRotate_right {m : ℕ} (u x : Fin m)
    (h : cyclicForwardDist u x + 1 < m) :
    cyclicForwardDist u (finRotate m x) = cyclicForwardDist u x + 1 := by
  rw [cyclicForwardDist_eq_ite u x] at h ⊢; rw [cyclicForwardDist_eq_ite u (finRotate m x)]
  have hu := u.isLt; have hx := x.isLt; have hrot := Fin.coe_finRotate_eq_ite x
  simp only [Fin.le_def, hrot] at h ⊢; split_ifs at h ⊢ <;> omega
private lemma cyclicForwardDist_iterate_finRotate {m : ℕ} (u : Fin m) {k : ℕ} (hk : k < m) :
    cyclicForwardDist u ((finRotate m)^[k] u) = k := by
  induction k with
  | zero => exact cyclicForwardDist_self u
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hn : cyclicForwardDist u ((finRotate m)^[n] u) = n := ih (Nat.lt_of_succ_lt hk)
    rw [cyclicForwardDist_finRotate_right u _ (by omega), hn]
private lemma iterate_finRotate_cyclicForwardDist {m : ℕ} (u v : Fin m) :
    (finRotate m)^[cyclicForwardDist u v] u = v :=
  cyclicForwardDist_injective u (cyclicForwardDist_iterate_finRotate u (cyclicForwardDist_lt u v))
private lemma finRotate_ne_self_of_two_le {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    finRotate m r ≠ r := by
  intro h; have hr := r.isLt; have hval := congrArg Fin.val h
  rw [Fin.coe_finRotate_eq_ite] at hval; split_ifs at hval <;> omega

/-- **Every source is alternating**: if `α` has no incoming arrows in `G.arcStateDigraph`, then
`α` is an alternating state on `G`. -/
theorem isAlternatingState_of_isSource (G : KnotShadow s) {α : Fin s → ZMod 2}
    (h : G.arcStateDigraph.IsSource α) : G.IsAlternatingState α := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [G.isAlternatingState_iff_selectedSet]; exact fun r ↦ Fin.elim0 r
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [G.isAlternatingState_iff_selectedSet]; intro r
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (G.card_selectedSet α)
    rw [hu, Finset.mem_singleton, Finset.mem_singleton]
    exact (show ∀ x y : Fin 2, finRotate 2 x = y ↔ x ≠ y by decide) r u
  · have hs2 : 2 ≤ s := by omega
    let S := G.selectedSet α; let ρ := finRotate (2 * s)
    by_contra hnot
    have hex : ∃ r : Fin (2 * s), r ∉ S ∧ ρ r ∉ S := by
      by_contra hall; push Not at hall
      have hsub : Sᶜ.map ρ.toEmbedding ⊆ S := fun y hy ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy; exact hall r (Finset.mem_compl.mp hr)
      have hcard_eq : (Sᶜ.map ρ.toEmbedding).card = S.card := by
        rw [Finset.card_map, G.card_compl_selectedSet α, G.card_selectedSet α]
      have heq : Sᶜ.map ρ.toEmbedding = S := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      apply hnot; rw [G.isAlternatingState_iff_selectedSet]; intro r
      change ρ r ∈ S ↔ r ∉ S
      refine ⟨fun hρ ↦ ?_, fun hr ↦ heq ▸ Finset.mem_map_of_mem _ (Finset.mem_compl.mpr hr)⟩
      rw [← heq] at hρ; obtain ⟨x, hx, hρx⟩ := Finset.mem_map.mp hρ
      exact ρ.injective hρx ▸ Finset.mem_compl.mp hx
    obtain ⟨r, hr₁, hr₂⟩ := hex
    let i := G.word r; let j := G.word (ρ r)
    have hri : r = G.overOcc α i :=
      ((G.word_eq_iff_eq_underOcc_or_overOcc α r i).mp rfl).resolve_left
        fun hu ↦ hr₁ (hu ▸ G.underOcc_mem_selectedSet α i)
    have hrj : ρ r = G.overOcc α j :=
      ((G.word_eq_iff_eq_underOcc_or_overOcc α (ρ r) j).mp rfl).resolve_left
        fun hu ↦ hr₂ (hu ▸ G.underOcc_mem_selectedSet α j)
    have hij : i ≠ j := fun heq ↦
      finRotate_ne_self_of_two_le (by omega) r
        (hrj.trans ((congrArg (G.overOcc α) heq.symm).trans hri.symm))
    have harc0 : IsCyclicArc (G.selectedSet (arcChangeState α i j)) r (ρ r) :=
      (isCyclicArc_finRotate_iff _ r).mpr
        ⟨hri ▸ G.overOcc_mem_selectedSet_arcChangeState_left α hij,
          hrj ▸ G.overOcc_mem_selectedSet_arcChangeState_right α hij⟩
    rw [hrj, hri] at harc0
    exact h.not_adj _ ((G.adj_arcChangeState_iff α hij).mpr (Or.inl harc0))

/-- Indegree-zero form of `isAlternatingState_of_isSource`: every state of indegree `0` in
`G.arcStateDigraph` is alternating. -/
theorem isAlternatingState_of_inDegree_eq_zero (G : KnotShadow s) {α : Fin s → ZMod 2}
    (h : G.arcStateDigraph.inDegree α = 0) : G.IsAlternatingState α :=
  G.isAlternatingState_of_isSource (G.inDegree_arcStateDigraph_eq_zero_iff.mp h)

/-- Every R1-reduced classical knot shadow with `0 < s` crossings has at least `3` crossings
(for `s = 1` or `s = 2`, Gauss parity forces an R1 curl). -/
theorem IsR1Reduced.three_le_of_pos {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 0 < s) :
    3 ≤ s := by
  by_contra hlt
  rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
  · exact hR1.word_ne_finRotate 0 (Subsingleton.elim _ _)
  · let r₀ : Fin 4 := 0
    have hfin4 : ∀ p : Fin 4, p.val % 2 ≠ r₀.val % 2 →
        p = finRotate 4 r₀ ∨ p = (finRotate 4).symm r₀ := by decide
    rcases hfin4 (G.partner.val r₀) (G.val_mod_two_partner_ne r₀) with hp | hp
    · have hw := G.word_partner r₀; rw [hp] at hw; exact hR1.word_ne_finRotate r₀ hw.symm
    · have hw := G.word_partner r₀; rw [hp] at hw; exact hR1.word_finRotate_symm_ne r₀ hw

/-- Predicate asserting that the marked occurrence word $W_\alpha$ on $G$ contains a cyclic
five-occurrence block $\mathrm{O}_i\,\mathrm{U}_j\,\mathrm{O}_k\,\mathrm{U}_i\,\mathrm{O}_j$ with
$i, j, k$ pairwise distinct. -/
def HasForbiddenFiveBlock (G : KnotShadow s) (α : Fin s → ZMod 2) : Prop :=
  ∃ (r : Fin (2 * s)) (i j k : Fin s),
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    G.markedWord α r = (.O, i) ∧
    G.markedWord α (finRotate (2 * s) r) = (.U, j) ∧
    G.markedWord α ((finRotate (2 * s))^[2] r) = (.O, k) ∧
    G.markedWord α ((finRotate (2 * s))^[3] r) = (.U, i) ∧
    G.markedWord α ((finRotate (2 * s))^[4] r) = (.O, j)

theorem hasForbiddenFiveBlock_def (G : KnotShadow s) (α : Fin s → ZMod 2) :
    G.HasForbiddenFiveBlock α =
      ∃ (r : Fin (2 * s)) (i j k : Fin s), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        G.markedWord α r = (.O, i) ∧ G.markedWord α (finRotate (2 * s) r) = (.U, j) ∧
        G.markedWord α ((finRotate (2 * s))^[2] r) = (.O, k) ∧
        G.markedWord α ((finRotate (2 * s))^[3] r) = (.U, i) ∧
        G.markedWord α ((finRotate (2 * s))^[4] r) = (.O, j) := by rfl

/-- Single-quantifier characterization of `G.HasForbiddenFiveBlock α` over the starting position
`r : Fin (2 * s)`. -/
theorem hasForbiddenFiveBlock_iff_exists_pos (G : KnotShadow s) (α : Fin s → ZMod 2) :
    G.HasForbiddenFiveBlock α ↔
      ∃ r : Fin (2 * s),
        G.word r ≠ G.word (finRotate (2 * s) r) ∧
        G.word r ≠ G.word ((finRotate (2 * s))^[2] r) ∧
        G.word (finRotate (2 * s) r) ≠ G.word ((finRotate (2 * s))^[2] r) ∧
        G.word ((finRotate (2 * s))^[3] r) = G.word r ∧
        G.word ((finRotate (2 * s))^[4] r) = G.word (finRotate (2 * s) r) ∧
        (G.markedWord α r).1 = .O ∧ (G.markedWord α (finRotate (2 * s) r)).1 = .U ∧
        (G.markedWord α ((finRotate (2 * s))^[2] r)).1 = .O ∧
        (G.markedWord α ((finRotate (2 * s))^[3] r)).1 = .U ∧
        (G.markedWord α ((finRotate (2 * s))^[4] r)).1 = .O := by
  rw [hasForbiddenFiveBlock_def]
  constructor
  · rintro ⟨r, i, j, k, hij, hik, hjk, h0, h1, h2, h3, h4⟩
    have hw (x : Fin (2 * s)) (m : CrossingMark) (c : Fin s)
        (hx : G.markedWord α x = (m, c)) : (G.markedWord α x).1 = m ∧ G.word x = c := by
      rw [← G.markedWord_snd α x, hx]; exact ⟨rfl, rfl⟩
    obtain ⟨hm0, hw0⟩ := hw _ _ _ h0; obtain ⟨hm1, hw1⟩ := hw _ _ _ h1
    obtain ⟨hm2, hw2⟩ := hw _ _ _ h2; obtain ⟨hm3, hw3⟩ := hw _ _ _ h3
    obtain ⟨hm4, hw4⟩ := hw _ _ _ h4
    exact ⟨r, by rwa [hw0, hw1], by rwa [hw0, hw2], by rwa [hw1, hw2], hw3.trans hw0.symm,
      hw4.trans hw1.symm, hm0, hm1, hm2, hm3, hm4⟩
  · rintro ⟨r, h01, h02, h12, h30, h41, hm0, hm1, hm2, hm3, hm4⟩
    have hmk (x : Fin (2 * s)) (m : CrossingMark) (hm : (G.markedWord α x).1 = m) :
        G.markedWord α x = (m, G.word x) := Prod.ext hm (G.markedWord_snd α x)
    refine ⟨r, G.word r, G.word (finRotate (2 * s) r), G.word ((finRotate (2 * s))^[2] r),
      h01, h02, h12, hmk _ _ hm0, hmk _ _ hm1, hmk _ _ hm2, ?_, ?_⟩
    · rw [← h30]; exact hmk _ _ hm3
    · rw [← h41]; exact hmk _ _ hm4

/-- Computable single-quantifier characterization of `G.HasForbiddenFiveBlock α` via `G.word` and
`(G.diagram α).over`. -/
theorem hasForbiddenFiveBlock_iff_diagram (G : KnotShadow s) (α : Fin s → ZMod 2) :
    G.HasForbiddenFiveBlock α ↔
      ∃ r : Fin (2 * s),
        G.word r ≠ G.word (finRotate (2 * s) r) ∧
        G.word r ≠ G.word ((finRotate (2 * s))^[2] r) ∧
        G.word (finRotate (2 * s) r) ≠ G.word ((finRotate (2 * s))^[2] r) ∧
        G.word ((finRotate (2 * s))^[3] r) = G.word r ∧
        G.word ((finRotate (2 * s))^[4] r) = G.word (finRotate (2 * s) r) ∧
        (G.diagram α).over r = true ∧ (G.diagram α).over (finRotate (2 * s) r) = false ∧
        (G.diagram α).over ((finRotate (2 * s))^[2] r) = true ∧
        (G.diagram α).over ((finRotate (2 * s))^[3] r) = false ∧
        (G.diagram α).over ((finRotate (2 * s))^[4] r) = true := by
  rw [G.hasForbiddenFiveBlock_iff_exists_pos α]
  have hO (x : Fin (2 * s)) : (G.markedWord α x).1 = .O ↔ (G.diagram α).over x = true := by
    rw [G.markedWord_fst, if_congr (G.mem_selectedSet_iff_over_eq_false α x) rfl rfl]
    cases (G.diagram α).over x <;> simp
  have hU (x : Fin (2 * s)) : (G.markedWord α x).1 = .U ↔ (G.diagram α).over x = false := by
    rw [G.markedWord_fst, if_congr (G.mem_selectedSet_iff_over_eq_false α x) rfl rfl]
    cases (G.diagram α).over x <;> simp
  exact exists_congr fun _ ↦ by simp only [hO, hU]

/-- Computable decidability of `G.HasForbiddenFiveBlock` quantifying over `r : Fin (2 * s)`. -/
instance instDecidablePredHasForbiddenFiveBlock (G : KnotShadow s) :
    DecidablePred G.HasForbiddenFiveBlock :=
  fun α ↦ decidable_of_iff _ (G.hasForbiddenFiveBlock_iff_diagram α).symm

private lemma iterate_finRotate_mem_selectedSet_iff_odd {G : KnotShadow s} {α : Fin s → ZMod 2}
    (hAlt : G.IsAlternatingState α) {r : Fin (2 * s)} (hr : r ∉ G.selectedSet α) (n : ℕ) :
    (finRotate (2 * s))^[n] r ∈ G.selectedSet α ↔ Odd n := by
  have hstep := (G.isAlternatingState_iff_selectedSet α).mp hAlt
  induction n with
  | zero => simp [hr]
  | succ m ih =>
    rw [Function.iterate_succ_apply', hstep ((finRotate (2 * s))^[m] r), ih.not,
      Nat.not_odd_iff_even, ← Nat.not_even_iff_odd, Nat.even_add_one, not_not]

private lemma five_step_positions_of_isCyclicArc {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (hs3 : 3 ≤ s) {α : Fin s → ZMod 2} (hAlt : G.IsAlternatingState α) {i j : Fin s}
    (hij : i ≠ j)
    (harc : IsCyclicArc (G.selectedSet (arcChangeState α i j)) (G.overOcc α i) (G.overOcc α j)) :
    finRotate (2 * s) (G.overOcc α i) = G.underOcc α j ∧
      (finRotate (2 * s))^[3] (G.overOcc α i) = G.underOcc α i ∧
      (finRotate (2 * s))^[4] (G.overOcc α i) = G.overOcc α j := by
  set r := G.overOcc α i; set v := G.overOcc α j
  set ρ := finRotate (2 * s); set d := cyclicForwardDist r v
  have hrv : v ≠ r := (G.overOcc_injective α).ne hij.symm
  have hd_pos : 0 < d := cyclicForwardDist_pos_iff.mpr hrv
  have hd_lt : d < 2 * s := cyclicForwardDist_lt r v
  have hv_eq : ρ^[d] r = v := iterate_finRotate_cyclicForwardDist r v
  have hr_notMem : r ∉ G.selectedSet α := G.overOcc_notMem_selectedSet α i
  have hv_notMem : v ∉ G.selectedSet α := G.overOcc_notMem_selectedSet α j
  have hd_even : Even d := Nat.not_odd_iff_even.mp fun hd_odd ↦
    hv_notMem (hv_eq ▸ (iterate_finRotate_mem_selectedSet_iff_odd hAlt hr_notMem d).mpr hd_odd)
  obtain ⟨t, ht_eq⟩ := hd_even
  have hodd_mem (m : ℕ) (hm : m < t) :
      ρ^[2 * m + 1] r ∈ ({G.underOcc α i, G.underOcc α j} : Finset (Fin (2 * s))) := by
    let x := ρ^[2 * m + 1] r
    have hx_dist : cyclicForwardDist r x = 2 * m + 1 :=
      cyclicForwardDist_iterate_finRotate r (by omega)
    have hx_int : x ∈ openCyclicInterval r v :=
      (mem_openCyclicInterval_iff_cyclicForwardDist hrv.symm).mpr ⟨by omega, by omega⟩
    have hx_not_γ : x ∉ G.selectedSet (arcChangeState α i j) :=
      fun hxγ ↦ Finset.disjoint_left.mp harc.disjoint hxγ hx_int
    have hx_α : x ∈ G.selectedSet α :=
      (iterate_finRotate_mem_selectedSet_iff_odd hAlt hr_notMem (2 * m + 1)).mpr ⟨m, rfl⟩
    rw [G.mem_selectedSet_arcChangeState_iff α hij] at hx_not_γ
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hx_ne; push Not at hx_ne; exact hx_not_γ (Or.inl ⟨hx_α, hx_ne.1, hx_ne.2⟩)
  have ht_le_two : t ≤ 2 := by
    by_contra ht3
    have hne (a b : ℕ) (hab : a ≠ b) (ha : a < 2 * s) (hb : b < 2 * s) : ρ^[a] r ≠ ρ^[b] r :=
      fun heq ↦ hab <| by
        have hd_ab := congrArg (cyclicForwardDist r) heq
        rwa [cyclicForwardDist_iterate_finRotate r ha,
          cyclicForwardDist_iterate_finRotate r hb] at hd_ab
    have hsub : ({ρ^[1] r, ρ^[3] r, ρ^[5] r} : Finset (Fin (2 * s))) ⊆
        {G.underOcc α i, G.underOcc α j} := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hodd_mem 0 (by omega), hodd_mem 1 (by omega), hodd_mem 2 (by omega)]
    have hc3 : ({ρ^[1] r, ρ^[3] r, ρ^[5] r} : Finset (Fin (2 * s))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rw [Finset.mem_singleton]; exact hne 3 5 (by decide) (by omega) (by omega)
      · rw [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        exacts [hne 1 3 (by decide) (by omega) (by omega) h,
          hne 1 5 (by decide) (by omega) (by omega) h]
    have hc_le : ({ρ^[1] r, ρ^[3] r, ρ^[5] r} : Finset (Fin (2 * s))).card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    omega
  have hr1_ne_ui : ρ r ≠ G.underOcc α i := fun heq ↦
    hR1.word_ne_finRotate r (by rw [heq, G.word_underOcc, G.word_overOcc])
  have ht_eq_two : t = 2 := by
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | ht2
    · have hm0 := hodd_mem 0 (by omega)
      simp only [Nat.mul_zero, zero_add, Function.iterate_one, Finset.mem_insert,
        Finset.mem_singleton] at hm0
      have h_uj := hm0.resolve_left hr1_ne_ui
      have hd2 : d = 2 := by omega
      have hv2 : ρ (ρ r) = v := by
        have hiter2 := hv_eq; rw [hd2] at hiter2
        exact (Function.iterate_succ_apply' ρ 1 r).symm.trans hiter2
      have hw : G.word (ρ r) = G.word (finRotate (2 * s) (ρ r)) := by
        rw [hv2, h_uj, G.word_underOcc, G.word_overOcc]
      exact (hR1.word_ne_finRotate (ρ r) hw).elim
    · exact ht2
  have hd4 : d = 4 := by omega
  have hv4 : ρ^[4] r = v := by have h := hv_eq; rwa [hd4] at h
  have hm0 := hodd_mem 0 (by omega)
  simp only [Nat.mul_zero, zero_add, Function.iterate_one, Finset.mem_insert,
    Finset.mem_singleton] at hm0
  have hr1_eq_uj : ρ r = G.underOcc α j := hm0.resolve_left hr1_ne_ui
  have hm1 := hodd_mem 1 (by omega)
  simp only [Nat.mul_one, Finset.mem_insert, Finset.mem_singleton] at hm1
  have hr1_ne_r3 : ρ r ≠ ρ^[3] r := fun heq ↦ by
    have heq' : (finRotate (2 * s))^[1] r = (finRotate (2 * s))^[3] r := heq
    have hd13 := congrArg (cyclicForwardDist r) heq'
    rw [cyclicForwardDist_iterate_finRotate r (by omega),
      cyclicForwardDist_iterate_finRotate r (by omega)] at hd13
    omega
  exact ⟨hr1_eq_uj, hm1.resolve_right fun h_uj ↦ hr1_ne_r3 (hr1_eq_uj.trans h_uj.symm), hv4⟩

private lemma hasForbiddenFiveBlock_and_adj_symm_of_adj {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {α γ : Fin s → ZMod 2} (hAlt : G.IsAlternatingState α) (hγ : G.arcStateDigraph.Adj γ α) :
    G.HasForbiddenFiveBlock α ∧ G.arcStateDigraph.Adj α γ := by
  obtain ⟨i₀, j₀, hij₀_lt, hγ_eq₀⟩ := exists_lt_arcChangeState_of_adj hγ
  have hs3 : 3 ≤ s := hR1.three_le_of_pos (Nat.zero_lt_of_lt i₀.isLt)
  have hconsec := (G.adj_arcChangeState_iff α hij₀_lt.ne).mp (hγ_eq₀ ▸ hγ)
  have hex_arc : ∃ i j : Fin s, i ≠ j ∧ γ = arcChangeState α i j ∧
      IsCyclicArc (G.selectedSet (arcChangeState α i j)) (G.overOcc α i) (G.overOcc α j) := by
    rcases (areCyclicallyConsecutive_def _ _ _).mp hconsec with harc | harc
    · exact ⟨i₀, j₀, hij₀_lt.ne, hγ_eq₀, harc⟩
    · refine ⟨j₀, i₀, hij₀_lt.ne', hγ_eq₀.trans (arcChangeState_comm α i₀ j₀), ?_⟩
      rwa [arcChangeState_comm α j₀ i₀]
  obtain ⟨i, j, hij, rfl, harc⟩ := hex_arc
  obtain ⟨hr1_eq_uj, hr3_eq_ui, hv4⟩ := five_step_positions_of_isCyclicArc hR1 hs3 hAlt hij harc
  set r := G.overOcc α i; set ρ := finRotate (2 * s)
  have hr_notMem : r ∉ G.selectedSet α := G.overOcc_notMem_selectedSet α i
  have hv_notMem : G.overOcc α j ∉ G.selectedSet α := G.overOcc_notMem_selectedSet α j
  have hr2_notMem : ρ^[2] r ∉ G.selectedSet α := by
    rw [iterate_finRotate_mem_selectedSet_iff_odd hAlt hr_notMem 2]; decide
  have hr1_ne_r3 : ρ r ≠ ρ^[3] r := by
    rw [hr1_eq_uj, hr3_eq_ui]; exact (G.underOcc_injective α).ne hij.symm
  let k := G.word (ρ^[2] r)
  have hjk : j ≠ k := fun heq ↦ by
    have hw1 : G.word (ρ r) = j := by rw [hr1_eq_uj, G.word_underOcc]
    have hw2 : G.word (finRotate (2 * s) (ρ r)) = k :=
      congrArg G.word (Function.iterate_succ_apply' ρ 1 r).symm
    exact hR1.word_ne_finRotate (ρ r) (hw1.trans (heq.trans hw2.symm))
  have hik : i ≠ k := fun heq ↦ by
    have hw3 : G.word (finRotate (2 * s) (ρ^[2] r)) = i := by
      change G.word (ρ (ρ^[2] r)) = i
      rw [← Function.iterate_succ_apply' ρ 2 r, hr3_eq_ui, G.word_underOcc]
    exact hR1.word_ne_finRotate (ρ^[2] r) (heq.symm.trans hw3.symm)
  refine ⟨⟨r, i, j, k, hij, hik, hjk, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (G.markedWord_eq_O_iff α r i).mpr ⟨hr_notMem, G.word_overOcc α i⟩
  · exact (G.markedWord_eq_U_iff α (ρ r) j).mpr
      ⟨hr1_eq_uj ▸ G.underOcc_mem_selectedSet α j, by rw [hr1_eq_uj, G.word_underOcc]⟩
  · exact (G.markedWord_eq_O_iff α (ρ^[2] r) k).mpr ⟨hr2_notMem, rfl⟩
  · exact (G.markedWord_eq_U_iff α (ρ^[3] r) i).mpr
      ⟨hr3_eq_ui ▸ G.underOcc_mem_selectedSet α i, by rw [hr3_eq_ui, G.word_underOcc]⟩
  · exact (G.markedWord_eq_O_iff α (ρ^[4] r) j).mpr
      ⟨hv4 ▸ hv_notMem, by rw [hv4, G.word_overOcc]⟩
  · rw [G.arcStateDigraph_adj]
    refine ⟨ρ r, ρ^[3] r, hr1_ne_r3, ⟨hr1_eq_uj ▸ G.underOcc_mem_selectedSet α j,
      hr3_eq_ui ▸ G.underOcc_mem_selectedSet α i, Finset.disjoint_left.mpr fun x hxS hxI ↦ ?_⟩, ?_⟩
    · have h3_step : ρ^[3] r = (finRotate (2 * s))^[2] (ρ r) := rfl
      have hdist_13 : cyclicForwardDist (ρ r) (ρ^[3] r) = 2 := by
        rw [h3_step]; exact cyclicForwardDist_iterate_finRotate (ρ r) (by omega)
      obtain ⟨hx0, hx2⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist hr1_ne_r3).mp hxI
      rw [hdist_13] at hx2
      have hx1 : cyclicForwardDist (ρ r) x = 1 := by omega
      have hx_eq : x = ρ^[2] r := by
        have hiter := iterate_finRotate_cyclicForwardDist (ρ r) x
        rw [hx1, Function.iterate_one] at hiter
        exact hiter.symm.trans (Function.iterate_succ_apply' ρ 1 r).symm
      exact hr2_notMem (hx_eq ▸ hxS)
    · rw [hr1_eq_uj, hr3_eq_ui, G.word_underOcc, G.word_underOcc, arcChangeState_comm]

private lemma inDegree_pos_of_hasForbiddenFiveBlock {G : KnotShadow s} {α : Fin s → ZMod 2}
    (h : G.HasForbiddenFiveBlock α) : 0 < G.arcStateDigraph.inDegree α := by
  obtain ⟨r, i, j, k, hij, hik, hjk, h0, h1, h2, h3, h4⟩ := h
  have hs3 : 3 ≤ s := by
    have hcard : ({i, j, k} : Finset (Fin s)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hjk]
      · simp [hij, hik]
    have hle := Finset.card_le_univ ({i, j, k} : Finset (Fin s))
    rwa [hcard, Fintype.card_fin] at hle
  let ρ := finRotate (2 * s)
  obtain ⟨hr0_not, hw0⟩ := (G.markedWord_eq_O_iff α r i).mp h0
  obtain ⟨hr1_mem, hw1⟩ := (G.markedWord_eq_U_iff α (ρ r) j).mp h1
  obtain ⟨hr2_not, _⟩ := (G.markedWord_eq_O_iff α (ρ^[2] r) k).mp h2
  obtain ⟨hr3_mem, hw3⟩ := (G.markedWord_eq_U_iff α (ρ^[3] r) i).mp h3
  obtain ⟨hr4_not, hw4⟩ := (G.markedWord_eq_O_iff α (ρ^[4] r) j).mp h4
  have hr0_eq : r = G.overOcc α i :=
    ((G.word_eq_iff_eq_underOcc_or_overOcc α r i).mp hw0).resolve_left
      fun hu ↦ hr0_not (hu ▸ G.underOcc_mem_selectedSet α i)
  have hr1_eq : ρ r = G.underOcc α j := hw1 ▸ (G.mem_selectedSet_iff α (ρ r)).mp hr1_mem
  have hr3_eq : ρ^[3] r = G.underOcc α i := hw3 ▸ (G.mem_selectedSet_iff α (ρ^[3] r)).mp hr3_mem
  have hr4_eq : ρ^[4] r = G.overOcc α j :=
    ((G.word_eq_iff_eq_underOcc_or_overOcc α (ρ^[4] r) j).mp hw4).resolve_left
      fun hu ↦ hr4_not (hu ▸ G.underOcc_mem_selectedSet α j)
  have h04_ne : r ≠ ρ^[4] r := fun heq ↦
    (G.overOcc_injective α).ne hij (hr0_eq.symm.trans (heq.trans hr4_eq))
  have harc : IsCyclicArc (G.selectedSet (arcChangeState α i j))
      (G.overOcc α i) (G.overOcc α j) := by
    refine ⟨G.overOcc_mem_selectedSet_arcChangeState_left α hij,
      G.overOcc_mem_selectedSet_arcChangeState_right α hij,
      Finset.disjoint_left.mpr fun x hxγ hxI ↦ ?_⟩
    rw [← hr0_eq, ← hr4_eq] at hxI
    obtain ⟨hx0, hx4⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist h04_ne).mp hxI
    rw [cyclicForwardDist_iterate_finRotate r (by omega)] at hx4
    let m := cyclicForwardDist r x
    have hm_iter : ρ^[m] r = x := iterate_finRotate_cyclicForwardDist r x
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with hm | hm | hm
    · rw [hm, Function.iterate_one, hr1_eq] at hm_iter
      exact G.underOcc_notMem_selectedSet_arcChangeState_right α hij (hm_iter ▸ hxγ)
    · rw [hm] at hm_iter
      rcases (G.mem_selectedSet_arcChangeState_iff α hij x).mp hxγ with ⟨hxα, -⟩ | hxi | hxj
      · exact hr2_not (hm_iter ▸ hxα)
      · have hd0 : cyclicForwardDist r x = 0 := by rw [hxi, ← hr0_eq, cyclicForwardDist_self]
        exact absurd hd0 (ne_of_gt hx0)
      · have hd := congrArg (cyclicForwardDist r) (hm_iter.trans (hxj.trans hr4_eq.symm))
        rw [cyclicForwardDist_iterate_finRotate r (by omega),
          cyclicForwardDist_iterate_finRotate r (by omega)] at hd
        omega
    · rw [hm, hr3_eq] at hm_iter
      exact G.underOcc_notMem_selectedSet_arcChangeState_left α hij (hm_iter ▸ hxγ)
  exact Digraph.inDegree_pos_iff.mpr
    ⟨arcChangeState α i j, (G.adj_arcChangeState_iff α hij).mpr (Or.inl harc)⟩

/-- **Alternating predecessor pattern (indegree criterion)**: for an alternating state `α` on an
R1-reduced shadow `G`, `0 < G.arcStateDigraph.inDegree α` holds if and only if $W_\alpha$ contains a
forbidden five-occurrence block $\mathrm{O}_i\,\mathrm{U}_j\,\mathrm{O}_k\,\mathrm{U}_i\,
\mathrm{O}_j$ with $i, j, k$ pairwise distinct. -/
theorem inDegree_pos_iff_hasForbiddenFiveBlock {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {α : Fin s → ZMod 2} (hAlt : G.IsAlternatingState α) :
    0 < G.arcStateDigraph.inDegree α ↔ G.HasForbiddenFiveBlock α :=
  ⟨fun hpos ↦ let ⟨_, hγ⟩ := Digraph.inDegree_pos_iff.mp hpos
    (hasForbiddenFiveBlock_and_adj_symm_of_adj hR1 hAlt hγ).1,
    inDegree_pos_of_hasForbiddenFiveBlock⟩

/-- **Alternating predecessor pattern (reversibility)**: on an R1-reduced shadow `G`, every
incoming arrow $\gamma \to \alpha$ into an alternating state `α` is reversible
($\alpha \to \gamma$). -/
theorem adj_symm_of_isAlternatingState {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {α γ : Fin s → ZMod 2} (hAlt : G.IsAlternatingState α)
    (hγ : G.arcStateDigraph.Adj γ α) : G.arcStateDigraph.Adj α γ :=
  (hasForbiddenFiveBlock_and_adj_symm_of_adj hR1 hAlt hγ).2

/-- **Source-state classification**: on an R1-reduced classical knot shadow `G`, a binary state `α`
is a source in `G.arcStateDigraph` if and only if `α` is alternating and $W_\alpha$ has no forbidden
five-occurrence block. -/
theorem isSource_arcStateDigraph_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (α : Fin s → ZMod 2) :
    G.arcStateDigraph.IsSource α ↔ G.IsAlternatingState α ∧ ¬ G.HasForbiddenFiveBlock α := by
  rw [← G.inDegree_arcStateDigraph_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨hAlt, hno⟩ ↦ ?_⟩
  · have hAlt := G.isAlternatingState_of_inDegree_eq_zero h0
    refine ⟨hAlt, fun h5 ↦ ?_⟩
    have hpos := (G.inDegree_pos_iff_hasForbiddenFiveBlock hR1 hAlt).mpr h5; omega
  · by_contra hne
    exact hno ((G.inDegree_pos_iff_hasForbiddenFiveBlock hR1 hAlt).mp (Nat.pos_of_ne_zero hne))

/-- Indegree-zero form of `isSource_arcStateDigraph_iff`: on an R1-reduced shadow `G`,
`G.arcStateDigraph.inDegree α = 0` iff `α` is alternating and avoids `G.HasForbiddenFiveBlock`. -/
theorem inDegree_eq_zero_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (α : Fin s → ZMod 2) :
    G.arcStateDigraph.inDegree α = 0 ↔ G.IsAlternatingState α ∧ ¬ G.HasForbiddenFiveBlock α := by
  rw [G.inDegree_arcStateDigraph_eq_zero_iff, G.isSource_arcStateDigraph_iff hR1]
/-- Every source state of `G.arcStateDigraph` belongs to the finite set of alternating states. -/
theorem sourceFinset_subset_alternatingStates (G : KnotShadow s) :
    G.sourceFinset ⊆ Finset.univ.filter G.IsAlternatingState := fun α hα ↦
  Finset.mem_filter.mpr
    ⟨Finset.mem_univ α, G.isAlternatingState_of_isSource (G.mem_sourceFinset_iff.mp hα)⟩
/-- Every classical knot shadow `G` has at most `2` source states in `G.arcStateDigraph`. -/
theorem card_sourceFinset_le_two (G : KnotShadow s) : G.sourceFinset.card ≤ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (Finset.card_le_univ _).trans (by simp)
  · exact (Finset.card_le_card G.sourceFinset_subset_alternatingStates).trans_eq
      (G.card_alternatingStates hs)

/-- Predicate asserting that a knot diagram `D : G.Diagram` is a source in `G.diagramArcDigraph`
(no diagram on `G` transforms into `D` by a single arc crossing change). -/
def IsSourceDiagram (G : KnotShadow s) (D : G.Diagram) : Prop := G.diagramArcDigraph.IsSource D
theorem isSourceDiagram_def (G : KnotShadow s) (D : G.Diagram) :
    G.IsSourceDiagram D = G.diagramArcDigraph.IsSource D := by rfl
@[simp, grind =] theorem isSourceDiagram_iff_state (G : KnotShadow s) (D : G.Diagram) :
    G.IsSourceDiagram D ↔ G.arcStateDigraph.IsSource (G.stateEquivDiagram.symm D) := by
  rw [isSourceDiagram_def, ← Digraph.Iso.isSource_iff G.arcStateDigraphIsoDiagram.symm,
    G.arcStateDigraphIsoDiagram_symm_apply]
/-- A diagram `G.stateEquivDiagram α` is a source diagram iff `α` is a source state. -/
theorem isSourceDiagram_stateEquivDiagram (G : KnotShadow s) (α : Fin s → ZMod 2) :
    G.IsSourceDiagram (G.stateEquivDiagram α) ↔ G.arcStateDigraph.IsSource α := by simp
/-- Computable decidability of `G.IsSourceDiagram`. -/
instance instDecidablePredIsSourceDiagram (G : KnotShadow s) :
    DecidablePred G.IsSourceDiagram :=
  fun D ↦ decidable_of_iff (G.arcStateDigraph.IsSource (G.stateEquivDiagram.symm D))
    (G.isSourceDiagram_iff_state D).symm

/-- Predicate asserting that the marked Gauss word of `D : G.Diagram` contains a cyclic
five-occurrence block $\mathrm{O}_i\,\mathrm{U}_j\,\mathrm{O}_k\,\mathrm{U}_i\,\mathrm{O}_j$ with
$i, j, k$ pairwise distinct. -/
def DiagramHasForbiddenFiveBlock (G : KnotShadow s) (D : G.Diagram) : Prop :=
  G.HasForbiddenFiveBlock (G.stateEquivDiagram.symm D)
theorem diagramHasForbiddenFiveBlock_def (G : KnotShadow s) (D : G.Diagram) :
    G.DiagramHasForbiddenFiveBlock D = G.HasForbiddenFiveBlock (G.stateEquivDiagram.symm D) := by
  rfl
@[simp, grind =] theorem diagramHasForbiddenFiveBlock_stateEquivDiagram (G : KnotShadow s)
    (α : Fin s → ZMod 2) :
    G.DiagramHasForbiddenFiveBlock (G.stateEquivDiagram α) ↔ G.HasForbiddenFiveBlock α := by
  rw [diagramHasForbiddenFiveBlock_def, Equiv.symm_apply_apply]
/-- Single-quantifier characterization of `G.DiagramHasForbiddenFiveBlock D` directly in terms of
`D.val.visit` and `D.val.over`. -/
theorem diagramHasForbiddenFiveBlock_iff_exists_pos (G : KnotShadow s) (D : G.Diagram) :
    G.DiagramHasForbiddenFiveBlock D ↔
      ∃ r : Fin (2 * s),
        D.val.visit r ≠ D.val.visit (finRotate (2 * s) r) ∧
        D.val.visit r ≠ D.val.visit ((finRotate (2 * s))^[2] r) ∧
        D.val.visit (finRotate (2 * s) r) ≠ D.val.visit ((finRotate (2 * s))^[2] r) ∧
        D.val.visit ((finRotate (2 * s))^[3] r) = D.val.visit r ∧
        D.val.visit ((finRotate (2 * s))^[4] r) = D.val.visit (finRotate (2 * s) r) ∧
        D.val.over r = true ∧ D.val.over (finRotate (2 * s) r) = false ∧
        D.val.over ((finRotate (2 * s))^[2] r) = true ∧
        D.val.over ((finRotate (2 * s))^[3] r) = false ∧
        D.val.over ((finRotate (2 * s))^[4] r) = true := by
  rw [diagramHasForbiddenFiveBlock_def, G.hasForbiddenFiveBlock_iff_diagram]
  have hvisit : D.val.visit = G.word := by
    rw [← G.diagram_stateEquivDiagram_symm D, G.diagram_visit]
  rw [G.diagram_stateEquivDiagram_symm D, hvisit]
/-- Direct Gauss-word characterization of `G.DiagramHasForbiddenFiveBlock D` via pairwise distinct
crossing labels `i, j, k` and `D.val.visit` / `D.val.over`. -/
theorem diagramHasForbiddenFiveBlock_iff (G : KnotShadow s) (D : G.Diagram) :
    G.DiagramHasForbiddenFiveBlock D ↔
      ∃ (r : Fin (2 * s)) (i j k : Fin s), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        D.val.visit r = i ∧ D.val.over r = true ∧
        D.val.visit (finRotate (2 * s) r) = j ∧ D.val.over (finRotate (2 * s) r) = false ∧
        D.val.visit ((finRotate (2 * s))^[2] r) = k ∧
          D.val.over ((finRotate (2 * s))^[2] r) = true ∧
        D.val.visit ((finRotate (2 * s))^[3] r) = i ∧
          D.val.over ((finRotate (2 * s))^[3] r) = false ∧
        D.val.visit ((finRotate (2 * s))^[4] r) = j ∧
          D.val.over ((finRotate (2 * s))^[4] r) = true := by
  rw [G.diagramHasForbiddenFiveBlock_iff_exists_pos D]
  constructor
  · rintro ⟨r, h01, h02, h12, h30, h41, ho0, ho1, ho2, ho3, ho4⟩
    exact ⟨r, D.val.visit r, D.val.visit (finRotate (2 * s) r),
      D.val.visit ((finRotate (2 * s))^[2] r), h01, h02, h12, rfl, ho0, rfl, ho1, rfl, ho2, h30,
      ho3, h41, ho4⟩
  · rintro ⟨r, i, j, k, hij, hik, hjk, hv0, ho0, hv1, ho1, hv2, ho2, hv3, ho3, hv4, ho4⟩
    exact ⟨r, by rwa [hv0, hv1], by rwa [hv0, hv2], by rwa [hv1, hv2], hv3.trans hv0.symm,
      hv4.trans hv1.symm, ho0, ho1, ho2, ho3, ho4⟩
/-- Computable decidability of `G.DiagramHasForbiddenFiveBlock`. -/
instance instDecidablePredDiagramHasForbiddenFiveBlock (G : KnotShadow s) :
    DecidablePred G.DiagramHasForbiddenFiveBlock :=
  fun D ↦ decidable_of_iff (G.HasForbiddenFiveBlock (G.stateEquivDiagram.symm D))
    (G.diagramHasForbiddenFiveBlock_def D).to_iff.symm

/-- **Source-diagram classification**: a diagram `D` on an R1-reduced classical knot shadow `G` is a
source if and only if `D` is alternating and its marked Gauss word contains no cyclic
five-occurrence block $\mathrm{O}_i\,\mathrm{U}_j\,\mathrm{O}_k\,\mathrm{U}_i\,\mathrm{O}_j$ with
$i, j, k$ pairwise distinct. -/
theorem isSourceDiagram_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (D : G.Diagram) :
    G.IsSourceDiagram D ↔ D.val.IsAlternating ∧ ¬ G.DiagramHasForbiddenFiveBlock D := by
  rw [G.isSourceDiagram_iff_state D, G.isSource_arcStateDigraph_iff hR1,
    G.isAlternatingState_iff_diagram, G.diagram_stateEquivDiagram_symm D,
    G.diagramHasForbiddenFiveBlock_def]
/-- The number of source diagrams on `G` equals `G.sourceFinset.card`. -/
theorem card_sourceDiagrams_eq_card_sourceFinset (G : KnotShadow s) :
    (Finset.univ.filter G.IsSourceDiagram).card = G.sourceFinset.card :=
  Finset.card_bij (fun D _ ↦ G.stateEquivDiagram.symm D)
    (fun D hD ↦ G.mem_sourceFinset_iff.mpr
      ((G.isSourceDiagram_iff_state D).mp (Finset.mem_filter.mp hD).2))
    (fun _ _ _ _ h ↦ G.stateEquivDiagram.symm.injective h)
    (fun α hα ↦ ⟨G.stateEquivDiagram α, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (G.isSourceDiagram_stateEquivDiagram α).mpr
        (G.mem_sourceFinset_iff.mp hα)⟩, G.stateEquivDiagram.symm_apply_apply α⟩)
/-- Every classical knot shadow `G` supports at most `2` source diagrams. -/
theorem card_sourceDiagrams_le_two (G : KnotShadow s) :
    (Finset.univ.filter G.IsSourceDiagram).card ≤ 2 := by
  rw [G.card_sourceDiagrams_eq_card_sourceFinset]; exact G.card_sourceFinset_le_two
end SourceStatesAndDiagrams
end KnotShadow
end Papers.arxiv_2608_07319
