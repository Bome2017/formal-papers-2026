module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Guastalla, Jean-François Côté,
   Roberto Aringhieri, "The Stochastic Team Orienteering Problem", arXiv:2608.29119,
   https://arxiv.org/abs/2608.29119. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29119.Formulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stochastic Team Orienteering Problem: Integer Route Decomposition

Decomposition of any combinatorial integer route flow (`StopInstance.IsIntegerRouteFlow`) of the
two-index STOP formulation into pairwise customer- and arc-disjoint active routes
$\mathcal{R}(x)$, cardinality identity $|\mathcal{R}(x)| + x_{1n} = m$, and exact subsquare arc
characterization for contiguous customer subpaths.

## Main declarations

- `Papers.arxiv_2608_29119.StopInstance.IsNonEmptyRoute.arc_props`,
  `Papers.arxiv_2608_29119.StopInstance.pairwise_disjoint_arcs_of_customers`,
  `Papers.arxiv_2608_29119.nodup_arcList_subsquare_le`,
  `Papers.arxiv_2608_29119.sum_subsquare_indicator_eq_filter_length`
- `Papers.arxiv_2608_29119.StopInstance.IsIntegerRouteFlow` properties:
  `x_eq_zero_or_one`, `x_nonneg`, `y_eq_zero_or_one`,
  `activeRoutes_pairwise_disjoint_customers`, `activeRoutes_pairwise_disjoint_arcs`,
  `exists_activeRoute_performsPath`, `y_eq_one_iff`, `x_eq_one_iff`,
  `x_source_customer_eq_one_iff_exists`, `x_source_customer_eq_one_iff`,
  `card_activeRoutes_add_empty`, `card_activeRoutes_le_fleetSize`,
  `sum_subsquare_natCast`, `sum_subsquare_le_card_sub_one`,
  `sum_subsquare_eq_card_sub_one_iff`, `sum_subsquare_eq_sub_one_visit_iff`

## Source correspondence

`main.tex` (`\label{sec:problem}`,
`\eqref{eq:2STOPstartend}`–`\eqref{eq:2STOPdef4}`, `\eqref{eq:2secs}`,
`\eqref{setIneq}`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Arc-Incident Properties and Subsquare Counting on Duplicate-Free Lists -/

section ArcHelpers
variable {V : Type*}

private lemma mem_arcList_ne_head {a : V} {ws : List V} (hnd : (a :: ws).Nodup) {e : V × V}
    (he : e ∈ arcList (a :: ws)) : e.2 ≠ a := by
  cases ws with
  | nil => simp at he
  | cons b bs =>
    rw [arcList_cons_cons, List.mem_cons] at he
    rcases he with rfl | ht
    · exact fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    · exact fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ (mem_of_mem_arcList ht).2)

private lemma mem_arcList_ne_last {p : List V} {b : V} (hp : p ≠ []) (hnd : (p ++ [b]).Nodup)
    {e : V × V} (he : e ∈ arcList (p ++ [b])) : e.1 ≠ b := by
  have hnot : b ∉ p := fun hm ↦
    (List.nodup_append.mp hnd).2.2 b hm b (List.mem_singleton_self _) rfl
  rw [arcList_append hp (List.cons_ne_nil b [])] at he
  simp only [arcList_singleton, List.append_nil, List.mem_append, List.mem_singleton] at he
  rcases he with hl | rfl
  · exact fun h ↦ hnot (h ▸ (mem_of_mem_arcList hl).1)
  · exact fun h ↦ hnot (h ▸ List.getLast_mem hp)

section DecidableArcHelpers
variable [DecidableEq V]

/-- Every arc of a non-empty route is distinct from `(source, sink)`, does not start at `sink`,
does not end at `source`, and has at least one customer endpoint. -/
theorem StopInstance.IsNonEmptyRoute.arc_props {I : StopInstance V} {r : List V}
    (hr : I.IsNonEmptyRoute r) {e : V × V} (he : e ∈ arcFinset r) :
    e ≠ (I.source, I.sink) ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧
      (e.1 ∈ I.customerFinset r ∨ e.2 ∈ I.customerFinset r) := by
  obtain ⟨hroute, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  set w := Digraph.pathInterior r
  have hr_eq : r = I.source :: (w ++ [I.sink]) := by
    simpa [w, List.append_assoc] using hroute.eq_cons_pathInterior_concat
  have hnd : (I.source :: (w ++ [I.sink])).Nodup := hr_eq ▸ hroute.nodup
  have harc : e ∈ arcList (I.source :: (w ++ [I.sink])) := hr_eq ▸ mem_arcFinset_iff.mp he
  have hmem := mem_of_mem_arcList (mem_arcFinset_iff.mp he)
  have hne_ss : e ≠ (I.source, I.sink) := fun he_eq ↦ by
    subst he_eq
    cases h : w with
    | nil => exact absurd h hw_ne
    | cons a ws =>
      have ha : (I.source, I.sink) ∈ arcList (I.source :: a :: (ws ++ [I.sink])) := by
        simpa [h] using harc
      have hnd' : (I.source :: a :: (ws ++ [I.sink])).Nodup := by simpa [h] using hnd
      rw [arcList_cons_cons, List.mem_cons] at ha
      rcases ha with h1 | ht
      · exact (List.nodup_cons.mp hnd'.of_cons).1
          (by simp [(Prod.mk.inj h1).2])
      · exact (List.nodup_cons.mp hnd').1 (mem_of_mem_arcList ht).1
  have he2_src : e.2 ≠ I.source := mem_arcList_ne_head hnd harc
  have he1_snk : e.1 ≠ I.sink := mem_arcList_ne_last (List.cons_ne_nil I.source w)
    (by simpa [List.append_assoc] using hnd) (by simpa [List.append_assoc] using harc)
  refine ⟨hne_ss, he1_snk, he2_src, ?_⟩
  by_cases hs : e.1 = I.source
  · right; exact I.mem_customerFinset_iff.mpr ⟨hmem.2, he2_src, fun h2 ↦ hne_ss (Prod.ext hs h2)⟩
  · left; exact I.mem_customerFinset_iff.mpr ⟨hmem.1, hs, he1_snk⟩

/-- Non-empty routes with pairwise disjoint customer sets also traverse pairwise disjoint arc
sets. -/
theorem StopInstance.pairwise_disjoint_arcs_of_customers {I : StopInstance V}
    {R : Finset (List V)} (hne : ∀ r ∈ R, I.IsNonEmptyRoute r)
    (hdisj : (R : Set (List V)).Pairwise fun r₁ r₂ ↦
      Disjoint (I.customerFinset r₁) (I.customerFinset r₂)) :
    (R : Set (List V)).Pairwise fun r₁ r₂ ↦ Disjoint (arcFinset r₁) (arcFinset r₂) := by
  intro r₁ hr₁ r₂ hr₂ hne_r; rw [Finset.disjoint_left]; intro e he₁ he₂
  have hc := Finset.disjoint_left.mp (hdisj hr₁ hr₂ hne_r)
  have hm₂ := mem_of_mem_arcList (mem_arcFinset_iff.mp he₂)
  rcases (hne r₁ hr₁).arc_props he₁ |>.2.2.2 with h1 | h2
  · have hc1 := I.mem_customerFinset_iff.mp h1
    exact hc h1 (I.mem_customerFinset_iff.mpr ⟨hm₂.1, hc1.2.1, hc1.2.2⟩)
  · have hc2 := I.mem_customerFinset_iff.mp h2
    exact hc h2 (I.mem_customerFinset_iff.mpr ⟨hm₂.2, hc2.2.1, hc2.2.2⟩)

/-- A duplicate-free list `L` contains at most `(S ∩ L.toFinset).card - 1` arcs with both
endpoints in `S`. -/
theorem nodup_arcList_subsquare_le :
    ∀ (L : List V), L.Nodup → ∀ (S : Finset V),
      ((arcList L).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S).length ≤ (S ∩ L.toFinset).card - 1
  | [], _, _ | [_], _, _ => by simp
  | a :: b :: xs, hnd, S => by
    have ha_not : a ∉ b :: xs := (List.nodup_cons.mp hnd).1
    have ih := nodup_arcList_subsquare_le (b :: xs) hnd.of_cons S
    rw [arcList_cons_cons, List.filter_cons]
    by_cases ha : a ∈ S
    · have hcard : (S ∩ (a :: b :: xs).toFinset).card = (S ∩ (b :: xs).toFinset).card + 1 := by
        have hins : S ∩ (a :: b :: xs).toFinset = insert a (S ∩ (b :: xs).toFinset) := by
          ext z; simp only [Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
          by_cases hza : z = a <;> simp [hza, ha]
        rw [hins, Finset.card_insert_of_notMem fun hm ↦
          ha_not (List.mem_toFinset.mp (Finset.mem_inter.mp hm).2)]
      by_cases hb : b ∈ S
      · have hpos : 1 ≤ (S ∩ (b :: xs).toFinset).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb, by simp⟩⟩
        split_ifs with h
        · rw [hcard, List.length_cons]; omega
        · exact absurd (decide_eq_true ⟨ha, hb⟩) h
      · split_ifs with h
        · exact absurd (decide_eq_true_eq.mp h).2 hb
        · rw [hcard]; omega
    · have heq : S ∩ (a :: b :: xs).toFinset = S ∩ (b :: xs).toFinset := by
        ext z; simp only [Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
        exact ⟨fun ⟨hzS, h⟩ ↦ ⟨hzS, h.resolve_left fun hza ↦ ha (hza ▸ hzS)⟩,
          fun ⟨hzS, hz⟩ ↦ ⟨hzS, .inr hz⟩⟩
      split_ifs with h
      · exact absurd (decide_eq_true_eq.mp h).1 ha
      · rw [heq]; exact ih

private lemma nodup_infix_of_arcList_subsquare_eq :
    ∀ (L : List V), L.Nodup → ∀ (S : Finset V), S ⊆ L.toFinset → S.Nonempty →
      ((arcList L).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S).length = S.card - 1 →
      ∃ w : List V, w ≠ [] ∧ w <:+: L ∧ w.toFinset = S
  | [], _, S, hS, hne, _ => by obtain ⟨x, hx⟩ := hne; exact absurd (hS hx) (by simp)
  | [a], _, S, hS, hne, _ => ⟨[a], List.cons_ne_nil a [], List.infix_refl [a], by
    rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun x hx ↦ by simpa using hS hx⟩]
    simp⟩
  | a :: b :: xs, hnd, S, hS, hne, heq => by
    have ha_not : a ∉ b :: xs := (List.nodup_cons.mp hnd).1
    rw [arcList_cons_cons, List.filter_cons] at heq
    by_cases ha : a ∈ S
    · by_cases hrest : (S.erase a).Nonempty
      · have hsub' : S.erase a ⊆ (b :: xs).toFinset := fun z hz ↦ List.mem_toFinset.mpr
          ((List.mem_cons.mp (List.mem_toFinset.mp (hS (Finset.mem_erase.mp hz).2))).resolve_left
            (Finset.mem_erase.mp hz).1)
        have hfilt_eq : ((arcList (b :: xs)).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S) =
            (arcList (b :: xs)).filter fun e ↦ e.1 ∈ S.erase a ∧ e.2 ∈ S.erase a :=
          List.filter_congr fun e he ↦ by
            have hm := mem_of_mem_arcList he
            have h1 : e.1 ≠ a := fun h ↦ ha_not (h ▸ hm.1)
            have h2 : e.2 ≠ a := fun h ↦ ha_not (h ▸ hm.2)
            simp [Finset.mem_erase, h1, h2]
        have hcard_er : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        have hge1 : 1 ≤ (S.erase a).card := hrest.card_pos
        by_cases hb : b ∈ S
        · split_ifs at heq with h
          · rw [hfilt_eq, List.length_cons] at heq
            obtain ⟨w', _, ⟨A, B, hAB⟩, hw'_set⟩ :=
              nodup_infix_of_arcList_subsquare_eq (b :: xs) hnd.of_cons (S.erase a) hsub' hrest
                (by omega)
            have hb_w' : b ∈ w' := List.mem_toFinset.mp
              (hw'_set ▸ Finset.mem_erase.mpr ⟨fun h ↦ ha_not (h ▸ List.mem_cons_self ..), hb⟩)
            have hA_nil : A = [] := by
              cases A with | nil => rfl | cons x as =>
                have hxb : x = b := by simpa using congrArg List.head? hAB
                subst hxb
                have hnd' : (x :: (as ++ w' ++ B)).Nodup := by
                  simpa [← hAB, List.append_assoc] using hnd.of_cons
                exact absurd (List.mem_append_left B (List.mem_append_right as hb_w'))
                  (List.nodup_cons.mp hnd').1
            subst hA_nil
            exact ⟨a :: w', List.cons_ne_nil a w', ⟨[], B, by simp [← hAB]⟩,
              by rw [List.toFinset_cons, hw'_set, Finset.insert_erase ha]⟩
          · exact absurd (decide_eq_true ⟨ha, hb⟩) h
        · split_ifs at heq with h
          · exact absurd (decide_eq_true_eq.mp h).2 hb
          · rw [hfilt_eq] at heq
            have hle := nodup_arcList_subsquare_le (b :: xs) hnd.of_cons (S.erase a)
            rw [Finset.inter_eq_left.mpr hsub'] at hle; omega
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hrest
        exact ⟨[a], List.cons_ne_nil a [], ⟨[], b :: xs, rfl⟩,
          by rw [hrest.resolve_left hne.ne_empty]; simp⟩
    · split_ifs at heq with h
      · exact absurd (decide_eq_true_eq.mp h).1 ha
      · have hsub' : S ⊆ (b :: xs).toFinset := fun z hz ↦ List.mem_toFinset.mpr
          ((List.mem_cons.mp (List.mem_toFinset.mp (hS hz))).resolve_left fun h ↦ ha (h ▸ hz))
        obtain ⟨w, hw_ne, hw_inf, hw_set⟩ :=
          nodup_infix_of_arcList_subsquare_eq (b :: xs) hnd.of_cons S hsub' hne heq
        exact ⟨w, hw_ne, hw_inf.trans ⟨[a], [], by simp⟩, hw_set⟩

/-- For any duplicate-free list `L` and vertex subset `U`, the indicator sum of `arcFinset L` over
`U ×ˢ U` equals the count of `arcList L` arcs with both endpoints in `U`. -/
theorem sum_subsquare_indicator_eq_filter_length {L : List V} (hnd : L.Nodup) (U : Finset V) :
    ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset L then (1 : ℝ) else 0) =
      (((arcList L).filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U).length : ℝ) := by
  set F := ((arcList L).filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U).toFinset
  have hsub : F ⊆ U ×ˢ U := fun e he ↦ Finset.mem_product.mpr
    (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp he)).2)
  calc ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset L then (1 : ℝ) else 0)
      = ∑ e ∈ U ×ˢ U, (if e ∈ arcFinset L then (1 : ℝ) else 0) := (Finset.sum_product' ..).symm
    _ = ∑ e ∈ F, (if e ∈ arcFinset L then (1 : ℝ) else 0) :=
        (Finset.sum_subset hsub fun e he hnot ↦ by
          split_ifs with hm
          · exact absurd (List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨mem_arcFinset_iff.mp hm, decide_eq_true (Finset.mem_product.mp he)⟩)) hnot
          · rfl).symm
    _ = ∑ _e ∈ F, (1 : ℝ) := Finset.sum_congr rfl fun e he ↦ by
        have hm := (List.mem_filter.mp (List.mem_toFinset.mp he)).1
        split_ifs with h
        · rfl
        · exact absurd (mem_arcFinset_iff.mpr hm) h
    _ = (F.card : ℝ) := by simp
    _ = (((arcList L).filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U).length : ℝ) := by
        rw [List.toFinset_card_of_nodup ((arcList_nodup_of_nodup hnd).filter _)]

end DecidableArcHelpers
end ArcHelpers

/-! ### Section 2: Active Route Bijection and Subsquare Characterization -/

section RouteDecomposition
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every non-`(source, sink)` pair has `x` equal to `0` or `1` in an integer route flow. -/
theorem StopInstance.IsIntegerRouteFlow.x_eq_zero_or_one {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {e : V × V}
    (he : e ≠ (I.source, I.sink)) : sol.x e = 0 ∨ sol.x e = 1 := by
  obtain ⟨_, _, hint, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  rw [I.satisfiesDepotBoundary_iff] at hbnd
  rw [I.satisfiesIntDomains_iff] at hint
  by_cases hdiag : e.1 = e.2
  · rcases e with ⟨a, b⟩; dsimp at hdiag; subst hdiag; exact .inl (hbnd.1 a).2.2
  · exact hint.2.1 e (mem_fullArcFinset_iff.mpr hdiag) he

/-- Every arc variable is nonnegative in an integer route flow. -/
theorem StopInstance.IsIntegerRouteFlow.x_nonneg {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) (e : V × V) : 0 ≤ sol.x e := by
  by_cases he : e = (I.source, I.sink)
  · obtain ⟨_, _, hint, _, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
    rw [I.satisfiesIntDomains_iff] at hint
    obtain ⟨m₀, hm₀⟩ := hint.2.2.2; rw [he, hm₀]; exact Nat.cast_nonneg m₀
  · rcases hsol.x_eq_zero_or_one he with h | h <;> linarith

/-- Every vertex variable `y k` is `0` or `1` in an integer route flow. -/
theorem StopInstance.IsIntegerRouteFlow.y_eq_zero_or_one {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) (k : V) :
    sol.y k = 0 ∨ sol.y k = 1 := by
  obtain ⟨_, _, hint, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  rw [I.satisfiesDepotBoundary_iff] at hbnd
  rw [I.satisfiesIntDomains_iff] at hint
  by_cases hk : k ∈ I.customers
  · exact hint.1 k hk
  · exact .inl (hbnd.2 k hk)

private lemma IsIntegerRouteFlow.sum_in_out {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {k : V} (hk : k ∈ I.customers) :
    (∑ u : V, sol.x (u, k) = sol.y k) ∧ (∑ v : V, sol.x (k, v) = sol.y k) := by
  obtain ⟨_, hconn, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  rw [I.satisfiesConnectivity_iff] at hconn
  rw [I.satisfiesDepotBoundary_iff] at hbnd
  have hkk : sol.x (k, k) = 0 := (hbnd.1 k).2.2
  constructor
  · rw [← (hconn k hk).1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hkk, zero_add]
    refine Finset.sum_bij (fun u _ ↦ (u, k)) (fun u hu ↦ Finset.mem_filter.mpr
      ⟨mem_fullArcFinset_iff.mpr (Finset.ne_of_mem_erase hu), rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (fun ⟨u, w⟩ hw ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp hw
    exact ⟨u, Finset.mem_erase.mpr ⟨mem_fullArcFinset_iff.mp hfull, Finset.mem_univ u⟩, rfl⟩
  · rw [← (hconn k hk).2, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hkk, zero_add]
    refine Finset.sum_bij (fun v _ ↦ (k, v)) (fun v hv ↦ Finset.mem_filter.mpr
      ⟨mem_fullArcFinset_iff.mpr (Finset.ne_of_mem_erase hv).symm, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun ⟨w, v⟩ hw ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp hw
    exact ⟨v, Finset.mem_erase.mpr ⟨(mem_fullArcFinset_iff.mp hfull).symm, Finset.mem_univ v⟩, rfl⟩

private lemma IsIntegerRouteFlow.unique_pred_succ {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {k : V} (hk : k ∈ I.customers) :
    (∀ u, sol.x (u, k) = 1 → sol.y k = 1 ∧ ∀ u', sol.x (u', k) = 1 → u' = u) ∧
      (∀ v, sol.x (k, v) = 1 → sol.y k = 1 ∧ ∀ v', sol.x (k, v') = 1 → v' = v) := by
  obtain ⟨hin, hout⟩ := IsIntegerRouteFlow.sum_in_out hsol hk
  have hy_le : sol.y k ≤ 1 := by rcases hsol.y_eq_zero_or_one k with h | h <;> linarith
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hge : 1 ≤ sol.y k := by
      rw [← hin, ← hu]
      exact Finset.single_le_sum (fun a _ ↦ hsol.x_nonneg (a, k)) (Finset.mem_univ u)
    refine ⟨le_antisymm hy_le hge, fun u' hu' ↦ ?_⟩; by_contra hne
    have h2 : (2 : ℝ) ≤ ∑ a : V, sol.x (a, k) := by
      calc (2 : ℝ) = ∑ a ∈ ({u, u'} : Finset V), sol.x (a, k) := by
            rw [Finset.sum_pair (Ne.symm hne), hu, hu']; norm_num
        _ ≤ ∑ a : V, sol.x (a, k) := Finset.sum_le_univ_sum_of_nonneg fun a ↦ hsol.x_nonneg (a, k)
    linarith
  · have hge : 1 ≤ sol.y k := by
      rw [← hout, ← hv]
      exact Finset.single_le_sum (fun a _ ↦ hsol.x_nonneg (k, a)) (Finset.mem_univ v)
    refine ⟨le_antisymm hy_le hge, fun v' hv' ↦ ?_⟩; by_contra hne
    have h2 : (2 : ℝ) ≤ ∑ a : V, sol.x (k, a) := by
      calc (2 : ℝ) = ∑ a ∈ ({v, v'} : Finset V), sol.x (k, a) := by
            rw [Finset.sum_pair (Ne.symm hne), hv, hv']; norm_num
        _ ≤ ∑ a : V, sol.x (k, a) := Finset.sum_le_univ_sum_of_nonneg fun a ↦ hsol.x_nonneg (k, a)
    linarith

private lemma IsIntegerRouteFlow.eq_to_sink {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) :
    ∀ (p₁ p₂ : List V), p₁.Nodup → p₂.Nodup →
      p₁.getLast? = some I.sink → p₂.getLast? = some I.sink →
      (∀ x ∈ p₁, x ≠ I.sink → x ∈ I.customers) → (∀ x ∈ p₂, x ≠ I.sink → x ∈ I.customers) →
      (∀ e ∈ arcList p₁, sol.x e = 1) → (∀ e ∈ arcList p₂, sol.x e = 1) →
      p₁.head? = p₂.head? → p₁ = p₂
  | [], _, _, _, hl₁, _, _, _, _, _, _ => by simp at hl₁
  | [a], p₂, _, hnd₂, hl₁, hl₂, _, _, _, _, hhd => by
    obtain rfl : a = I.sink := by simpa using hl₁
    cases p₂ with | nil => simp at hhd | cons x xs =>
      obtain rfl : x = I.sink := by simpa using hhd.symm
      cases xs with | nil => rfl | cons y ys =>
        exact absurd (List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hl₂))
          (List.nodup_cons.mp hnd₂).1
  | a :: b₁ :: xs₁, p₂, hnd₁, hnd₂, hl₁, hl₂, hc₁, hc₂, hx₁, hx₂, hhd => by
    have ha_ne : a ≠ I.sink := fun h ↦ (List.nodup_cons.mp hnd₁).1
      (h ▸ List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hl₁))
    have ha_cust := hc₁ a (List.mem_cons_self ..) ha_ne
    cases p₂ with | nil => simp at hhd | cons x xs =>
      obtain rfl : a = x := by simpa using hhd
      cases xs with | nil => exact absurd (by simpa using hl₂ : a = I.sink) ha_ne | cons b₂ xs₂ =>
        have hb_eq : b₂ = b₁ := ((IsIntegerRouteFlow.unique_pred_succ hsol ha_cust).2 b₁
          (hx₁ (a, b₁) (by simp))).2 b₂ (hx₂ (a, b₂) (by simp))
        rcases hb_eq with rfl
        rw [IsIntegerRouteFlow.eq_to_sink hsol (b₂ :: xs₁) (b₂ :: xs₂) hnd₁.of_cons hnd₂.of_cons
          (by simpa [List.getLast?_cons_cons] using hl₁)
          (by simpa [List.getLast?_cons_cons] using hl₂)
          (fun z hz ↦ hc₁ z (List.mem_cons_of_mem a hz))
          (fun z hz ↦ hc₂ z (List.mem_cons_of_mem a hz))
          (fun e he ↦ hx₁ e (by rw [arcList_cons_cons]; exact List.mem_cons_of_mem _ he))
          (fun e he ↦ hx₂ e (by rw [arcList_cons_cons]; exact List.mem_cons_of_mem _ he)) rfl]

private lemma IsIntegerRouteFlow.eq_from_source {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) :
    ∀ (q₁ q₂ : List V), q₁.Nodup → q₂.Nodup →
      q₁.head? = some I.source → q₂.head? = some I.source →
      (∀ x ∈ q₁, x ≠ I.source → x ∈ I.customers) → (∀ x ∈ q₂, x ≠ I.source → x ∈ I.customers) →
      (∀ e ∈ arcList q₁, sol.x e = 1) → (∀ e ∈ arcList q₂, sol.x e = 1) →
      q₁.getLast? = q₂.getLast? → q₁ = q₂ := by
  intro q₁; induction q₁ using List.reverseRecOn with
  | nil => intro _ _ _ hh₁ _ _ _ _ _ _; simp at hh₁
  | append_singleton p₁ c ih =>
    intro q₂ hnd₁ hnd₂ hh₁ hh₂ hc₁ hc₂ hx₁ hx₂ hlast
    have hl₂ : q₂.getLast? = some c := by simpa using hlast.symm
    cases p₁ with
    | nil =>
      obtain rfl : c = I.source := by simpa using hh₁
      cases q₂ with | nil => simp at hh₂ | cons x xs =>
        obtain rfl : x = I.source := by simpa using hh₂
        cases xs with | nil => rfl | cons y ys =>
          exact absurd (List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hl₂))
            (List.nodup_cons.mp hnd₂).1
    | cons a₀ as =>
      let p := a₀ :: as; have hp_ne : p ≠ [] := List.cons_ne_nil a₀ as
      have ha₀ : a₀ = I.source := by simpa [p] using hh₁
      have hc_ne : c ≠ I.source := fun h ↦ (List.nodup_append.mp hnd₁).2.2 I.source
        (by simp [ha₀]) c (List.mem_singleton_self c) h.symm
      have hc_cust := hc₁ c (by simp) hc_ne
      have q₂_ne : q₂ ≠ [] := fun h ↦ by simp [h] at hh₂
      have hq₂_split : q₂ = q₂.dropLast ++ [c] := by
        have hl := Option.some.inj ((List.getLast?_eq_some_getLast q₂_ne).symm.trans hl₂)
        rw [← hl]; exact (List.dropLast_append_getLast q₂_ne).symm
      have hq₂_dr_ne : q₂.dropLast ≠ [] := fun h0 ↦ by
        rw [h0, List.nil_append] at hq₂_split; subst hq₂_split
        exact hc_ne (by simpa using hh₂)
      let u₁ := p.getLast hp_ne; let u₂ := q₂.dropLast.getLast hq₂_dr_ne
      have harc₁ : arcList (p ++ [c]) = arcList p ++ [(u₁, c)] := by
        rw [arcList_append hp_ne (List.cons_ne_nil c [])]; simp [u₁]
      have harc₂ : arcList q₂ = arcList q₂.dropLast ++ [(u₂, c)] := by
        conv_lhs => rw [hq₂_split]
        rw [arcList_append hq₂_dr_ne (List.cons_ne_nil c [])]; simp [u₂]
      have hu_eq : u₂ = u₁ := ((IsIntegerRouteFlow.unique_pred_succ hsol hc_cust).1 u₁
        (hx₁ (u₁, c) (by rw [harc₁]; simp))).2 u₂ (hx₂ (u₂, c) (by rw [harc₂]; simp))
      have hpeq := ih q₂.dropLast (List.nodup_append.mp hnd₁).1
        (List.nodup_append.mp (hq₂_split ▸ hnd₂)).1 (by simpa [p] using hh₁)
        (by conv_lhs at hh₂ => rw [hq₂_split, List.head?_append_of_ne_nil _ hq₂_dr_ne]
            exact hh₂)
        (fun z hz ↦ hc₁ z (List.mem_append_left _ hz))
        (fun z hz ↦ hc₂ z (hq₂_split ▸ List.mem_append_left _ hz))
        (fun e he ↦ hx₁ e (by rw [harc₁]; exact List.mem_append_left _ he))
        (fun e he ↦ hx₂ e (by rw [harc₂]; exact List.mem_append_left _ he))
        (by rw [List.getLast?_eq_some_getLast hp_ne, List.getLast?_eq_some_getLast hq₂_dr_ne,
              Option.some.injEq]; exact hu_eq.symm)
      rw [hq₂_split, hpeq]

/-- Active routes of an integer route flow visit pairwise disjoint customer sets. -/
theorem StopInstance.IsIntegerRouteFlow.activeRoutes_pairwise_disjoint_customers
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    (I.activeRoutes sol : Set (List V)).Pairwise fun r₁ r₂ ↦
      Disjoint (I.customerFinset r₁) (I.customerFinset r₂) := by
  intro r₁ hr₁ r₂ hr₂ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
  have hroute₁ := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr₁).1).1
  have hroute₂ := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr₂).1).1
  have hx₁ := ((I.mem_activeRoutes_iff sol).mp hr₁).2
  have hx₂ := ((I.mem_activeRoutes_iff sol).mp hr₂).2
  have hpi_cust : ∀ {r : List V}, I.IsRoute r → ∀ z ∈ Digraph.pathInterior r, z ∈ I.customers :=
    fun {r} hr z hz ↦ I.customerFinset_subset_customers r
      (by rw [I.customerFinset_isRoute hr, mem_nodeFinset_iff]; exact hz)
  obtain ⟨C₁, D₁, hCD₁⟩ := List.append_of_mem (by
    rwa [I.customerFinset_isRoute hroute₁, mem_nodeFinset_iff] at hk₁)
  obtain ⟨C₂, D₂, hCD₂⟩ := List.append_of_mem (by
    rwa [I.customerFinset_isRoute hroute₂, mem_nodeFinset_iff] at hk₂)
  have hr₁_eq : r₁ = I.source :: C₁ ++ k :: (D₁ ++ [I.sink]) := by
    rw [hroute₁.eq_cons_pathInterior_concat, hCD₁]; simp [List.append_assoc]
  have hr₂_eq : r₂ = I.source :: C₂ ++ k :: (D₂ ++ [I.sink]) := by
    rw [hroute₂.eq_cons_pathInterior_concat, hCD₂]; simp [List.append_assoc]
  let L₁ := (I.source :: C₁) ++ [k]; let L₂ := (I.source :: C₂) ++ [k]
  let R₁ := k :: (D₁ ++ [I.sink]); let R₂ := k :: (D₂ ++ [I.sink])
  have hinfL₁ : L₁ <:+: r₁ := ⟨[], D₁ ++ [I.sink], by simp [L₁, hr₁_eq, List.append_assoc]⟩
  have hinfL₂ : L₂ <:+: r₂ := ⟨[], D₂ ++ [I.sink], by simp [L₂, hr₂_eq, List.append_assoc]⟩
  have hinfR₁ : R₁ <:+: r₁ := ⟨I.source :: C₁, [], by simp [R₁, hr₁_eq]⟩
  have hinfR₂ : R₂ <:+: r₂ := ⟨I.source :: C₂, [], by simp [R₂, hr₂_eq]⟩
  have hL_cust : ∀ {C D : List V} {r : List V}, I.IsRoute r →
      Digraph.pathInterior r = C ++ k :: D →
      ∀ z ∈ (I.source :: C) ++ [k], z ≠ I.source → z ∈ I.customers := fun hr hCD z hz hzs ↦ by
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
    refine hpi_cust hr z ?_
    rcases hz with rfl | hzC | hzK
    · exact absurd rfl hzs
    · rw [hCD]; exact List.mem_append_left _ hzC
    · obtain rfl : z = k := by simpa using hzK
      rw [hCD]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hR_cust : ∀ {C D : List V} {r : List V}, I.IsRoute r →
      Digraph.pathInterior r = C ++ k :: D →
      ∀ z ∈ k :: (D ++ [I.sink]), z ≠ I.sink → z ∈ I.customers := fun hr hCD z hz hzt ↦ by
    simp only [List.mem_cons, List.mem_append] at hz
    refine hpi_cust hr z ?_
    rcases hz with rfl | hzD | hzS
    · rw [hCD]; exact List.mem_append_right _ (List.mem_cons_self ..)
    · rw [hCD]; exact List.mem_append_right _ (List.mem_cons_of_mem k hzD)
    · exact absurd (by simpa using hzS) hzt
  have hLeq : L₁ = L₂ := IsIntegerRouteFlow.eq_from_source hsol L₁ L₂
    (hroute₁.nodup.sublist hinfL₁.sublist) (hroute₂.nodup.sublist hinfL₂.sublist)
    (by simp [L₁]) (by simp [L₂]) (hL_cust hroute₁ hCD₁) (hL_cust hroute₂ hCD₂)
    (fun e he ↦ hx₁ e (arcFinset_infix_subset hinfL₁ (mem_arcFinset_iff.mpr he)))
    (fun e he ↦ hx₂ e (arcFinset_infix_subset hinfL₂ (mem_arcFinset_iff.mpr he)))
    (by dsimp [L₁, L₂]; rw [← List.cons_append, ← List.cons_append,
      List.getLast?_concat, List.getLast?_concat])
  have hReq : R₁ = R₂ := IsIntegerRouteFlow.eq_to_sink hsol R₁ R₂
    (hroute₁.nodup.sublist hinfR₁.sublist) (hroute₂.nodup.sublist hinfR₂.sublist)
    (by dsimp [R₁]; rw [← List.cons_append]; exact List.getLast?_concat)
    (by dsimp [R₂]; rw [← List.cons_append]; exact List.getLast?_concat)
    (hR_cust hroute₁ hCD₁) (hR_cust hroute₂ hCD₂)
    (fun e he ↦ hx₁ e (arcFinset_infix_subset hinfR₁ (mem_arcFinset_iff.mpr he)))
    (fun e he ↦ hx₂ e (arcFinset_infix_subset hinfR₂ (mem_arcFinset_iff.mpr he))) (by simp [R₁, R₂])
  exact hne (by rw [hr₁_eq, hr₂_eq, List.append_cancel_right hLeq]; exact congrArg (_ ++ ·) hReq)

/-- Active routes of an integer route flow traverse pairwise disjoint arc sets. -/
theorem StopInstance.IsIntegerRouteFlow.activeRoutes_pairwise_disjoint_arcs
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    (I.activeRoutes sol : Set (List V)).Pairwise fun r₁ r₂ ↦
      Disjoint (arcFinset r₁) (arcFinset r₂) :=
  I.pairwise_disjoint_arcs_of_customers (fun _ hr ↦ ((I.mem_activeRoutes_iff sol).mp hr).1)
    hsol.activeRoutes_pairwise_disjoint_customers

private lemma IsIntegerRouteFlow.not_customer_cycle {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {C : List V} (hne : C ≠ [])
    (_hnd : C.Nodup) (hcust : ∀ u ∈ C, u ∈ I.customers) (hx : ∀ e ∈ arcList C, sol.x e = 1)
    (hclose : sol.x (C.getLast hne, C.head hne) = 1) : False := by
  let U := C.toFinset; have hU : U ⊆ I.customers := fun u hu ↦ hcust u (List.mem_toFinset.mp hu)
  have hk₀ : C.head hne ∈ U := List.mem_toFinset.mpr (List.head_mem hne)
  have hout1 : ∀ u ∈ U, ∃ v ∈ U, sol.x (u, v) = 1 := fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    by_cases hlt : i + 1 < C.length
    · refine ⟨C[i + 1]'hlt, List.mem_toFinset.mpr (List.getElem_mem hlt), hx _ ?_⟩
      have hsplit : C = C.take i ++ [C[i]'hi, C[i + 1]'hlt] ++ C.drop (i + 2) := by
        have h1 := List.take_append_drop i C
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hlt] at h1
        conv_lhs => rw [← h1]
        simp [List.append_assoc]
      exact (arcList_infix_of_infix ⟨C.take i, C.drop (i + 2), hsplit.symm⟩).subset (by simp)
    · have hilast : C[i]'hi = C.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
      exact ⟨C.head hne, hk₀, hilast ▸ hclose⟩
  have hy1 : ∀ u ∈ U, sol.y u = 1 := fun u hu ↦
    let ⟨_, _, huv⟩ := hout1 u hu; ((IsIntegerRouteFlow.unique_pred_succ hsol (hU hu)).2 _ huv).1
  have hsum_ge : (U.card : ℝ) ≤ ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) := by
    calc (U.card : ℝ) = ∑ _i ∈ U, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) := Finset.sum_le_sum fun i hi ↦ by
          obtain ⟨j, hj, hij⟩ := hout1 i hi
          exact hij ▸ Finset.single_le_sum (fun a _ ↦ hsol.x_nonneg (i, a)) hj
  have hsec := (I.satisfiesSubtourElim_iff sol).mp
    ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.2.2 U hU (C.head hne) hk₀
  have hsum_y : ∑ i ∈ U, sol.y i = (U.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hy1 i hi]; simp
  linarith [hy1 (C.head hne) hk₀]

private lemma IsIntegerRouteFlow.extend_to_sink {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) :
    ∀ (n : ℕ) {p : List V} (hp : p ≠ []), p.Nodup → (∀ u ∈ p, u ∈ I.customers) →
      (∀ e ∈ arcList p, sol.x e = 1) → sol.y (p.getLast hp) = 1 →
      Fintype.card V - p.length ≤ n →
      ∃ q : List V, (∀ u ∈ q, u ∈ I.customers) ∧ (p ++ q ++ [I.sink]).Nodup ∧
        (∀ e ∈ arcList (p ++ q ++ [I.sink]), sol.x e = 1) := by
  intro n; induction n with
  | zero =>
    intro p _ hnd hcust _ _ hrem
    have hlt : p.length < Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hall ↦
        (I.mem_customers_iff.mp (hcust I.sink (List.mem_toFinset.mp (hall (Finset.mem_univ _))))).2
          rfl⟩
    omega
  | succ n ih =>
    intro p hp hnd hcust hx hy hrem
    obtain ⟨_, _, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
    rw [I.satisfiesDepotBoundary_iff] at hbnd
    let u := p.getLast hp; have hu_cust := hcust u (List.getLast_mem hp)
    obtain ⟨v, _, hv_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [(IsIntegerRouteFlow.sum_in_out hsol hu_cust).2, hy]; norm_num :
        ∑ v : V, sol.x (u, v) ≠ 0)
    have huv : sol.x (u, v) = 1 := (hsol.x_eq_zero_or_one fun h ↦
      (I.mem_customers_iff.mp hu_cust).1 (congrArg Prod.fst h)).resolve_left hv_ne0
    have hv_ne_src : v ≠ I.source := fun h ↦ by
      rw [h, (hbnd.1 u).1] at huv; norm_num at huv
    by_cases hv_snk : v = I.sink
    · subst hv_snk; refine ⟨[], (fun _ h ↦ nomatch h), ?_, ?_⟩
      · rw [List.append_nil]
        exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx_p y hy_s heq ↦ by
          subst heq; simp only [List.mem_singleton] at hy_s
          exact (I.mem_customers_iff.mp (hcust x hx_p)).2 hy_s⟩
      · rw [List.append_nil, arcList_append hp (List.cons_ne_nil I.sink [])]
        intro e he; simp only [arcList_singleton, List.append_nil, List.mem_append,
          List.mem_singleton] at he
        exact he.elim (hx e) fun h ↦ h ▸ huv
    · have hv_cust := I.mem_customers_iff.mpr ⟨hv_ne_src, hv_snk⟩
      have hyv : sol.y v = 1 := ((IsIntegerRouteFlow.unique_pred_succ hsol hv_cust).1 u huv).1
      have hv_not : v ∉ p := fun hvp ↦ by
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hvp
        have hC_last : (v :: B).getLast (List.cons_ne_nil v B) = u := by simp [u, hAB]
        exact IsIntegerRouteFlow.not_customer_cycle hsol (List.cons_ne_nil v B)
          (hnd.sublist (List.IsInfix.sublist ⟨A, [], by simp [hAB]⟩))
          (fun z hz ↦ hcust z (hAB ▸ List.mem_append_right A hz))
          (fun e he ↦ hx e ((arcList_infix_of_infix ⟨A, [], by simp [hAB]⟩).subset he))
          (by simpa [hC_last] using huv)
      have hp'_nd : (p ++ [v]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton v,
        fun x hxp y hyv' heq ↦ hv_not (by
          simp only [List.mem_singleton] at hyv'; exact hyv' ▸ heq ▸ hxp)⟩
      have hp'_arc : arcList (p ++ [v]) = arcList p ++ [(u, v)] := by
        rw [arcList_append hp (List.cons_ne_nil v [])]; simp [u]
      obtain ⟨q, hqc, hqnd, hqx⟩ := ih (by simp) hp'_nd
        (fun z hz ↦ (List.mem_append.mp hz).elim (hcust z) fun h ↦ by
          simp only [List.mem_singleton] at h; exact h ▸ hv_cust)
        (fun e he ↦ by rw [hp'_arc, List.mem_append, List.mem_singleton] at he
                       exact he.elim (hx e) fun h ↦ h ▸ huv)
        (by simpa using hyv) (by simp only [List.length_append, List.length_singleton]; omega)
      exact ⟨v :: q, fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hv_cust) (hqc z),
        by simpa [List.append_assoc] using hqnd, by simpa [List.append_assoc] using hqx⟩

private lemma IsIntegerRouteFlow.extend_from_source {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) :
    ∀ (n : ℕ) {w : List V} (hw : w ≠ []), (w ++ [I.sink]).Nodup →
      (∀ u ∈ w, u ∈ I.customers) → (∀ e ∈ arcList (w ++ [I.sink]), sol.x e = 1) →
      sol.y (w.head hw) = 1 → Fintype.card V - w.length ≤ n →
      ∃ q₀ : List V, I.IsCustomerPath (q₀ ++ w) ∧
        ∀ e ∈ arcFinset (I.routeOfCustomerPath (q₀ ++ w)), sol.x e = 1 := by
  intro n; induction n with
  | zero =>
    intro w _ hnd hcust _ _ hrem
    have hlt : w.length < Fintype.card V := by
      rw [← List.toFinset_card_of_nodup (List.nodup_append.mp hnd).1, ← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hall ↦
        (I.mem_customers_iff.mp
          (hcust I.source (List.mem_toFinset.mp (hall (Finset.mem_univ _))))).1 rfl⟩
    omega
  | succ n ih =>
    intro w hw hnd hcust hx hy hrem
    obtain ⟨_, _, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
    rw [I.satisfiesDepotBoundary_iff] at hbnd
    let u := w.head hw; have hu_cust := hcust u (List.head_mem hw)
    obtain ⟨a, _, ha_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [(IsIntegerRouteFlow.sum_in_out hsol hu_cust).1, hy]; norm_num :
        ∑ a : V, sol.x (a, u) ≠ 0)
    have hau : sol.x (a, u) = 1 := (hsol.x_eq_zero_or_one fun h ↦
      (I.mem_customers_iff.mp hu_cust).2 (congrArg Prod.snd h)).resolve_left ha_ne0
    have ha_ne_snk : a ≠ I.sink := fun h ↦ by
      rw [h, (hbnd.1 u).2.1] at hau; norm_num at hau
    by_cases ha_src : a = I.source
    · subst ha_src
      refine ⟨[], by simpa using I.isCustomerPath_iff.mpr ⟨isDirectedPath_stopDigraph_iff.mpr
        ⟨hw, (List.nodup_append.mp hnd).1⟩,
        fun h ↦ (I.mem_customers_iff.mp (hcust _ h)).1 rfl,
        fun h ↦ (I.mem_customers_iff.mp (hcust _ h)).2 rfl⟩, fun e he ↦ ?_⟩
      rw [List.nil_append, I.routeOfCustomerPath_def, mem_arcFinset_iff, List.append_assoc,
        List.singleton_append] at he
      cases w with | nil => exact absurd rfl hw | cons x xs =>
        rw [List.cons_append, arcList_cons_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ hau) (hx e)
    · have ha_cust := I.mem_customers_iff.mpr ⟨ha_src, ha_ne_snk⟩
      have hya : sol.y a = 1 := ((IsIntegerRouteFlow.unique_pred_succ hsol ha_cust).2 u hau).1
      have ha_not : a ∉ w := fun haw ↦ by
        obtain ⟨A, B, hAB⟩ := List.append_of_mem haw
        let C := A ++ [a]; have hC_ne : C ≠ [] := by simp [C]
        have hC_head : C.head hC_ne = u := by
          cases A <;> simp [C, u, hAB]
        have hinfC : C <:+: w := ⟨[], B, by simp [C, List.append_assoc, hAB]⟩
        exact IsIntegerRouteFlow.not_customer_cycle hsol hC_ne
          ((List.nodup_append.mp hnd).1.sublist hinfC.sublist)
          (fun z hz ↦ hcust z (hinfC.subset hz))
          (fun e he ↦ hx e ((arcList_infix_of_infix
            (hinfC.trans ⟨[], [I.sink], by simp⟩)).subset he))
          (by simpa [C, hC_head] using hau)
      have hw'_nd : ((a :: w) ++ [I.sink]).Nodup := by
        rw [List.cons_append, List.nodup_cons]
        exact ⟨fun h ↦ (List.mem_append.mp h).elim ha_not fun hs ↦ ha_ne_snk (by simpa using hs),
          hnd⟩
      have hw'_arc : ∀ e ∈ arcList ((a :: w) ++ [I.sink]), sol.x e = 1 := by
        cases w with | nil => exact absurd rfl hw | cons x xs =>
          intro e he
          rw [List.cons_append, List.cons_append, arcList_cons_cons, List.mem_cons] at he
          exact he.elim (fun h ↦ h ▸ hau) (hx e)
      obtain ⟨q₀, hcp, hrx⟩ := ih (List.cons_ne_nil a w) hw'_nd
        (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ ha_cust) (hcust z))
        hw'_arc hya (by simp only [List.length_cons]; omega)
      exact ⟨q₀ ++ [a], by simpa [List.append_assoc] using hcp,
        by simpa [List.append_assoc] using hrx⟩

/-- Any customer path whose arcs have `x = 1` and whose head customer has `y = 1` is performed
by an active route of the integer route flow. -/
theorem StopInstance.IsIntegerRouteFlow.exists_activeRoute_performsPath {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {w : List V}
    (hw : I.IsCustomerPath w) (hx : ∀ e ∈ arcFinset w, sol.x e = 1)
    (hy : sol.y (w.head (I.isCustomerPath_iff.mp hw).1.ne_nil) = 1) :
    ∃ r ∈ I.activeRoutes sol, I.PerformsPath r w := by
  obtain ⟨hw_dir, hw_ns, hw_nt⟩ := I.isCustomerPath_iff.mp hw
  have hw_cust : ∀ u ∈ w, u ∈ I.customers := fun u hu ↦
    I.mem_customers_iff.mpr ⟨fun h ↦ hw_ns (h ▸ hu), fun h ↦ hw_nt (h ▸ hu)⟩
  have hy_last : sol.y (w.getLast hw_dir.ne_nil) = 1 := by
    obtain ⟨a, xs, hw_eq⟩ := List.exists_cons_of_ne_nil hw_dir.ne_nil
    cases xs with
    | nil => simpa [hw_eq] using hy
    | cons b bs =>
      let p := a :: b :: bs; have hp_ne : p.dropLast ≠ [] := by simp [p]
      have harc : (p.dropLast.getLast hp_ne, p.getLast (List.cons_ne_nil a _)) ∈ arcFinset p :=
        mem_arcFinset_iff.mpr (by
          have hdl : arcList p =
              arcList (p.dropLast ++ [p.getLast (List.cons_ne_nil a (b :: bs))]) :=
            congrArg arcList (List.dropLast_append_getLast (List.cons_ne_nil a (b :: bs))).symm
          rw [hdl, arcList_append hp_ne (List.cons_ne_nil _ [])]; simp)
      have hlast_mem : p.getLast (List.cons_ne_nil a _) ∈ w := hw_eq ▸ List.getLast_mem _
      have hx_arc : sol.x (p.dropLast.getLast hp_ne, p.getLast (List.cons_ne_nil a _)) = 1 :=
        hx _ (hw_eq ▸ harc)
      simpa [p, hw_eq] using ((IsIntegerRouteFlow.unique_pred_succ hsol (hw_cust _ hlast_mem)).1 _
        hx_arc).1
  obtain ⟨q, hqc, hqnd, hqx⟩ := IsIntegerRouteFlow.extend_to_sink hsol (Fintype.card V)
    hw_dir.ne_nil hw_dir.nodup hw_cust (fun e he ↦ hx e (mem_arcFinset_iff.mpr he)) hy_last
    (by omega)
  have hwq_ne : w ++ q ≠ [] := List.append_ne_nil_of_left_ne_nil hw_dir.ne_nil q
  obtain ⟨q₀, hcp, hrx⟩ := IsIntegerRouteFlow.extend_from_source hsol (Fintype.card V) hwq_ne
    (by simpa [List.append_assoc] using hqnd)
    (fun z hz ↦ (List.mem_append.mp hz).elim (hw_cust z) (hqc z))
    (by simpa [List.append_assoc] using hqx)
    (by rw [List.head_append_of_ne_nil hw_dir.ne_nil]; exact hy) (by omega)
  refine ⟨I.routeOfCustomerPath (q₀ ++ (w ++ q)), (I.mem_activeRoutes_iff sol).mpr
    ⟨I.isNonEmptyRoute_routeOfCustomerPath (by simpa [List.append_assoc] using hcp),
      by simpa [List.append_assoc] using hrx⟩,
    (I.performsPath_iff_infix_pathInterior
      (I.isRoute_routeOfCustomerPath (by simpa [List.append_assoc] using hcp)) hw).mpr
      (by rw [I.pathInterior_routeOfCustomerPath]; exact ⟨q₀, q, by simp [List.append_assoc]⟩)⟩

/-- Customer `k` has `sol.y k = 1` iff some active route visits `k`. -/
theorem StopInstance.IsIntegerRouteFlow.y_eq_one_iff {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {k : V} (hk : k ∈ I.customers) :
    sol.y k = 1 ↔ ∃ r ∈ I.activeRoutes sol, k ∈ I.customerFinset r := by
  refine ⟨fun hy ↦ ?_, fun ⟨r, hr, hkr⟩ ↦ ?_⟩
  · have hkc := I.mem_customers_iff.mp hk
    have hcp : I.IsCustomerPath [k] := I.isCustomerPath_iff.mpr ⟨isDirectedPath_stopDigraph_iff.mpr
      ⟨List.cons_ne_nil k [], List.nodup_singleton k⟩,
      by simp [hkc.1.symm], by simp [hkc.2.symm]⟩
    obtain ⟨r, hr, hperf⟩ := hsol.exists_activeRoute_performsPath hcp (by simp) (by simpa using hy)
    exact ⟨r, hr, I.mem_customerFinset_iff.mpr
      ⟨(I.performsPath_iff.mp hperf).2.2.subset (List.mem_singleton_self k), hkc.1, hkc.2⟩⟩
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem (I.mem_customerFinset_iff.mp hkr).1
    have hroute := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    cases B with
    | nil =>
      have hlast : r.getLast? = some k := by simp [hAB]
      exact absurd (Option.some.inj (hlast.symm.trans hroute.getLast?_eq))
        (I.mem_customerFinset_iff.mp hkr).2.2
    | cons v bs =>
      have hkv : (k, v) ∈ arcFinset r := arcFinset_infix_subset
        (⟨A, bs, by simpa [List.append_assoc] using hAB.symm⟩ : [k, v] <:+: r) (by simp)
      exact ((IsIntegerRouteFlow.unique_pred_succ hsol hk).2 v
        (((I.mem_activeRoutes_iff sol).mp hr).2 (k, v) hkv)).1

/-- Non-`(source, sink)` arc `e` has `sol.x e = 1` iff `e` lies on some active route. -/
theorem StopInstance.IsIntegerRouteFlow.x_eq_one_iff {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {e : V × V}
    (_he : e ∈ fullArcFinset V) (hne : e ≠ (I.source, I.sink)) :
    sol.x e = 1 ↔ ∃ r ∈ I.activeRoutes sol, e ∈ arcFinset r := by
  refine ⟨fun hx1 ↦ ?_, fun ⟨r, hr, her⟩ ↦ ((I.mem_activeRoutes_iff sol).mp hr).2 e her⟩
  obtain ⟨_, _, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  rw [I.satisfiesDepotBoundary_iff] at hbnd
  rcases e with ⟨u, v⟩
  have hu_ne_snk : u ≠ I.sink := fun h ↦ by subst h; rw [(hbnd.1 v).2.1] at hx1; norm_num at hx1
  have hv_ne_src : v ≠ I.source := fun h ↦ by subst h; rw [(hbnd.1 u).1] at hx1; norm_num at hx1
  by_cases hu_src : u = I.source
  · subst hu_src
    have hv_cust := I.mem_customers_iff.mpr ⟨hv_ne_src, fun h ↦ hne (congrArg (I.source, ·) h)⟩
    obtain ⟨r, hr, hvr⟩ := (hsol.y_eq_one_iff hv_cust).mp
      (((IsIntegerRouteFlow.unique_pred_succ hsol hv_cust).1 I.source hx1).1)
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (I.mem_customerFinset_iff.mp hvr).1
    have hroute := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    have hA_ne : A ≠ [] := fun h0 ↦ hv_ne_src (by simpa [h0, hAB] using hroute.head?_eq)
    let a := A.getLast hA_ne
    have hav : (a, v) ∈ arcFinset r := mem_arcFinset_iff.mpr (by
      rw [hAB, arcList_append hA_ne (List.cons_ne_nil v B)]; simp [a])
    exact ⟨r, hr, ((IsIntegerRouteFlow.unique_pred_succ hsol hv_cust).1 I.source hx1).2 a
      (((I.mem_activeRoutes_iff sol).mp hr).2 (a, v) hav) ▸ hav⟩
  · have hu_cust := I.mem_customers_iff.mpr ⟨hu_src, hu_ne_snk⟩
    obtain ⟨r, hr, hur⟩ := (hsol.y_eq_one_iff hu_cust).mp
      (((IsIntegerRouteFlow.unique_pred_succ hsol hu_cust).2 v hx1).1)
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (I.mem_customerFinset_iff.mp hur).1
    have hroute := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    cases B with
    | nil =>
      have hlast : r.getLast? = some u := by simp [hAB]
      exact absurd (Option.some.inj (hlast.symm.trans hroute.getLast?_eq)) hu_ne_snk
    | cons b bs =>
      have hub : (u, b) ∈ arcFinset r := arcFinset_infix_subset
        (⟨A, bs, by simpa [List.append_assoc] using hAB.symm⟩ : [u, b] <:+: r) (by simp)
      exact ⟨r, hr, ((IsIntegerRouteFlow.unique_pred_succ hsol hu_cust).2 v hx1).2 b
        (((I.mem_activeRoutes_iff sol).mp hr).2 (u, b) hub) ▸ hub⟩

omit [Fintype V] in
private lemma firstCustomer?_eq_some_iff_source_arc {I : StopInstance V} {r : List V}
    (hr : I.IsNonEmptyRoute r) {k : V} :
    firstCustomer? r = some k ↔ (I.source, k) ∈ arcFinset r := by
  obtain ⟨hroute, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  rw [firstCustomer?_def]; set w := Digraph.pathInterior r
  have hr_eq : r = I.source :: (w ++ [I.sink]) := by
    simpa [w, List.append_assoc] using hroute.eq_cons_pathInterior_concat
  have hnd : (I.source :: (w ++ [I.sink])).Nodup := hr_eq ▸ hroute.nodup
  cases h : w with
  | nil => exact absurd h hw_ne
  | cons a ws =>
    simp only [List.head?_cons, Option.some.injEq]
    have harc_iff : (I.source, k) ∈ arcFinset r ↔
        (I.source, k) ∈ arcList (I.source :: a :: (ws ++ [I.sink])) := by
      rw [mem_arcFinset_iff, hr_eq, h, List.cons_append]
    have hnd' : (I.source :: a :: (ws ++ [I.sink])).Nodup := by simpa [h] using hnd
    rw [harc_iff, arcList_cons_cons, List.mem_cons]
    refine ⟨fun heq ↦ .inl (congrArg (I.source, ·) heq.symm), fun hmem ↦ ?_⟩
    rcases hmem with heq | htail
    · exact (Prod.mk.inj heq).2.symm
    · exact absurd (mem_of_mem_arcList htail).1 (List.nodup_cons.mp hnd').1

/-- Depot-to-customer arc `(source, k)` has `sol.x = 1` iff an active route starts at `k`. -/
theorem StopInstance.IsIntegerRouteFlow.x_source_customer_eq_one_iff_exists {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {k : V} (hk : k ∈ I.customers) :
    sol.x (I.source, k) = 1 ↔ ∃ r ∈ I.activeRoutes sol, firstCustomer? r = some k := by
  have hkc := I.mem_customers_iff.mp hk
  rw [hsol.x_eq_one_iff (mem_fullArcFinset_iff.mpr hkc.1.symm)
    (fun h ↦ hkc.2 (Prod.mk.inj h).2)]
  exact ⟨fun ⟨r, hr, harc⟩ ↦ ⟨r, hr, (firstCustomer?_eq_some_iff_source_arc
    ((I.mem_activeRoutes_iff sol).mp hr).1).mpr harc⟩,
    fun ⟨r, hr, hf⟩ ↦ ⟨r, hr, (firstCustomer?_eq_some_iff_source_arc
      ((I.mem_activeRoutes_iff sol).mp hr).1).mp hf⟩⟩

/-- Depot-to-customer arc `(source, k)` has `sol.x = 1` iff a unique active route has first
customer `k`. -/
theorem StopInstance.IsIntegerRouteFlow.x_source_customer_eq_one_iff {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {k : V} (hk : k ∈ I.customers) :
    sol.x (I.source, k) = 1 ↔ ∃! r, r ∈ I.activeRoutes sol ∧ firstCustomer? r = some k := by
  rw [hsol.x_source_customer_eq_one_iff_exists hk]
  refine ⟨fun ⟨r, hr, hf⟩ ↦ ⟨r, ⟨hr, hf⟩, fun r' ⟨hr', hf'⟩ ↦ ?_⟩,
    fun ⟨r, ⟨hr, hf⟩, _⟩ ↦ ⟨r, hr, hf⟩⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hsol.activeRoutes_pairwise_disjoint_arcs hr' hr hne)
    ((firstCustomer?_eq_some_iff_source_arc ((I.mem_activeRoutes_iff sol).mp hr').1).mp hf')
    ((firstCustomer?_eq_some_iff_source_arc ((I.mem_activeRoutes_iff sol).mp hr).1).mp hf)

/-- Active route count plus empty-route variable equals `I.fleetSize`. -/
theorem StopInstance.IsIntegerRouteFlow.card_activeRoutes_add_empty {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    ((I.activeRoutes sol).card : ℝ) + sol.x (I.source, I.sink) = (I.fleetSize : ℝ) := by
  have hstart := ((I.satisfiesStartEnd_iff sol).mp ((I.isIntegerRouteFlow_iff sol).mp hsol).1).1
  have hss : (I.source, I.sink) ∈ (fullArcFinset V).filter (·.1 = I.source) :=
    Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr I.source_ne_sink, rfl⟩
  rw [← Finset.add_sum_erase _ _ hss] at hstart
  have hbij_cust : ∑ e ∈ ((fullArcFinset V).filter (·.1 = I.source)).erase (I.source, I.sink),
      sol.x e = ∑ k ∈ I.customers, sol.x (I.source, k) := by
    refine (Finset.sum_bij (fun k _ ↦ (I.source, k)) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun ⟨u, k⟩ he ↦ ?_) fun _ _ ↦ rfl).symm
    · have hkc := I.mem_customers_iff.mp hk
      exact Finset.mem_erase.mpr ⟨fun h ↦ hkc.2 (Prod.mk.inj h).2,
        Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hkc.1.symm, rfl⟩⟩
    · obtain ⟨hne_ss, hf⟩ := Finset.mem_erase.mp he; obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp hf
      exact ⟨k, I.mem_customers_iff.mpr ⟨(mem_fullArcFinset_iff.mp hfull).symm,
        fun h ↦ hne_ss (congrArg (I.source, ·) h)⟩, rfl⟩
  have hsum_card : ∑ k ∈ I.customers, sol.x (I.source, k) =
      ((I.customers.filter fun k ↦ sol.x (I.source, k) = 1).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases hsol.x_eq_zero_or_one fun h ↦ (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2
      with h | h <;> (rw [h]; norm_num)
  have hcard_eq : (I.activeRoutes sol).card =
      (I.customers.filter fun k ↦ sol.x (I.source, k) = 1).card := by
    refine Finset.card_bij (fun r hr ↦ (Digraph.pathInterior r).head
      (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol).mp hr).1).2)
      (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) fun k hk ↦ ?_
    · obtain ⟨hroute, hw_ne⟩ :=
        I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp ((I.mem_activeRoutes_iff sol).mp hr).1
      have hc : (Digraph.pathInterior r).head hw_ne ∈ I.customers :=
        I.customerFinset_subset_customers r
          (by rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]; exact List.head_mem hw_ne)
      exact Finset.mem_filter.mpr ⟨hc, (hsol.x_source_customer_eq_one_iff_exists hc).mpr
        ⟨r, hr, by rw [firstCustomer?_def, List.head?_eq_some_head hw_ne]⟩⟩
    · have hw₁ := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp
        ((I.mem_activeRoutes_iff sol).mp hr₁).1).2
      have hw₂ := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp
        ((I.mem_activeRoutes_iff sol).mp hr₂).1).2
      have hc : (Digraph.pathInterior r₁).head hw₁ ∈ I.customers :=
        I.customerFinset_subset_customers r₁ (by
          rw [I.customerFinset_isRoute (I.isNonEmptyRoute_iff.mp
            ((I.mem_activeRoutes_iff sol).mp hr₁).1).1, mem_nodeFinset_iff]
          exact List.head_mem hw₁)
      obtain ⟨_, _, hu⟩ := (hsol.x_source_customer_eq_one_iff hc).mp
        ((hsol.x_source_customer_eq_one_iff_exists hc).mpr
          ⟨r₁, hr₁, by rw [firstCustomer?_def, List.head?_eq_some_head hw₁]⟩)
      exact (hu r₁ ⟨hr₁, by rw [firstCustomer?_def, List.head?_eq_some_head hw₁]⟩).trans
        (hu r₂ ⟨hr₂, by rw [firstCustomer?_def, List.head?_eq_some_head hw₂, ← heq]⟩).symm
    · obtain ⟨hkc, hx1⟩ := Finset.mem_filter.mp hk
      obtain ⟨r, hr, hfc⟩ := (hsol.x_source_customer_eq_one_iff_exists hkc).mp hx1
      rw [firstCustomer?_def] at hfc
      have hw := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp
        ((I.mem_activeRoutes_iff sol).mp hr).1).2
      exact ⟨r, hr, Option.some.inj ((List.head?_eq_some_head hw).symm.trans hfc)⟩
  linarith [hstart, hbij_cust, hsum_card, congrArg (Nat.cast (R := ℝ)) hcard_eq]

/-- An integer route flow activates at most `I.fleetSize` non-empty routes. -/
theorem StopInstance.IsIntegerRouteFlow.card_activeRoutes_le_fleetSize {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    (I.activeRoutes sol).card ≤ I.fleetSize := by
  have hint := (I.satisfiesIntDomains_iff sol).mp ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.1
  obtain ⟨m₀, hm₀⟩ := hint.2.2.2
  have h := hsol.card_activeRoutes_add_empty; rw [hm₀] at h
  exact (by omega : (I.activeRoutes sol).card ≤ (I.activeRoutes sol).card + m₀).trans_eq
    (Nat.cast_injective (R := ℝ) (by push_cast; exact h))

/-- For any customer subset `S`, the induced arc sum `∑ i ∈ S, ∑ j ∈ S, sol.x (i, j)` is a
natural number. -/
theorem StopInstance.IsIntegerRouteFlow.sum_subsquare_natCast {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {S : Finset V}
    (hS : S ⊆ I.customers) :
    ∃ m : ℕ, ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = (m : ℝ) := by
  refine ⟨((S ×ˢ S).filter fun e ↦ sol.x e = 1).card, ?_⟩
  rw [← Finset.sum_product', Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases hsol.x_eq_zero_or_one fun h ↦ (I.mem_customers_iff.mp (hS (Finset.mem_product.mp he).1)).1
    (congrArg Prod.fst h) with h | h <;> simp [h]

/-- On any nonempty customer subset `S`, `∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≤ S.card - 1`. -/
theorem StopInstance.IsIntegerRouteFlow.sum_subsquare_le_card_sub_one {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {S : Finset V}
    (hS : S ⊆ I.customers) (hne : S.Nonempty) :
    ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≤ (S.card : ℝ) - 1 := by
  by_cases hex : ∃ k ∈ S, sol.y k = 1
  · obtain ⟨k, hk, hyk⟩ := hex
    have hsec := (I.satisfiesSubtourElim_iff sol).mp
      ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.2.2 S hS k hk
    have hyle : ∑ i ∈ S, sol.y i ≤ (S.card : ℝ) := by
      calc ∑ i ∈ S, sol.y i ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rcases hsol.y_eq_zero_or_one i with h | h <;> linarith
        _ = (S.card : ℝ) := by simp
    linarith
  · push Not at hex
    have h0 : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = 0 := Finset.sum_eq_zero fun i hi ↦
      Finset.sum_eq_zero fun j _ ↦ by
        have hy0 := (hsol.y_eq_zero_or_one i).resolve_right (hex i hi)
        have hle : sol.x (i, j) ≤ sol.y i := by
          rw [← (IsIntegerRouteFlow.sum_in_out hsol (hS hi)).2]
          exact Finset.single_le_sum (fun a _ ↦ hsol.x_nonneg (i, a)) (Finset.mem_univ j)
        exact le_antisymm (hle.trans hy0.le) (hsol.x_nonneg (i, j))
    have hpos : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hne.card_pos
    linarith

/-- For any nonempty customer subset `S`, `∑_{S×S} sol.x = S.card - 1` together with at least one
visited vertex in `S` holds iff an active route visits `S` consecutively. -/
theorem StopInstance.IsIntegerRouteFlow.sum_subsquare_eq_sub_one_visit_iff
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    {S : Finset V} (hS : S ⊆ I.customers) (hne : S.Nonempty) :
    (∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = (S.card : ℝ) - 1 ∧ ∃ k ∈ S, sol.y k = 1) ↔
      ∃ r ∈ I.activeRoutes sol, ∃ w : List V, I.PerformsPath r w ∧ nodeFinset w = S := by
  have hne_s : S.Nonempty := hne
  constructor
  · rintro ⟨heq, k₀, hk₀S, hy_k0⟩
    obtain ⟨_, _, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
    rw [I.satisfiesDepotBoundary_iff] at hbnd
    obtain ⟨r, hr, hk₀r⟩ := (hsol.y_eq_one_iff (hS hk₀S)).mp hy_k0
    let T := S ∩ I.customerFinset r; let U := S \ I.customerFinset r
    have hTne : T.Nonempty := ⟨k₀, Finset.mem_inter.mpr ⟨hk₀S, hk₀r⟩⟩
    have hroute_mem : ∀ {i j}, i ∈ S → j ∈ S → sol.x (i, j) ≠ 0 →
        ∃ r' ∈ I.activeRoutes sol, i ∈ I.customerFinset r' ∧ j ∈ I.customerFinset r' ∧
          (i, j) ∈ arcFinset r' := by
      intro i j hi hj hne0
      have hij_ne : (i, j) ≠ (I.source, I.sink) := fun h ↦
        (I.mem_customers_iff.mp (hS hi)).1 (congrArg Prod.fst h)
      have hij1 : sol.x (i, j) = 1 := (hsol.x_eq_zero_or_one hij_ne).resolve_left hne0
      have hfull : (i, j) ∈ fullArcFinset V := mem_fullArcFinset_iff.mpr fun h ↦ by
        dsimp at h; subst h; rw [(hbnd.1 i).2.2] at hij1; norm_num at hij1
      obtain ⟨r', hr', hij_r'⟩ := (hsol.x_eq_one_iff hfull hij_ne).mp hij1
      have hm := mem_of_mem_arcList (mem_arcFinset_iff.mp hij_r')
      exact ⟨r', hr',
        I.mem_customerFinset_iff.mpr ⟨hm.1, (I.mem_customers_iff.mp (hS hi)).1,
          (I.mem_customers_iff.mp (hS hi)).2⟩,
        I.mem_customerFinset_iff.mpr ⟨hm.2, (I.mem_customers_iff.mp (hS hj)).1,
          (I.mem_customers_iff.mp (hS hj)).2⟩, hij_r'⟩
    have hcross : ∀ i ∈ S, ∀ j ∈ S, ¬(i ∈ T ∧ j ∈ T) → ¬(i ∈ U ∧ j ∈ U) → sol.x (i, j) = 0 := by
      intro i hi j hj hnotT hnotU; by_contra hne0
      obtain ⟨r', hr', hir', hjr', _⟩ := hroute_mem hi hj hne0
      by_cases hir : i ∈ I.customerFinset r
      · have hrr' : r' = r := by_contra fun hne_r ↦ Finset.disjoint_left.mp
          (hsol.activeRoutes_pairwise_disjoint_customers hr' hr hne_r) hir' hir
        exact hnotT ⟨Finset.mem_inter.mpr ⟨hi, hir⟩, Finset.mem_inter.mpr ⟨hj, hrr' ▸ hjr'⟩⟩
      · by_cases hjr : j ∈ I.customerFinset r
        · have hrr' : r' = r := by_contra fun hne_r ↦ Finset.disjoint_left.mp
            (hsol.activeRoutes_pairwise_disjoint_customers hr' hr hne_r) hjr' hjr
          exact hir (hrr' ▸ hir')
        · exact hnotU ⟨Finset.mem_sdiff.mpr ⟨hi, hir⟩, Finset.mem_sdiff.mpr ⟨hj, hjr⟩⟩
    have hsplit_sum : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) =
        (∑ i ∈ T, ∑ j ∈ T, sol.x (i, j)) + ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) := by
      have hdisj_TU : Disjoint (T ×ˢ T) (U ×ˢ U) := Finset.disjoint_left.mpr fun e heT heU ↦
        (Finset.mem_sdiff.mp (Finset.mem_product.mp heU).1).2
          (Finset.mem_inter.mp (Finset.mem_product.mp heT).1).2
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product',
        ← Finset.sum_union hdisj_TU]
      refine (Finset.sum_subset (Finset.union_subset
        (Finset.product_subset_product Finset.inter_subset_left Finset.inter_subset_left)
        (Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset))
        fun ⟨i, j⟩ hij hnot ↦ hcross i (Finset.mem_product.mp hij).1
          j (Finset.mem_product.mp hij).2
          (fun h ↦ hnot (Finset.mem_union.mpr (.inl (Finset.mem_product.mpr h))))
          (fun h ↦ hnot (Finset.mem_union.mpr (.inr (Finset.mem_product.mpr h))))).symm
    have hU_empty : U = ∅ := by
      by_contra hUne
      have hleT := hsol.sum_subsquare_le_card_sub_one (Finset.inter_subset_left.trans hS) hTne
      have hleU := hsol.sum_subsquare_le_card_sub_one (Finset.sdiff_subset.trans hS)
        (Finset.nonempty_iff_ne_empty.mpr hUne)
      have hcard_TU : (T.card : ℝ) + (U.card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast Finset.card_inter_add_card_sdiff S (I.customerFinset r)
      linarith
    have hS_sub_r : S ⊆ I.customerFinset r := Finset.sdiff_eq_empty_iff_subset.mp hU_empty
    have hroute := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    let L := Digraph.pathInterior r
    have hL_nd : L.Nodup := hroute.nodup.sublist
      (List.IsInfix.sublist ⟨[I.source], [I.sink], by
        simpa [L, List.append_assoc] using hroute.eq_cons_pathInterior_concat.symm⟩)
    have hS_sub_L : S ⊆ L.toFinset := by
      have hcf := I.customerFinset_isRoute hroute; rw [nodeFinset_def] at hcf; exact hcf ▸ hS_sub_r
    have hsum_eq_arc : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) =
        (((arcList L).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S).length : ℝ) := by
      rw [← sum_subsquare_indicator_eq_filter_length hL_nd S]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hij_L
      · exact ((I.mem_activeRoutes_iff sol).mp hr).2 (i, j)
          (arcFinset_infix_subset ⟨[I.source], [I.sink], hroute.eq_cons_pathInterior_concat.symm⟩
            hij_L)
      · by_contra hne0
        obtain ⟨r', hr', hir', _, hij_r'⟩ := hroute_mem hi hj hne0
        have hrr' : r' = r := by_contra fun hne_r ↦ Finset.disjoint_left.mp
          (hsol.activeRoutes_pairwise_disjoint_customers hr' hr hne_r) hir' (hS_sub_r hi)
        subst hrr'
        have harc_r := mem_arcFinset_iff.mp hij_r'
        have hL_ne : L ≠ [] := fun h0 ↦ by
          rw [h0, List.toFinset_nil] at hS_sub_L
          exact hne_s.ne_empty (Finset.subset_empty.mp hS_sub_L)
        rw [hroute.eq_cons_pathInterior_concat, List.append_assoc,
          arcList_append (List.cons_ne_nil I.source [])
            (List.append_ne_nil_of_left_ne_nil hL_ne _),
          arcList_append hL_ne (List.cons_ne_nil I.sink [])] at harc_r
        simp only [arcList_singleton, List.nil_append, List.append_nil, List.mem_cons,
          List.mem_append, List.getLast_singleton, List.head_append_of_ne_nil hL_ne,
          List.head_cons, List.mem_nil_iff, or_false] at harc_r
        rcases harc_r with h1 | hmid | h2
        · exact (I.mem_customers_iff.mp (hS hi)).1 (congrArg Prod.fst h1)
        · exact hij_L (mem_arcFinset_iff.mpr hmid)
        · exact (I.mem_customers_iff.mp (hS hj)).2 (congrArg Prod.snd h2)
    have hlen_eq : ((arcList L).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S).length = S.card - 1 := by
      apply Nat.cast_injective (R := ℝ)
      rw [← hsum_eq_arc, heq, Nat.cast_sub hne_s.card_pos, Nat.cast_one]
    obtain ⟨w, hw_ne, hw_inf, hw_set⟩ :=
      nodup_infix_of_arcList_subsquare_eq L hL_nd S hS_sub_L hne_s hlen_eq
    have hw_cp : I.IsCustomerPath w := I.isCustomerPath_iff.mpr ⟨isDirectedPath_stopDigraph_iff.mpr
      ⟨hw_ne, hL_nd.sublist hw_inf.sublist⟩,
      fun h ↦ (I.mem_customers_iff.mp (hS (hw_set ▸ List.mem_toFinset.mpr h))).1 rfl,
      fun h ↦ (I.mem_customers_iff.mp (hS (hw_set ▸ List.mem_toFinset.mpr h))).2 rfl⟩
    exact ⟨r, hr, w, (I.performsPath_iff_infix_pathInterior hroute hw_cp).mpr hw_inf,
      by rwa [nodeFinset_def]⟩
  · rintro ⟨r, hr, w, hperf, hnw⟩
    obtain ⟨_, hw_cp, hw_inf⟩ := I.performsPath_iff.mp hperf; obtain ⟨k₀, hk₀⟩ := hne_s
    have hk₀r : k₀ ∈ I.customerFinset r := I.mem_customerFinset_iff.mpr
      ⟨hw_inf.subset (by rwa [← mem_nodeFinset_iff, hnw]),
        (I.mem_customers_iff.mp (hS hk₀)).1, (I.mem_customers_iff.mp (hS hk₀)).2⟩
    refine ⟨le_antisymm (hsol.sum_subsquare_le_card_sub_one hS hne) ?_,
      k₀, hk₀, (hsol.y_eq_one_iff (hS hk₀)).mpr ⟨r, hr, hk₀r⟩⟩
    have hw_nd := (I.isCustomerPath_iff.mp hw_cp).1.nodup
    have hw_card : w.length = S.card := by
      rw [← hnw, nodeFinset_def, List.toFinset_card_of_nodup hw_nd]
    have harc_card : ((arcFinset w).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [arcFinset_card_of_nodup hw_nd, hw_card, Nat.cast_sub hne.card_pos, Nat.cast_one]
    rw [← Finset.sum_product', ← harc_card, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hsub : arcFinset w ⊆ S ×ˢ S := fun e he ↦ by
      have hm := mem_of_mem_arcList (mem_arcFinset_iff.mp he)
      rw [← hnw]; exact Finset.mem_product.mpr ⟨mem_nodeFinset_iff.mpr hm.1,
        mem_nodeFinset_iff.mpr hm.2⟩
    calc ∑ e ∈ arcFinset w, (1 : ℝ)
      _ = ∑ e ∈ arcFinset w, sol.x e := Finset.sum_congr rfl fun e he ↦
            (((I.mem_activeRoutes_iff sol).mp hr).2 e (arcFinset_infix_subset hw_inf he)).symm
      _ ≤ ∑ e ∈ S ×ˢ S, sol.x e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hsol.x_nonneg e

/-- For any customer subset `S` of cardinality at least `2`, `∑_{S×S} sol.x = S.card - 1` iff an
active route performs a customer subpath whose vertex set is `S`. -/
theorem StopInstance.IsIntegerRouteFlow.sum_subsquare_eq_card_sub_one_iff
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    {S : Finset V} (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card) :
    ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = (S.card : ℝ) - 1 ↔
      ∃ r ∈ I.activeRoutes sol, ∃ w : List V, I.PerformsPath r w ∧ nodeFinset w = S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [← hsol.sum_subsquare_eq_sub_one_visit_iff hS hne]
  refine ⟨fun heq ↦ ⟨heq, ?_⟩, fun h ↦ h.1⟩
  have hpos : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≠ 0 := by
    rw [heq]; intro h0
    have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    linarith
  obtain ⟨i, hiS, hne_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  obtain ⟨j, _, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_i
  have hij1 : sol.x (i, j) = 1 := (hsol.x_eq_zero_or_one fun h ↦
    (I.mem_customers_iff.mp (hS hiS)).1 (congrArg Prod.fst h)).resolve_left hne0
  exact ⟨i, hiS, ((IsIntegerRouteFlow.unique_pred_succ hsol (hS hiS)).2 j hij1).1⟩

end RouteDecomposition

end Papers.arxiv_2608_29119
