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

public import Papers.arxiv_2608_29119.RouteDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stochastic Team Orienteering Problem: Route-Set Flow Reconstruction

Reconstruction of first-stage two-index decision variables `(x, y, z)`
(`StopInstance.varsOfRouteSet`) from any valid set of pairwise customer-disjoint non-empty routes
(`StopInstance.IsValidRouteSet`), preserving active routes, recourse objective, combinatorial
integer route-flow feasibility, chance-relaxed first-stage feasibility $\mathscr{F}$, and full
chance-constrained feasibility, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet`,
  `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet.pairwise_disjoint_arcs`,
  `Papers.arxiv_2608_29119.StopInstance.IsIntegerRouteFlow.isValidRouteSet_activeRoutes`
- `Papers.arxiv_2608_29119.StopInstance.arcArrivalMean`,
  `Papers.arxiv_2608_29119.StopInstance.varsOfRouteSet`
- `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet.isIntegerRouteFlow_varsOfRouteSet`,
  `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet.activeRoutes_varsOfRouteSet`,
  `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet.firstStageRecourse_varsOfRouteSet`,
  `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet.isRelaxedFirstStage_varsOfRouteSet`,
  `Papers.arxiv_2608_29119.StopInstance.IsValidRouteSet.isFeasibleFirstStage_varsOfRouteSet`,
  `Papers.arxiv_2608_29119.StopInstance.isIntegerRouteFlow_iff_exists_isValidRouteSet`

## Source correspondence

`main.tex` (`\label{sec:problem}`,
`\eqref{eq:2STOPof}`–`\eqref{eq:2STOPdef4}`, `\eqref{eq:2secs}`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Valid Route Sets -/

section ValidRouteSet
variable {V : Type*} [DecidableEq V]

/-- A finite set of routes `R` is valid if every route in `R` is non-empty, routes in `R` visit
pairwise disjoint customer sets, and `R.card ≤ I.fleetSize`. -/
def StopInstance.IsValidRouteSet (I : StopInstance V) (R : Finset (List V)) : Prop :=
  (∀ r ∈ R, I.IsNonEmptyRoute r) ∧
    (R : Set (List V)).Pairwise
      (fun r₁ r₂ ↦ Disjoint (I.customerFinset r₁) (I.customerFinset r₂)) ∧
    R.card ≤ I.fleetSize

lemma StopInstance.isValidRouteSet_def (I : StopInstance V) (R : Finset (List V)) :
    I.IsValidRouteSet R = ((∀ r ∈ R, I.IsNonEmptyRoute r) ∧
      (R : Set (List V)).Pairwise
        (fun r₁ r₂ ↦ Disjoint (I.customerFinset r₁) (I.customerFinset r₂)) ∧
      R.card ≤ I.fleetSize) := by rfl

@[simp, grind =] theorem StopInstance.isValidRouteSet_iff (I : StopInstance V)
    (R : Finset (List V)) :
    I.IsValidRouteSet R ↔ (∀ r ∈ R, I.IsNonEmptyRoute r) ∧
      (R : Set (List V)).Pairwise
        (fun r₁ r₂ ↦ Disjoint (I.customerFinset r₁) (I.customerFinset r₂)) ∧
      R.card ≤ I.fleetSize := by rfl

/-- Every route in a valid route set is non-empty. -/
theorem StopInstance.IsValidRouteSet.isNonEmptyRoute {I : StopInstance V} {R : Finset (List V)}
    (hR : I.IsValidRouteSet R) {r : List V} (hr : r ∈ R) : I.IsNonEmptyRoute r :=
  ((I.isValidRouteSet_iff R).mp hR).1 r hr

/-- Routes in a valid route set visit pairwise disjoint customer sets. -/
theorem StopInstance.IsValidRouteSet.pairwise_disjoint_customers {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    (R : Set (List V)).Pairwise
      (fun r₁ r₂ ↦ Disjoint (I.customerFinset r₁) (I.customerFinset r₂)) :=
  ((I.isValidRouteSet_iff R).mp hR).2.1

/-- A valid route set has cardinality at most `I.fleetSize`. -/
theorem StopInstance.IsValidRouteSet.card_le_fleetSize {I : StopInstance V} {R : Finset (List V)}
    (hR : I.IsValidRouteSet R) : R.card ≤ I.fleetSize :=
  ((I.isValidRouteSet_iff R).mp hR).2.2

/-- Routes in a valid route set traverse pairwise disjoint arc sets. -/
theorem StopInstance.IsValidRouteSet.pairwise_disjoint_arcs {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    (R : Set (List V)).Pairwise fun r₁ r₂ ↦ Disjoint (arcFinset r₁) (arcFinset r₂) :=
  I.pairwise_disjoint_arcs_of_customers (fun _ hr ↦ hR.isNonEmptyRoute hr)
    hR.pairwise_disjoint_customers

/-- The active routes of any integer route flow form a valid route set. -/
theorem StopInstance.IsIntegerRouteFlow.isValidRouteSet_activeRoutes [Fintype V]
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    I.IsValidRouteSet (I.activeRoutes sol) :=
  (I.isValidRouteSet_iff (I.activeRoutes sol)).mpr
    ⟨fun _ hr ↦ ((I.mem_activeRoutes_iff sol).mp hr).1,
      hsol.activeRoutes_pairwise_disjoint_customers, hsol.card_activeRoutes_le_fleetSize⟩

end ValidRouteSet

/-! ### Section 2: Arrival-Time Flow Construction and Variables of a Route Set -/

private lemma exists_append_of_mem_arcList {V : Type*} :
    ∀ {w : List V} {e : V × V}, e ∈ arcList w → ∃ A B : List V, w = A ++ [e.1] ++ e.2 :: B
  | [], _, he | [_], _, he => by simp at he
  | u :: v :: xs, e, he => by
    rw [arcList_cons_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨A, B, hAB⟩ := exists_append_of_mem_arcList he'
      exact ⟨u :: A, B, by simp [hAB]⟩

section ArrivalAndVars
variable {V : Type*} [DecidableEq V]

/-- Cumulative expected travel time along `r` up to and including arc `e`
(`0` if `e ∉ arcList r`). -/
noncomputable def StopInstance.arcArrivalMean (I : StopInstance V) : List V → V × V → ℝ
  | [], _ | [_], _ => 0
  | u :: v :: xs, e =>
    if (u, v) = e then I.μ u v
    else if e ∈ arcList (v :: xs) then I.μ u v + I.arcArrivalMean (v :: xs) e
    else 0

@[simp, grind =] theorem StopInstance.arcArrivalMean_nil (I : StopInstance V) (e : V × V) :
    I.arcArrivalMean [] e = 0 := by rfl

@[simp, grind =] theorem StopInstance.arcArrivalMean_singleton (I : StopInstance V) (v : V)
    (e : V × V) : I.arcArrivalMean [v] e = 0 := by rfl

theorem StopInstance.arcArrivalMean_cons_cons (I : StopInstance V) (u v : V) (xs : List V)
    (e : V × V) :
    I.arcArrivalMean (u :: v :: xs) e =
      if (u, v) = e then I.μ u v
      else if e ∈ arcList (v :: xs) then I.μ u v + I.arcArrivalMean (v :: xs) e
      else 0 := by rfl

@[simp] theorem StopInstance.arcArrivalMean_head (I : StopInstance V) (u v : V) (xs : List V) :
    I.arcArrivalMean (u :: v :: xs) (u, v) = I.μ u v := by
  rw [arcArrivalMean_cons_cons]; split_ifs <;> simp_all

theorem StopInstance.arcArrivalMean_of_notMem (I : StopInstance V) {w : List V} {e : V × V}
    (he : e ∉ arcList w) : I.arcArrivalMean w e = 0 := by
  match w with
  | [] | [_] => simp
  | u :: v :: xs =>
    rw [arcList_cons_cons, List.mem_cons, not_or] at he
    rw [arcArrivalMean_cons_cons]
    split_ifs with h1 h2
    · exact absurd h1.symm he.1
    · exact absurd h2 he.2
    · rfl

theorem StopInstance.arcArrivalMean_nonneg (I : StopInstance V) {w : List V}
    (hμ : ∀ e ∈ arcList w, 0 ≤ I.μ e.1 e.2) (e : V × V) : 0 ≤ I.arcArrivalMean w e := by
  match w with
  | [] | [_] => simp
  | u :: v :: xs =>
    rw [arcArrivalMean_cons_cons]
    split_ifs
    · exact hμ (u, v) (by simp)
    · exact add_nonneg (hμ (u, v) (by simp))
        (I.arcArrivalMean_nonneg (fun a ha ↦ hμ a (by rw [arcList_cons_cons]; simp [ha])) e)
    · exact le_rfl

private lemma arcArrivalMean_step {I : StopInstance V} :
    ∀ {w : List V} {a b : V × V}, w.Nodup → [a, b] <:+: arcList w →
      I.arcArrivalMean w b = I.arcArrivalMean w a + I.μ b.1 b.2
  | [], _, _, _, hinf | [_], _, _, _, hinf => by
    obtain ⟨A, B, hAB⟩ := hinf
    have hlen := congrArg List.length hAB
    simp at hlen
  | [_, _], _, _, _, hinf => by
    obtain ⟨A, B, hAB⟩ := hinf
    have hlen := congrArg List.length hAB
    simp [arcList_cons_cons] at hlen
    omega
  | u :: v :: w :: xs, a, b, hnd, hinf => by
    obtain ⟨A, B, hAB⟩ := hinf
    cases A with
    | nil =>
      rw [arcList_cons_cons, arcList_cons_cons, List.nil_append, List.cons_append,
        List.cons.injEq] at hAB
      obtain ⟨rfl, htail⟩ := hAB
      rw [List.cons_append, List.cons.injEq] at htail
      obtain ⟨rfl, _⟩ := htail
      have hne : (u, v) ≠ (v, w) := fun h ↦ by
        have huv := (Prod.mk.inj h).1
        have hvw := (Prod.mk.inj h).2
        exact (List.nodup_cons.mp hnd).1 (by simp [huv, hvw])
      rw [I.arcArrivalMean_head, I.arcArrivalMean_cons_cons]
      split_ifs with h1 h2
      · exact absurd h1 hne
      · rw [I.arcArrivalMean_head]
      · exact absurd (by simp : (v, w) ∈ arcList (v :: w :: xs)) h2
    | cons c A' =>
      rw [arcList_cons_cons, List.cons_append, List.cons_append, List.cons.injEq] at hAB
      have hinf_t : [a, b] <:+: arcList (v :: w :: xs) := ⟨A', B, hAB.2⟩
      have ha_mem : a ∈ arcList (v :: w :: xs) := hinf_t.subset (by simp)
      have hb_mem : b ∈ arcList (v :: w :: xs) := hinf_t.subset (by simp)
      have hne_a : (u, v) ≠ a := fun h ↦
        (List.nodup_cons.mp hnd).1 ((Prod.mk.inj h).1 ▸ (mem_of_mem_arcList ha_mem).1)
      have hne_b : (u, v) ≠ b := fun h ↦
        (List.nodup_cons.mp hnd).1 ((Prod.mk.inj h).1 ▸ (mem_of_mem_arcList hb_mem).1)
      conv_lhs =>
        rw [I.arcArrivalMean_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hne_b,
          ite_eq_left_iff.mpr fun h ↦ absurd hb_mem h]
      conv_rhs =>
        rw [I.arcArrivalMean_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hne_a,
          ite_eq_left_iff.mpr fun h ↦ absurd ha_mem h]
      rw [arcArrivalMean_step hnd.of_cons hinf_t]
      ring

private lemma arcArrivalMean_append {I : StopInstance V} :
    ∀ (A : List V) (u v : V) (B : List V), (A ++ [u] ++ v :: B).Nodup →
      I.arcArrivalMean (A ++ [u] ++ v :: B) (u, v) =
        ((arcList (A ++ [u])).map fun e ↦ I.μ e.1 e.2).sum + I.μ u v
  | [], u, v, B, _ => by simp
  | x :: A', u, v, B, hnd => by
    cases A' with
    | nil =>
      have hxu : x ≠ u := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
      have hne : (x, u) ≠ (u, v) := fun h ↦ hxu (Prod.mk.inj h).1
      simp only [List.nil_append, List.cons_append]
      rw [I.arcArrivalMean_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h, I.arcArrivalMean_head]
      simp
    | cons y A'' =>
      have hinf : [u, v] <:+: (y :: A'' ++ [u] ++ v :: B) := ⟨y :: A'', B, by simp⟩
      have huv_mem : (u, v) ∈ arcList (y :: A'' ++ [u] ++ v :: B) :=
        (arcList_infix_of_infix hinf).subset (by simp)
      have hx_not : x ∉ y :: A'' ++ [u] ++ v :: B := (List.nodup_cons.mp hnd).1
      have hne : (x, y) ≠ (u, v) := fun h ↦
        hx_not ((Prod.mk.inj h).1 ▸ (mem_of_mem_arcList huv_mem).1)
      have ih := arcArrivalMean_append (I := I) (y :: A'') u v B hnd.of_cons
      simp only [List.cons_append] at huv_mem ih ⊢
      rw [I.arcArrivalMean_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_left_iff.mpr fun h ↦ absurd huv_mem h, ih, arcList_cons_cons,
        List.map_cons, List.sum_cons, add_assoc]

/-- Construct first-stage two-index variables `(x, y, z)` from a finite route set `R`. -/
noncomputable def StopInstance.varsOfRouteSet (I : StopInstance V) (R : Finset (List V)) :
    FirstStageVars V where
  x e := if e = (I.source, I.sink) then ((I.fleetSize - R.card : ℕ) : ℝ)
    else if ∃ r ∈ R, e ∈ arcFinset r then 1 else 0
  y k := if ∃ r ∈ R, k ∈ I.customerFinset r then 1 else 0
  z e := if e = (I.source, I.sink) then I.μ I.source I.sink * ((I.fleetSize - R.card : ℕ) : ℝ)
    else ∑ r ∈ R, I.arcArrivalMean r e

lemma StopInstance.varsOfRouteSet_def (I : StopInstance V) (R : Finset (List V)) :
    I.varsOfRouteSet R =
      { x := fun e ↦ if e = (I.source, I.sink) then ((I.fleetSize - R.card : ℕ) : ℝ)
          else if ∃ r ∈ R, e ∈ arcFinset r then 1 else 0
        y := fun k ↦ if ∃ r ∈ R, k ∈ I.customerFinset r then 1 else 0
        z := fun e ↦ if e = (I.source, I.sink) then
            I.μ I.source I.sink * ((I.fleetSize - R.card : ℕ) : ℝ)
          else ∑ r ∈ R, I.arcArrivalMean r e } := by rfl

@[simp] theorem StopInstance.varsOfRouteSet_x_source_sink (I : StopInstance V)
    (R : Finset (List V)) :
    (I.varsOfRouteSet R).x (I.source, I.sink) = ((I.fleetSize - R.card : ℕ) : ℝ) := by
  simp [varsOfRouteSet_def]

@[simp] theorem StopInstance.varsOfRouteSet_x_of_ne (I : StopInstance V) (R : Finset (List V))
    {e : V × V} (he : e ≠ (I.source, I.sink)) :
    (I.varsOfRouteSet R).x e = if ∃ r ∈ R, e ∈ arcFinset r then 1 else 0 := by
  simp [varsOfRouteSet_def, he]

@[simp] theorem StopInstance.varsOfRouteSet_y (I : StopInstance V) (R : Finset (List V))
    (k : V) :
    (I.varsOfRouteSet R).y k = if ∃ r ∈ R, k ∈ I.customerFinset r then 1 else 0 := by
  simp [varsOfRouteSet_def]

@[simp] theorem StopInstance.varsOfRouteSet_z_source_sink (I : StopInstance V)
    (R : Finset (List V)) :
    (I.varsOfRouteSet R).z (I.source, I.sink) =
      I.μ I.source I.sink * ((I.fleetSize - R.card : ℕ) : ℝ) := by
  simp [varsOfRouteSet_def]

@[simp] theorem StopInstance.varsOfRouteSet_z_of_ne (I : StopInstance V) (R : Finset (List V))
    {e : V × V} (he : e ≠ (I.source, I.sink)) :
    (I.varsOfRouteSet R).z e = ∑ r ∈ R, I.arcArrivalMean r e := by
  simp [varsOfRouteSet_def, he]

theorem StopInstance.varsOfRouteSet_x_eq_zero_of_notMem (I : StopInstance V)
    (R : Finset (List V)) {e : V × V} (he : e ≠ (I.source, I.sink))
    (hnot : ∀ r ∈ R, e ∉ arcFinset r) : (I.varsOfRouteSet R).x e = 0 := by
  rw [I.varsOfRouteSet_x_of_ne R he, ite_eq_right_iff.mpr fun h ↦ by
    obtain ⟨r, hr, her⟩ := h; exact absurd her (hnot r hr)]

theorem StopInstance.varsOfRouteSet_z_eq_zero_of_notMem (I : StopInstance V)
    (R : Finset (List V)) {e : V × V} (he : e ≠ (I.source, I.sink))
    (hnot : ∀ r ∈ R, e ∉ arcFinset r) : (I.varsOfRouteSet R).z e = 0 := by
  rw [I.varsOfRouteSet_z_of_ne R he]
  exact Finset.sum_eq_zero fun r hr ↦
    I.arcArrivalMean_of_notMem (fun h ↦ hnot r hr (mem_arcFinset_iff.mpr h))

theorem StopInstance.IsValidRouteSet.varsOfRouteSet_x_of_mem {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) {r : List V} (hr : r ∈ R) {e : V × V}
    (he : e ∈ arcFinset r) : (I.varsOfRouteSet R).x e = 1 := by
  have hne := ((hR.isNonEmptyRoute hr).arc_props he).1
  rw [I.varsOfRouteSet_x_of_ne R hne, ite_eq_left_iff.mpr fun h ↦ absurd ⟨r, hr, he⟩ h]

theorem StopInstance.IsValidRouteSet.varsOfRouteSet_z_of_mem {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) {r : List V} (hr : r ∈ R) {e : V × V}
    (he : e ∈ arcFinset r) : (I.varsOfRouteSet R).z e = I.arcArrivalMean r e := by
  have hne := ((hR.isNonEmptyRoute hr).arc_props he).1
  rw [I.varsOfRouteSet_z_of_ne R hne, ← Finset.add_sum_erase R _ hr]
  have h0 : ∑ r' ∈ R.erase r, I.arcArrivalMean r' e = 0 := Finset.sum_eq_zero fun r' hr' ↦ by
    obtain ⟨hne_r, hr'R⟩ := Finset.mem_erase.mp hr'
    have hdisj := hR.pairwise_disjoint_arcs hr'R hr hne_r
    exact I.arcArrivalMean_of_notMem fun h ↦
      Finset.disjoint_left.mp hdisj (mem_arcFinset_iff.mpr h) he
  rw [h0, add_zero]

end ArrivalAndVars

/-! ### Section 3: Combinatorial Integer Route-Flow Reconstruction -/

section IntegerFlowReconstruction
variable {V : Type*} [DecidableEq V]

private lemma source_arc_mem_iff {I : StopInstance V} {r : List V} (hr : I.IsNonEmptyRoute r)
    {k : V} : (I.source, k) ∈ arcFinset r ↔ firstCustomer? r = some k := by
  obtain ⟨hroute, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  rw [firstCustomer?_def]
  set w := Digraph.pathInterior r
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
    refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
    · rcases heq with h1 | htail
      · exact (Prod.mk.inj h1).2.symm
      · exact absurd (mem_of_mem_arcList htail).1 (List.nodup_cons.mp hnd').1
    · exact .inl (congrArg (I.source, ·) hmem.symm)

private lemma sink_arc_mem_iff {I : StopInstance V} {r : List V} (hr : I.IsNonEmptyRoute r)
    {k : V} :
    (k, I.sink) ∈ arcFinset r ↔
      (Digraph.pathInterior r).getLast
        (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr).2 = k := by
  obtain ⟨hroute, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  set w := Digraph.pathInterior r
  set c := w.getLast hw_ne
  have hr_eq : r = (I.source :: (w.dropLast ++ [c])) ++ [I.sink] := by
    simpa [w, c, List.dropLast_append_getLast hw_ne, List.append_assoc] using
      hroute.eq_cons_pathInterior_concat
  have hnd : ((I.source :: (w.dropLast ++ [c])) ++ [I.sink]).Nodup := hr_eq ▸ hroute.nodup
  have hp_ne : I.source :: (w.dropLast ++ [c]) ≠ [] := List.cons_ne_nil _ _
  have hp_last : (I.source :: (w.dropLast ++ [c])).getLast hp_ne = c := by
    rw [List.getLast_cons (by simp), List.getLast_append_singleton]
  have harc : arcList r = arcList (I.source :: (w.dropLast ++ [c])) ++ [(c, I.sink)] := by
    conv_lhs => rw [hr_eq]
    rw [arcList_append hp_ne (List.cons_ne_nil I.sink []), hp_last]
    simp
  have hsnk_not : I.sink ∉ I.source :: (w.dropLast ++ [c]) := fun hm ↦
    (List.nodup_append.mp hnd).2.2 I.sink hm I.sink (List.mem_singleton_self _) rfl
  rw [mem_arcFinset_iff, harc, List.mem_append, List.mem_singleton]
  refine ⟨fun h ↦ ?_, fun heq ↦ .inr (by simp [heq])⟩
  rcases h with hl | h1
  · exact absurd (mem_of_mem_arcList hl).2 hsnk_not
  · exact (Prod.mk.inj h1).1.symm

private lemma unique_incident_arcs_of_mem_customer {I : StopInstance V} {R : Finset (List V)}
    (hR : I.IsValidRouteSet R) {r : List V} (hr : r ∈ R) {k : V} (hk : k ∈ I.customerFinset r) :
    ∃ u v : V, u ≠ k ∧ k ≠ v ∧ [(u, k), (k, v)] <:+: arcList r ∧
      (∀ e : V × V, e.2 = k → e ≠ (u, k) → ∀ r' ∈ R, e ∉ arcFinset r') ∧
      (∀ e : V × V, e.1 = k → e ≠ (k, v) → ∀ r' ∈ R, e ∉ arcFinset r') := by
  have hne := hR.isNonEmptyRoute hr
  have hroute := (I.isNonEmptyRoute_iff.mp hne).1
  have hk_mem := (I.mem_customerFinset_iff.mp hk)
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hk_mem.1
  have hA_ne : A ≠ [] := fun h0 ↦ hk_mem.2.1 (by simpa [h0, hAB] using hroute.head?_eq)
  have hB_ne : B ≠ [] := fun h0 ↦ hk_mem.2.2 (by simpa [h0, hAB] using hroute.getLast?_eq)
  let u := A.getLast hA_ne
  obtain ⟨v, B', hB_eq⟩ := List.exists_cons_of_ne_nil hB_ne
  have hnd : (A ++ k :: v :: B').Nodup := by simpa [hAB, hB_eq] using hroute.nodup
  have hA_not : k ∉ A := fun hm ↦
    (List.nodup_append.mp hnd).2.2 k hm k (List.mem_cons_self ..) rfl
  have hB_not : k ∉ v :: B' :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have huk : u ≠ k := fun h ↦ hA_not (h ▸ List.getLast_mem hA_ne)
  have hkv : k ≠ v := fun h ↦ hB_not (h ▸ List.mem_cons_self ..)
  have hinf_v : [u, k, v] <:+: r := ⟨A.dropLast, B', by
    rw [hAB, hB_eq]
    conv_rhs => rw [← List.dropLast_append_getLast hA_ne]
    simp [u, List.append_assoc]⟩
  have harc_split : arcList r = arcList A ++ [(u, k), (k, v)] ++ arcList (v :: B') := by
    conv_lhs => rw [hAB, hB_eq]
    rw [arcList_append hA_ne (List.cons_ne_nil k _), arcList_cons_cons]
    simp [u, List.append_assoc]
  have huniq_r' : ∀ {e : V × V}, (e.1 = k ∨ e.2 = k) → ∀ r' ∈ R, e ∈ arcFinset r' → r' = r := by
    intro e he r' hr' her'
    have hm := mem_of_mem_arcList (mem_arcFinset_iff.mp her')
    have hk_r' : k ∈ I.customerFinset r' := I.mem_customerFinset_iff.mpr
      ⟨he.elim (· ▸ hm.1) (· ▸ hm.2), hk_mem.2.1, hk_mem.2.2⟩
    by_contra hne_r
    exact Finset.disjoint_left.mp (hR.pairwise_disjoint_customers hr' hr hne_r) hk_r' hk
  refine ⟨u, v, huk, hkv, by simpa using arcList_infix_of_infix hinf_v, ?_, ?_⟩
  · intro e he2 hne_uk r' hr' her'
    subst he2
    obtain rfl := huniq_r' (.inr rfl) r' hr' her'
    have harc := mem_arcFinset_iff.mp her'
    rw [harc_split, List.mem_append, List.mem_append] at harc
    rcases harc with (hA | hmid) | hB
    · exact hA_not (mem_of_mem_arcList hA).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with h1 | h2
      · exact hne_uk h1
      · exact hkv (Prod.mk.inj h2).2
    · exact hB_not (mem_of_mem_arcList hB).2
  · intro e he1 hne_kv r' hr' her'
    subst he1
    obtain rfl := huniq_r' (.inl rfl) r' hr' her'
    have harc := mem_arcFinset_iff.mp her'
    rw [harc_split, List.mem_append, List.mem_append] at harc
    rcases harc with (hA | hmid) | hB
    · exact hA_not (mem_of_mem_arcList hA).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with h1 | h2
      · exact huk (Prod.mk.inj h1).1.symm
      · exact hne_kv h2
    · exact hB_not (mem_of_mem_arcList hB).1

section FiniteFlowReconstruction
variable [Fintype V]

/-- Reconstructed variables from a valid route set satisfy the depot start-and-end constraints. -/
theorem StopInstance.IsValidRouteSet.satisfiesStartEnd_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.SatisfiesStartEnd (I.varsOfRouteSet R) := by
  rw [I.satisfiesStartEnd_iff]
  have hcast : ((I.fleetSize - R.card : ℕ) : ℝ) + (R.card : ℝ) = (I.fleetSize : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hR.card_le_fleetSize
  constructor
  · have hss : (I.source, I.sink) ∈ (fullArcFinset V).filter (·.1 = I.source) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr I.source_ne_sink, rfl⟩
    rw [← Finset.add_sum_erase _ _ hss, I.varsOfRouteSet_x_source_sink]
    have hbij : ∑ e ∈ ((fullArcFinset V).filter (·.1 = I.source)).erase (I.source, I.sink),
        (I.varsOfRouteSet R).x e =
        ∑ k ∈ I.customers, (I.varsOfRouteSet R).x (I.source, k) := by
      refine (Finset.sum_bij (fun k _ ↦ (I.source, k)) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun ⟨u, k⟩ he ↦ ?_) fun _ _ ↦ rfl).symm
      · have hkc := I.mem_customers_iff.mp hk
        exact Finset.mem_erase.mpr ⟨fun h ↦ hkc.2 (Prod.mk.inj h).2,
          Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hkc.1.symm, rfl⟩⟩
      · obtain ⟨hne_ss, hf⟩ := Finset.mem_erase.mp he
        obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp hf
        exact ⟨k, I.mem_customers_iff.mpr ⟨(mem_fullArcFinset_iff.mp hfull).symm,
          fun h ↦ hne_ss (congrArg (I.source, ·) h)⟩, rfl⟩
    have hsum_card : ∑ k ∈ I.customers, (I.varsOfRouteSet R).x (I.source, k) =
        ((I.customers.filter fun k ↦ ∃ r ∈ R, (I.source, k) ∈ arcFinset r).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [I.varsOfRouteSet_x_of_ne R (fun h ↦ (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2)]
    have hcard_eq : R.card =
        (I.customers.filter fun k ↦ ∃ r ∈ R, (I.source, k) ∈ arcFinset r).card := by
      refine Finset.card_bij (fun r hr ↦ (Digraph.pathInterior r).head
        (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr)).2)
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) fun k hk ↦ ?_
      · obtain ⟨hroute, hw_ne⟩ :=
          I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr)
        have hc : (Digraph.pathInterior r).head hw_ne ∈ I.customers :=
          I.customerFinset_subset_customers r
            (by rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]; exact List.head_mem _)
        exact Finset.mem_filter.mpr ⟨hc, r, hr, (source_arc_mem_iff (hR.isNonEmptyRoute hr)).mpr
          (by rw [firstCustomer?_def, List.head?_eq_some_head hw_ne])⟩
      · have hw₁ := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr₁)).2
        have hw₂ := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr₂)).2
        have hroute₁ := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr₁)).1
        have hroute₂ := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr₂)).1
        have hk₁ : (Digraph.pathInterior r₁).head hw₁ ∈ I.customerFinset r₁ := by
          rw [I.customerFinset_isRoute hroute₁, mem_nodeFinset_iff]; exact List.head_mem hw₁
        have hk₂ : (Digraph.pathInterior r₁).head hw₁ ∈ I.customerFinset r₂ := by
          rw [heq, I.customerFinset_isRoute hroute₂, mem_nodeFinset_iff]; exact List.head_mem hw₂
        by_contra hne_r
        exact Finset.disjoint_left.mp (hR.pairwise_disjoint_customers hr₁ hr₂ hne_r) hk₁ hk₂
      · obtain ⟨_, r, hr, harc⟩ := Finset.mem_filter.mp hk
        have hfc := (source_arc_mem_iff (hR.isNonEmptyRoute hr)).mp harc
        rw [firstCustomer?_def] at hfc
        have hw := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr)).2
        exact ⟨r, hr, Option.some.inj ((List.head?_eq_some_head hw).symm.trans hfc)⟩
    rw [hbij, hsum_card, ← hcard_eq, hcast]
  · have hss : (I.source, I.sink) ∈ (fullArcFinset V).filter (·.2 = I.sink) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr I.source_ne_sink, rfl⟩
    rw [← Finset.add_sum_erase _ _ hss, I.varsOfRouteSet_x_source_sink]
    have hbij : ∑ e ∈ ((fullArcFinset V).filter (·.2 = I.sink)).erase (I.source, I.sink),
        (I.varsOfRouteSet R).x e =
        ∑ k ∈ I.customers, (I.varsOfRouteSet R).x (k, I.sink) := by
      refine (Finset.sum_bij (fun k _ ↦ (k, I.sink)) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (fun ⟨k, v⟩ he ↦ ?_) fun _ _ ↦ rfl).symm
      · have hkc := I.mem_customers_iff.mp hk
        exact Finset.mem_erase.mpr ⟨fun h ↦ hkc.1 (Prod.mk.inj h).1,
          Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hkc.2, rfl⟩⟩
      · obtain ⟨hne_ss, hf⟩ := Finset.mem_erase.mp he
        obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp hf
        exact ⟨k, I.mem_customers_iff.mpr ⟨fun h ↦ hne_ss (congrArg (·, I.sink) h),
          mem_fullArcFinset_iff.mp hfull⟩, rfl⟩
    have hsum_card : ∑ k ∈ I.customers, (I.varsOfRouteSet R).x (k, I.sink) =
        ((I.customers.filter fun k ↦ ∃ r ∈ R, (k, I.sink) ∈ arcFinset r).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [I.varsOfRouteSet_x_of_ne R (fun h ↦ (I.mem_customers_iff.mp hk).1 (Prod.mk.inj h).1)]
    have hcard_eq : R.card =
        (I.customers.filter fun k ↦ ∃ r ∈ R, (k, I.sink) ∈ arcFinset r).card := by
      refine Finset.card_bij (fun r hr ↦ (Digraph.pathInterior r).getLast
        (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr)).2)
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) fun k hk ↦ ?_
      · obtain ⟨hroute, hw_ne⟩ :=
          I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr)
        have hc : (Digraph.pathInterior r).getLast hw_ne ∈ I.customers :=
          I.customerFinset_subset_customers r (by
            rw [I.customerFinset_isRoute hroute, mem_nodeFinset_iff]
            exact List.getLast_mem _)
        exact Finset.mem_filter.mpr
          ⟨hc, r, hr, (sink_arc_mem_iff (hR.isNonEmptyRoute hr)).mpr rfl⟩
      · have hw₁ := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr₁)).2
        have hw₂ := (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr₂)).2
        have hroute₁ := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr₁)).1
        have hroute₂ := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr₂)).1
        have hk₁ : (Digraph.pathInterior r₁).getLast hw₁ ∈ I.customerFinset r₁ := by
          rw [I.customerFinset_isRoute hroute₁, mem_nodeFinset_iff]; exact List.getLast_mem hw₁
        have hk₂ : (Digraph.pathInterior r₁).getLast hw₁ ∈ I.customerFinset r₂ := by
          rw [heq, I.customerFinset_isRoute hroute₂, mem_nodeFinset_iff]
          exact List.getLast_mem hw₂
        by_contra hne_r
        exact Finset.disjoint_left.mp (hR.pairwise_disjoint_customers hr₁ hr₂ hne_r) hk₁ hk₂
      · obtain ⟨_, r, hr, harc⟩ := Finset.mem_filter.mp hk
        exact ⟨r, hr, (sink_arc_mem_iff (hR.isNonEmptyRoute hr)).mp harc⟩
    rw [hbij, hsum_card, ← hcard_eq, hcast]

/-- Reconstructed variables from a valid route set satisfy customer connectivity constraints. -/
theorem StopInstance.IsValidRouteSet.satisfiesConnectivity_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.SatisfiesConnectivity (I.varsOfRouteSet R) := by
  rw [I.satisfiesConnectivity_iff]
  intro k hk
  have hkc := I.mem_customers_iff.mp hk
  by_cases hex : ∃ r ∈ R, k ∈ I.customerFinset r
  · obtain ⟨r, hr, hkr⟩ := hex
    obtain ⟨u, v, huk, hkv, hinf, huniq_in, huniq_out⟩ :=
      unique_incident_arcs_of_mem_customer hR hr hkr
    have harc_uk : (u, k) ∈ arcFinset r :=
      mem_arcFinset_iff.mpr (hinf.subset (by simp))
    have harc_kv : (k, v) ∈ arcFinset r :=
      mem_arcFinset_iff.mpr (hinf.subset (by simp))
    have hin_mem : (u, k) ∈ (fullArcFinset V).filter (·.2 = k) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr huk, rfl⟩
    have hout_mem : (k, v) ∈ (fullArcFinset V).filter (·.1 = k) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hkv, rfl⟩
    have hyk : (I.varsOfRouteSet R).y k = 1 := by
      rw [I.varsOfRouteSet_y, ite_eq_left_iff.mpr fun h ↦ absurd ⟨r, hr, hkr⟩ h]
    constructor
    · rw [← Finset.add_sum_erase _ _ hin_mem, hR.varsOfRouteSet_x_of_mem hr harc_uk, hyk]
      rw [Finset.sum_eq_zero fun e he ↦ ?_, add_zero]
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp he
      obtain ⟨_, he2⟩ := Finset.mem_filter.mp hf
      exact I.varsOfRouteSet_x_eq_zero_of_notMem R
        (fun h ↦ hkc.2 (he2 ▸ (Prod.mk.inj h).2)) (huniq_in e he2 hne)
    · rw [← Finset.add_sum_erase _ _ hout_mem, hR.varsOfRouteSet_x_of_mem hr harc_kv, hyk]
      rw [Finset.sum_eq_zero fun e he ↦ ?_, add_zero]
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp he
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hf
      exact I.varsOfRouteSet_x_eq_zero_of_notMem R
        (fun h ↦ hkc.1 (he1 ▸ (Prod.mk.inj h).1)) (huniq_out e he1 hne)
  · have hyk : (I.varsOfRouteSet R).y k = 0 := by
      rw [I.varsOfRouteSet_y, ite_eq_right_iff.mpr fun h ↦ absurd h hex]
    push Not at hex
    constructor
    · rw [hyk]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨_, he2⟩ := Finset.mem_filter.mp he
      refine I.varsOfRouteSet_x_eq_zero_of_notMem R
        (fun h ↦ hkc.2 (he2 ▸ (Prod.mk.inj h).2)) fun r hr harc ↦ hex r hr ?_
      exact I.mem_customerFinset_iff.mpr
        ⟨he2 ▸ (mem_of_mem_arcList (mem_arcFinset_iff.mp harc)).2, hkc.1, hkc.2⟩
    · rw [hyk]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp he
      refine I.varsOfRouteSet_x_eq_zero_of_notMem R
        (fun h ↦ hkc.1 (he1 ▸ (Prod.mk.inj h).1)) fun r hr harc ↦ hex r hr ?_
      exact I.mem_customerFinset_iff.mpr
        ⟨he1 ▸ (mem_of_mem_arcList (mem_arcFinset_iff.mp harc)).1, hkc.1, hkc.2⟩

/-- Reconstructed variables from a valid route set satisfy depot boundary conditions. -/
theorem StopInstance.IsValidRouteSet.satisfiesDepotBoundary_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.SatisfiesDepotBoundary (I.varsOfRouteSet R) := by
  rw [I.satisfiesDepotBoundary_iff]
  refine ⟨fun v ↦ ⟨?_, ?_, ?_⟩, fun k hk ↦ ?_⟩
  · exact I.varsOfRouteSet_x_eq_zero_of_notMem R
      (fun h ↦ I.source_ne_sink (Prod.mk.inj h).2)
      fun r hr he ↦ ((hR.isNonEmptyRoute hr).arc_props he).2.2.1 rfl
  · exact I.varsOfRouteSet_x_eq_zero_of_notMem R
      (fun h ↦ I.source_ne_sink (Prod.mk.inj h).1.symm)
      fun r hr he ↦ ((hR.isNonEmptyRoute hr).arc_props he).2.1 rfl
  · exact I.varsOfRouteSet_x_eq_zero_of_notMem R
      (fun h ↦ I.source_ne_sink ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2))
      fun r hr he ↦ mem_fullArcFinset_iff.mp
        (arcFinset_subset_fullArcFinset (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr)).1.nodup
          he) rfl
  · rw [I.varsOfRouteSet_y, ite_eq_right_iff.mpr]
    rintro ⟨r, hr, hkr⟩
    exact absurd (I.customerFinset_subset_customers r hkr) hk

/-- Reconstructed variables from a valid route set satisfy Dantzig–Fulkerson–Johnson subtour
elimination constraints directly by counting induced arcs along each route in `R`. -/
theorem StopInstance.IsValidRouteSet.satisfiesSubtourElim_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.SatisfiesSubtourElim (I.varsOfRouteSet R) := by
  rw [I.satisfiesSubtourElim_iff]
  intro U hU k₀ hk₀
  have hx_sum : ∀ i ∈ U, ∀ j ∈ U,
      (I.varsOfRouteSet R).x (i, j) =
        ∑ r ∈ R, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) := by
    intro i hi j _
    have hne : (i, j) ≠ (I.source, I.sink) := fun h ↦
      (I.mem_customers_iff.mp (hU hi)).1 (Prod.mk.inj h).1
    rw [I.varsOfRouteSet_x_of_ne R hne]
    split_ifs with hex
    · obtain ⟨r, hr, her⟩ := hex
      rw [← Finset.add_sum_erase R _ hr, ite_eq_left_iff.mpr (fun h ↦ absurd her h),
        Finset.sum_eq_zero, add_zero]
      intro r' hr'
      obtain ⟨hne_r, hr'R⟩ := Finset.mem_erase.mp hr'
      exact ite_eq_right_iff.mpr fun h ↦
        False.elim (Finset.disjoint_left.mp (hR.pairwise_disjoint_arcs hr'R hr hne_r) h her)
    · push Not at hex
      exact (Finset.sum_eq_zero fun r hr ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (hex r hr)).symm
  have hsplit : ∑ i ∈ U, ∑ j ∈ U, (I.varsOfRouteSet R).x (i, j) =
      ∑ r ∈ R, ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) := by
    calc ∑ i ∈ U, ∑ j ∈ U, (I.varsOfRouteSet R).x (i, j)
        = ∑ i ∈ U, ∑ j ∈ U, ∑ r ∈ R, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hx_sum i hi j hj
      _ = ∑ i ∈ U, ∑ r ∈ R, ∑ j ∈ U, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ R, ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) :=
          Finset.sum_comm
  have hroute_le : ∀ r ∈ R,
      ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) ≤
        (((U ∩ I.customerFinset r).card - 1 : ℕ) : ℝ) := by
    intro r hr
    have hnd := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr)).1.nodup
    rw [sum_subsquare_indicator_eq_filter_length hnd U]
    have hinter : U ∩ r.toFinset = U ∩ I.customerFinset r := by
      ext z
      simp only [Finset.mem_inter, List.mem_toFinset, I.mem_customerFinset_iff]
      exact ⟨fun ⟨hzU, hzr⟩ ↦ ⟨hzU, hzr, (I.mem_customers_iff.mp (hU hzU)).1,
        (I.mem_customers_iff.mp (hU hzU)).2⟩, fun ⟨hzU, hzr, _⟩ ↦ ⟨hzU, hzr⟩⟩
    exact_mod_cast (hinter ▸ nodup_arcList_subsquare_le r hnd U)
  have hsum_y : ∑ r ∈ R, ((U ∩ I.customerFinset r).card : ℝ) =
      ∑ i ∈ U, (I.varsOfRouteSet R).y i := by
    have hdisj : (R : Set (List V)).PairwiseDisjoint fun r ↦ U ∩ I.customerFinset r := by
      intro r₁ hr₁ r₂ hr₂ hne
      exact (hR.pairwise_disjoint_customers hr₁ hr₂ hne).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hunion : R.biUnion (fun r ↦ U ∩ I.customerFinset r) =
        U.filter (fun i ↦ ∃ r ∈ R, i ∈ I.customerFinset r) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨r, hr, hiU, hir⟩ ↦ ⟨hiU, r, hr, hir⟩, fun ⟨hiU, r, hr, hir⟩ ↦ ⟨r, hr, hiU, hir⟩⟩
    have hcard : ∑ r ∈ R, (U ∩ I.customerFinset r).card =
        (U.filter fun i ↦ ∃ r ∈ R, i ∈ I.customerFinset r).card := by
      rw [← Finset.card_biUnion hdisj, hunion]
    have hcard_r : ∑ r ∈ R, ((U ∩ I.customerFinset r).card : ℝ) =
        ((U.filter fun i ↦ ∃ r ∈ R, i ∈ I.customerFinset r).card : ℝ) := by
      exact_mod_cast hcard
    rw [hcard_r, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ (I.varsOfRouteSet_y R i).symm
  rw [hsplit]
  by_cases hex : ∃ r₀ ∈ R, k₀ ∈ I.customerFinset r₀
  · obtain ⟨r₀, hr₀, hk₀r⟩ := hex
    have hyk : (I.varsOfRouteSet R).y k₀ = 1 := by
      rw [I.varsOfRouteSet_y, ite_eq_left_iff.mpr fun h ↦ absurd ⟨r₀, hr₀, hk₀r⟩ h]
    have hpos : 1 ≤ (U ∩ I.customerFinset r₀).card :=
      Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk₀, hk₀r⟩⟩
    have hcast_sub : (((U ∩ I.customerFinset r₀).card - 1 : ℕ) : ℝ) =
        ((U ∩ I.customerFinset r₀).card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hle_sum : ∑ r ∈ R, ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) ≤
        (∑ r ∈ R, ((U ∩ I.customerFinset r).card : ℝ)) - 1 := by
      rw [← Finset.add_sum_erase R _ hr₀, ← Finset.add_sum_erase R _ hr₀]
      have h0 : (∑ i ∈ U, ∑ j ∈ U, if (i, j) ∈ arcFinset r₀ then (1 : ℝ) else 0) ≤
          ((U ∩ I.customerFinset r₀).card : ℝ) - 1 := (hroute_le r₀ hr₀).trans_eq hcast_sub
      have hrest : ∑ r ∈ R.erase r₀, ∑ i ∈ U, ∑ j ∈ U,
          (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) ≤
          ∑ r ∈ R.erase r₀, ((U ∩ I.customerFinset r).card : ℝ) :=
        Finset.sum_le_sum fun r hr ↦
          (hroute_le r (Finset.mem_of_mem_erase hr)).trans (by exact_mod_cast Nat.sub_le _ 1)
      linarith
    linarith [hsum_y, hyk]
  · have hyk : (I.varsOfRouteSet R).y k₀ = 0 := by
      rw [I.varsOfRouteSet_y, ite_eq_right_iff.mpr fun h ↦ absurd h hex]
    have hle_sum : ∑ r ∈ R, ∑ i ∈ U, ∑ j ∈ U, (if (i, j) ∈ arcFinset r then (1 : ℝ) else 0) ≤
        ∑ r ∈ R, ((U ∩ I.customerFinset r).card : ℝ) := by
      refine Finset.sum_le_sum fun r hr ↦ (hroute_le r hr).trans ?_
      exact_mod_cast Nat.sub_le _ 1
    linarith [hsum_y, hyk]

/-- Reconstructed variables satisfy the integer domain constraints when arc expectations are
nonnegative. -/
theorem StopInstance.IsValidRouteSet.satisfiesIntDomains_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2) :
    I.SatisfiesIntDomains (I.varsOfRouteSet R) := by
  rw [I.satisfiesIntDomains_iff]
  refine ⟨fun k _ ↦ ?_, fun e _ hne ↦ ?_, fun e he ↦ ?_,
    I.fleetSize - R.card, I.varsOfRouteSet_x_source_sink R⟩
  · rw [I.varsOfRouteSet_y]; split_ifs <;> simp
  · rw [I.varsOfRouteSet_x_of_ne R hne]; split_ifs <;> simp
  · by_cases hss : e = (I.source, I.sink)
    · rw [hss, I.varsOfRouteSet_z_source_sink]
      exact mul_nonneg (hμ_nonneg (I.source, I.sink) (mem_fullArcFinset_iff.mpr I.source_ne_sink))
        (Nat.cast_nonneg _)
    · rw [I.varsOfRouteSet_z_of_ne R hss]
      refine Finset.sum_nonneg fun r hr ↦ I.arcArrivalMean_nonneg (fun a ha ↦ hμ_nonneg a ?_) e
      exact arcFinset_subset_fullArcFinset
        (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr)).1.nodup (mem_arcFinset_iff.mpr ha)

/-- Under nonnegative arc expectations, the variables reconstructed from a valid route set form
an integer route flow. -/
theorem StopInstance.IsValidRouteSet.isIntegerRouteFlow_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2) :
    I.IsIntegerRouteFlow (I.varsOfRouteSet R) :=
  (I.isIntegerRouteFlow_iff _).mpr
    ⟨hR.satisfiesStartEnd_varsOfRouteSet, hR.satisfiesConnectivity_varsOfRouteSet,
      hR.satisfiesIntDomains_varsOfRouteSet hμ_nonneg,
      hR.satisfiesDepotBoundary_varsOfRouteSet, hR.satisfiesSubtourElim_varsOfRouteSet⟩

private lemma isIntegerRouteFlow_zero_z {I : StopInstance V} {R : Finset (List V)}
    (hR : I.IsValidRouteSet R) :
    I.IsIntegerRouteFlow
      { x := (I.varsOfRouteSet R).x, y := (I.varsOfRouteSet R).y, z := fun _ ↦ 0 } := by
  let sol₀ : FirstStageVars V :=
    { x := (I.varsOfRouteSet R).x, y := (I.varsOfRouteSet R).y, z := fun _ ↦ 0 }
  refine (I.isIntegerRouteFlow_iff sol₀).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [sol₀, I.satisfiesStartEnd_iff] using
      (I.satisfiesStartEnd_iff _).mp hR.satisfiesStartEnd_varsOfRouteSet
  · simpa [sol₀, I.satisfiesConnectivity_iff] using
      (I.satisfiesConnectivity_iff _).mp hR.satisfiesConnectivity_varsOfRouteSet
  · rw [I.satisfiesIntDomains_iff]
    refine ⟨fun k _ ↦ ?_, fun e _ hne ↦ ?_, fun _ _ ↦ le_rfl,
      I.fleetSize - R.card, I.varsOfRouteSet_x_source_sink R⟩
    · simp only [sol₀, I.varsOfRouteSet_y]; split_ifs <;> simp
    · simp only [sol₀, I.varsOfRouteSet_x_of_ne R hne]; split_ifs <;> simp
  · simpa [sol₀, I.satisfiesDepotBoundary_iff] using
      (I.satisfiesDepotBoundary_iff _).mp hR.satisfiesDepotBoundary_varsOfRouteSet
  · simpa [sol₀, I.satisfiesSubtourElim_iff] using
      (I.satisfiesSubtourElim_iff _).mp hR.satisfiesSubtourElim_varsOfRouteSet

/-- The active routes of `I.varsOfRouteSet R` recover `R` exactly. -/
theorem StopInstance.IsValidRouteSet.activeRoutes_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.activeRoutes (I.varsOfRouteSet R) = R := by
  let sol₀ : FirstStageVars V :=
    { x := (I.varsOfRouteSet R).x, y := (I.varsOfRouteSet R).y, z := fun _ ↦ 0 }
  have hsol₀ : I.IsIntegerRouteFlow sol₀ := isIntegerRouteFlow_zero_z hR
  have hact_eq : I.activeRoutes (I.varsOfRouteSet R) = I.activeRoutes sol₀ := by
    ext r
    simp [I.mem_activeRoutes_iff, sol₀]
  rw [hact_eq]
  ext r'
  rw [I.mem_activeRoutes_iff]
  refine ⟨fun ⟨hne', hx'⟩ ↦ ?_, fun hr' ↦
    ⟨hR.isNonEmptyRoute hr', fun e he ↦ hR.varsOfRouteSet_x_of_mem hr' he⟩⟩
  obtain ⟨hroute', hw_ne'⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hne'
  set k := (Digraph.pathInterior r').head hw_ne'
  have hk : k ∈ I.customers := I.customerFinset_subset_customers r'
    (by rw [I.customerFinset_isRoute hroute', mem_nodeFinset_iff]; exact List.head_mem hw_ne')
  have hfc' : firstCustomer? r' = some k := by
    rw [firstCustomer?_def, List.head?_eq_some_head hw_ne']
  have harc_sk : (I.source, k) ∈ arcFinset r' := (source_arc_mem_iff hne').mpr hfc'
  have hx_sk : sol₀.x (I.source, k) = 1 := hx' (I.source, k) harc_sk
  have hne_ss : (I.source, k) ≠ (I.source, I.sink) := fun h ↦
    (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2
  have hx_var : (I.varsOfRouteSet R).x (I.source, k) = 1 := hx_sk
  rw [I.varsOfRouteSet_x_of_ne R hne_ss] at hx_var
  have hex : ∃ r ∈ R, (I.source, k) ∈ arcFinset r := by
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hx_var
    norm_num at hx_var
  obtain ⟨r, hr, harc_r⟩ := hex
  have hr_act : r ∈ I.activeRoutes sol₀ := (I.mem_activeRoutes_iff sol₀).mpr
    ⟨hR.isNonEmptyRoute hr, fun e he ↦ hR.varsOfRouteSet_x_of_mem hr he⟩
  have hfc_r : firstCustomer? r = some k :=
    (source_arc_mem_iff (hR.isNonEmptyRoute hr)).mp harc_r
  obtain ⟨_, _, huniq⟩ := (hsol₀.x_source_customer_eq_one_iff hk).mp hx_sk
  have hr'_act : r' ∈ I.activeRoutes sol₀ := (I.mem_activeRoutes_iff sol₀).mpr ⟨hne', hx'⟩
  have heq : r' = r :=
    (huniq r' ⟨hr'_act, hfc'⟩).trans (huniq r ⟨hr_act, hfc_r⟩).symm
  exact heq ▸ hr

/-- The first-stage recourse objective evaluated at `I.varsOfRouteSet R` equals
`I.solutionRecourse R`. -/
theorem StopInstance.IsValidRouteSet.firstStageRecourse_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.firstStageRecourse (I.varsOfRouteSet R) = I.solutionRecourse R := by
  rw [I.firstStageRecourse_def, hR.activeRoutes_varsOfRouteSet]

end FiniteFlowReconstruction
end IntegerFlowReconstruction

/-! ### Section 4: First-Stage LP and Chance-Constrained Feasibility Reconstruction -/

section FirstStageReconstruction
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reconstructed variables satisfy Gavish–Graves arrival-time flow-balance constraints. -/
theorem StopInstance.IsValidRouteSet.satisfiesFlowBalance_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.SatisfiesFlowBalance (I.varsOfRouteSet R) := by
  rw [I.satisfiesFlowBalance_iff]
  intro k hk
  have hkc := I.mem_customers_iff.mp hk
  by_cases hex : ∃ r ∈ R, k ∈ I.customerFinset r
  · obtain ⟨r, hr, hkr⟩ := hex
    obtain ⟨u, v, huk, hkv, hinf, huniq_in, huniq_out⟩ :=
      unique_incident_arcs_of_mem_customer hR hr hkr
    have harc_uk : (u, k) ∈ arcFinset r :=
      mem_arcFinset_iff.mpr (hinf.subset (by simp))
    have harc_kv : (k, v) ∈ arcFinset r :=
      mem_arcFinset_iff.mpr (hinf.subset (by simp))
    have hin_mem : (u, k) ∈ (fullArcFinset V).filter (·.2 = k) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr huk, rfl⟩
    have hout_mem : (k, v) ∈ (fullArcFinset V).filter (·.1 = k) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hkv, rfl⟩
    have hz_out : ∑ e ∈ (fullArcFinset V).filter (·.1 = k), (I.varsOfRouteSet R).z e =
        I.arcArrivalMean r (k, v) := by
      rw [← Finset.add_sum_erase _ _ hout_mem, hR.varsOfRouteSet_z_of_mem hr harc_kv]
      rw [Finset.sum_eq_zero fun e he ↦ ?_, add_zero]
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp he
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hf
      exact I.varsOfRouteSet_z_eq_zero_of_notMem R
        (fun h ↦ hkc.1 (he1 ▸ (Prod.mk.inj h).1)) (huniq_out e he1 hne)
    have hz_in : ∑ e ∈ (fullArcFinset V).filter (·.2 = k), (I.varsOfRouteSet R).z e =
        I.arcArrivalMean r (u, k) := by
      rw [← Finset.add_sum_erase _ _ hin_mem, hR.varsOfRouteSet_z_of_mem hr harc_uk]
      rw [Finset.sum_eq_zero fun e he ↦ ?_, add_zero]
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp he
      obtain ⟨_, he2⟩ := Finset.mem_filter.mp hf
      exact I.varsOfRouteSet_z_eq_zero_of_notMem R
        (fun h ↦ hkc.2 (he2 ▸ (Prod.mk.inj h).2)) (huniq_in e he2 hne)
    have hμ_out : ∑ e ∈ (fullArcFinset V).filter (·.1 = k),
        I.μ e.1 e.2 * (I.varsOfRouteSet R).x e = I.μ k v := by
      rw [← Finset.add_sum_erase _ _ hout_mem, hR.varsOfRouteSet_x_of_mem hr harc_kv, mul_one]
      rw [Finset.sum_eq_zero fun e he ↦ ?_, add_zero]
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp he
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hf
      rw [I.varsOfRouteSet_x_eq_zero_of_notMem R
        (fun h ↦ hkc.1 (he1 ▸ (Prod.mk.inj h).1)) (huniq_out e he1 hne), mul_zero]
    rw [hz_out, hz_in, hμ_out,
      arcArrivalMean_step (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr)).1.nodup hinf]
    ring
  · push Not at hex
    have hzero_out : ∀ e ∈ (fullArcFinset V).filter (·.1 = k),
        (I.varsOfRouteSet R).x e = 0 ∧ (I.varsOfRouteSet R).z e = 0 := fun e he ↦ by
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp he
      have hne : e ≠ (I.source, I.sink) := fun h ↦ hkc.1 (he1 ▸ (Prod.mk.inj h).1)
      have hnot : ∀ r ∈ R, e ∉ arcFinset r := fun r hr harc ↦ hex r hr
        (I.mem_customerFinset_iff.mpr
          ⟨he1 ▸ (mem_of_mem_arcList (mem_arcFinset_iff.mp harc)).1, hkc.1, hkc.2⟩)
      exact ⟨I.varsOfRouteSet_x_eq_zero_of_notMem R hne hnot,
        I.varsOfRouteSet_z_eq_zero_of_notMem R hne hnot⟩
    have hzero_in : ∀ e ∈ (fullArcFinset V).filter (·.2 = k),
        (I.varsOfRouteSet R).z e = 0 := fun e he ↦ by
      obtain ⟨_, he2⟩ := Finset.mem_filter.mp he
      have hne : e ≠ (I.source, I.sink) := fun h ↦ hkc.2 (he2 ▸ (Prod.mk.inj h).2)
      refine I.varsOfRouteSet_z_eq_zero_of_notMem R hne fun r hr harc ↦ hex r hr ?_
      exact I.mem_customerFinset_iff.mpr
        ⟨he2 ▸ (mem_of_mem_arcList (mem_arcFinset_iff.mp harc)).2, hkc.1, hkc.2⟩
    rw [Finset.sum_eq_zero fun e he ↦ (hzero_out e he).2,
      Finset.sum_eq_zero hzero_in,
      Finset.sum_eq_zero fun e he ↦ by rw [(hzero_out e he).1, mul_zero], sub_zero]

/-- Reconstructed variables satisfy the arrival-time lower-bound constraints under zero diagonal
depot expectations and the mean triangle inequality. -/
theorem StopInstance.IsValidRouteSet.satisfiesFlowLB_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) :
    I.SatisfiesFlowLB (I.varsOfRouteSet R) := by
  rw [I.satisfiesFlowLB_iff]
  rintro ⟨u, v⟩ _
  dsimp
  by_cases hss : (u, v) = (I.source, I.sink)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
    rw [I.varsOfRouteSet_x_source_sink, I.varsOfRouteSet_z_source_sink, hμ_diag.1, zero_add]
  · by_cases hex : ∃ r ∈ R, (u, v) ∈ arcFinset r
    · obtain ⟨r, hr, her⟩ := hex
      rw [hR.varsOfRouteSet_x_of_mem hr her, mul_one, hR.varsOfRouteSet_z_of_mem hr her]
      have hroute := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr)).1
      obtain ⟨A, B, hAB⟩ := exists_append_of_mem_arcList (mem_arcFinset_iff.mp her)
      dsimp at hAB
      have hnd : (A ++ [u] ++ v :: B).Nodup := by simpa [hAB] using hroute.nodup
      have harr : I.arcArrivalMean r (u, v) =
          ((arcList (A ++ [u])).map fun a ↦ I.μ a.1 a.2).sum + I.μ u v := by
        simpa [← hAB] using arcArrivalMean_append (I := I) A u v B hnd
      rw [harr]
      refine add_le_add ?_ le_rfl
      cases A with
      | nil =>
        have hu : u = I.source := by simpa [hAB] using hroute.head?_eq
        rw [hu, hμ_diag.1]
        simp
      | cons a A' =>
        let P := a :: A' ++ [u]
        have hP_nd : P.Nodup := (List.nodup_append.mp (hAB ▸ hroute.nodup)).1
        have hP_dir : (stopDigraph V).IsDirectedPath P :=
          isDirectedPath_stopDigraph_iff.mpr ⟨List.cons_ne_nil _ _, hP_nd⟩
        have hP_len : 2 ≤ P.length := by simp [P]
        have hP_head : P.head? = some I.source := by
          have ha : a = I.source := by simpa [hAB] using hroute.head?_eq
          simp [P, ha]
        have hP_last : P.getLast? = some u := by
          dsimp [P]; rw [← List.cons_append]; exact List.getLast?_concat
        calc I.μ I.source u
            ≤ I.routeMean P := hμ_tri.arc_le_routeMean hP_dir hP_len hP_head hP_last
          _ = ((arcList P).map fun a ↦ I.μ a.1 a.2).sum := I.routeMean_eq_list_sum hP_nd
    · push Not at hex
      rw [I.varsOfRouteSet_x_eq_zero_of_notMem R hss hex,
        I.varsOfRouteSet_z_eq_zero_of_notMem R hss hex, mul_zero]

/-- Reconstructed variables satisfy the arrival-time upper-bound constraints under zero diagonal
depot expectations, the mean triangle inequality, route mean bounds `≤ Tmax`, and empty-route
validity. -/
theorem StopInstance.IsValidRouteSet.satisfiesFlowUB_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hmean : ∀ r ∈ R, I.routeMean r ≤ I.Tmax)
    (hempty : R.card = I.fleetSize ∨ I.μ I.source I.sink ≤ I.Tmax) :
    I.SatisfiesFlowUB (I.varsOfRouteSet R) := by
  rw [I.satisfiesFlowUB_iff]
  rintro ⟨u, v⟩ _
  dsimp
  by_cases hss : (u, v) = (I.source, I.sink)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
    rw [I.varsOfRouteSet_z_source_sink, I.varsOfRouteSet_x_source_sink, hμ_diag.2, sub_zero]
    rcases hempty with hcard | hle
    · simp [hcard]
    · exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · by_cases hex : ∃ r ∈ R, (u, v) ∈ arcFinset r
    · obtain ⟨r, hr, her⟩ := hex
      rw [hR.varsOfRouteSet_x_of_mem hr her, mul_one, hR.varsOfRouteSet_z_of_mem hr her]
      have hroute := (I.isNonEmptyRoute_iff.mp (hR.isNonEmptyRoute hr)).1
      obtain ⟨A, B, hAB⟩ := exists_append_of_mem_arcList (mem_arcFinset_iff.mp her)
      dsimp at hAB
      have hnd : (A ++ [u] ++ v :: B).Nodup := by simpa [hAB] using hroute.nodup
      have harr : I.arcArrivalMean r (u, v) =
          ((arcList (A ++ [u])).map fun a ↦ I.μ a.1 a.2).sum + I.μ u v := by
        simpa [← hAB] using arcArrivalMean_append (I := I) A u v B hnd
      have harc_r : arcList r =
          arcList (A ++ [u]) ++ [(u, v)] ++ arcList (v :: B) := by
        conv_lhs => rw [hAB]
        rw [arcList_append (by simp) (List.cons_ne_nil v B)]
        simp
      have hsum_r : I.arcArrivalMean r (u, v) +
          ((arcList (v :: B)).map fun a ↦ I.μ a.1 a.2).sum = I.routeMean r := by
        rw [harr, I.routeMean_eq_list_sum hroute.nodup, harc_r, List.map_append, List.map_append,
          List.sum_append, List.sum_append]
        simp
      have htail_le : I.μ v I.sink ≤
          ((arcList (v :: B)).map fun a ↦ I.μ a.1 a.2).sum := by
        cases B with
        | nil =>
          have hv : v = I.sink := by
            have hl := hroute.getLast?_eq
            rw [hAB, List.getLast?_append_of_ne_nil _ (by simp)] at hl
            simpa using hl
          rw [hv, hμ_diag.2]
          simp
        | cons b B' =>
          let Q := v :: b :: B'
          have hQ_nd : Q.Nodup := (List.nodup_append.mp (hAB ▸ hroute.nodup)).2.1
          have hQ_dir : (stopDigraph V).IsDirectedPath Q :=
            isDirectedPath_stopDigraph_iff.mpr ⟨List.cons_ne_nil _ _, hQ_nd⟩
          have hQ_len : 2 ≤ Q.length := by simp [Q]
          have hQ_head : Q.head? = some v := rfl
          have hQ_last : Q.getLast? = some I.sink := by
            have hl := hroute.getLast?_eq
            rwa [hAB, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
          calc I.μ v I.sink
              ≤ I.routeMean Q := hμ_tri.arc_le_routeMean hQ_dir hQ_len hQ_head hQ_last
            _ = ((arcList Q).map fun a ↦ I.μ a.1 a.2).sum := I.routeMean_eq_list_sum hQ_nd
      linarith [hmean r hr]
    · push Not at hex
      rw [I.varsOfRouteSet_x_eq_zero_of_notMem R hss hex,
        I.varsOfRouteSet_z_eq_zero_of_notMem R hss hex, mul_zero]

/-- Reconstructed variables satisfy the initial-depot flow initialization constraints. -/
theorem StopInstance.IsValidRouteSet.satisfiesDepotFlow_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R) :
    I.SatisfiesDepotFlow (I.varsOfRouteSet R) := by
  rw [I.satisfiesDepotFlow_iff]
  intro k hk
  have hne : (I.source, k) ≠ (I.source, I.sink) := fun h ↦
    (I.mem_customers_iff.mp hk).2 (Prod.mk.inj h).2
  by_cases hex : ∃ r ∈ R, (I.source, k) ∈ arcFinset r
  · obtain ⟨r, hr, her⟩ := hex
    rw [hR.varsOfRouteSet_x_of_mem hr her, mul_one, hR.varsOfRouteSet_z_of_mem hr her]
    obtain ⟨hroute, hw_ne⟩ :=
      I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp (hR.isNonEmptyRoute hr)
    have hfc := (source_arc_mem_iff (hR.isNonEmptyRoute hr)).mp her
    rw [firstCustomer?_def] at hfc
    obtain ⟨k', ws, hws⟩ := List.exists_cons_of_ne_nil hw_ne
    have hk_head : (Digraph.pathInterior r).head? = some k := hfc
    rw [hws, List.head?_cons, Option.some.injEq] at hk_head
    subst hk_head
    have hr_eq : r = I.source :: k' :: (ws ++ [I.sink]) := by
      simpa [hws, List.append_assoc] using hroute.eq_cons_pathInterior_concat
    rw [hr_eq, I.arcArrivalMean_head]
  · push Not at hex
    rw [I.varsOfRouteSet_x_eq_zero_of_notMem R hne hex,
      I.varsOfRouteSet_z_eq_zero_of_notMem R hne hex, mul_zero]

/-- Under nonnegative arc expectations, zero depot diagonal expectations, and the mean triangle
inequality, any valid route set whose routes have expected travel time `≤ Tmax` (and with `μ_{1n}
≤ Tmax` if empty routes are used) reconstructs a literal chance-relaxed first-stage solution. -/
theorem StopInstance.IsValidRouteSet.isLiteralRelaxedFirstStage_varsOfRouteSet
    {I : StopInstance V} {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hmean : ∀ r ∈ R, I.routeMean r ≤ I.Tmax)
    (hempty : R.card = I.fleetSize ∨ I.μ I.source I.sink ≤ I.Tmax) :
    I.IsLiteralRelaxedFirstStage (I.varsOfRouteSet R) :=
  (I.isLiteralRelaxedFirstStage_iff _).mpr
    ⟨hR.satisfiesStartEnd_varsOfRouteSet, hR.satisfiesConnectivity_varsOfRouteSet,
      hR.satisfiesFlowBalance_varsOfRouteSet,
      hR.satisfiesFlowUB_varsOfRouteSet hμ_diag hμ_tri hmean hempty,
      hR.satisfiesFlowLB_varsOfRouteSet hμ_diag hμ_tri,
      hR.satisfiesDepotFlow_varsOfRouteSet,
      hR.satisfiesIntDomains_varsOfRouteSet hμ_nonneg⟩

/-- Reconstructed variables from a valid route set satisfy the full chance-relaxed formulation
$\mathscr{F}$ (with depot boundary and subtour elimination constraints). -/
theorem StopInstance.IsValidRouteSet.isRelaxedFirstStage_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hmean : ∀ r ∈ R, I.routeMean r ≤ I.Tmax)
    (hempty : R.card = I.fleetSize ∨ I.μ I.source I.sink ≤ I.Tmax) :
    I.IsRelaxedFirstStage (I.varsOfRouteSet R) :=
  (I.isRelaxedFirstStage_iff _).mpr
    ⟨hR.isLiteralRelaxedFirstStage_varsOfRouteSet hμ_nonneg hμ_diag hμ_tri hmean hempty,
      hR.satisfiesDepotBoundary_varsOfRouteSet, hR.satisfiesSubtourElim_varsOfRouteSet⟩

/-- Under `1 / 2 ≤ I.α` and the expectation assumptions, any valid route set of feasible routes
reconstructs a feasible first-stage solution of the chance-constrained STOP formulation. -/
theorem StopInstance.IsValidRouteSet.isFeasibleFirstStage_varsOfRouteSet {I : StopInstance V}
    {R : Finset (List V)} (hR : I.IsValidRouteSet R)
    (hμ_nonneg : ∀ e ∈ fullArcFinset V, 0 ≤ I.μ e.1 e.2)
    (hμ_diag : I.μ I.source I.source = 0 ∧ I.μ I.sink I.sink = 0)
    (hμ_tri : I.MeanTriangleIneq) (hfeas : ∀ r ∈ R, I.IsFeasibleRoute r)
    (hα : 1 / 2 ≤ I.α) (hempty : R.card = I.fleetSize ∨ I.μ I.source I.sink ≤ I.Tmax) :
    I.IsFeasibleFirstStage (I.varsOfRouteSet R) := by
  have hmean : ∀ r ∈ R, I.routeMean r ≤ I.Tmax := fun r hr ↦
    (I.half_le_routeReliability_iff_routeMean_le r).mp
      (hα.trans ((I.isFeasibleRoute_iff).mp (hfeas r hr)).2)
  rw [I.isFeasibleFirstStage_iff]
  refine ⟨hR.isRelaxedFirstStage_varsOfRouteSet hμ_nonneg hμ_diag hμ_tri hmean hempty, ?_⟩
  rw [I.satisfiesChanceConstraints_iff, hR.activeRoutes_varsOfRouteSet]
  exact hfeas

end FirstStageReconstruction

/-! ### Section 5: Equivalence Between Integer Route Flows and Valid Route Sets -/

section Equivalence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The arc variables `sol.x` of any integer route flow coincide with `(I.varsOfRouteSet
(I.activeRoutes sol)).x`. -/
theorem StopInstance.IsIntegerRouteFlow.varsOfRouteSet_x_eq {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    (I.varsOfRouteSet (I.activeRoutes sol)).x = sol.x := by
  funext e
  obtain ⟨_, _, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  rw [I.satisfiesDepotBoundary_iff] at hbnd
  by_cases hss : e = (I.source, I.sink)
  · rw [hss, I.varsOfRouteSet_x_source_sink]
    have hadd := hsol.card_activeRoutes_add_empty
    rw [Nat.cast_sub hsol.card_activeRoutes_le_fleetSize]
    linarith
  · rw [I.varsOfRouteSet_x_of_ne _ hss]
    by_cases hdiag : e.1 = e.2
    · have hx0 : sol.x e = 0 := by
        rcases e with ⟨a, b⟩
        dsimp at hdiag
        subst hdiag
        exact (hbnd.1 a).2.2
      have hnot : ¬ ∃ r ∈ I.activeRoutes sol, e ∈ arcFinset r := by
        rintro ⟨r, hr, harc⟩
        have hnd := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1.nodup
        exact mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset hnd harc) hdiag
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hx0]
    · have hfull : e ∈ fullArcFinset V := mem_fullArcFinset_iff.mpr hdiag
      split_ifs with hex
      · exact ((hsol.x_eq_one_iff hfull hss).mpr hex).symm
      · have hne1 : sol.x e ≠ 1 := fun h1 ↦ hex ((hsol.x_eq_one_iff hfull hss).mp h1)
        exact ((hsol.x_eq_zero_or_one hss).resolve_right hne1).symm

/-- The visit variables `sol.y` of any integer route flow coincide with `(I.varsOfRouteSet
(I.activeRoutes sol)).y`. -/
theorem StopInstance.IsIntegerRouteFlow.varsOfRouteSet_y_eq {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) :
    (I.varsOfRouteSet (I.activeRoutes sol)).y = sol.y := by
  funext k
  obtain ⟨_, _, _, hbnd, _⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  rw [I.satisfiesDepotBoundary_iff] at hbnd
  rw [I.varsOfRouteSet_y]
  by_cases hk : k ∈ I.customers
  · split_ifs with hex
    · exact ((hsol.y_eq_one_iff hk).mpr hex).symm
    · have hne1 : sol.y k ≠ 1 := fun h1 ↦ hex ((hsol.y_eq_one_iff hk).mp h1)
      exact ((hsol.y_eq_zero_or_one k).resolve_right hne1).symm
  · have hnot : ¬ ∃ r ∈ I.activeRoutes sol, k ∈ I.customerFinset r := by
      rintro ⟨r, hr, hkr⟩
      exact hk (I.customerFinset_subset_customers r hkr)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hbnd.2 k hk]

/-- A first-stage solution `sol` is an integer route flow iff its `(x, y)` components are
reconstructed from a valid route set `R` and `sol.z` is nonnegative on all arcs. -/
theorem StopInstance.isIntegerRouteFlow_iff_exists_isValidRouteSet (I : StopInstance V)
    (sol : FirstStageVars V) :
    I.IsIntegerRouteFlow sol ↔
      (∃ R : Finset (List V), I.IsValidRouteSet R ∧
        sol.x = (I.varsOfRouteSet R).x ∧ sol.y = (I.varsOfRouteSet R).y) ∧
        ∀ e ∈ fullArcFinset V, 0 ≤ sol.z e := by
  constructor
  · intro hsol
    have hdom := ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.1
    rw [I.satisfiesIntDomains_iff] at hdom
    exact ⟨⟨I.activeRoutes sol, hsol.isValidRouteSet_activeRoutes,
      hsol.varsOfRouteSet_x_eq.symm, hsol.varsOfRouteSet_y_eq.symm⟩, hdom.2.2.1⟩
  · rintro ⟨⟨R, hR, hx, hy⟩, hz⟩
    rw [I.isIntegerRouteFlow_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [hx, I.satisfiesStartEnd_iff] using
        (I.satisfiesStartEnd_iff _).mp hR.satisfiesStartEnd_varsOfRouteSet
    · simpa [hx, hy, I.satisfiesConnectivity_iff] using
        (I.satisfiesConnectivity_iff _).mp hR.satisfiesConnectivity_varsOfRouteSet
    · rw [I.satisfiesIntDomains_iff]
      refine ⟨fun k _ ↦ ?_, fun e _ hne ↦ ?_, hz, I.fleetSize - R.card, ?_⟩
      · simp only [hy, I.varsOfRouteSet_y]; split_ifs <;> simp
      · simp only [hx, I.varsOfRouteSet_x_of_ne R hne]; split_ifs <;> simp
      · rw [hx, I.varsOfRouteSet_x_source_sink]
    · simpa [hx, hy, I.satisfiesDepotBoundary_iff] using
        (I.satisfiesDepotBoundary_iff _).mp hR.satisfiesDepotBoundary_varsOfRouteSet
    · simpa [hx, hy, I.satisfiesSubtourElim_iff] using
        (I.satisfiesSubtourElim_iff _).mp hR.satisfiesSubtourElim_varsOfRouteSet

/-- Pair `(x, y)` extends to an integer route flow iff it is reconstructed from some valid route
set `R`. -/
theorem StopInstance.exists_z_isIntegerRouteFlow_iff_exists_isValidRouteSet (I : StopInstance V)
    (x : V × V → ℝ) (y : V → ℝ) :
    (∃ z : V × V → ℝ, I.IsIntegerRouteFlow { x := x, y := y, z := z }) ↔
      ∃ R : Finset (List V), I.IsValidRouteSet R ∧
        x = (I.varsOfRouteSet R).x ∧ y = (I.varsOfRouteSet R).y := by
  constructor
  · rintro ⟨z, hz⟩
    exact ((I.isIntegerRouteFlow_iff_exists_isValidRouteSet _).mp hz).1
  · rintro ⟨R, hR, hx, hy⟩
    exact ⟨fun _ ↦ 0, (I.isIntegerRouteFlow_iff_exists_isValidRouteSet _).mpr
      ⟨⟨R, hR, hx, hy⟩, fun _ _ ↦ le_rfl⟩⟩

end Equivalence

end Papers.arxiv_2608_29119
