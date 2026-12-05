module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.OMCostSchemes
public import Papers.arxiv_2609_21985.OMCostAndAlignments
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Metric Axioms, Lipschitz Bounds, Perturbations, and Multichannel OM Costs

This module establishes the metric axioms for Optimal Matching distance (`omDissim`), concatenation
subadditivity, uniform upper bounds via `maxSubst`, Hamming Lipschitz and one-step shift/prefix
perturbation bounds on `omDistVec`, and multichannel weighted OM cost schemes.

## Main declarations

- `omDissim_nonneg`, `omDissim_self`, `omDissim_symm`, `omDissim_triangle`,
  `eq_of_omDissim_eq_zero`, `omDissim_append_le`: metric properties and subadditivity.
- `maxSubst`, `maxGapCost`, `omDistVec_le_sum_cSub`, `omDissim_le_maxSubst_mul`,
  `abs_omDistVec_sub_le`, `abs_omDistVec_shift_left_sub_le`,
  `abs_omDistVec_shift_right_sub_le`, `omDistVec_succ_prefix_le`: substitution/gap bounds and
  Lipschitz/shift/prefix perturbation estimates.
- `mcSubCost`, `mcInsCost`, `mcDelCost`, `isMetricOMCost_multichannel`: multichannel weighted OM
  cost scheme and preservation of metric cost axioms.

## Source correspondence

- `main.tex` (Sections 2.1–2.2, Section 4, and Section 6.1):
  - Metric properties and `\eqref{eq:Mdef}`: `omDissim_symm`, `omDissim_triangle`,
    `eq_of_omDissim_eq_zero`, `maxSubst`, `omDissim_le_maxSubst_mul`.
  - Equation `\eqref{eq:subadd}`: `omDissim_append_le`.
  - Bounded differences `\eqref{eq:bd}`: `abs_omDistVec_sub_le`.
  - Multichannel costs: `mcSubCost`, `mcInsCost`, `mcDelCost`, `isMetricOMCost_multichannel`.

-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2609_21985

/-! ### 1. Metric Properties and Subadditivity of OM Distance -/

section MetricAndSubadditivity

variable {α : Type*}

/-- Nonnegativity of `omDissim`. -/
theorem omDissim_nonneg {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (x y : List α) : 0 ≤ omDissim cSub cIns cDel x y := by
  obtain ⟨π₀⟩ := editPath_nonempty x y
  exact le_csInf ⟨_, π₀, rfl⟩ fun _ ⟨π, h'⟩ ↦ h' ▸ editPathCost_nonneg h π

/-- Every string has zero OM dissimilarity to itself. -/
theorem omDissim_self {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (x : List α) : omDissim cSub cIns cDel x x = 0 := by
  have hbdd : BddBelow {r : ℝ | ∃ π : EditPath α x x, editPathCost cSub cIns cDel π = r} :=
    ⟨0, fun _ ⟨π, h'⟩ ↦ h' ▸ editPathCost_nonneg h π⟩
  exact le_antisymm (csInf_le hbdd ⟨.nil x, editPathCost_nil cSub cIns cDel x⟩)
    (omDissim_nonneg h x x)

/-- Symmetry of the OM distance under a metric OM cost scheme. -/
theorem omDissim_symm {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (x y : List α) :
    omDissim cSub δ δ x y = omDissim cSub δ δ y x := by
  rw [omDissim_eq_sInf_alignmentCost h x y, omDissim_eq_sInf_alignmentCost h y x]
  congr 1; ext r
  exact ⟨fun ⟨ax, ay, h1, h2⟩ ↦
      ⟨ay, ax, isAlignment_swap h1, (alignmentCost_swap h ax ay).trans h2⟩,
    fun ⟨ay, ax, h1, h2⟩ ↦
      ⟨ax, ay, isAlignment_swap h1, (alignmentCost_swap h ay ax).trans h2⟩⟩

/-- Triangle inequality for `omDissim`. -/
theorem omDissim_triangle {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (x y z : List α) :
    omDissim cSub cIns cDel x z ≤ omDissim cSub cIns cDel x y + omDissim cSub cIns cDel y z := by
  have hbdd : BddBelow {r : ℝ | ∃ π : EditPath α x z, editPathCost cSub cIns cDel π = r} :=
    ⟨0, fun _ ⟨π, h'⟩ ↦ h' ▸ editPathCost_nonneg h π⟩
  have hle : ∀ (p : EditPath α x y) (q : EditPath α y z),
      omDissim cSub cIns cDel x z - editPathCost cSub cIns cDel q ≤
        editPathCost cSub cIns cDel p := by
    intro p q
    have hpq : omDissim cSub cIns cDel x z ≤
        editPathCost cSub cIns cDel p + editPathCost cSub cIns cDel q := by
      rw [← editPathCost_trans]
      exact csInf_le hbdd ⟨p.trans q, rfl⟩
    linarith
  obtain ⟨p₀⟩ := editPath_nonempty x y; obtain ⟨q₀⟩ := editPath_nonempty y z
  have h1 : ∀ q : EditPath α y z,
      omDissim cSub cIns cDel x z - editPathCost cSub cIns cDel q ≤ omDissim cSub cIns cDel x y :=
    fun q ↦ le_csInf ⟨_, p₀, rfl⟩ fun _ ⟨p, h'⟩ ↦ h' ▸ hle p q
  have h2 : omDissim cSub cIns cDel x z - omDissim cSub cIns cDel x y ≤
      omDissim cSub cIns cDel y z :=
    le_csInf ⟨_, q₀, rfl⟩ fun _ ⟨q, h'⟩ ↦ by linarith [h1 q]
  linarith

private theorem list_eq_zero_of_sum_eq_zero {l : List ℝ}
    (hnonneg : ∀ r ∈ l, 0 ≤ r) (hsum : l.sum = 0) : ∀ r ∈ l, r = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp] at hnonneg hsum ⊢
    have ha : a = 0 := by have hl : 0 ≤ l.sum := List.sum_nonneg hnonneg.2; linarith
    exact ⟨ha, ih hnonneg.2 (by linarith)⟩

/-- Definiteness of the OM distance: zero OM distance implies string equality. -/
theorem eq_of_omDissim_eq_zero {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {x y : List α} (hxy : omDissim cSub δ δ x y = 0) : x = y := by
  obtain ⟨ax, ay, ⟨hlen, -, rfl, rfl⟩, hcost⟩ := exists_optimal_alignment h x y
  rw [hxy, alignmentCost_def] at hcost
  have hzero : ∀ p ∈ List.zip ax ay, dBar cSub δ p.1 p.2 = 0 := by
    have hmap := list_eq_zero_of_sum_eq_zero (fun r hr ↦ by
      rcases List.mem_map.1 hr with ⟨p, _, rfl⟩; exact dBar_nonneg h p.1 p.2) hcost
    exact fun p hp ↦ hmap _ (List.mem_map_of_mem hp)
  have haxay : ax = ay := List.ext_getElem hlen fun i hi1 hi2 ↦ by
    have hi : i < (List.zip ax ay).length := by simp [hi1, hi2]
    exact eq_of_dBar_eq_zero h (hzero _ (by simpa [List.getElem_zip] using List.getElem_mem hi))
  subst haxay; rfl

private def shiftEditOp' (k : ℕ) : EditOp α → EditOp α
  | .subst pos a b => .subst (k + pos) a b
  | .del pos a => .del (k + pos) a
  | .ins pos b => .ins (k + pos) b

private theorem editOpCost_shiftEditOp' (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    (k : ℕ) (op : EditOp α) :
    editOpCost cSub cIns cDel (shiftEditOp' k op) = editOpCost cSub cIns cDel op := by
  cases op <;> rfl

private theorem applyEditOp_append_right (op : EditOp α) (u v z : List α)
    (hop : applyEditOp op u = some v) : applyEditOp op (u ++ z) = some (v ++ z) := by
  classical
  cases op with
  | subst pos a b =>
    simp only [applyEditOp_subst] at hop ⊢; split_ifs at hop with hget; cases hop
    have hpos : pos < u.length := (List.getElem?_eq_some_iff.1 hget).1
    rw [List.getElem?_append_left hpos, hget, ite_eq_left rfl, List.set_append, ite_eq_left hpos]
  | del pos a =>
    simp only [applyEditOp_del] at hop ⊢; split_ifs at hop with hget; cases hop
    have hpos : pos < u.length := (List.getElem?_eq_some_iff.1 hget).1
    rw [List.getElem?_append_left hpos, hget, ite_eq_left rfl, List.eraseIdx_append,
      ite_eq_left hpos]
  | ins pos b =>
    simp only [applyEditOp_ins] at hop ⊢; split_ifs at hop with hpos; cases hop
    have hpos' : pos ≤ (u ++ z).length := by rw [List.length_append]; omega
    rw [ite_eq_left hpos', list_insertIdx_append_right z hpos b]

private theorem applyEditOp_append_left (op : EditOp α) (w u v : List α)
    (hop : applyEditOp op u = some v) :
    applyEditOp (shiftEditOp' w.length op) (w ++ u) = some (w ++ v) := by
  classical
  cases op with
  | subst pos a b =>
    simp only [shiftEditOp', applyEditOp_subst] at hop ⊢; split_ifs at hop with hget; cases hop
    rw [List.getElem?_append_right (Nat.le_add_right w.length pos), Nat.add_sub_cancel_left,
      hget, ite_eq_left rfl, List.set_append]; simp
  | del pos a =>
    simp only [shiftEditOp', applyEditOp_del] at hop ⊢; split_ifs at hop with hget; cases hop
    rw [List.getElem?_append_right (Nat.le_add_right w.length pos), Nat.add_sub_cancel_left,
      hget, ite_eq_left rfl, List.eraseIdx_append]; simp
  | ins pos b =>
    simp only [shiftEditOp', applyEditOp_ins] at hop ⊢; split_ifs at hop with hpos; cases hop
    have hpos' : w.length + pos ≤ (w ++ u).length := by rw [List.length_append]; omega
    rw [ite_eq_left hpos', list_insertIdx_append_left w u pos b]

private def EditPath.appendRight {x y : List α} (z : List α) :
    EditPath α x y → EditPath α (x ++ z) (y ++ z)
  | .nil x => .nil (x ++ z)
  | .cons op hop rest => .cons op (applyEditOp_append_right op _ _ z hop) (rest.appendRight z)

private def EditPath.appendLeft (w : List α) {x y : List α} :
    EditPath α x y → EditPath α (w ++ x) (w ++ y)
  | .nil x => .nil (w ++ x)
  | .cons op hop rest =>
    .cons (shiftEditOp' w.length op) (applyEditOp_append_left op w _ _ hop) (rest.appendLeft w)

private theorem editPathCost_appendRight (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    {x y : List α} (z : List α) (π : EditPath α x y) :
    editPathCost cSub cIns cDel (π.appendRight z) = editPathCost cSub cIns cDel π := by
  induction π with | nil _ => rfl | cons _ _ _ ih => simp [EditPath.appendRight, ih]

private theorem editPathCost_appendLeft (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    (w : List α) {x y : List α} (π : EditPath α x y) :
    editPathCost cSub cIns cDel (π.appendLeft w) = editPathCost cSub cIns cDel π := by
  induction π with
  | nil _ => rfl
  | cons _ _ _ ih => simp [EditPath.appendLeft, editOpCost_shiftEditOp', ih]

/-- Subadditivity of `omDissim` under string concatenation. -/
theorem omDissim_append_le {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (x₁ x₂ y₁ y₂ : List α) :
    omDissim cSub cIns cDel (x₁ ++ x₂) (y₁ ++ y₂) ≤
      omDissim cSub cIns cDel x₁ y₁ + omDissim cSub cIns cDel x₂ y₂ := by
  refine (omDissim_triangle h (x₁ ++ x₂) (y₁ ++ x₂) (y₁ ++ y₂)).trans (add_le_add ?_ ?_)
  · obtain ⟨π₀⟩ := editPath_nonempty x₁ y₁
    have hbdd : BddBelow
        {r : ℝ | ∃ π : EditPath α (x₁ ++ x₂) (y₁ ++ x₂), editPathCost cSub cIns cDel π = r} :=
      ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ editPathCost_nonneg h p⟩
    refine le_csInf ⟨_, π₀, rfl⟩ fun _ ⟨π, h'⟩ ↦ ?_
    rw [← h', ← editPathCost_appendRight cSub cIns cDel x₂ π]
    exact csInf_le hbdd ⟨π.appendRight x₂, rfl⟩
  · obtain ⟨π₀⟩ := editPath_nonempty x₂ y₂
    have hbdd : BddBelow
        {r : ℝ | ∃ π : EditPath α (y₁ ++ x₂) (y₁ ++ y₂), editPathCost cSub cIns cDel π = r} :=
      ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ editPathCost_nonneg h p⟩
    refine le_csInf ⟨_, π₀, rfl⟩ fun _ ⟨π, h'⟩ ↦ ?_
    rw [← h', ← editPathCost_appendLeft cSub cIns cDel y₁ π]
    exact csInf_le hbdd ⟨π.appendLeft y₁, rfl⟩

end MetricAndSubadditivity

/-! ### 2. Substitution Bounds and Lipschitz / Shift Perturbations -/

section SubstitutionAndShiftBounds

variable {α : Type*}

/-- Maximum substitution cost `M = \max_{a, b \in \Sigma} c_{\mathrm{sub}}(a, b)` over a finite
alphabet. -/
noncomputable def maxSubst [Fintype α] (cSub : α → α → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (α × α)).Nonempty then
    Finset.univ.sup' h (fun p ↦ cSub p.1 p.2)
  else 0

/-- Supremum characterization of `maxSubst`. -/
theorem maxSubst_def [Fintype α] (cSub : α → α → ℝ) :
    maxSubst cSub = sSup (Set.range fun p : α × α ↦ cSub p.1 p.2) := by
  unfold maxSubst
  split_ifs with h
  · apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun p _ ↦
        le_csSup (Set.toFinite _).bddAbove ⟨p, rfl⟩
    · obtain ⟨p₀, _⟩ := h
      refine csSup_le ⟨cSub p₀.1 p₀.2, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact Finset.le_sup' (fun q : α × α ↦ cSub q.1 q.2) (Finset.mem_univ p)
  · have : IsEmpty (α × α) := ⟨fun p ↦ h ⟨p, Finset.mem_univ p⟩⟩
    simp [Set.range_eq_empty]

/-- Every substitution cost is bounded above by `maxSubst cSub`. -/
theorem cSub_le_maxSubst [Fintype α] (cSub : α → α → ℝ) (a b : α) :
    cSub a b ≤ maxSubst cSub := by
  rw [maxSubst_def]
  exact le_csSup (Set.toFinite _).bddAbove ⟨(a, b), rfl⟩

/-- `maxSubst cSub` is nonnegative under `IsOMCost`. -/
theorem maxSubst_nonneg [Fintype α] {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) : 0 ≤ maxSubst cSub := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne; exact (h.sub_nonneg a a).trans (cSub_le_maxSubst cSub a a)
  · rw [not_nonempty_iff] at hne; simp [maxSubst_def, Set.range_eq_empty]

/-- When `|\Sigma| \ge 2` and the cost scheme is metric, `maxSubst cSub > 0`. -/
theorem maxSubst_pos_of_two_le_card [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (hcard : 2 ≤ Fintype.card α) : 0 < maxSubst cSub := by
  obtain ⟨a, b, hab⟩ := (Fintype.one_lt_card_iff (α := α)).1 (by omega)
  exact (h.sub_pos_of_ne a b hab).trans_le (cSub_le_maxSubst cSub a b)

/-- Maximum gap cost `\max_{a \in \Sigma} \delta(a)` over a finite alphabet. -/
noncomputable def maxGapCost [Fintype α] (δ : α → ℝ) : ℝ :=
  if h : (Finset.univ : Finset α).Nonempty then
    Finset.univ.sup' h δ
  else 0

/-- Supremum characterization of `maxGapCost`. -/
theorem maxGapCost_def [Fintype α] (δ : α → ℝ) :
    maxGapCost δ = sSup (Set.range δ) := by
  unfold maxGapCost
  split_ifs with h
  · apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun a _ ↦
        le_csSup (Set.toFinite _).bddAbove ⟨a, rfl⟩
    · obtain ⟨a₀, _⟩ := h
      refine csSup_le ⟨δ a₀, a₀, rfl⟩ ?_
      rintro _ ⟨a, rfl⟩
      exact Finset.le_sup' δ (Finset.mem_univ a)
  · have : IsEmpty α := ⟨fun a ↦ h ⟨a, Finset.mem_univ a⟩⟩
    simp [Set.range_eq_empty]

/-- Pointwise upper bound on `δ` by `maxGapCost δ`. -/
theorem le_maxGapCost [Fintype α] (δ : α → ℝ) (a : α) :
    δ a ≤ maxGapCost δ := by
  rw [maxGapCost_def]
  exact le_csSup (Set.toFinite _).bddAbove ⟨a, rfl⟩

/-- `maxGapCost` is nonnegative for any insertion cost under `IsOMCost`. -/
theorem maxGapCost_ins_nonneg [Fintype α] {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) : 0 ≤ maxGapCost cIns := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne; exact (h.ins_pos a).le.trans (le_maxGapCost cIns a)
  · rw [not_nonempty_iff] at hne; simp [maxGapCost_def, Set.range_eq_empty]

/-- `maxGapCost` is nonnegative for any deletion cost under `IsOMCost`. -/
theorem maxGapCost_del_nonneg [Fintype α] {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) : 0 ≤ maxGapCost cDel := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne; exact (h.del_pos a).le.trans (le_maxGapCost cDel a)
  · rw [not_nonempty_iff] at hne; simp [maxGapCost_def, Set.range_eq_empty]

private theorem editPathCost_congr' {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    {x₁ x₂ y₁ y₂ : List α} (hx : x₁ = x₂) (hy : y₁ = y₂) (π : EditPath α x₁ y₁) :
    editPathCost cSub cIns cDel (hx ▸ hy ▸ π) = editPathCost cSub cIns cDel π := by
  subst hx hy; rfl

private theorem exists_substPath_aux (cSub : α → α → ℝ) (cIns cDel : α → ℝ) :
    ∀ (x y : List α), x.length = y.length → ∀ (pref : List α),
      ∃ π : EditPath α (pref ++ x) (pref ++ y),
        editPathCost cSub cIns cDel π = ((List.zip x y).map fun p ↦ cSub p.1 p.2).sum
  | [], y, hlen, _ => by
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hlen.symm; exact ⟨.nil _, by simp⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: x, b :: y, hlen, pref => by
    obtain ⟨π, hπ⟩ := exists_substPath_aux cSub cIns cDel x y (Nat.succ.inj hlen) (pref ++ [b])
    have hop : applyEditOp (.subst pref.length a b) (pref ++ a :: x) =
        some (pref ++ b :: x) := by classical simp [applyEditOp_subst]
    have hx : (pref ++ [b]) ++ x = pref ++ b :: x := List.append_assoc pref [b] _
    have hy : (pref ++ [b]) ++ y = pref ++ b :: y := List.append_assoc pref [b] _
    refine ⟨.cons (.subst pref.length a b) hop (hx ▸ hy ▸ π), ?_⟩
    rw [editPathCost_cons, editOpCost_subst, editPathCost_congr' hx hy π, hπ,
      List.zip_cons_cons, List.map_cons, List.sum_cons]

private theorem omDissim_le_sum_zip {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) {x y : List α} (hlen : x.length = y.length) :
    omDissim cSub cIns cDel x y ≤ ((List.zip x y).map fun p ↦ cSub p.1 p.2).sum := by
  obtain ⟨π, hπ⟩ := exists_substPath_aux cSub cIns cDel x y hlen []
  simp only [List.nil_append] at π; rw [← hπ]
  have hbdd : BddBelow {r : ℝ | ∃ p : EditPath α x y, editPathCost cSub cIns cDel p = r} :=
    ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ editPathCost_nonneg h p⟩
  exact csInf_le hbdd ⟨π, rfl⟩

/-- For equal-length vectors `x, y : Fin n → α`, `omDistVec` is at most the coordinatewise
sum of substitution costs. -/
theorem omDistVec_le_sum_cSub {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) {n : ℕ} (x y : Fin n → α) :
    omDistVec cSub cIns cDel x y ≤ ∑ i : Fin n, cSub (x i) (y i) := by
  rw [omDistVec_def]
  have hle := omDissim_le_sum_zip h (by simp : (List.ofFn x).length = (List.ofFn y).length)
  refine hle.trans_eq ?_; clear hle
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
      Fin.sum_univ_succ]
    congr 1; exact ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)

/-- Equal-length OM distance is bounded above by `maxSubst cSub * n`. -/
theorem omDissim_le_maxSubst_mul [Fintype α] {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) {n : ℕ} {x y : List α} (hx : x.length = n) (hy : y.length = n) :
    omDissim cSub cIns cDel x y ≤ maxSubst cSub * n := by
  have hlen : (List.zip x y).length = n := by rw [List.length_zip, hx, hy, min_self]
  calc
    omDissim cSub cIns cDel x y ≤ ((List.zip x y).map fun p ↦ cSub p.1 p.2).sum :=
      omDissim_le_sum_zip h (hx.trans hy.symm)
    _ ≤ ((List.zip x y).map fun _ ↦ maxSubst cSub).sum :=
      List.sum_le_sum fun p _ ↦ cSub_le_maxSubst cSub p.1 p.2
    _ = maxSubst cSub * n := by simp [hlen, mul_comm]

private theorem omDistVec_le_maxSubst_mul_hamming [Fintype α] [DecidableEq α]
    {cSub : α → α → ℝ} {cIns cDel : α → ℝ} (h : IsOMCost cSub cIns cDel)
    {n : ℕ} (x y : Fin n → α) :
    omDistVec cSub cIns cDel x y ≤
      maxSubst cSub * (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card := by
  refine (omDistVec_le_sum_cSub h x y).trans ?_
  calc
    ∑ i : Fin n, cSub (x i) (y i) ≤ ∑ i : Fin n, if x i ≠ y i then maxSubst cSub else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · exact cSub_le_maxSubst cSub (x i) (y i)
      · rw [not_not.1 hi, h.sub_self]
    _ = maxSubst cSub * (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card := by
      rw [← Finset.sum_filter]; simp [mul_comm]

/-- Hamming Lipschitz estimate for `omDistVec`: changing `(x, y)` to `(x', y')` changes
`omDistVec` by at most `maxSubst cSub * (#{i : x i ≠ x' i} + #{i : y i ≠ y' i})`. -/
theorem abs_omDistVec_sub_le [Fintype α] [DecidableEq α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {n : ℕ} (x x' y y' : Fin n → α) :
    |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y'| ≤
      maxSubst cSub * ((Finset.univ.filter fun i ↦ x i ≠ x' i).card +
        (Finset.univ.filter fun i ↦ y i ≠ y' i).card) := by
  have tri : ∀ u v w : Fin n → α,
      omDistVec cSub δ δ u w ≤ omDistVec cSub δ δ u v + omDistVec cSub δ δ v w :=
    fun u v w ↦ omDissim_triangle h.toIsOMCost (List.ofFn u) (List.ofFn v) (List.ofFn w)
  have sym : ∀ u v : Fin n → α, omDistVec cSub δ δ u v = omDistVec cSub δ δ v u :=
    fun u v ↦ omDissim_symm h (List.ofFn u) (List.ofFn v)
  have h1 : omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y' ≤
      omDistVec cSub δ δ x x' + omDistVec cSub δ δ y y' := by
    have := tri x x' y; have := tri x' y' y; rw [sym y' y] at *; linarith
  have h2 : omDistVec cSub δ δ x' y' - omDistVec cSub δ δ x y ≤
      omDistVec cSub δ δ x x' + omDistVec cSub δ δ y y' := by
    have := tri x' x y'; have := tri x y y'; rw [sym x' x] at *; linarith
  calc
    |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y'|
        ≤ omDistVec cSub δ δ x x' + omDistVec cSub δ δ y y' := abs_sub_le_iff.2 ⟨h1, h2⟩
    _ ≤ maxSubst cSub * (Finset.univ.filter fun i ↦ x i ≠ x' i).card +
          maxSubst cSub * (Finset.univ.filter fun i ↦ y i ≠ y' i).card :=
        add_le_add (omDistVec_le_maxSubst_mul_hamming h.toIsOMCost x x')
          (omDistVec_le_maxSubst_mul_hamming h.toIsOMCost y y')
    _ = maxSubst cSub * ((Finset.univ.filter fun i ↦ x i ≠ x' i).card +
          (Finset.univ.filter fun i ↦ y i ≠ y' i).card) := by ring

private theorem omDissim_ins_last {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (u : List α) (b : α) :
    omDissim cSub cIns cDel u (u ++ [b]) ≤ cIns b := by
  have hop : applyEditOp (.ins u.length b) u = some (u ++ [b]) := by
    rw [applyEditOp_ins, ite_eq_left le_rfl]
    simp
  have hbdd : BddBelow {r : ℝ | ∃ π : EditPath α u (u ++ [b]), editPathCost cSub cIns cDel π = r} :=
    ⟨0, fun _ ⟨π, hπ⟩ ↦ hπ ▸ editPathCost_nonneg h π⟩
  refine csInf_le hbdd ⟨.cons (.ins u.length b) hop (.nil _), by simp⟩

private theorem omDissim_del_last {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (u : List α) (b : α) :
    omDissim cSub cIns cDel (u ++ [b]) u ≤ cDel b := by
  have hop : applyEditOp (.del u.length b) (u ++ [b]) = some u := by
    classical
    rw [applyEditOp_del]
    have hget : (u ++ [b])[u.length]? = some b := by simp
    rw [ite_eq_left hget]
    simpa using list_eraseIdx_append_self u b []
  have hbdd : BddBelow {r : ℝ | ∃ π : EditPath α (u ++ [b]) u, editPathCost cSub cIns cDel π = r} :=
    ⟨0, fun _ ⟨π, hπ⟩ ↦ hπ ▸ editPathCost_nonneg h π⟩
  refine csInf_le hbdd ⟨.cons (.del u.length b) hop (.nil _), by simp⟩

private theorem omDissim_cons_to_snoc {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (a : α) (u : List α) (b : α) :
    omDissim cSub cIns cDel (a :: u) (u ++ [b]) ≤ cDel a + cIns b := by
  have hop₁ : applyEditOp (.del 0 a) (a :: u) = some u := by classical simp [applyEditOp_del]
  have hop₂ : applyEditOp (.ins u.length b) u = some (u ++ [b]) := by
    rw [applyEditOp_ins, ite_eq_left le_rfl]
    simp
  have hbdd : BddBelow
      {r : ℝ | ∃ π : EditPath α (a :: u) (u ++ [b]), editPathCost cSub cIns cDel π = r} :=
    ⟨0, fun _ ⟨π, hπ⟩ ↦ hπ ▸ editPathCost_nonneg h π⟩
  exact csInf_le hbdd
    ⟨.cons (.del 0 a) hop₁ (.cons (.ins u.length b) hop₂ (.nil _)), by simp⟩

private theorem omDissim_snoc_to_cons {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (a : α) (u : List α) (b : α) :
    omDissim cSub cIns cDel (u ++ [b]) (a :: u) ≤ cDel b + cIns a := by
  have hop₁ : applyEditOp (.del u.length b) (u ++ [b]) = some u := by
    classical
    rw [applyEditOp_del]
    have hget : (u ++ [b])[u.length]? = some b := by simp
    rw [ite_eq_left hget]
    simpa using list_eraseIdx_append_self u b []
  have hop₂ : applyEditOp (.ins 0 a) u = some (a :: u) := by simp [applyEditOp_ins]
  have hbdd : BddBelow
      {r : ℝ | ∃ π : EditPath α (u ++ [b]) (a :: u), editPathCost cSub cIns cDel π = r} :=
    ⟨0, fun _ ⟨π, hπ⟩ ↦ hπ ▸ editPathCost_nonneg h π⟩
  exact csInf_le hbdd
    ⟨.cons (.del u.length b) hop₁ (.cons (.ins 0 a) hop₂ (.nil _)), by simp⟩

private theorem list_ofFn_shift {m : ℕ} (x : ℕ → α) :
    List.ofFn (fun i : Fin (m + 1) ↦ x i.1) =
      x 0 :: List.ofFn (fun i : Fin m ↦ x (i.1 + 1)) ∧
    List.ofFn (fun i : Fin (m + 1) ↦ x (i.1 + 1)) =
      List.ofFn (fun i : Fin m ↦ x (i.1 + 1)) ++ [x (m + 1)] := by
  refine ⟨List.ofFn_succ, ?_⟩
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1

/-- One-step left-shift perturbation bound for `omDistVec`: shifting `x` by 1 changes
`omDistVec` by at most `maxGapCost cDel + maxGapCost cIns`. -/
theorem abs_omDistVec_shift_left_sub_le [Fintype α] {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (n : ℕ) (x y : ℕ → α) :
    |omDistVec cSub cIns cDel (fun i : Fin n ↦ x i.1) (fun i : Fin n ↦ y i.1) -
      omDistVec cSub cIns cDel (fun i : Fin n ↦ x (i.1 + 1)) (fun i : Fin n ↦ y i.1)| ≤
      maxGapCost cDel + maxGapCost cIns := by
  cases n with
  | zero =>
    simp only [omDistVec_def, List.ofFn_zero, sub_self, abs_zero]
    exact add_nonneg (maxGapCost_del_nonneg h) (maxGapCost_ins_nonneg h)
  | succ m =>
    obtain ⟨hx₁, hx₂⟩ := list_ofFn_shift (m := m) x
    set u := List.ofFn (fun i : Fin m ↦ x (i.1 + 1))
    set vy := List.ofFn (fun i : Fin (m + 1) ↦ y i.1)
    have h12 : omDissim cSub cIns cDel (x 0 :: u) (u ++ [x (m + 1)]) ≤
        maxGapCost cDel + maxGapCost cIns :=
      (omDissim_cons_to_snoc h (x 0) u (x (m + 1))).trans
        (add_le_add (le_maxGapCost cDel _) (le_maxGapCost cIns _))
    have h21 : omDissim cSub cIns cDel (u ++ [x (m + 1)]) (x 0 :: u) ≤
        maxGapCost cDel + maxGapCost cIns :=
      (omDissim_snoc_to_cons h (x 0) u (x (m + 1))).trans
        (add_le_add (le_maxGapCost cDel _) (le_maxGapCost cIns _))
    simp only [omDistVec_def, hx₁, hx₂]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [omDissim_triangle h (x 0 :: u) (u ++ [x (m + 1)]) vy],
      by linarith [omDissim_triangle h (u ++ [x (m + 1)]) (x 0 :: u) vy]⟩

/-- One-step right-shift perturbation bound for `omDistVec`: shifting `y` by 1 changes
`omDistVec` by at most `maxGapCost cDel + maxGapCost cIns`. -/
theorem abs_omDistVec_shift_right_sub_le [Fintype α] {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (n : ℕ) (x y : ℕ → α) :
    |omDistVec cSub cIns cDel (fun i : Fin n ↦ x i.1) (fun i : Fin n ↦ y i.1) -
      omDistVec cSub cIns cDel (fun i : Fin n ↦ x i.1) (fun i : Fin n ↦ y (i.1 + 1))| ≤
      maxGapCost cDel + maxGapCost cIns := by
  cases n with
  | zero =>
    simp only [omDistVec_def, List.ofFn_zero, sub_self, abs_zero]
    exact add_nonneg (maxGapCost_del_nonneg h) (maxGapCost_ins_nonneg h)
  | succ m =>
    obtain ⟨hy₁, hy₂⟩ := list_ofFn_shift (m := m) y
    set u := List.ofFn (fun i : Fin m ↦ y (i.1 + 1))
    set vx := List.ofFn (fun i : Fin (m + 1) ↦ x i.1)
    have h12 : omDissim cSub cIns cDel (y 0 :: u) (u ++ [y (m + 1)]) ≤
        maxGapCost cDel + maxGapCost cIns :=
      (omDissim_cons_to_snoc h (y 0) u (y (m + 1))).trans
        (add_le_add (le_maxGapCost cDel _) (le_maxGapCost cIns _))
    have h21 : omDissim cSub cIns cDel (u ++ [y (m + 1)]) (y 0 :: u) ≤
        maxGapCost cDel + maxGapCost cIns :=
      (omDissim_snoc_to_cons h (y 0) u (y (m + 1))).trans
        (add_le_add (le_maxGapCost cDel _) (le_maxGapCost cIns _))
    simp only [omDistVec_def, hy₁, hy₂]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [omDissim_triangle h vx (u ++ [y (m + 1)]) (y 0 :: u)],
      by linarith [omDissim_triangle h vx (y 0 :: u) (u ++ [y (m + 1)])]⟩

/-- Prefix comparison bound for `omDistVec`: truncating length `n + 1` sequences to length `n`
increases `omDistVec` by at most `cIns (x n) + cDel (y n)`. -/
theorem omDistVec_succ_prefix_le {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    (h : IsOMCost cSub cIns cDel) (n : ℕ) (x y : ℕ → α) :
    omDistVec cSub cIns cDel (fun i : Fin n ↦ x i.1) (fun i : Fin n ↦ y i.1) ≤
      omDistVec cSub cIns cDel (fun i : Fin (n + 1) ↦ x i.1) (fun i : Fin (n + 1) ↦ y i.1) +
        cIns (x n) + cDel (y n) := by
  simp only [omDistVec_def, List.ofFn_succ', List.concat_eq_append,
    Fin.val_castSucc, Fin.val_last]
  set ux := List.ofFn (fun i : Fin n ↦ x i.1)
  set uy := List.ofFn (fun i : Fin n ↦ y i.1)
  have h1 := omDissim_triangle h ux (ux ++ [x n]) (uy ++ [y n])
  have h2 := omDissim_triangle h ux (uy ++ [y n]) uy
  have hi := omDissim_ins_last h ux (x n)
  have hd := omDissim_del_last h uy (y n)
  linarith

end SubstitutionAndShiftBounds

/-! ### 3. Multichannel Optimal Matching Cost Schemes -/

section Multichannel

variable {ι : Type*} {β : ι → Type*}

/-- Multichannel substitution cost
`c^{\mathrm{mc}}_{\mathrm{sub}}(a, b) = \sum_j \lambda_j c^{(j)}_{\mathrm{sub}}(a_j, b_j)`. -/
def mcSubCost [Fintype ι] (w : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) (a b : ∀ j, β j) : ℝ :=
  ∑ j : ι, w j * cSub j (a j) (b j)

/-- Definitional equation for `mcSubCost`. -/
theorem mcSubCost_def [Fintype ι] (w : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) (a b : ∀ j, β j) :
    mcSubCost w cSub a b = ∑ j : ι, w j * cSub j (a j) (b j) := rfl

/-- Multichannel insertion cost
`\delta^{\mathrm{mc}}(a) = \sum_j \lambda_j \delta^{(j)}(a_j)`. -/
def mcInsCost [Fintype ι] (w : ι → ℝ) (δ : ∀ j, β j → ℝ) (a : ∀ j, β j) : ℝ :=
  ∑ j : ι, w j * δ j (a j)

/-- Definitional equation for `mcInsCost`. -/
theorem mcInsCost_def [Fintype ι] (w : ι → ℝ) (δ : ∀ j, β j → ℝ) (a : ∀ j, β j) :
    mcInsCost w δ a = ∑ j : ι, w j * δ j (a j) := rfl

/-- Multichannel deletion cost
`\delta^{\mathrm{mc}}(a) = \sum_j \lambda_j \delta^{(j)}(a_j)`. -/
def mcDelCost [Fintype ι] (w : ι → ℝ) (δ : ∀ j, β j → ℝ) (a : ∀ j, β j) : ℝ :=
  ∑ j : ι, w j * δ j (a j)

/-- Definitional equation for `mcDelCost`. -/
theorem mcDelCost_def [Fintype ι] (w : ι → ℝ) (δ : ∀ j, β j → ℝ) (a : ∀ j, β j) :
    mcDelCost w δ a = ∑ j : ι, w j * δ j (a j) := rfl

/-- A positively weighted sum of metric OM cost schemes over `J \ge 1` channels defines a metric
OM cost scheme on the product alphabet. -/
theorem isMetricOMCost_multichannel [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (h : ∀ j, IsMetricOMCost (cSub j) (δ j) (δ j)) :
    IsMetricOMCost (mcSubCost w cSub) (mcInsCost w δ) (mcDelCost w δ) := by
  have sum_le : ∀ (f g₁ g₂ : ι → ℝ), (∀ j, f j ≤ g₁ j + g₂ j) →
      (∑ j, w j * f j) ≤ (∑ j, w j * g₁ j) + (∑ j, w j * g₂ j) := by
    intro f g₁ g₂ hf; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hf j) (hw j).le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le ((h j).sub_nonneg _ _)
  · intro a; simp [mcSubCost, (h _).sub_self]
  · intro a b; exact Finset.sum_congr rfl fun j _ ↦ by rw [(h j).sub_symm]
  · intro a; exact Finset.sum_pos (fun j _ ↦ mul_pos (hw j) ((h j).ins_pos _)) Finset.univ_nonempty
  · intro a; exact Finset.sum_pos (fun j _ ↦ mul_pos (hw j) ((h j).ins_pos _)) Finset.univ_nonempty
  · intro a; rfl
  · intro a b c; exact sum_le _ _ _ fun j ↦ (h j).sub_triangle _ _ _
  · intro a b; exact sum_le _ _ _ fun j ↦ (h j).sub_le_ins_add_ins _ _
  · intro a b; exact sum_le _ _ _ fun j ↦ (h j).ins_le_sub_add_ins _ _
  · intro a b hab
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hab
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le ((h j).sub_nonneg _ _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hw j₀) ((h j₀).sub_pos_of_ne _ _ hj₀)⟩

end Multichannel

end Papers.arxiv_2609_21985
