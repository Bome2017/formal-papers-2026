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

/-!
# String Alignments and Attainment of the Optimal Matching Distance

This module formalizes global string alignments over `Option α`, the equivalence between edit
paths and alignments under metric OM cost schemes (`omDissim_eq_sInf_alignmentCost`), and the
existence of optimal alignments (`exists_optimal_alignment`).

## Main declarations

- `IsAlignment`, `isAlignment_def`, `isAlignment_iff`: valid gap-padded string alignments
  without double-gap columns.
- `alignmentCost`, `trivialAlignment`, `exists_editPath_of_isAlignment`,
  `omDissim_eq_sInf_alignmentCost`, `exists_optimal_alignment`: alignment cost, realization of
  alignments as edit paths, equality of edit-path and alignment infima, and attainment.

## Source correspondence

- `main.tex` (Section 2.1, Equation `\eqref{eq:aligncost}`):
  `IsAlignment`, `alignmentCost`, `omDissim_eq_sInf_alignmentCost`, `exists_optimal_alignment`.

-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2609_21985

/-! ### 1. Alignments and Attainment of OM Distance -/

section Alignments

variable {α : Type*}

/-- An alignment of two strings `x, y : List α` is a pair `(ax, ay)` of equal-length strings
over `Option α` containing no double-gap column `(none, none)` such that dropping `none` recovers
`x` from `ax` and `y` from `ay`. -/
structure IsAlignment (x y : List α) (ax ay : List (Option α)) : Prop where
  /-- Aligned strings have equal length. -/
  length_eq : ax.length = ay.length
  /-- No column aligns a gap with a gap. -/
  no_double_gap : ∀ p ∈ List.zip ax ay, p ≠ (none, none)
  /-- Dropping gaps from `ax` recovers `x`. -/
  filterMap_left : ax.filterMap id = x
  /-- Dropping gaps from `ay` recovers `y`. -/
  filterMap_right : ay.filterMap id = y

/-- Definitional equation for `IsAlignment`. -/
theorem isAlignment_def (x y : List α) (ax ay : List (Option α)) :
    IsAlignment x y ax ay =
      (ax.length = ay.length ∧ (∀ p ∈ List.zip ax ay, p ≠ (none, none)) ∧
        ax.filterMap id = x ∧ ay.filterMap id = y) :=
  propext ⟨fun h ↦ ⟨h.length_eq, h.no_double_gap, h.filterMap_left, h.filterMap_right⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `IsAlignment`. -/
@[simp, grind =]
theorem isAlignment_iff (x y : List α) (ax ay : List (Option α)) :
    IsAlignment x y ax ay ↔
      ax.length = ay.length ∧ (∀ p ∈ List.zip ax ay, p ≠ (none, none)) ∧
        ax.filterMap id = x ∧ ay.filterMap id = y :=
  ⟨fun h ↦ ⟨h.length_eq, h.no_double_gap, h.filterMap_left, h.filterMap_right⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Total cost of an alignment `(ax, ay)` under `(cSub, \delta)`. -/
def alignmentCost (cSub : α → α → ℝ) (δ : α → ℝ) (ax ay : List (Option α)) : ℝ :=
  ((List.zip ax ay).map fun p ↦ dBar cSub δ p.1 p.2).sum

/-- Definitional equation for `alignmentCost`. -/
theorem alignmentCost_def (cSub : α → α → ℝ) (δ : α → ℝ) (ax ay : List (Option α)) :
    alignmentCost cSub δ ax ay = ((List.zip ax ay).map fun p ↦ dBar cSub δ p.1 p.2).sum := rfl

@[simp] theorem alignmentCost_nil_left (cSub : α → α → ℝ) (δ : α → ℝ) (ay : List (Option α)) :
    alignmentCost cSub δ [] ay = 0 := by simp [alignmentCost]

@[simp] theorem alignmentCost_nil_right (cSub : α → α → ℝ) (δ : α → ℝ) (ax : List (Option α)) :
    alignmentCost cSub δ ax [] = 0 := by simp [alignmentCost]

@[simp, grind =] theorem alignmentCost_cons (cSub : α → α → ℝ) (δ : α → ℝ) (a b : Option α)
    (ax ay : List (Option α)) :
    alignmentCost cSub δ (a :: ax) (b :: ay) = dBar cSub δ a b + alignmentCost cSub δ ax ay := by
  simp [alignmentCost]

/-- Nonnegativity of `alignmentCost` under a metric OM cost scheme. -/
theorem alignmentCost_nonneg {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    (ax ay : List (Option α)) : 0 ≤ alignmentCost cSub δ ax ay := by
  rw [alignmentCost_def]
  exact List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.1 hr with ⟨p, _, rfl⟩; exact dBar_nonneg h p.1 p.2

private theorem isAlignment_nil_left_iff (y : List α) (ay : List (Option α)) :
    IsAlignment ([] : List α) y [] ay ↔ y = [] ∧ ay = [] := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp⟩
  rintro ⟨hl, -, -, hy⟩; obtain rfl : ay = [] := List.eq_nil_of_length_eq_zero hl.symm
  exact ⟨hy.symm, rfl⟩

private theorem isAlignment_cons {x y x' y' : List α} {a b : Option α}
    {ax ay : List (Option α)} (hab : (a, b) ≠ (none, none)) (h : IsAlignment x y ax ay)
    (hx : (a :: ax).filterMap id = x') (hy : (b :: ay).filterMap id = y') :
    IsAlignment x' y' (a :: ax) (b :: ay) :=
  ⟨by simp [h.length_eq], fun p hp ↦ by
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp; exacts [hab, h.no_double_gap p hp], hx, hy⟩

private theorem isAlignment_cons_some_some {x y : List α} (a b : α) {ax ay : List (Option α)}
    (h : IsAlignment x y ax ay) : IsAlignment (a :: x) (b :: y) (some a :: ax) (some b :: ay) :=
  isAlignment_cons (by simp) h (by rw [List.filterMap_cons, h.filterMap_left]; rfl)
    (by rw [List.filterMap_cons, h.filterMap_right]; rfl)

private theorem isAlignment_cons_some_none {x y : List α} (a : α) {ax ay : List (Option α)}
    (h : IsAlignment x y ax ay) : IsAlignment (a :: x) y (some a :: ax) (none :: ay) :=
  isAlignment_cons (by simp) h (by rw [List.filterMap_cons, h.filterMap_left]; rfl)
    (by rw [List.filterMap_cons, h.filterMap_right]; rfl)

private theorem isAlignment_cons_none_some {x y : List α} (b : α) {ax ay : List (Option α)}
    (h : IsAlignment x y ax ay) : IsAlignment x (b :: y) (none :: ax) (some b :: ay) :=
  isAlignment_cons (by simp) h (by rw [List.filterMap_cons, h.filterMap_left]; rfl)
    (by rw [List.filterMap_cons, h.filterMap_right]; rfl)

private theorem isAlignment_cons_iff (x y : List α) (a : Option α) (ax : List (Option α))
    (b : Option α) (ay : List (Option α)) :
    IsAlignment x y (a :: ax) (b :: ay) ↔ (a, b) ≠ (none, none) ∧
      IsAlignment (ax.filterMap id) (ay.filterMap id) ax ay ∧
      (a :: ax).filterMap id = x ∧ (b :: ay).filterMap id = y := by
  simp only [isAlignment_iff, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
    List.mem_cons, forall_eq_or_imp]; tauto

/-- Symmetry of valid alignments under column swap. -/
theorem isAlignment_swap :
    ∀ {ax ay : List (Option α)} {x y : List α}, IsAlignment x y ax ay → IsAlignment y x ay ax
  | [], ay, x, y, h => by
    obtain rfl : ay = [] := List.eq_nil_of_length_eq_zero h.length_eq.symm
    obtain rfl : x = [] := h.filterMap_left.symm; obtain rfl : y = [] := h.filterMap_right.symm
    simp
  | _ :: _, [], _, _, h => by have hl := h.length_eq; simp at hl
  | a :: ax, b :: ay, x, y, h => by
    rcases (isAlignment_cons_iff x y a ax b ay).1 h with ⟨hab, hrest, rfl, rfl⟩
    exact isAlignment_cons (fun h0 ↦ hab (Prod.ext (Prod.mk.inj h0).2 (Prod.mk.inj h0).1))
      (isAlignment_swap hrest) rfl rfl

/-- Symmetry of alignment cost under a metric OM cost scheme. -/
theorem alignmentCost_swap {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) :
    ∀ ax ay : List (Option α), alignmentCost cSub δ ay ax = alignmentCost cSub δ ax ay
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: ax, b :: ay => by simp [dBar_comm h b a, alignmentCost_swap h ax ay]

/-- Trivial alignment of any two strings `x, y : List α` obtained by deleting all symbols of `x`
and inserting all symbols of `y`. -/
def trivialAlignment (x y : List α) : List (Option α) × List (Option α) :=
  (x.map some ++ List.replicate y.length none, List.replicate x.length none ++ y.map some)

theorem trivialAlignment_def (x y : List α) :
    trivialAlignment x y =
      (x.map some ++ List.replicate y.length none,
        List.replicate x.length none ++ y.map some) := rfl

/-- The trivial alignment is a valid alignment. -/
theorem isAlignment_trivialAlignment (x y : List α) :
    IsAlignment x y (trivialAlignment x y).1 (trivialAlignment x y).2 := by
  rw [trivialAlignment_def]
  induction x with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, List.replicate_zero]
    induction y with
    | nil => simp
    | cons b y ih => simpa [List.replicate_succ] using isAlignment_cons_none_some b ih
  | cons a x ih => simpa [List.replicate_succ] using isAlignment_cons_some_none a ih

private theorem editPathCost_congr {cSub : α → α → ℝ} {cIns cDel : α → ℝ}
    {x₁ x₂ y₁ y₂ : List α} (hx : x₁ = x₂) (hy : y₁ = y₂) (π : EditPath α x₁ y₁) :
    editPathCost cSub cIns cDel (hx ▸ hy ▸ π) = editPathCost cSub cIns cDel π := by
  subst hx hy; rfl

private def shiftEditOp (k : ℕ) : EditOp α → EditOp α
  | .subst pos a b => .subst (k + pos) a b
  | .del pos a => .del (k + pos) a
  | .ins pos b => .ins (k + pos) b

private theorem editOpCost_shiftEditOp (cSub : α → α → ℝ) (cIns cDel : α → ℝ)
    (k : ℕ) (op : EditOp α) :
    editOpCost cSub cIns cDel (shiftEditOp k op) = editOpCost cSub cIns cDel op := by
  cases op <;> rfl

private theorem applyEditOp_cons_succ (op : EditOp α) (b₀ : α) (u : List α) :
    applyEditOp (shiftEditOp 1 op) (b₀ :: u) = (applyEditOp op u).map (b₀ :: ·) := by
  classical
  cases op with
  | subst pos a b =>
    simp only [shiftEditOp, applyEditOp_subst, Nat.add_comm 1 pos, List.getElem?_cons_succ]
    split_ifs <;> simp [List.set_cons_succ]
  | del pos a =>
    simp only [shiftEditOp, applyEditOp_del, Nat.add_comm 1 pos, List.getElem?_cons_succ]
    split_ifs <;> simp [List.eraseIdx_cons_succ]
  | ins pos b =>
    simp only [shiftEditOp, applyEditOp_ins, Nat.add_comm 1 pos, List.length_cons,
      Nat.succ_le_succ_iff, List.insertIdx_succ_cons]
    split_ifs <;> rfl

private theorem exists_editPath_of_isAlignment_aux {cSub : α → α → ℝ} {δ : α → ℝ}
    (x y : List α) (ax ay : List (Option α)) (h : IsAlignment x y ax ay) (pref : List α) :
    ∃ π : EditPath α (pref ++ x) (pref ++ y),
      editPathCost cSub δ δ π = alignmentCost cSub δ ax ay := by
  induction ax generalizing ay x y pref with
  | nil =>
    obtain rfl : x = [] := by simpa using h.filterMap_left.symm
    obtain ⟨rfl, rfl⟩ := (isAlignment_nil_left_iff y ay).1 h; exact ⟨.nil _, by simp⟩
  | cons a ax ih =>
    cases ay with
    | nil => have hlen := h.length_eq; simp at hlen
    | cons b ay =>
      rcases (isAlignment_cons_iff x y a ax b ay).1 h with ⟨hab, hrest, rfl, rfl⟩
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some b₀ =>
          obtain ⟨π, hπ⟩ := ih _ _ ay hrest (pref ++ [b₀])
          have hop : applyEditOp (.ins pref.length b₀) (pref ++ (none :: ax).filterMap id) =
              some (pref ++ b₀ :: ax.filterMap id) := by
            have hle : pref.length ≤ (pref ++ ax.filterMap id).length := by simp
            rw [List.filterMap_cons, id_eq, applyEditOp_ins, ite_eq_left hle]
            simpa using list_insertIdx_append_left pref (ax.filterMap id) 0 b₀
          have hx : (pref ++ [b₀]) ++ ax.filterMap id = pref ++ b₀ :: ax.filterMap id :=
            List.append_assoc pref [b₀] _
          have hy : (pref ++ [b₀]) ++ ay.filterMap id = pref ++ (some b₀ :: ay).filterMap id :=
            List.append_assoc pref [b₀] _
          refine ⟨.cons (.ins pref.length b₀) hop (hx ▸ hy ▸ π), ?_⟩
          rw [editPathCost_cons, editOpCost_ins, editPathCost_congr hx hy π, hπ,
            alignmentCost_cons, dBar_none_some]
      | some a₀ =>
        cases b with
        | none =>
          obtain ⟨π, hπ⟩ := ih _ _ ay hrest pref
          have hop : applyEditOp (.del pref.length a₀) (pref ++ (some a₀ :: ax).filterMap id) =
              some (pref ++ ax.filterMap id) := by
            classical
            rw [List.filterMap_cons, id_eq, applyEditOp_del]
            have hget : (pref ++ a₀ :: ax.filterMap id)[pref.length]? = some a₀ := by simp
            rw [ite_eq_left hget, list_eraseIdx_append_self]
          have hy : pref ++ ay.filterMap id = pref ++ (none :: ay).filterMap id := by simp
          refine ⟨.cons (.del pref.length a₀) hop (hy ▸ π), ?_⟩
          rw [editPathCost_cons, editOpCost_del, editPathCost_congr rfl hy π, hπ,
            alignmentCost_cons, dBar_some_none]
        | some b₀ =>
          obtain ⟨π, hπ⟩ := ih _ _ ay hrest (pref ++ [b₀])
          have hop : applyEditOp (.subst pref.length a₀ b₀)
              (pref ++ (some a₀ :: ax).filterMap id) =
              some (pref ++ b₀ :: ax.filterMap id) := by classical simp [applyEditOp_subst]
          have hx : (pref ++ [b₀]) ++ ax.filterMap id = pref ++ b₀ :: ax.filterMap id :=
            List.append_assoc pref [b₀] _
          have hy : (pref ++ [b₀]) ++ ay.filterMap id = pref ++ (some b₀ :: ay).filterMap id :=
            List.append_assoc pref [b₀] _
          refine ⟨.cons (.subst pref.length a₀ b₀) hop (hx ▸ hy ▸ π), ?_⟩
          rw [editPathCost_cons, editOpCost_subst, editPathCost_congr hx hy π, hπ,
            alignmentCost_cons, dBar_some_some]

/-- Every alignment of `(x, y)` is realized by an edit path of equal cost. -/
theorem exists_editPath_of_isAlignment (cSub : α → α → ℝ) (δ : α → ℝ)
    {x y : List α} {ax ay : List (Option α)} (h : IsAlignment x y ax ay) :
    ∃ π : EditPath α x y, editPathCost cSub δ δ π = alignmentCost cSub δ ax ay := by
  simpa using exists_editPath_of_isAlignment_aux (cSub := cSub) (δ := δ) x y ax ay h []

private theorem isAlignment_cons_left_some {x : List α} (a : Option α) (b : α)
    {ax ax' ay : List (Option α)} (h : IsAlignment (ax.filterMap id) x ax' ay) :
    IsAlignment ((a :: ax).filterMap id) (b :: x) (a :: ax') (some b :: ay) :=
  isAlignment_cons (by simp) h (by rw [List.filterMap_cons, h.filterMap_left, List.filterMap_cons])
    (by rw [List.filterMap_cons, h.filterMap_right]; rfl)

private theorem isAlignment_cons_left_none {x : List α} (a : Option α)
    {ax ax' ay : List (Option α)} (hab : (a, (none : Option α)) ≠ (none, none))
    (h : IsAlignment (ax.filterMap id) x ax' ay) :
    IsAlignment ((a :: ax).filterMap id) x (a :: ax') (none :: ay) :=
  isAlignment_cons hab h (by rw [List.filterMap_cons, h.filterMap_left, List.filterMap_cons])
    (by rw [List.filterMap_cons, h.filterMap_right]; rfl)

private def tailEditOp : EditOp α → Option (EditOp α)
  | .subst 0 _ _ => none | .subst (pos + 1) a b => some (.subst pos a b)
  | .del 0 _ => none | .del (pos + 1) a => some (.del pos a)
  | .ins 0 _ => none | .ins (pos + 1) b => some (.ins pos b)

private theorem eq_shiftEditOp_one_of_tailEditOp {op op' : EditOp α}
    (ht : tailEditOp op = some op') : op = shiftEditOp 1 op' := by
  cases op with
  | subst pos _ _ => cases pos with
    | zero => simp [tailEditOp] at ht
    | succ _ =>
      simp only [tailEditOp, Option.some.injEq] at ht; subst ht
      simp [shiftEditOp, Nat.add_comm]
  | del pos _ => cases pos with
    | zero => simp [tailEditOp] at ht
    | succ _ =>
      simp only [tailEditOp, Option.some.injEq] at ht; subst ht
      simp [shiftEditOp, Nat.add_comm]
  | ins pos _ => cases pos with
    | zero => simp [tailEditOp] at ht
    | succ _ =>
      simp only [tailEditOp, Option.some.injEq] at ht; subst ht
      simp [shiftEditOp, Nat.add_comm]

private theorem exists_isAlignment_of_applyEditOp {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) :
    ∀ (ax ay : List (Option α)) {x u v : List α} (op : EditOp α),
      IsAlignment x u ax ay → applyEditOp op u = some v →
      ∃ ax' ay', IsAlignment x v ax' ay' ∧
        alignmentCost cSub δ ax' ay' ≤ alignmentCost cSub δ ax ay + editOpCost cSub δ δ op := by
  intro ax
  induction ax with
  | nil =>
    intro ay x u v op halign hop
    obtain rfl : x = [] := by simpa using halign.filterMap_left.symm
    obtain ⟨rfl, rfl⟩ := (isAlignment_nil_left_iff u ay).1 halign
    classical
    cases op with
    | subst _ _ _ => simp [applyEditOp_subst] at hop
    | del _ _ => simp [applyEditOp_del] at hop
    | ins pos b =>
      simp only [applyEditOp_ins, List.length_nil, Nat.le_zero] at hop
      split_ifs at hop with hpos; subst hpos; cases hop
      exact ⟨[none], [some b], by simp, by simp⟩
  | cons a ax ih =>
    intro ay x u v op halign hop
    cases ay with
    | nil => have hlen := halign.length_eq; simp at hlen
    | cons b ay =>
      rcases (isAlignment_cons_iff x u a ax b ay).1 halign with ⟨hab, hrest, rfl, rfl⟩
      cases b with
      | none =>
        obtain ⟨ax', ay', halign', hcost'⟩ := ih ay op hrest hop
        refine ⟨a :: ax', none :: ay', isAlignment_cons_left_none a hab halign', ?_⟩
        simp only [alignmentCost_cons]; linarith
      | some b₀ =>
        cases htail : tailEditOp op with
        | some op' =>
          obtain rfl := eq_shiftEditOp_one_of_tailEditOp htail
          rw [List.filterMap_cons, id_eq, applyEditOp_cons_succ] at hop
          rcases Option.map_eq_some_iff.1 hop with ⟨v', hop', rfl⟩
          obtain ⟨ax', ay', halign', hcost'⟩ := ih ay op' hrest hop'
          refine ⟨a :: ax', some b₀ :: ay', isAlignment_cons_left_some a b₀ halign', ?_⟩
          simp only [alignmentCost_cons, editOpCost_shiftEditOp] at hcost' ⊢; linarith
        | none =>
          classical
          cases op with
          | subst pos _ b₁ => cases pos with
            | succ _ => simp [tailEditOp] at htail
            | zero =>
              simp only [applyEditOp_subst, List.filterMap_cons, id_eq, List.getElem?_cons_zero,
                Option.some.injEq] at hop
              split_ifs at hop with ha₁; subst ha₁; cases hop
              refine ⟨a :: ax, some b₁ :: ay, isAlignment_cons_left_some a b₁ hrest, ?_⟩
              simp only [alignmentCost_cons, editOpCost_subst]
              have hcol : dBar cSub δ a (some b₁) ≤ dBar cSub δ a (some b₀) + cSub b₀ b₁ := by
                cases a with
                | none =>
                  simp only [dBar_none_some]; rw [add_comm, h.sub_symm b₀ b₁]
                  exact h.ins_le_sub_add_ins b₁ b₀
                | some a₀ => simp only [dBar_some_some]; exact h.sub_triangle a₀ b₀ b₁
              linarith
          | del pos _ => cases pos with
            | succ _ => simp [tailEditOp] at htail
            | zero =>
              simp only [applyEditOp_del, List.filterMap_cons, id_eq, List.getElem?_cons_zero,
                Option.some.injEq, List.eraseIdx_zero, List.tail_cons] at hop
              split_ifs at hop with ha₁; subst ha₁; cases hop
              cases a with
              | none =>
                refine ⟨ax, ay, hrest, ?_⟩
                simp only [alignmentCost_cons, dBar_none_some, editOpCost_del]
                linarith [h.ins_pos b₀]
              | some a₀ =>
                refine ⟨some a₀ :: ax, none :: ay, isAlignment_cons_some_none a₀ hrest, ?_⟩
                simp only [alignmentCost_cons, dBar_some_none, dBar_some_some, editOpCost_del]
                linarith [h.ins_le_sub_add_ins a₀ b₀]
          | ins pos b₁ => cases pos with
            | succ _ => simp [tailEditOp] at htail
            | zero =>
              simp only [applyEditOp_ins, List.filterMap_cons, id_eq, Nat.zero_le, ↓reduceIte,
                List.insertIdx_zero, Option.some.injEq] at hop
              cases hop
              refine ⟨none :: a :: ax, some b₁ :: some b₀ :: ay,
                isAlignment_cons_none_some b₁ (isAlignment_cons_left_some a b₀ hrest), ?_⟩
              simp only [alignmentCost_cons, dBar_none_some, editOpCost_ins]; linarith

private theorem isAlignment_self {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (u : List α) :
    IsAlignment u u (u.map some) (u.map some) ∧
      alignmentCost cSub δ (u.map some) (u.map some) = 0 := by
  induction u with
  | nil => simp
  | cons a u ih => refine ⟨isAlignment_cons_some_some a a ih.1, by simp [h.sub_self a, ih.2]⟩

private theorem exists_isAlignment_of_editPath_aux {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {u z : List α} (π : EditPath α u z) :
    ∀ {x : List α} {ax ay : List (Option α)}, IsAlignment x u ax ay →
      ∃ ax' ay', IsAlignment x z ax' ay' ∧
        alignmentCost cSub δ ax' ay' ≤ alignmentCost cSub δ ax ay + editPathCost cSub δ δ π := by
  induction π with
  | nil _ => intro x ax ay halign; exact ⟨ax, ay, halign, by simp⟩
  | cons op hop _ ih =>
    intro x ax ay halign
    obtain ⟨ax', ay', halign', hstep⟩ := exists_isAlignment_of_applyEditOp h ax ay op halign hop
    obtain ⟨ax'', ay'', halign'', hrest⟩ := ih halign'
    refine ⟨ax'', ay'', halign'', ?_⟩; simp only [editPathCost_cons]; linarith

private theorem exists_isAlignment_of_editPath {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {x y : List α} (π : EditPath α x y) :
    ∃ ax ay, IsAlignment x y ax ay ∧ alignmentCost cSub δ ax ay ≤ editPathCost cSub δ δ π := by
  obtain ⟨halign0, _⟩ := isAlignment_self h x
  obtain ⟨ax, ay, halign, hle⟩ := exists_isAlignment_of_editPath_aux h π halign0
  exact ⟨ax, ay, halign, by linarith⟩

private theorem isAlignment_left_cons_cases {a₀ : α} {x' y : List α} {ax' ay' : List (Option α)}
    (h : IsAlignment (a₀ :: x') y ax' ay') :
    (∃ ax ay, ax' = some a₀ :: ax ∧ ay' = none :: ay ∧ IsAlignment x' y ax ay) ∨
    (∃ b₀ y' ax ay, y = b₀ :: y' ∧ ax' = none :: ax ∧ ay' = some b₀ :: ay ∧
      IsAlignment (a₀ :: x') y' ax ay) ∨
    (∃ b₀ y' ax ay, y = b₀ :: y' ∧ ax' = some a₀ :: ax ∧ ay' = some b₀ :: ay ∧
      IsAlignment x' y' ax ay) := by
  cases ax' with
  | nil => have hfx := h.filterMap_left; simp at hfx
  | cons a ax =>
    cases ay' with
    | nil => have hl := h.length_eq; simp at hl
    | cons b ay =>
      rcases (isAlignment_cons_iff (a₀ :: x') y a ax b ay).1 h with
        ⟨hab, ⟨hl, hn, _, _⟩, hfx, hfy⟩
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some b₀ =>
          simp only [List.filterMap_cons, id_eq] at hfx hfy
          exact Or.inr
            (Or.inl ⟨b₀, ay.filterMap id, ax, ay, hfy.symm, rfl, rfl, ⟨hl, hn, hfx, rfl⟩⟩)
      | some a₁ =>
        simp only [List.filterMap_cons, id_eq, List.cons.injEq] at hfx
        rcases hfx with ⟨rfl, hx'⟩
        cases b with
        | none =>
          simp only [List.filterMap_cons, id_eq] at hfy
          exact Or.inl ⟨ax, ay, rfl, rfl, ⟨hl, hn, hx', hfy⟩⟩
        | some b₀ =>
          simp only [List.filterMap_cons, id_eq] at hfy
          exact Or.inr
            (Or.inr ⟨b₀, ay.filterMap id, ax, ay, hfy.symm, rfl, rfl, ⟨hl, hn, hx', rfl⟩⟩)

private theorem exists_optimal_alignment_aux (cSub : α → α → ℝ) (δ : α → ℝ) :
    ∀ (n : ℕ) (x y : List α), x.length + y.length ≤ n →
      ∃ ax ay, IsAlignment x y ax ay ∧
        ∀ ax' ay', IsAlignment x y ax' ay' →
          alignmentCost cSub δ ax ay ≤ alignmentCost cSub δ ax' ay' := by
  intro n; induction n with
  | zero =>
    intro x y hlen
    obtain ⟨rfl, rfl⟩ : x = [] ∧ y = [] :=
      ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    refine ⟨[], [], by simp, fun ax' ay' h' ↦ ?_⟩
    cases ax' with
    | nil => obtain ⟨_, rfl⟩ := (isAlignment_nil_left_iff [] ay').1 h'; simp
    | cons a ax' => cases ay' with
      | nil => have hl := h'.length_eq; simp at hl
      | cons b ay' =>
        rcases (isAlignment_cons_iff [] [] a ax' b ay').1 h' with ⟨hab, -, hfx, hfy⟩
        cases a <;> cases b <;> simp_all
  | succ n ih =>
    intro x y hlen
    cases x with
    | nil =>
      cases y with
      | nil => exact ih [] [] (by simp)
      | cons b₀ y' =>
        obtain ⟨ax₁, ay₁, h₁, hmin₁⟩ := ih [] y' (by simp at hlen ⊢; omega)
        refine ⟨none :: ax₁, some b₀ :: ay₁, isAlignment_cons_none_some b₀ h₁, fun ax' ay' h' ↦ ?_⟩
        rcases isAlignment_left_cons_cases (isAlignment_swap h') with
          ⟨ay, ax, rfl, rfl, hr⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, h0, _⟩
        · simp only [alignmentCost_cons, dBar_none_some]
          linarith [hmin₁ ax ay (isAlignment_swap hr)]
        · cases h0
        · cases h0
    | cons a₀ x' =>
      cases y with
      | nil =>
        obtain ⟨ax₁, ay₁, h₁, hmin₁⟩ := ih x' [] (by simp at hlen ⊢; omega)
        refine ⟨some a₀ :: ax₁, none :: ay₁, isAlignment_cons_some_none a₀ h₁, fun ax' ay' h' ↦ ?_⟩
        rcases isAlignment_left_cons_cases h' with
          ⟨ax, ay, rfl, rfl, hr⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, h0, _⟩
        · simp only [alignmentCost_cons, dBar_some_none]; linarith [hmin₁ ax ay hr]
        · cases h0
        · cases h0
      | cons b₀ y' =>
        obtain ⟨ax₁, ay₁, h₁, hmin₁⟩ := ih x' y' (by simp at hlen ⊢; omega)
        obtain ⟨ax₂, ay₂, h₂, hmin₂⟩ := ih x' (b₀ :: y') (by simp at hlen ⊢; omega)
        obtain ⟨ax₃, ay₃, h₃, hmin₃⟩ := ih (a₀ :: x') y' (by simp at hlen ⊢; omega)
        let c₁ := cSub a₀ b₀ + alignmentCost cSub δ ax₁ ay₁
        let c₂ := δ a₀ + alignmentCost cSub δ ax₂ ay₂
        let c₃ := δ b₀ + alignmentCost cSub δ ax₃ ay₃
        have hcand : ∃ ax ay, IsAlignment (a₀ :: x') (b₀ :: y') ax ay ∧
            alignmentCost cSub δ ax ay ≤ c₁ ∧ alignmentCost cSub δ ax ay ≤ c₂ ∧
            alignmentCost cSub δ ax ay ≤ c₃ := by
          rcases le_total c₁ c₂ with h12 | h21
          · rcases le_total c₁ c₃ with h13 | h31
            · exact ⟨_, _, isAlignment_cons_some_some a₀ b₀ h₁, le_rfl, h12, h13⟩
            · exact ⟨_, _, isAlignment_cons_none_some b₀ h₃, h31, h31.trans h12, le_rfl⟩
          · rcases le_total c₂ c₃ with h23 | h32
            · exact ⟨_, _, isAlignment_cons_some_none a₀ h₂, h21, le_rfl, h23⟩
            · exact ⟨_, _, isAlignment_cons_none_some b₀ h₃, h32.trans h21, h32, le_rfl⟩
        rcases hcand with ⟨ax, ay, halign, hc₁, hc₂, hc₃⟩
        refine ⟨ax, ay, halign, fun ax' ay' h' ↦ ?_⟩
        rcases isAlignment_left_cons_cases h' with
          ⟨ax', ay', rfl, rfl, hr⟩ | ⟨b₁, y₁, ax', ay', hy, rfl, rfl, hr⟩ |
          ⟨b₁, y₁, ax', ay', hy, rfl, rfl, hr⟩
        · simp only [alignmentCost_cons, dBar_some_none]
          exact hc₂.trans (add_le_add_right (hmin₂ ax' ay' hr) _)
        · cases hy; simp only [alignmentCost_cons, dBar_none_some]
          exact hc₃.trans (add_le_add_right (hmin₃ ax' ay' hr) _)
        · cases hy; simp only [alignmentCost_cons, dBar_some_some]
          exact hc₁.trans (add_le_add_right (hmin₁ ax' ay' hr) _)

/-- Under a metric OM cost scheme, the OM distance equals the infimum of alignment costs. -/
theorem omDissim_eq_sInf_alignmentCost {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (x y : List α) :
    omDissim cSub δ δ x y =
      sInf {r : ℝ | ∃ ax ay, IsAlignment x y ax ay ∧ alignmentCost cSub δ ax ay = r} := by
  rw [omDissim_def]; apply le_antisymm
  · refine le_csInf ⟨_, (trivialAlignment x y).1, (trivialAlignment x y).2,
      isAlignment_trivialAlignment x y, rfl⟩ ?_
    rintro r ⟨ax, ay, halign, rfl⟩; obtain ⟨π, hπ⟩ := exists_editPath_of_isAlignment cSub δ halign
    have hbdd : BddBelow {r : ℝ | ∃ π : EditPath α x y, editPathCost cSub δ δ π = r} :=
      ⟨0, fun _ ⟨π', h'⟩ ↦ h' ▸ editPathCost_nonneg h.toIsOMCost π'⟩
    exact csInf_le hbdd ⟨π, hπ⟩
  · obtain ⟨π₀, hπ₀⟩ := exists_editPath_of_isAlignment cSub δ (isAlignment_trivialAlignment x y)
    refine le_csInf ⟨_, π₀, hπ₀⟩ ?_
    rintro r ⟨π, rfl⟩; obtain ⟨ax, ay, halign, hcost⟩ := exists_isAlignment_of_editPath h π
    have hbdd : BddBelow
        {r : ℝ | ∃ ax ay, IsAlignment x y ax ay ∧ alignmentCost cSub δ ax ay = r} :=
      ⟨0, fun _ ⟨ax', ay', _, h'⟩ ↦ h' ▸ alignmentCost_nonneg h ax' ay'⟩
    exact (csInf_le hbdd ⟨ax, ay, halign, rfl⟩).trans hcost

/-- Every pair of strings admits an alignment attaining the OM distance. -/
theorem exists_optimal_alignment {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (x y : List α) :
    ∃ ax ay, IsAlignment x y ax ay ∧ alignmentCost cSub δ ax ay = omDissim cSub δ δ x y := by
  obtain ⟨ax, ay, halign, hmin⟩ :=
    exists_optimal_alignment_aux cSub δ (x.length + y.length) x y le_rfl
  refine ⟨ax, ay, halign, ?_⟩; rw [omDissim_eq_sInf_alignmentCost h x y]
  have hbdd : BddBelow
      {r : ℝ | ∃ ax ay, IsAlignment x y ax ay ∧ alignmentCost cSub δ ax ay = r} :=
    ⟨0, fun _ ⟨ax', ay', _, h'⟩ ↦ h' ▸ alignmentCost_nonneg h ax' ay'⟩
  exact le_antisymm
    (le_csInf ⟨_, ax, ay, halign, rfl⟩ fun _ ⟨ax', ay', h', h''⟩ ↦ h'' ▸ hmin ax' ay' h')
    (csInf_le hbdd ⟨ax, ay, halign, rfl⟩)

end Alignments

end Papers.arxiv_2609_21985
