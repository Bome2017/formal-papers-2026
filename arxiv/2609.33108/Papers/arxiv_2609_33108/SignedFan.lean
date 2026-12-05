module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Lu, Jingru Zhao, Li Zhang, "Vizing's
   theorem for signed multigraphs", arXiv:2609.33108, https://arxiv.org/abs/2609.33108. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33108.Basic

/-!
# Signed Fans and Fan Shifts

This module formalizes Section 2.2 ("Signed fans") of You Lu, Jingru Zhao, and Li Zhang,
*Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`), covering Eq. `(2)`
(`AssignmentCondition`), distinct parallel-edge missing-color choices (`IsFanColorAssignment`),
return colors (`fanReturnColor`), maximal signed fans (`SignedFan`, Definition `\label{df:fan}`),
fan shifts (`fanShift`), and Lemma `\label{le:fan-shift}`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

/-! ### Neighborhood missing-color condition and parallel-edge color assignment -/

section Assignment

variable {α : Type u} {β : Type v}
variable (Sg : SignedGraph α β) (k : ℕ) (e₀ : β) (u : α) (γ₀ : β → α → ℤ)

/-- The neighborhood missing-color cardinality condition (Eq. `(2)`): for every neighbor `v` of
`u` in `Sg.graph`, `μ_G(u, v) ≤ |\overline{C}_{γ₀}(v)|`. -/
def AssignmentCondition : Prop :=
  ∀ v, Sg.graph.Adj u v →
    Sg.graph.edgeMultiplicity u v ≤ (missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v).card

/-- Definitional unfolding of `AssignmentCondition`. -/
theorem assignmentCondition_def : AssignmentCondition Sg k e₀ u γ₀ =
    (∀ v, Sg.graph.Adj u v → Sg.graph.edgeMultiplicity u v ≤
      (missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v).card) := (rfl)

/-- Logical characterization of `AssignmentCondition`. -/
theorem assignmentCondition_iff : AssignmentCondition Sg k e₀ u γ₀ ↔
    ∀ v, Sg.graph.Adj u v → Sg.graph.edgeMultiplicity u v ≤
      (missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v).card := (Iff.rfl)

/-- A valid fan color assignment `c : β → ℤ` at hinge `u` assigns to each edge `e` linking `u`
and `v` a color `c e ∈ \overline{C}_{γ₀}(v)` such that parallel edges between `u` and `v`
receive pairwise distinct colors. -/
def IsFanColorAssignment (c : β → ℤ) : Prop :=
  (∀ ⦃v : α⦄ ⦃e : β⦄, Sg.graph.IsLink e u v →
    c e ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v) ∧
  (∀ ⦃v : α⦄ ⦃e₁ e₂ : β⦄, Sg.graph.IsLink e₁ u v → Sg.graph.IsLink e₂ u v →
    e₁ ≠ e₂ → c e₁ ≠ c e₂)

/-- Definitional unfolding of `IsFanColorAssignment`. -/
theorem isFanColorAssignment_def (c : β → ℤ) : IsFanColorAssignment Sg k e₀ u γ₀ c =
    ((∀ ⦃v : α⦄ ⦃e : β⦄, Sg.graph.IsLink e u v →
      c e ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v) ∧
    (∀ ⦃v : α⦄ ⦃e₁ e₂ : β⦄, Sg.graph.IsLink e₁ u v → Sg.graph.IsLink e₂ u v →
      e₁ ≠ e₂ → c e₁ ≠ c e₂)) := (rfl)

/-- Logical characterization of `IsFanColorAssignment`. -/
theorem isFanColorAssignment_iff (c : β → ℤ) : IsFanColorAssignment Sg k e₀ u γ₀ c ↔
    (∀ ⦃v : α⦄ ⦃e : β⦄, Sg.graph.IsLink e u v →
      c e ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v) ∧
    (∀ ⦃v : α⦄ ⦃e₁ e₂ : β⦄, Sg.graph.IsLink e₁ u v → Sg.graph.IsLink e₂ u v →
      e₁ ≠ e₂ → c e₁ ≠ c e₂) := (Iff.rfl)

end Assignment

section FanColorAssignmentAPI

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {k : ℕ} {e₀ : β} {u : α}
variable {γ₀ : β → α → ℤ} {c : β → ℤ}

/-- Every edge linking `u` to `v` receives a color missing at `v` under `γ₀`. -/
theorem IsFanColorAssignment.mem_missingColors (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    {v : α} {e : β} (hlink : Sg.graph.IsLink e u v) :
    c e ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v := hc.1 hlink

/-- Distinct parallel edges between `u` and `v` receive distinct colors under `c`. -/
theorem IsFanColorAssignment.ne_of_ne (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    {v : α} {e₁ e₂ : β} (h₁ : Sg.graph.IsLink e₁ u v) (h₂ : Sg.graph.IsLink e₂ u v)
    (hne : e₁ ≠ e₂) : c e₁ ≠ c e₂ := hc.2 h₁ h₂ hne

/-- Parallel edges between `u` and `v` receiving the same color under `c` must coincide. -/
theorem IsFanColorAssignment.eq_of_eq (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    {v : α} {e₁ e₂ : β} (h₁ : Sg.graph.IsLink e₁ u v) (h₂ : Sg.graph.IsLink e₂ u v)
    (heq : c e₁ = c e₂) : e₁ = e₂ := by by_contra hne; exact hc.ne_of_ne h₁ h₂ hne heq

private lemma exists_inj_of_finset_card_le {s : Finset β} {t : Finset ℤ}
    (hcard : s.card ≤ t.card) :
    ∃ f : β → ℤ, (∀ x ∈ s, f x ∈ t) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≠ f y) := by
  classical
  have hfc : Fintype.card s ≤ Fintype.card t := by simpa using hcard
  let g : s → t := fun x ↦ (Fintype.equivFin t).symm (Fin.castLE hfc (Fintype.equivFin s x))
  have hg : Function.Injective g := (Fintype.equivFin t).symm.injective.comp
    ((Fin.castLE_injective hfc).comp (Fintype.equivFin s).injective)
  refine ⟨fun x ↦ if hx : x ∈ s then (g ⟨x, hx⟩).1 else 0,
    fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact (g ⟨x, hx⟩).2, fun x hx y hy hne heq ↦ ?_⟩
  simp only [hx, hy, ↓reduceDIte] at heq; exact hne (congrArg Subtype.val (hg (Subtype.ext heq)))

private lemma exists_inj_of_finset_card_le_fixing {s : Finset β} {t : Finset ℤ}
    (hcard : s.card ≤ t.card) {x₀ : β} (hx₀ : x₀ ∈ s) {y₀ : ℤ} (hy₀ : y₀ ∈ t) :
    ∃ f : β → ℤ, f x₀ = y₀ ∧ (∀ x ∈ s, f x ∈ t) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≠ f y) := by
  classical
  have hcard' : (s.erase x₀).card ≤ (t.erase y₀).card := by
    rw [Finset.card_erase_of_mem hx₀, Finset.card_erase_of_mem hy₀]; omega
  obtain ⟨g, hgmem, hginj⟩ := exists_inj_of_finset_card_le hcard'
  refine ⟨fun x ↦ if x = x₀ then y₀ else g x, by simp, fun x hx ↦ ?_, fun x hx y hy hne heq ↦ ?_⟩
  · dsimp only; split_ifs with h
    · exact hy₀
    · exact Finset.mem_of_mem_erase (hgmem x (Finset.mem_erase.mpr ⟨h, hx⟩))
  · by_cases h1 : x = x₀ <;> by_cases h2 : y = x₀ <;> simp only [h1, h2, ↓reduceIte] at heq
    · exact hne (h1.trans h2.symm)
    · exact (Finset.mem_erase.mp (heq ▸ hgmem y (Finset.mem_erase.mpr ⟨h2, hy⟩))).1 rfl
    · exact (Finset.mem_erase.mp (heq ▸ hgmem x (Finset.mem_erase.mpr ⟨h1, hx⟩))).1 rfl
    · exact hginj x (Finset.mem_erase.mpr ⟨h1, hx⟩) y (Finset.mem_erase.mpr ⟨h2, hy⟩) hne heq

private noncomputable def linkEdgeFinset (G : Graph α β) [Finite E(G)] (u v : α) : Finset β :=
  (G.finite_linkEdgeSet (Set.finite_coe_iff.mp inferInstance) u v).toFinset

private lemma mem_linkEdgeFinset_iff {G : Graph α β} [Finite E(G)] {u v : α} {e : β} :
    e ∈ linkEdgeFinset G u v ↔ G.IsLink e u v := by
  rw [linkEdgeFinset, Set.Finite.mem_toFinset, Graph.mem_linkEdgeSet_iff]

private lemma card_linkEdgeFinset_le [Finite E(Sg.graph)]
    (hcond : AssignmentCondition Sg k e₀ u γ₀) (v : α) :
    (linkEdgeFinset Sg.graph u v).card ≤
      (missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v).card := by
  by_cases hadj : Sg.graph.Adj u v
  · rw [linkEdgeFinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      ← Graph.edgeMultiplicity_def]; exact hcond v hadj
  · have hempty : linkEdgeFinset Sg.graph u v = ∅ := by
      ext e; simp only [mem_linkEdgeFinset_iff, Finset.notMem_empty, iff_false]
      exact fun hlink ↦ hadj hlink.adj
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

private lemma glue_fanColorAssignment [Finite E(Sg.graph)] {P : α → (β → ℤ) → Prop}
    (hpick : ∀ v : α, ∃ f : β → ℤ, P v f ∧
      (∀ e ∈ linkEdgeFinset Sg.graph u v,
        f e ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v) ∧
      (∀ e₁ ∈ linkEdgeFinset Sg.graph u v, ∀ e₂ ∈ linkEdgeFinset Sg.graph u v,
        e₁ ≠ e₂ → f e₁ ≠ f e₂)) :
    ∃ c : β → ℤ, IsFanColorAssignment Sg k e₀ u γ₀ c ∧
      (∀ ⦃v : α⦄ ⦃e : β⦄, Sg.graph.IsLink e u v → ∃ f, f e = c e ∧ P v f) := by
  classical
  let c : β → ℤ := fun e ↦ if hinc : Sg.graph.Inc e u then (hpick hinc.other).choose e else 0
  have hc_eval : ∀ ⦃v : α⦄ ⦃e : β⦄, Sg.graph.IsLink e u v → c e = (hpick v).choose e := by
    intro v e hl; have hinc := hl.inc_left
    obtain rfl := hinc.isLink_other.right_unique hl; simp only [c, hinc, ↓reduceDIte]
  refine ⟨c, ⟨fun v e hl ↦ ?_, fun v e₁ e₂ h₁ h₂ hne ↦ ?_⟩, fun v e hl ↦ ?_⟩
  · rw [hc_eval hl]; exact (hpick v).choose_spec.2.1 e (mem_linkEdgeFinset_iff.mpr hl)
  · rw [hc_eval h₁, hc_eval h₂]
    exact (hpick v).choose_spec.2.2 e₁ (mem_linkEdgeFinset_iff.mpr h₁) e₂
      (mem_linkEdgeFinset_iff.mpr h₂) hne
  · exact ⟨(hpick v).choose, (hc_eval hl).symm, (hpick v).choose_spec.1⟩

/-- Under `AssignmentCondition`, there exists a valid fan color assignment at `u` fixing
`c e₀ = c₀` for a chosen `c₀ ∈ \overline{C}_{γ₀}(v₀)` along `e₀ = u v₀`. -/
theorem exists_fanColorAssignment_of_mem [Finite E(Sg.graph)]
    (hcond : AssignmentCondition Sg k e₀ u γ₀) {v₀ : α} (hlink₀ : Sg.graph.IsLink e₀ u v₀)
    {c₀ : ℤ} (hc₀ : c₀ ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v₀) :
    ∃ c : β → ℤ, IsFanColorAssignment Sg k e₀ u γ₀ c ∧ c e₀ = c₀ := by
  classical
  obtain ⟨c, hc, hq⟩ := glue_fanColorAssignment (Sg := Sg) (k := k) (e₀ := e₀) (u := u) (γ₀ := γ₀)
    (P := fun v f ↦ v = v₀ → f e₀ = c₀) fun v ↦ by
      have hcard := card_linkEdgeFinset_le hcond v
      by_cases hv : v = v₀
      · subst hv
        obtain ⟨f, hf0, hfm, hfi⟩ := exists_inj_of_finset_card_le_fixing hcard
          (mem_linkEdgeFinset_iff.mpr hlink₀) hc₀
        exact ⟨f, fun _ ↦ hf0, hfm, hfi⟩
      · obtain ⟨f, hfm, hfi⟩ := exists_inj_of_finset_card_le hcard
        exact ⟨f, fun h ↦ absurd h hv, hfm, hfi⟩
  obtain ⟨f, hfe, hf0⟩ := hq hlink₀; exact ⟨c, hc, hfe.symm.trans (hf0 rfl)⟩

/-- Under `AssignmentCondition`, there exists a valid fan color assignment at `u`. -/
theorem exists_fanColorAssignment [Finite E(Sg.graph)]
    (hcond : AssignmentCondition Sg k e₀ u γ₀) :
    ∃ c : β → ℤ, IsFanColorAssignment Sg k e₀ u γ₀ c := by
  obtain ⟨c, hc, _⟩ := glue_fanColorAssignment (Sg := Sg) (k := k) (e₀ := e₀) (u := u) (γ₀ := γ₀)
    (P := fun _ _ ↦ True) fun v ↦ by
      obtain ⟨f, hfm, hfi⟩ := exists_inj_of_finset_card_le (card_linkEdgeFinset_le hcond v)
      exact ⟨f, trivial, hfm, hfi⟩
  exact ⟨c, hc⟩

end FanColorAssignmentAPI

/-! ### Fan return colors and other incident endpoints -/

section ReturnColorAndOther

variable {α : Type u} {β : Type v}

/-- The return color `r(e) = -σ(e) c(e)` placed at the hinge `u` when shifting edge `e`. -/
def fanReturnColor (Sg : SignedGraph α β) (c : β → ℤ) (e : β) : ℤ :=
  -(signToInt (Sg.sign e)) * c e

/-- Definitional unfolding of `fanReturnColor`. -/
theorem fanReturnColor_def (Sg : SignedGraph α β) (c : β → ℤ) (e : β) :
    fanReturnColor Sg c e = -(signToInt (Sg.sign e)) * c e := (rfl)

/-- Simplification rule for `fanReturnColor`. -/
@[simp]
theorem fanReturnColor_apply (Sg : SignedGraph α β) (c : β → ℤ) (e : β) :
    fanReturnColor Sg c e = -(signToInt (Sg.sign e)) * c e := (rfl)

/-- The return color `r(e)` has the same magnitude as `c(e)`. -/
theorem abs_fanReturnColor (Sg : SignedGraph α β) (c : β → ℤ) (e : β) :
    |fanReturnColor Sg c e| = |c e| := by rw [fanReturnColor_def, abs_neg_signToInt_mul]

/-- The return color `r(e)` lies in `M_k` if and only if `c(e)` lies in `M_k`. -/
theorem fanReturnColor_mem_colorSet_iff (Sg : SignedGraph α β) (c : β → ℤ) (e : β) (k : ℕ) :
    fanReturnColor Sg c e ∈ colorSet k ↔ c e ∈ colorSet k := by
  rw [fanReturnColor_def, neg_signToInt_mul_mem_colorSet_iff]

/-- Inverting the sign multiplication recovers `c(e)` from `r(e)`. -/
theorem neg_signToInt_mul_fanReturnColor (Sg : SignedGraph α β) (c : β → ℤ) (e : β) :
    -(signToInt (Sg.sign e)) * fanReturnColor Sg c e = c e := by
  rw [fanReturnColor_def, neg_signToInt_mul_neg_signToInt]

/-- Given `G.Inc e u`, the unique other endpoint `v` of `e` in `G`. -/
noncomputable def otherVertexOfInc (G : Graph α β) {e : β} {u : α} (h : G.Inc e u) : α := h.other

/-- Definitional unfolding of `otherVertexOfInc`. -/
theorem otherVertexOfInc_def (G : Graph α β) {e : β} {u : α} (h : G.Inc e u) :
    otherVertexOfInc G h = h.other := (rfl)

/-- The edge `e` links `u` and `otherVertexOfInc G h` in `G`. -/
theorem isLink_otherVertexOfInc (G : Graph α β) {e : β} {u : α} (h : G.Inc e u) :
    G.IsLink e u (otherVertexOfInc G h) := h.isLink_other

/-- `otherVertexOfInc G h` is incident to `e` in `G`. -/
theorem inc_otherVertexOfInc (G : Graph α β) {e : β} {u : α} (h : G.Inc e u) :
    G.Inc e (otherVertexOfInc G h) := h.inc_other

/-- `otherVertexOfInc G h` is adjacent to `u` in `G`. -/
theorem adj_otherVertexOfInc (G : Graph α β) {e : β} {u : α} (h : G.Inc e u) :
    G.Adj u (otherVertexOfInc G h) := (isLink_otherVertexOfInc G h).adj

/-- `otherVertexOfInc G h` is characterized by linking `u` along `e`. -/
theorem otherVertexOfInc_eq_iff (G : Graph α β) {e : β} {u v : α} (h : G.Inc e u) :
    otherVertexOfInc G h = v ↔ G.IsLink e u v :=
  ⟨fun heq ↦ heq ▸ isLink_otherVertexOfInc G h,
   fun hlink ↦ (isLink_otherVertexOfInc G h).right_unique hlink⟩

/-- Any vertex linked to `u` along `e` equals `otherVertexOfInc G h`. -/
theorem otherVertexOfInc_eq_of_isLink (G : Graph α β) {e : β} {u v : α} (h : G.Inc e u)
    (hlink : G.IsLink e u v) : otherVertexOfInc G h = v := (otherVertexOfInc_eq_iff G h).mpr hlink

/-- In a loopless multigraph, `otherVertexOfInc G h` is distinct from `u`. -/
theorem otherVertexOfInc_ne (G : Graph α β) [G.Loopless] {e : β} {u : α} (h : G.Inc e u) :
    otherVertexOfInc G h ≠ u := (isLink_otherVertexOfInc G h).ne.symm

end ReturnColorAndOther

/-! ### Signed fans and their existence -/

/-- A signed fan `F = (e₀, e₁, ..., e_s)` with hinge `u` (Definition `\label{df:fan}`): a maximal
sequence of distinct edges incident with `u` starting at `e₀` such that
`γ₀(h_{e_{i+1}}^u) = r(e_i)` for all `i < s`. -/
structure SignedFan {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) (e₀ : β) (u : α) (γ₀ : β → α → ℤ) (c : β → ℤ) : Type (max u v) where
  /-- The underlying list of distinct edges `(e₀, e₁, ..., e_s)`. -/
  edges : List β
  /-- A signed fan is nonempty (it always starts at `e₀`). -/
  ne_nil : edges ≠ []
  /-- The first edge of the fan is `e₀`. -/
  head_eq : edges.head ne_nil = e₀
  /-- The edges of the fan are pairwise distinct. -/
  nodup : edges.Nodup
  /-- Every edge in the fan is incident with the hinge `u`. -/
  inc_u : ∀ e ∈ edges, Sg.graph.Inc e u
  /-- The fan-chaining condition `γ₀ e_{i+1} u = r(e_i)` for consecutive edges. -/
  chain : ∀ i (hi : i + 1 < edges.length), γ₀ edges[i + 1] u = fanReturnColor Sg c edges[i]
  /-- Maximality: no edge outside `edges` incident with `u` has color `r(e_s)` at `u`. -/
  maximal : ∀ e, Sg.graph.Inc e u → e ∉ edges →
    γ₀ e u ≠ fanReturnColor Sg c (edges.getLast ne_nil)

namespace SignedFan

section API

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {e₀ : β} {u : α}
variable {γ₀ : β → α → ℤ} {c : β → ℤ} (F : SignedFan Sg e₀ u γ₀ c)

/-- The number of edges `s + 1` in the signed fan `F`. -/
def length : ℕ := F.edges.length

/-- Definitional unfolding of `SignedFan.length`. -/
theorem length_def : F.length = F.edges.length := (rfl)

/-- Every signed fan has positive length. -/
theorem length_pos : 0 < F.edges.length := List.length_pos_of_ne_nil F.ne_nil

/-- The last index `s = F.edges.length - 1` of the signed fan `F`. -/
def lastIndex : ℕ := F.edges.length - 1

/-- Definitional unfolding of `SignedFan.lastIndex`. -/
theorem lastIndex_def : F.lastIndex = F.edges.length - 1 := (rfl)

/-- `F.lastIndex` is strictly less than `F.edges.length`. -/
theorem lastIndex_lt : F.lastIndex < F.edges.length := Nat.sub_lt F.length_pos Nat.one_pos

/-- `F.lastIndex + 1 = F.edges.length`. -/
theorem lastIndex_add_one : F.lastIndex + 1 = F.edges.length := Nat.sub_add_cancel F.length_pos

/-- The `i`-th edge `e_i` of `F` (defaulting to `e₀` when `i ≥ F.edges.length`). -/
def edge (i : ℕ) : β := if hi : i < F.edges.length then F.edges[i] else e₀

/-- Definitional unfolding of `SignedFan.edge`. -/
theorem edge_def (i : ℕ) :
    F.edge i = if hi : i < F.edges.length then F.edges[i] else e₀ := (rfl)

/-- For `i < F.edges.length`, `F.edge i` equals `F.edges[i]`. -/
@[simp]
theorem edge_eq_getElem {i : ℕ} (hi : i < F.edges.length) : F.edge i = F.edges[i] := by
  rw [edge_def]; split_ifs; rfl

/-- The `0`-th edge of `F.edges` is `e₀`. -/
@[simp]
theorem getElem_zero : F.edges[0]'F.length_pos = e₀ := by
  rw [← List.head_eq_getElem F.ne_nil, F.head_eq]

/-- The `0`-th edge `F.edge 0` is `e₀`. -/
@[simp]
theorem head_edge : F.edge 0 = e₀ := by rw [F.edge_eq_getElem F.length_pos, F.getElem_zero]

/-- `F.edges.getLast F.ne_nil` equals `F.edges[F.lastIndex]`. -/
theorem getLast_eq_getElem : F.edges.getLast F.ne_nil = F.edges[F.lastIndex]'F.lastIndex_lt := by
  simp only [List.getLast_eq_getElem, lastIndex_def]

/-- `F.edge F.lastIndex` equals `F.edges.getLast F.ne_nil`. -/
theorem edge_lastIndex : F.edge F.lastIndex = F.edges.getLast F.ne_nil := by
  rw [F.edge_eq_getElem F.lastIndex_lt, F.getLast_eq_getElem]

/-- For every `i : ℕ`, `F.edge i` belongs to `F.edges`. -/
theorem mem_edges (i : ℕ) : F.edge i ∈ F.edges := by
  rw [edge_def]; split_ifs with hi
  · exact List.getElem_mem hi
  · have h0 := List.getElem_mem F.length_pos; rwa [F.getElem_zero] at h0

/-- Membership in `F.edges` in terms of index positions. -/
theorem mem_edges_iff {e : β} : e ∈ F.edges ↔ ∃ i, ∃ (_ : i < F.edges.length), F.edges[i] = e :=
  List.mem_iff_getElem

/-- Every edge `F.edge i` is incident with the hinge `u`. -/
theorem inc_edge (i : ℕ) : Sg.graph.Inc (F.edge i) u := F.inc_u _ (F.mem_edges i)

/-- Indexing `F.edges` is injective on `0 ≤ i < F.edges.length`. -/
theorem getElem_inj {i j : ℕ} (hi : i < F.edges.length) (hj : j < F.edges.length)
    (h : F.edges[i] = F.edges[j]) : i = j := (F.nodup.getElem_inj_iff).mp h

/-- `F.edge` is injective on `0 ≤ i < F.edges.length`. -/
theorem edge_inj {i j : ℕ} (hi : i < F.edges.length) (hj : j < F.edges.length)
    (h : F.edge i = F.edge j) : i = j :=
  F.getElem_inj hi hj (by rwa [← F.edge_eq_getElem hi, ← F.edge_eq_getElem hj])

/-- Every edge at a positive index `0 < i < F.edges.length` is distinct from `e₀`. -/
theorem ne_head_of_pos {i : ℕ} (hipos : 0 < i) (hi : i < F.edges.length) : F.edges[i] ≠ e₀ := by
  intro heq; have := F.getElem_inj hi F.length_pos (heq.trans F.getElem_zero.symm); omega

/-- The neighbor `v_i` of `u` along the fan edge `e_i`. -/
noncomputable def otherVertex (i : ℕ) : α := otherVertexOfInc Sg.graph (F.inc_edge i)

/-- Definitional unfolding of `SignedFan.otherVertex`. -/
theorem otherVertex_def (i : ℕ) :
    F.otherVertex i = otherVertexOfInc Sg.graph (F.inc_edge i) := (rfl)

/-- The edge `F.edge i` links `u` and `F.otherVertex i` in `Sg.graph`. -/
theorem isLink_edge (i : ℕ) : Sg.graph.IsLink (F.edge i) u (F.otherVertex i) :=
  isLink_otherVertexOfInc Sg.graph (F.inc_edge i)

/-- For `i < F.edges.length`, `F.edges[i]` links `u` and `F.otherVertex i` in `Sg.graph`. -/
theorem isLink_getElem {i : ℕ} (hi : i < F.edges.length) :
    Sg.graph.IsLink F.edges[i] u (F.otherVertex i) :=
  F.edge_eq_getElem hi ▸ F.isLink_edge i

/-- `F.otherVertex i` is adjacent to `u` in `Sg.graph`. -/
theorem adj_otherVertex (i : ℕ) : Sg.graph.Adj u (F.otherVertex i) := (F.isLink_edge i).adj

/-- In a loopless signed multigraph, `F.otherVertex i ≠ u`. -/
theorem otherVertex_ne [Sg.graph.Loopless] (i : ℕ) : F.otherVertex i ≠ u :=
  (F.isLink_edge i).ne.symm

/-- Any vertex `v` linked to `u` along `F.edge i` equals `F.otherVertex i`. -/
theorem otherVertex_eq_of_isLink {i : ℕ} {v : α} (hlink : Sg.graph.IsLink (F.edge i) u v) :
    F.otherVertex i = v := otherVertexOfInc_eq_of_isLink Sg.graph (F.inc_edge i) hlink

/-- If `e₀` links `u` and `v₀`, then `F.otherVertex 0 = v₀`. -/
theorem otherVertex_zero_eq {v₀ : α} (hlink : Sg.graph.IsLink e₀ u v₀) : F.otherVertex 0 = v₀ :=
  F.otherVertex_eq_of_isLink (F.head_edge.symm ▸ hlink)

end API

end SignedFan

private lemma length_lt_card_of_notMem {α : Type u} {β : Type v} {Sg : SignedGraph α β}
    {u : α} {I : Finset β} (hI : ∀ e, Sg.graph.Inc e u → e ∈ I) {L : List β}
    (hnodup : L.Nodup) (hinc : ∀ x ∈ L, Sg.graph.Inc x u)
    {e : β} (he : Sg.graph.Inc e u) (heL : e ∉ L) : L.length < I.card := by
  classical
  rw [← List.toFinset_card_of_nodup hnodup]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦
    hI x (hinc x (List.mem_toFinset.mp hx))).mpr
    ⟨e, hI e he, by simpa [List.mem_toFinset] using heL⟩)

private lemma exists_signedFan_aux {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) (e₀ : β) (u : α) (γ₀ : β → α → ℤ) (c : β → ℤ)
    (I : Finset β) (hI : ∀ e, Sg.graph.Inc e u → e ∈ I) :
    ∀ (d : ℕ) (L : List β) (hne : L ≠ []),
      L.head hne = e₀ → L.Nodup → (∀ e ∈ L, Sg.graph.Inc e u) →
      (∀ i (hi : i + 1 < L.length), γ₀ L[i + 1] u = fanReturnColor Sg c L[i]) →
      I.card - L.length ≤ d → Nonempty (SignedFan Sg e₀ u γ₀ c) := by
  classical
  intro d; induction d with
  | zero =>
    intro L hne hhead hnodup hinc hchain hle
    exact ⟨⟨L, hne, hhead, hnodup, hinc, hchain, fun e he heL ↦ by
      have := length_lt_card_of_notMem hI hnodup hinc he heL; omega⟩⟩
  | succ d ih =>
    intro L hne hhead hnodup hinc hchain hle
    by_cases hmax : ∀ e, Sg.graph.Inc e u → e ∉ L →
        γ₀ e u ≠ fanReturnColor Sg c (L.getLast hne)
    · exact ⟨⟨L, hne, hhead, hnodup, hinc, hchain, hmax⟩⟩
    · push Not at hmax; obtain ⟨e, he_inc, heL, he_col⟩ := hmax
      have hnodup' : (L ++ [e]).Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton e,
        fun x hxL y hy hxy ↦ by rcases List.mem_singleton.mp hy with rfl; exact heL (hxy ▸ hxL)⟩
      have hinc' : ∀ x ∈ L ++ [e], Sg.graph.Inc x u := fun x hx ↦
        (List.mem_append.mp hx).elim (hinc x) (fun h ↦ List.mem_singleton.mp h ▸ he_inc)
      have hchain' : ∀ i (hi : i + 1 < (L ++ [e]).length),
          γ₀ (L ++ [e])[i + 1] u = fanReturnColor Sg c (L ++ [e])[i] := fun i hi ↦ by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
          exact hchain i hlt
        · have hlast : L[i]'(by omega) = L.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega), hlast]
          simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton]; exact he_col
      have hlt := length_lt_card_of_notMem hI hnodup hinc he_inc heL
      exact ih (L ++ [e]) (by simp) (by rw [List.head_append_of_ne_nil hne, hhead]) hnodup' hinc'
        hchain' (by rw [List.length_append, List.length_singleton]; omega)

/-- For any finite-edge signed multigraph and edge `e₀` incident with `u`, there exists a
signed fan starting at `e₀` with hinge `u`. -/
theorem exists_signedFan {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) [Finite E(Sg.graph)] {e₀ : β} {u : α} (he₀ : Sg.graph.Inc e₀ u)
    (γ₀ : β → α → ℤ) (c : β → ℤ) : Nonempty (SignedFan Sg e₀ u γ₀ c) := by
  have hfin := Sg.graph.finite_incidenceSet u
  exact exists_signedFan_aux Sg e₀ u γ₀ c hfin.toFinset
    (fun e he ↦ hfin.mem_toFinset.mpr he) hfin.toFinset.card [e₀] (by simp) rfl (by simp)
    (fun e he ↦ by simp only [List.mem_singleton] at he; exact he ▸ he₀)
    (fun i hi ↦ by simp at hi) (Nat.sub_le _ _)

/-! ### Fan shift `γ_t` and Lemma `\label{le:fan-shift}` -/

/-- The fan shift `γ_t` of `γ₀` along a signed fan `F = (e₀, ..., e_s)` to `e_t`: for
`i < t`, half-edges of `e_i` receive `r(e_i)` at `u` and `c(e_i)` at `w ≠ u`; all other
half-edges retain their colors under `γ₀`. -/
noncomputable def fanShift {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) (u : α) (γ₀ : β → α → ℤ) (c : β → ℤ)
    {e₀ : β} (F : SignedFan Sg e₀ u γ₀ c) (t : ℕ) (e : β) (w : α) : ℤ :=
  @ite _ (∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e)
    (Classical.propDecidable _)
    (@ite _ (w = u) (Classical.propDecidable _) (fanReturnColor Sg c e) (c e))
    (γ₀ e w)

section FanShiftAPI

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {e₀ : β} {u : α}
variable {γ₀ : β → α → ℤ} {c : β → ℤ} {F : SignedFan Sg e₀ u γ₀ c}

/-- Definitional unfolding of `fanShift`. -/
theorem fanShift_def (Sg : SignedGraph α β) (u : α) (γ₀ : β → α → ℤ) (c : β → ℤ)
    (F : SignedFan Sg e₀ u γ₀ c) (t : ℕ) (e : β) (w : α) :
    fanShift Sg u γ₀ c F t e w =
      @ite _ (∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e)
        (Classical.propDecidable _) (@ite _ (w = u) (Classical.propDecidable _)
          (fanReturnColor Sg c e) (c e)) (γ₀ e w) := (rfl)

private lemma fanShift_eq_of_not_exists {t : ℕ} {e : β}
    (hnot : ¬ ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e) (w : α) :
    fanShift Sg u γ₀ c F t e w = γ₀ e w := by
  rw [fanShift_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ False.elim (hnot h))

/-- Shifting by `0` leaves `γ₀` unchanged: `γ_0 = γ₀`. -/
@[simp]
theorem fanShift_zero : fanShift Sg u γ₀ c F 0 = γ₀ := by
  funext e w; exact fanShift_eq_of_not_exists (fun ⟨i, _, hi0, _⟩ ↦ Nat.not_lt_zero i hi0) w

/-- Edges outside the fan `F` retain their colors under every shift `γ_t`. -/
@[simp]
theorem fanShift_eq_of_notMem {t : ℕ} {e : β} (he : e ∉ F.edges) (w : α) :
    fanShift Sg u γ₀ c F t e w = γ₀ e w :=
  fanShift_eq_of_not_exists (fun ⟨_, hi, _, heq⟩ ↦ he (heq ▸ List.getElem_mem hi)) w

/-- Edges at indices `t ≤ i` retain their colors under the shift `γ_t`. -/
theorem fanShift_eq_of_le {t i : ℕ} (hi : i < F.edges.length) (hti : t ≤ i) (w : α) :
    fanShift Sg u γ₀ c F t F.edges[i] w = γ₀ F.edges[i] w :=
  fanShift_eq_of_not_exists (fun ⟨j, hj, hjt, heq⟩ ↦ by have := F.getElem_inj hj hi heq; omega) w

/-- Edges at indices `t < i` retain their colors under the shift `γ_t`. -/
@[simp]
theorem fanShift_eq_of_gt {t i : ℕ} {hi : i < F.edges.length} (hti : t < i) (w : α) :
    fanShift Sg u γ₀ c F t F.edges[i] w = γ₀ F.edges[i] w := fanShift_eq_of_le hi hti.le w

/-- For `i < t`, the half-edge of `e_i` at the hinge `u` receives `r_i = fanReturnColor Sg c e_i`
under `γ_t`. -/
@[simp]
theorem fanShift_lt_at_hinge {t i : ℕ} {hi : i < F.edges.length} (hit : i < t) :
    fanShift Sg u γ₀ c F t F.edges[i] u = fanReturnColor Sg c F.edges[i] := by
  rw [fanShift_def, (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ False.elim (h ⟨i, hi, hit, rfl⟩)),
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ False.elim (h rfl))]

/-- For `i < t` and `w ≠ u`, the half-edge of `e_i` at `w` receives `c_i = c e_i` under `γ_t`. -/
theorem fanShift_lt_of_ne {t i : ℕ} (hi : i < F.edges.length) (hit : i < t) {w : α} (hw : w ≠ u) :
    fanShift Sg u γ₀ c F t F.edges[i] w = c F.edges[i] := by
  rw [fanShift_def, (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ False.elim (h ⟨i, hi, hit, rfl⟩)),
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ False.elim (hw h))]

/-- For `i < t` in a loopless graph, the half-edge of `e_i` at `v_i = F.otherVertex i` receives
`c_i = c e_i` under `γ_t`. -/
@[simp]
theorem fanShift_lt_at_other [Sg.graph.Loopless] {t i : ℕ} {hi : i < F.edges.length}
    (hit : i < t) : fanShift Sg u γ₀ c F t F.edges[i] (F.otherVertex i) = c F.edges[i] :=
  fanShift_lt_of_ne hi hit (F.otherVertex_ne i)

/-- Any edge `e_i` with `i < t₁` and `i < t₂` receives the same half-edge colors under `γ_{t₁}`
and `γ_{t₂}`. -/
theorem fanShift_eq_of_lt {t₁ t₂ i : ℕ} (hi : i < F.edges.length) (ht₁ : i < t₁) (ht₂ : i < t₂)
    (w : α) : fanShift Sg u γ₀ c F t₁ F.edges[i] w = fanShift Sg u γ₀ c F t₂ F.edges[i] w := by
  by_cases hw : w = u
  · subst hw; rw [fanShift_lt_at_hinge ht₁, fanShift_lt_at_hinge ht₂]
  · rw [fanShift_lt_of_ne hi ht₁ hw, fanShift_lt_of_ne hi ht₂ hw]

private lemma inc_del_iff {e' e : β} {v : α} :
    (Sg.deleteEdges {e'}).graph.Inc e v ↔ Sg.graph.Inc e v ∧ e ≠ e' := by
  rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]

private lemma isLink_del_iff {e' e : β} {x y : α} :
    (Sg.deleteEdges {e'}).graph.IsLink e x y ↔ Sg.graph.IsLink e x y ∧ e ≠ e' := by
  rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink, Set.mem_singleton_iff]

private lemma notMem_shift_ne_head {t : ℕ} (ht : t < F.edges.length) {e : β}
    (hne : e ≠ F.edges[t])
    (hnot : ¬ ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e) : e ≠ e₀ := by
  intro he0; rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact hne (he0.trans F.getElem_zero.symm)
  · exact hnot ⟨0, F.length_pos, ht0, F.getElem_zero.trans he0.symm⟩

private lemma inc_del_head_of_notMem {t : ℕ} (ht : t < F.edges.length) {e : β} {w : α}
    (he : Sg.graph.Inc e w) (hne : e ≠ F.edges[t])
    (hnot : ¬ ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e) :
    (Sg.deleteEdges {e₀}).graph.Inc e w :=
  inc_del_iff.mpr ⟨he, notMem_shift_ne_head ht hne hnot⟩

private lemma isLink_of_inc_other_ne {w : α} {i : ℕ} (hi : i < F.edges.length)
    (he : Sg.graph.Inc F.edges[i] w) (hw : w ≠ u) : Sg.graph.IsLink F.edges[i] u w := by
  have h := he.eq_of_isLink_of_ne_left (F.isLink_getElem hi) hw; exact h ▸ F.isLink_getElem hi

end FanShiftAPI

namespace SignedFan

section LemmaFanShift

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {e₀ : β} {u : α}
variable {γ₀ : β → α → ℤ} {c : β → ℤ} (F : SignedFan Sg e₀ u γ₀ c)

/-- Lemma `\label{le:fan-shift}` (1a): the return colors `r_0, r_1, ..., r_{s-1}` are
pairwise distinct. -/
theorem fanReturnColor_pairwise_distinct {k : ℕ}
    (hγ₀ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {i j : ℕ} (hi : i < F.edges.length - 1) (hj : j < F.edges.length - 1) (hne : i ≠ j) :
    fanReturnColor Sg c (F.edges[i]'(by omega)) ≠
      fanReturnColor Sg c (F.edges[j]'(by omega)) := by
  intro heq; have hi1 : i + 1 < F.edges.length := by omega
  have hj1 : j + 1 < F.edges.length := by omega
  have hij := F.getElem_inj hi1 hj1 (hγ₀.inj_at_vertex
    (inc_del_iff.mpr ⟨F.inc_u _ (List.getElem_mem hi1), F.ne_head_of_pos (Nat.succ_pos i) hi1⟩)
    (inc_del_iff.mpr ⟨F.inc_u _ (List.getElem_mem hj1), F.ne_head_of_pos (Nat.succ_pos j) hj1⟩)
    (by rw [F.chain i hi1, F.chain j hj1, heq]))
  omega

/-- Equality of return colors among `r_0, ..., r_{s-1}` holds iff their indices agree. -/
theorem fanReturnColor_eq_iff_eq {k : ℕ}
    (hγ₀ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {i j : ℕ} (hi : i < F.edges.length - 1) (hj : j < F.edges.length - 1) :
    fanReturnColor Sg c (F.edges[i]'(by omega)) =
      fanReturnColor Sg c (F.edges[j]'(by omega)) ↔ i = j :=
  ⟨fun h ↦ by by_contra hne; exact F.fanReturnColor_pairwise_distinct hγ₀ hi hj hne h,
   fun h ↦ by subst h; rfl⟩

/-- Lemma `\label{le:fan-shift}` (1b): if `r_s ∈ C_{γ₀}(u)`, there exists a unique
`ℓ < F.edges.length - 1` such that `r_s = r_ℓ`. -/
theorem existsUnique_fanReturnColor_eq_last [Finite E(Sg.graph)] {k : ℕ}
    (hγ₀ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    (hmem : fanReturnColor Sg c (F.edges.getLast F.ne_nil) ∈
      presentColors (Sg.deleteEdges {e₀}).graph γ₀ u) :
    ∃! ℓ, ℓ < F.edges.length - 1 ∧
      fanReturnColor Sg c (F.edges.getLast F.ne_nil) = fanReturnColor Sg c (F.edge ℓ) := by
  have _ : Finite E((Sg.deleteEdges {e₀}).graph) := finite_edgeSet_deleteEdges {e₀}
  obtain ⟨e, he_inc, he_col⟩ := mem_presentColors_iff.mp hmem; rw [inc_del_iff] at he_inc
  have heF : e ∈ F.edges := by by_contra h; exact F.maximal e he_inc.1 h he_col
  obtain ⟨j, hj, rfl⟩ := F.mem_edges_iff.mp heF
  have hjpos : 0 < j := by
    by_contra hj0; have hjz : j = 0 := by omega
    exact he_inc.2 ((by simp only [hjz] : F.edges[j] = F.edges[0]'F.length_pos).trans
      F.getElem_zero)
  let ℓ := j - 1; have hℓ : ℓ < F.edges.length - 1 := by omega
  have hchain : γ₀ F.edges[j] u = fanReturnColor Sg c (F.edge ℓ) := by
    have := F.chain ℓ (by omega : ℓ + 1 < F.edges.length)
    simpa only [show ℓ + 1 = j by omega, F.edge_eq_getElem (by omega : ℓ < F.edges.length)]
  refine ⟨ℓ, ⟨hℓ, he_col.symm.trans hchain⟩, fun ℓ' ⟨hℓ', hreq'⟩ ↦ ?_⟩
  refine (F.fanReturnColor_eq_iff_eq hγ₀ hℓ' hℓ).mp ?_
  rw [← F.edge_eq_getElem (by omega : ℓ' < F.edges.length),
    ← F.edge_eq_getElem (by omega : ℓ < F.edges.length)]
  exact hreq'.symm.trans (he_col.symm.trans hchain)

/-- Shifting a `k`-edge-coloring of `Sg - e₀` to `e_t` yields a valid `k`-edge-coloring of
`Sg - e_t`. -/
theorem isSignedEdgeColoring_fanShift [Sg.graph.Loopless] [Finite E(Sg.graph)] {k : ℕ}
    (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (hγ₀ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {t : ℕ} (ht : t < F.edges.length) :
    IsSignedEdgeColoring (Sg.deleteEdges {F.edges[t]}) k (fanShift Sg u γ₀ c F t) := by
  classical
  have _ : Finite E(Sg.graph.deleteEdges {e₀}) := finite_edgeSet_graph_deleteEdges {e₀}
  refine ⟨?_, ?_, ?_⟩
  · intro e v hev; rw [inc_del_iff] at hev
    by_cases hex : ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e
    · obtain ⟨i, hi, hit, rfl⟩ := hex
      have hmemc := mem_colorSet_of_mem_missingColors (hc.mem_missingColors (F.isLink_getElem hi))
      by_cases hvu : v = u
      · subst hvu; rwa [fanShift_lt_at_hinge hit, fanReturnColor_mem_colorSet_iff]
      · rwa [fanShift_lt_of_ne hi hit hvu]
    · rw [fanShift_eq_of_not_exists hex]
      exact hγ₀.mem_colorSet (inc_del_head_of_notMem ht hev.1 hev.2 hex)
  · intro w e₁ e₂ he₁ he₂ hcol; rw [inc_del_iff] at he₁ he₂
    by_cases hw : w = u
    · subst hw
      have hmix_u : ∀ {i : ℕ} (hi : i < F.edges.length) (hit : i < t) (e' : β),
          Sg.graph.Inc e' w → e' ≠ F.edges[t] →
          (¬ ∃ j, ∃ (_ : j < F.edges.length), j < t ∧ F.edges[j] = e') →
          fanReturnColor Sg c F.edges[i] = γ₀ e' w → False :=
        fun {i} hi hit e' he' hnet hnot heq ↦ by
          have hi1 : i + 1 < F.edges.length := by omega
          have hEq := hγ₀.inj_at_vertex (inc_del_iff.mpr
            ⟨F.inc_u _ (List.getElem_mem hi1), F.ne_head_of_pos (Nat.succ_pos i) hi1⟩)
            (inc_del_head_of_notMem ht he' hnet hnot) (by rw [F.chain i hi1, heq])
          rcases eq_or_ne (i + 1) t with heqt | _
          · exact hnet (hEq.symm.trans (by simp only [heqt]))
          · exact hnot ⟨i + 1, hi1, by omega, hEq⟩
      by_cases hx₁ : ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e₁ <;>
        by_cases hx₂ : ∃ j, ∃ (_ : j < F.edges.length), j < t ∧ F.edges[j] = e₂
      · obtain ⟨i, hi, hit, rfl⟩ := hx₁; obtain ⟨j, hj, hjt, rfl⟩ := hx₂
        rw [fanShift_lt_at_hinge hit, fanShift_lt_at_hinge hjt] at hcol
        simp only [(F.fanReturnColor_eq_iff_eq hγ₀ (by omega) (by omega)).mp hcol]
      · obtain ⟨i, hi, hit, rfl⟩ := hx₁
        rw [fanShift_lt_at_hinge hit, fanShift_eq_of_not_exists hx₂] at hcol
        exact False.elim (hmix_u hi hit e₂ he₂.1 he₂.2 hx₂ hcol)
      · obtain ⟨j, hj, hjt, rfl⟩ := hx₂
        rw [fanShift_eq_of_not_exists hx₁, fanShift_lt_at_hinge hjt] at hcol
        exact False.elim (hmix_u hj hjt e₁ he₁.1 he₁.2 hx₁ hcol.symm)
      · rw [fanShift_eq_of_not_exists hx₁, fanShift_eq_of_not_exists hx₂] at hcol
        exact hγ₀.inj_at_vertex (inc_del_head_of_notMem ht he₁.1 he₁.2 hx₁)
          (inc_del_head_of_notMem ht he₂.1 he₂.2 hx₂) hcol
    · have hne_case : ∀ {i : ℕ} (hi : i < F.edges.length) (hit : i < t) (e' : β),
          Sg.graph.Inc F.edges[i] w → Sg.graph.Inc e' w → e' ≠ F.edges[t] →
          (¬ ∃ j, ∃ (_ : j < F.edges.length), j < t ∧ F.edges[j] = e') →
          c F.edges[i] = γ₀ e' w → False := fun hi hit e' h1 h2 hnet hnot heq ↦
        (mem_missingColors_iff.mp (hc.mem_missingColors (isLink_of_inc_other_ne hi h1 hw))).2
          e' (inc_del_head_of_notMem ht h2 hnet hnot) heq.symm
      by_cases hx₁ : ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e₁ <;>
        by_cases hx₂ : ∃ j, ∃ (_ : j < F.edges.length), j < t ∧ F.edges[j] = e₂
      · obtain ⟨i, hi, hit, rfl⟩ := hx₁; obtain ⟨j, hj, hjt, rfl⟩ := hx₂
        rw [fanShift_lt_of_ne hi hit hw, fanShift_lt_of_ne hj hjt hw] at hcol
        exact hc.eq_of_eq (isLink_of_inc_other_ne hi he₁.1 hw)
          (isLink_of_inc_other_ne hj he₂.1 hw) hcol
      · obtain ⟨i, hi, hit, rfl⟩ := hx₁
        rw [fanShift_lt_of_ne hi hit hw, fanShift_eq_of_not_exists hx₂] at hcol
        exact False.elim (hne_case hi hit e₂ he₁.1 he₂.1 he₂.2 hx₂ hcol)
      · obtain ⟨j, hj, hjt, rfl⟩ := hx₂
        rw [fanShift_eq_of_not_exists hx₁, fanShift_lt_of_ne hj hjt hw] at hcol
        exact False.elim (hne_case hj hjt e₁ he₂.1 he₁.1 he₁.2 hx₁ hcol.symm)
      · rw [fanShift_eq_of_not_exists hx₁, fanShift_eq_of_not_exists hx₂] at hcol
        exact hγ₀.inj_at_vertex (inc_del_head_of_notMem ht he₁.1 he₁.2 hx₁)
          (inc_del_head_of_notMem ht he₂.1 he₂.2 hx₂) hcol
  · intro e x y hxy; rw [isLink_del_iff] at hxy
    by_cases hex : ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e
    · obtain ⟨i, hi, hit, rfl⟩ := hex
      rcases hxy.1.eq_and_eq_or_eq_and_eq (F.isLink_getElem hi) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [fanShift_lt_at_hinge hit, fanShift_lt_at_other hit, SignedGraph.sign_deleteEdges,
          fanReturnColor_def]
      · rw [fanShift_lt_at_other hit, fanShift_lt_at_hinge hit, SignedGraph.sign_deleteEdges,
          neg_signToInt_mul_fanReturnColor]
    · rw [fanShift_eq_of_not_exists hex, fanShift_eq_of_not_exists hex,
        SignedGraph.sign_deleteEdges]
      exact hγ₀.sign_compat (isLink_del_iff.mpr ⟨hxy.1, notMem_shift_ne_head ht hxy.2 hex⟩)

/-- Lemma `\label{le:fan-shift}` (2a): for every `t < F.edges.length`, shifting a zero-free
`k`-edge-coloring `γ₀` of `Σ - e₀` to `e_t` produces a zero-free `k`-edge-coloring `γ_t` of
`Σ - e_t`. -/
theorem isZeroFreeSignedEdgeColoring_fanShift [Sg.graph.Loopless] [Finite E(Sg.graph)] {k : ℕ}
    (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {t : ℕ} (ht : t < F.edges.length) :
    IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edges[t]}) k (fanShift Sg u γ₀ c F t) :=
  (isZeroFreeSignedEdgeColoring_def _ _ _).mpr
    ⟨hγ₀.even, F.isSignedEdgeColoring_fanShift hc hγ₀.coloring ht⟩

/-- Lemma `\label{le:fan-shift}` (2b): `C_{γ_t}(u) = C_{γ₀}(u)` for all `t < F.edges.length`. -/
theorem presentColors_fanShift_hinge [Finite E(Sg.graph)]
    {t : ℕ} (ht : t < F.edges.length) :
    presentColors (Sg.deleteEdges {F.edges[t]}).graph (fanShift Sg u γ₀ c F t) u =
      presentColors (Sg.deleteEdges {e₀}).graph γ₀ u := by
  have _ := finite_edgeSet_deleteEdges (Sg := Sg) {F.edges[t]}
  have _ := finite_edgeSet_deleteEdges (Sg := Sg) {e₀}
  ext z; rw [mem_presentColors_iff, mem_presentColors_iff]; constructor
  · rintro ⟨e, he, hcol⟩; rw [inc_del_iff] at he
    by_cases hex : ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e
    · obtain ⟨i, hi, hit, rfl⟩ := hex; have hi1 : i + 1 < F.edges.length := by omega
      refine ⟨F.edges[i + 1], inc_del_iff.mpr
        ⟨F.inc_u _ (List.getElem_mem hi1), F.ne_head_of_pos (Nat.succ_pos i) hi1⟩, ?_⟩
      rwa [F.chain i hi1,
        ← fanShift_lt_at_hinge (F := F) (Sg := Sg) (γ₀ := γ₀) (c := c) (hi := hi) hit]
    · exact ⟨e, inc_del_head_of_notMem ht he.1 he.2 hex,
        by rwa [fanShift_eq_of_not_exists hex] at hcol⟩
  · rintro ⟨e, he, hcol⟩; rw [inc_del_iff] at he
    by_cases hex : ∃ j, ∃ (_ : j < F.edges.length), 0 < j ∧ j ≤ t ∧ F.edges[j] = e
    · obtain ⟨j, hj, hjpos, hjt, rfl⟩ := hex; have hjm1 : j - 1 < F.edges.length := by omega
      refine ⟨F.edges[j - 1], inc_del_iff.mpr ⟨F.inc_u _ (List.getElem_mem hjm1),
        fun heq ↦ by have := F.getElem_inj hjm1 ht heq; omega⟩, ?_⟩
      have hc := F.chain (j - 1) (by omega : j - 1 + 1 < F.edges.length)
      simp only [show j - 1 + 1 = j by omega] at hc
      rw [fanShift_lt_at_hinge (by omega : j - 1 < t), ← hc]; exact hcol
    · have hnet : e ≠ F.edges[t] := fun heq ↦ (Nat.eq_zero_or_pos t).elim
        (fun h ↦ by subst h; exact he.2 (heq.trans F.getElem_zero))
        (fun h ↦ hex ⟨t, ht, h, le_rfl, heq.symm⟩)
      have hnot : ¬ ∃ i, ∃ (_ : i < F.edges.length), i < t ∧ F.edges[i] = e := by
        rintro ⟨i, hi, hit, rfl⟩
        exact (Nat.eq_zero_or_pos i).elim (fun h ↦ by subst h; exact he.2 F.getElem_zero)
          (fun h ↦ hex ⟨i, hi, h, hit.le, rfl⟩)
      exact ⟨e, inc_del_iff.mpr ⟨he.1, hnet⟩, by rw [fanShift_eq_of_not_exists hnot]; exact hcol⟩

/-- The missing colors at the hinge `u` are invariant under all fan shifts `γ_t`. -/
theorem missingColors_fanShift_hinge [Finite E(Sg.graph)]
    {k t : ℕ} (ht : t < F.edges.length) :
    missingColors (Sg.deleteEdges {F.edges[t]}).graph k (fanShift Sg u γ₀ c F t) u =
      missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u := by
  rw [missingColors_def, missingColors_def, F.presentColors_fanShift_hinge ht]

/-- Lemma `\label{le:fan-shift}` (2c): for every `t ≤ i < F.edges.length`, the color
`c_i = c(e_i)` remains missing at `v_i = F.otherVertex i` under `γ_t`. -/
theorem missingColors_fanShift_other [Sg.graph.Loopless] [Finite E(Sg.graph)] {k : ℕ}
    (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    {t i : ℕ} (hti : t ≤ i) (hi : i < F.edges.length) :
    c F.edges[i] ∈ missingColors (Sg.deleteEdges {F.edges[t]}).graph k
      (fanShift Sg u γ₀ c F t) (F.otherVertex i) := by
  have _ := finite_edgeSet_deleteEdges (Sg := Sg) {F.edges[t]}
  have _ := finite_edgeSet_graph_deleteEdges (G := Sg.graph) {e₀}
  have hlink := F.isLink_getElem hi
  have hmiss₀ := mem_missingColors_iff.mp (hc.mem_missingColors hlink)
  rw [mem_missingColors_iff]; refine ⟨hmiss₀.1, fun e he hcol ↦ ?_⟩; rw [inc_del_iff] at he
  by_cases hex : ∃ j, ∃ (_ : j < F.edges.length), j < t ∧ F.edges[j] = e
  · obtain ⟨j, hj, hjt, rfl⟩ := hex; have hne_u := F.otherVertex_ne i
    rw [fanShift_lt_of_ne hj hjt hne_u] at hcol
    exact hc.ne_of_ne (isLink_of_inc_other_ne hj he.1 hne_u) hlink
      (fun heq ↦ by have := F.getElem_inj hj hi heq; omega) hcol
  · rw [fanShift_eq_of_not_exists hex] at hcol
    exact hmiss₀.2 e (inc_del_head_of_notMem (lt_of_le_of_lt hti hi) he.1 he.2 hex) hcol

end LemmaFanShift

end SignedFan

end Papers.arxiv_2609_33108
