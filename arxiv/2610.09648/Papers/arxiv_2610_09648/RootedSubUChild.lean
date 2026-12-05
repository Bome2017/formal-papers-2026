module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedSimpleChildren
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Case 3 Outside-Component Child Graphs (`arXiv:2610.09648`)

Constructs the unified Case 3 child `ArmedRootedGraph` (`subUChild`) for an outside component `U`
of `J.graph - V(subA J)` under both Rule 1 (`rule2 = false`, arms of length `dist - 1`) and Rule 2
(`rule2 = true`, length-one arms), proves exact depth under Rule 1, depth upper bound under Rule 2,
smaller root eccentricity, and link characterizations for Section 3 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 226–237).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section SubUChildBuild
variable {α β : Type*}

/-- Fresh artificial index bound `N` exceeding all `Sum.inr k` in `V(J.graph)` and `E(J.graph)`. -/
noncomputable def subUFreshBound (J : ArmedRootedGraph α β) : ℕ :=
  J.exists_fresh_bound.choose

lemma lt_subUFreshBound_vert (J : ArmedRootedGraph α β) {k : ℕ}
    (hk : Sum.inr k ∈ V(J.graph)) : k < subUFreshBound J :=
  J.exists_fresh_bound.choose_spec.1 k hk

lemma lt_subUFreshBound_edge (J : ArmedRootedGraph α β) {k : ℕ}
    (hk : Sum.inr k ∈ E(J.graph)) : k < subUFreshBound J :=
  J.exists_fresh_bound.choose_spec.2 k hk

/-- Fresh child root `Sum.inr (subUFreshBound J)` for Case 3 child graphs. -/
noncomputable def subURoot (J : ArmedRootedGraph α β) : α ⊕ ℕ :=
  Sum.inr (subUFreshBound J)

/-- Arm length for a positive attachment `s`: `1` under Rule 2, `dist root s - 1` under Rule 1. -/
@[expose] noncomputable def subUArmLen (J : ArmedRootedGraph α β) (rule2 : Bool)
    (s : α ⊕ ℕ) : ℕ :=
  if rule2 then 1 else J.graph.dist J.root s - 1

@[simp] lemma subUArmLen_true (J : ArmedRootedGraph α β) (s : α ⊕ ℕ) :
    subUArmLen J true s = 1 := rfl

@[simp] lemma subUArmLen_false (J : ArmedRootedGraph α β) (s : α ⊕ ℕ) :
    subUArmLen J false s = J.graph.dist J.root s - 1 := rfl

lemma subUAtts_mem_subA {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ}
    (hs : s ∈ subUAtts J U) : s ∈ V(subA J) := (mem_subUAtts_iff.mp hs).1

lemma subUPosAtts_mem_att {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ}
    (hs : s ∈ subUPosAtts J U) : s ∈ subUAtts J U := (mem_subUPosAtts_iff.mp hs).1

lemma subUPosAtts_dist {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ}
    (hs : s ∈ subUPosAtts J U) : 2 ≤ J.graph.dist J.root s := (mem_subUPosAtts_iff.mp hs).2

lemma subUZeroAtts_mem_att {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ}
    (hs : s ∈ subUZeroAtts J U) : s ∈ subUAtts J U := (mem_subUZeroAtts_iff.mp hs).1

lemma subUZeroAtts_dist {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ}
    (hs : s ∈ subUZeroAtts J U) : J.graph.dist J.root s = 1 := (mem_subUZeroAtts_iff.mp hs).2

lemma one_le_subUArmLen (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) :
    1 ≤ subUArmLen J rule2 s := by
  cases rule2
  · rw [subUArmLen_false]; exact Nat.le_sub_of_add_le (subUPosAtts_dist hs)
  · simp

/-- Retained edges of a Case 3 component `U`: edges of `J.graph` with at least one endpoint in
`V(U)`. -/
def subURetainedEdges (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Set (β ⊕ ℕ) :=
  {e ∈ E(J.graph) | ∃ x ∈ V(U), ∃ y, J.graph.IsLink e x y}

lemma mem_subURetainedEdges_iff {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {e : β ⊕ ℕ} :
    e ∈ subURetainedEdges J U ↔ e ∈ E(J.graph) ∧ ∃ x ∈ V(U), ∃ y, J.graph.IsLink e x y := Iff.rfl

lemma subURetainedEdges_subset_edgeSet (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    subURetainedEdges J U ⊆ E(J.graph) := fun _ h ↦ h.1

lemma subURetainedEdges_notMem_subA (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) {e : β ⊕ ℕ}
    (he : e ∈ subURetainedEdges J U) : e ∉ E(subA J) := fun heA ↦ by
  obtain ⟨_, x, hxU, y, hl⟩ := he
  exact notMem_subA_of_mem_subU hU hxU
    (subA_mem_of_isLink_subA J (((subA_le J).isLink_iff heA).mpr hl)).1

lemma subURetainedEdges_disjoint_of_ne (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U₁ U₂ : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hU₁ : U₁.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hU₂ : U₂.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hne : U₁ ≠ U₂) : Disjoint (subURetainedEdges J U₁) (subURetainedEdges J U₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  obtain ⟨_, x₁, hx₁, y₁, hl₁⟩ := he₁
  obtain ⟨_, x₂, hx₂, y₂, hl₂⟩ := he₂
  rcases hl₁.eq_and_eq_or_eq_and_eq hl₂ with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact hne (hU₁.eq_of_mem_of_mem hU₂ hx₁ hx₂)
  · rcases (subU_edges_ordEdges J hconn htwo hU₁ hl₁ hx₁).2 with hyU | hyA
    · exact hne (hU₁.eq_of_mem_of_mem hU₂ hyU hx₂)
    · exact notMem_subA_of_mem_subU hU₂ hx₂ (subUAtts_mem_subA hyA)

/-- Map an original vertex of `J` into `subUChild`: zero attachments map to `subURoot J`,
all others stay unchanged. -/
noncomputable def mapSubUVert (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
    (u : α ⊕ ℕ) : α ⊕ ℕ := by
  classical exact if u ∈ subUZeroAtts J U then subURoot J else u

lemma mapSubUVert_of_mem_zero (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {u : α ⊕ ℕ} (hu : u ∈ subUZeroAtts J U) : mapSubUVert J U u = subURoot J := by
  classical simp [mapSubUVert, hu]

lemma mapSubUVert_of_notMem_zero (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {u : α ⊕ ℕ} (hu : u ∉ subUZeroAtts J U) : mapSubUVert J U u = u := by
  classical simp [mapSubUVert, hu]

lemma mapSubUVert_of_mem_U (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : α ⊕ ℕ} (hu : u ∈ V(U)) : mapSubUVert J U u = u :=
  mapSubUVert_of_notMem_zero J fun hz ↦
    notMem_subA_of_mem_subU hU hu (subUAtts_mem_subA (subUZeroAtts_mem_att hz))

lemma mapSubUVert_of_mem_pos (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) : mapSubUVert J U s = s :=
  mapSubUVert_of_notMem_zero J fun hz ↦ by
    have := subUZeroAtts_dist hz; have := subUPosAtts_dist hs; omega

private noncomputable def subUVertCode (J : ArmedRootedGraph α β) (s : α ⊕ ℕ) : ℕ := by
  classical
  exact if hs : s ∈ V(J.graph) then (@Finite.equivFin _ J.finite_verts ⟨s, hs⟩).1 else 0

private lemma subUVertCode_lt (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ V(J.graph)) :
    subUVertCode J s < Nat.card V(J.graph) := by
  classical
  simp only [subUVertCode, hs, ↓reduceDIte]
  exact (@Finite.equivFin _ J.finite_verts ⟨s, hs⟩).isLt

private lemma subUVertCode_inj (J : ArmedRootedGraph α β) {s₁ s₂ : α ⊕ ℕ}
    (hs₁ : s₁ ∈ V(J.graph)) (hs₂ : s₂ ∈ V(J.graph))
    (heq : subUVertCode J s₁ = subUVertCode J s₂) : s₁ = s₂ := by
  classical
  simp only [subUVertCode, hs₁, hs₂, ↓reduceDIte] at heq
  exact congrArg Subtype.val ((@Finite.equivFin _ J.finite_verts).injective (Fin.ext heq))

private noncomputable def subUArmEdgeCode (J : ArmedRootedGraph α β) (s : α ⊕ ℕ) (b : Bool)
    (i : ℕ) : ℕ :=
  subUFreshBound J + 1 + Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i)

private noncomputable def subUArmVertCode (J : ArmedRootedGraph α β) (s : α ⊕ ℕ) (b : Bool)
    (i : ℕ) : ℕ :=
  subUArmEdgeCode J s b i + 1

private lemma subUArmEdgeCode_inj (J : ArmedRootedGraph α β) {s₁ s₂ : α ⊕ ℕ}
    (hs₁ : s₁ ∈ V(J.graph)) (hs₂ : s₂ ∈ V(J.graph)) {b₁ b₂ : Bool} {i₁ i₂ : ℕ}
    (h : subUArmEdgeCode J s₁ b₁ i₁ = subUArmEdgeCode J s₂ b₂ i₂) :
    s₁ = s₂ ∧ b₁ = b₂ ∧ i₁ = i₂ := by
  simp only [subUArmEdgeCode, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at h
  exact ⟨subUVertCode_inj J hs₁ hs₂ h.1, by cases b₁ <;> cases b₂ <;> simp_all, h.2.2⟩

private lemma subUArmVertCode_inj (J : ArmedRootedGraph α β) {s₁ s₂ : α ⊕ ℕ}
    (hs₁ : s₁ ∈ V(J.graph)) (hs₂ : s₂ ∈ V(J.graph)) {b₁ b₂ : Bool} {i₁ i₂ : ℕ}
    (h : subUArmVertCode J s₁ b₁ i₁ = subUArmVertCode J s₂ b₂ i₂) :
    s₁ = s₂ ∧ b₁ = b₂ ∧ i₁ = i₂ :=
  subUArmEdgeCode_inj J hs₁ hs₂ (Nat.succ.inj h)

private noncomputable def subUArmNode (J : ArmedRootedGraph α β) (rule2 : Bool)
    (s : α ⊕ ℕ) (b : Bool) (i : ℕ) : α ⊕ ℕ :=
  if i = 0 then subURoot J
  else if i < subUArmLen J rule2 s then Sum.inr (subUArmVertCode J s b i)
  else s

private lemma subUArmNode_eq_cases (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (rule2 : Bool)
    {s₁ s₂ : α ⊕ ℕ} (hs₁ : s₁ ∈ subUPosAtts J U) (hs₂ : s₂ ∈ subUPosAtts J U)
    (h1inl : ∃ a₁, s₁ = Sum.inl a₁) (h2inl : ∃ a₂, s₂ = Sum.inl a₂)
    {b₁ b₂ : Bool} {i j : ℕ}
    (h : subUArmNode J rule2 s₁ b₁ i = subUArmNode J rule2 s₂ b₂ j) :
    (i = 0 ∧ j = 0) ∨
      (i ≠ 0 ∧ i < subUArmLen J rule2 s₁ ∧ j ≠ 0 ∧ j < subUArmLen J rule2 s₂ ∧
        s₁ = s₂ ∧ b₁ = b₂ ∧ i = j) ∨
      (i ≠ 0 ∧ ¬ i < subUArmLen J rule2 s₁ ∧ j ≠ 0 ∧ ¬ j < subUArmLen J rule2 s₂ ∧ s₁ = s₂) := by
  obtain ⟨a₁, rfl⟩ := h1inl; obtain ⟨a₂, rfl⟩ := h2inl
  have hs₁V : Sum.inl a₁ ∈ V(J.graph) :=
    (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs₁))
  have hs₂V : Sum.inl a₂ ∈ V(J.graph) :=
    (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs₂))
  simp only [subUArmNode, subURoot] at h
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] at h
  · exact Or.inl ⟨hi, hj⟩
  · by_cases hjl : j < subUArmLen J rule2 (Sum.inl a₂) <;> simp only [hjl, ↓reduceIte] at h
    · simp only [Sum.inr.injEq, subUArmVertCode, subUArmEdgeCode] at h; omega
    · cases h
  · by_cases hil : i < subUArmLen J rule2 (Sum.inl a₁) <;> simp only [hil, ↓reduceIte] at h
    · simp only [Sum.inr.injEq, subUArmVertCode, subUArmEdgeCode] at h; omega
    · cases h
  · by_cases hil : i < subUArmLen J rule2 (Sum.inl a₁) <;>
        by_cases hjl : j < subUArmLen J rule2 (Sum.inl a₂) <;>
        simp only [hil, hjl, ↓reduceIte] at h
    · exact Or.inr (Or.inl ⟨hi, hil, hj, hjl,
        subUArmVertCode_inj J hs₁V hs₂V (Sum.inr.inj h)⟩)
    · cases h
    · cases h
    · exact Or.inr (Or.inr ⟨hi, hil, hj, hjl, h⟩)

private noncomputable def subUVerts (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
    (rule2 : Bool) : Set (α ⊕ ℕ) :=
  {subURoot J} ∪ V(U) ∪ subUPosAtts J U ∪
    {u | ∃ s ∈ subUPosAtts J U, ∃ (b : Bool) (i : ℕ),
      0 < i ∧ i < subUArmLen J rule2 s ∧ u = Sum.inr (subUArmVertCode J s b i)}

private noncomputable def subUEdges (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
    (rule2 : Bool) : Set (β ⊕ ℕ) :=
  subURetainedEdges J U ∪
    {e | ∃ s ∈ subUPosAtts J U, ∃ (b : Bool) (i : ℕ),
      i < subUArmLen J rule2 s ∧ e = Sum.inr (subUArmEdgeCode J s b i)}

private lemma mem_subUEdges_inr_iff {J : ArmedRootedGraph α β}
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {rule2 : Bool} {m : ℕ} :
    Sum.inr m ∈ subUEdges J U rule2 ↔
      ∃ s ∈ subUPosAtts J U, ∃ (b : Bool) (i : ℕ),
        i < subUArmLen J rule2 s ∧ m = subUArmEdgeCode J s b i := by
  constructor
  · rintro (hret | ⟨s, hs, b, i, hi, he⟩)
    · obtain ⟨e₀, he₀⟩ := J.ordEdges_eq_inl
        (subU_edges_ordEdges J hconn htwo hU hret.2.choose_spec.2.choose_spec
          hret.2.choose_spec.1).1
      cases he₀
    · exact ⟨s, hs, b, i, hi, Sum.inr.inj he⟩
  · rintro ⟨s, hs, b, i, hi, rfl⟩; exact Or.inr ⟨s, hs, b, i, hi, rfl⟩

private noncomputable def subUEnds (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
    (rule2 : Bool) : (β ⊕ ℕ) → Sym2 (α ⊕ ℕ)
  | Sum.inl e₀ => by
    classical exact if h : ∃ x y, J.graph.IsLink (Sum.inl e₀) x y then
      s(mapSubUVert J U h.choose, mapSubUVert J U h.choose_spec.choose)
    else s(subURoot J, subURoot J)
  | Sum.inr m =>
    let m' := m - (subUFreshBound J + 1)
    if h : m'.unpair.1 < Nat.card V(J.graph) then
      let s := ((@Finite.equivFin _ J.finite_verts).symm ⟨m'.unpair.1, h⟩).1
      let b := m'.unpair.2.unpair.1 == 1
      let i := m'.unpair.2.unpair.2
      s(subUArmNode J rule2 s b i, subUArmNode J rule2 s b (i + 1))
    else s(subURoot J, subURoot J)

private lemma subUEnds_inl_of_isLink (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {rule2 : Bool} {e₀ : β} {x y : α ⊕ ℕ} (hl : J.graph.IsLink (Sum.inl e₀) x y) :
    subUEnds J U rule2 (Sum.inl e₀) = s(mapSubUVert J U x, mapSubUVert J U y) := by
  classical
  have hex : ∃ a b, J.graph.IsLink (Sum.inl e₀) a b := ⟨x, y, hl⟩
  simp only [subUEnds, hex, ↓reduceDIte]
  rcases hl.eq_and_eq_or_eq_and_eq hex.choose_spec.choose_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

private lemma subUEnds_armEdgeCode (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ V(J.graph)) (b : Bool) (i : ℕ) :
    subUEnds J U rule2 (Sum.inr (subUArmEdgeCode J s b i)) =
      s(subUArmNode J rule2 s b i, subUArmNode J rule2 s b (i + 1)) := by
  classical
  have hsV : (subUFreshBound J + 1 +
      Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i)) -
      (subUFreshBound J + 1) =
      Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i) := Nat.add_sub_cancel_left ..
  have hs_lt := subUVertCode_lt J hs
  have h1 : (Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i)).unpair =
      (subUVertCode J s, Nat.pair (bif b then 1 else 0) i) := Nat.unpair_pair ..
  have h2 : (Nat.pair (bif b then 1 else 0) i).unpair = (bif b then 1 else 0, i) :=
    Nat.unpair_pair ..
  have hb : ((bif b then 1 else 0) == 1) = b := by cases b <;> rfl
  have hs_eq : ((@Finite.equivFin _ J.finite_verts).symm ⟨subUVertCode J s, hs_lt⟩).1 = s := by
    simp only [subUVertCode, hs, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  simp only [subUEnds, subUArmEdgeCode, hsV, h1, h2, hb, hs_lt, ↓reduceDIte, hs_eq]

private lemma subUEnds_mem_subUVerts (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    ∀ e ∈ subUEdges J U rule2, ∀ u ∈ subUEnds J U rule2 e, u ∈ subUVerts J U rule2 := by
  intro e he u hu
  rcases he with ⟨_, x, hxU, y, hl⟩ | ⟨s, hs, b, i, hi, rfl⟩
  · obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU hl hxU).1
    rw [subUEnds_inl_of_isLink J hl, mapSubUVert_of_mem_U J hU hxU] at hu
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact Or.inl (Or.inl (Or.inr hxU))
    · rcases (subU_edges_ordEdges J hconn htwo hU hl hxU).2 with hyU | hyA
      · rw [mapSubUVert_of_mem_U J hU hyU]; exact Or.inl (Or.inl (Or.inr hyU))
      · by_cases hy0 : y ∈ subUZeroAtts J U
        · rw [mapSubUVert_of_mem_zero J hy0]; exact Or.inl (Or.inl (Or.inl rfl))
        · have hy_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hyA)
          have hyd := (J.connected.reachable J.root_mem (J.ordVerts_subset hy_ord)).pos_dist_of_ne
            (Ne.symm ((mem_ordVerts_iff J).mp hy_ord).2.1)
          have hne1 : J.graph.dist J.root y ≠ 1 := fun h1 ↦ hy0 (mem_subUZeroAtts_iff.mpr ⟨hyA, h1⟩)
          have hyP : y ∈ subUPosAtts J U := mem_subUPosAtts_iff.mpr ⟨hyA, by omega⟩
          rw [mapSubUVert_of_mem_pos J hyP]; exact Or.inl (Or.inr hyP)
  · rw [subUEnds_armEdgeCode J U rule2
        ((subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs)))] at hu
    have hchk : ∀ j ≤ subUArmLen J rule2 s,
        subUArmNode J rule2 s b j ∈ subUVerts J U rule2 := fun j _ ↦ by
      simp only [subUArmNode]; split_ifs with hj0 hjl
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr ⟨s, hs, b, j, Nat.pos_of_ne_zero hj0, hjl, rfl⟩
      · exact Or.inl (Or.inr hs)
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> [exact hchk i hi.le; exact hchk (i + 1) hi]

private noncomputable def subURawGraph (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) : Graph (α ⊕ ℕ) (β ⊕ ℕ) :=
  mkGraphOfEnds (subUVerts J U rule2) (subUEdges J U rule2) (subUEnds J U rule2)
    (subUEnds_mem_subUVerts J hconn htwo hU rule2)

private noncomputable def buildSubUArmPrefix (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) (b : Bool) :
    ∀ i, i ≤ subUArmLen J rule2 s →
      {w : (subURawGraph J hconn htwo hU rule2).Walk (subURoot J)
          (subUArmNode J rule2 s b i) //
        w.edges = (List.range i).map (fun j ↦ Sum.inr (subUArmEdgeCode J s b j)) ∧
        w.support = (List.range (i + 1)).map (subUArmNode J rule2 s b) ∧
        w.length = i}
  | 0, _ =>
    ⟨Graph.Walk.nil.copy rfl (by simp [subUArmNode]), by simp, by simp [subUArmNode], by simp⟩
  | i + 1, hi =>
    have hsV : s ∈ V(J.graph) :=
      (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))
    have hlink : (subURawGraph J hconn htwo hU rule2).IsLink
        (Sum.inr (subUArmEdgeCode J s b i))
        (subUArmNode J rule2 s b i) (subUArmNode J rule2 s b (i + 1)) := by
      rw [subURawGraph, mkGraphOfEnds_isLink, subUEnds_armEdgeCode J U rule2 hsV b i]
      exact ⟨Or.inr ⟨s, hs, b, i, hi, rfl⟩, rfl⟩
    let prev := buildSubUArmPrefix J hconn htwo hU rule2 hs b i (Nat.le_of_lt hi)
    ⟨prev.1.append hlink.toWalk, by simp [prev.2.1, List.range_succ], by
      simp [Graph.Walk.support_append, prev.2.2.1, List.range_succ], by simp [prev.2.2.2]⟩

private noncomputable def buildSubUArmWalk (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) (b : Bool) :
    (subURawGraph J hconn htwo hU rule2).Walk (subURoot J) s :=
  (buildSubUArmPrefix J hconn htwo hU rule2 hs b (subUArmLen J rule2 s) le_rfl).1.copy rfl
    (by have hw := one_le_subUArmLen J rule2 hs
        simp [subUArmNode, show subUArmLen J rule2 s ≠ 0 by omega])

private lemma buildSubUArmWalk_spec (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) (b : Bool) :
    (buildSubUArmWalk J hconn htwo hU rule2 hs b).edges =
      (List.range (subUArmLen J rule2 s)).map (fun i ↦ Sum.inr (subUArmEdgeCode J s b i)) ∧
    (buildSubUArmWalk J hconn htwo hU rule2 hs b).support =
      (List.range (subUArmLen J rule2 s + 1)).map (subUArmNode J rule2 s b) ∧
    (buildSubUArmWalk J hconn htwo hU rule2 hs b).length = subUArmLen J rule2 s ∧
    (buildSubUArmWalk J hconn htwo hU rule2 hs b).IsPath := by
  have hp := (buildSubUArmPrefix J hconn htwo hU rule2 hs b (subUArmLen J rule2 s) le_rfl).2
  have hsp : (buildSubUArmWalk J hconn htwo hU rule2 hs b).support =
      (List.range (subUArmLen J rule2 s + 1)).map (subUArmNode J rule2 s b) := by
    simpa [buildSubUArmWalk] using hp.2.1
  have hinl := J.ordVerts_eq_inl
    (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
  refine ⟨by simpa [buildSubUArmWalk] using hp.1, hsp, by simpa [buildSubUArmWalk] using hp.2.2, ?_⟩
  rw [Graph.Walk.isPath_def, hsp, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij; rw [List.mem_range] at hi hj
  rcases subUArmNode_eq_cases J rule2 hs hs hinl hinl hij with
    ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, hi', _, hj', _⟩
  · rfl
  · exact h
  · omega

private noncomputable def subULevel (J : ArmedRootedGraph α β) : α ⊕ ℕ → ℕ
  | Sum.inl x => J.graph.dist J.root (Sum.inl x) - 1
  | Sum.inr k =>
    if k = subUFreshBound J then 0
    else (k - 1 - (subUFreshBound J + 1)).unpair.2.unpair.2

private lemma subULevel_subURoot (J : ArmedRootedGraph α β) :
    subULevel J (subURoot J) = 0 := by simp [subULevel, subURoot]

private lemma subULevel_armNode (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) (b : Bool) {i : ℕ}
    (hi : i ≤ subUArmLen J false s) :
    subULevel J (subUArmNode J false s b i) = i := by
  obtain ⟨s₀, hs₀⟩ := J.ordVerts_eq_inl
    (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
  simp only [subUArmNode]; split_ifs with hi0 hil
  · subst hi0; exact subULevel_subURoot J
  · rw [subULevel, subUArmVertCode, subUArmEdgeCode]
    have hne : subUFreshBound J + 1 +
        Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i) + 1 ≠
        subUFreshBound J := by omega
    simp only [hne, ↓reduceIte]
    rw [show subUFreshBound J + 1 +
          Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i) + 1 - 1 -
          (subUFreshBound J + 1) =
        Nat.pair (subUVertCode J s) (Nat.pair (bif b then 1 else 0) i) by omega,
      Nat.unpair_pair, Nat.unpair_pair]
  · rw [hs₀, subULevel]; simp only [subUArmLen_false] at hi hil; rw [← hs₀]; omega

private lemma subULevel_walk_le (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u v : α ⊕ ℕ} (w : (subURawGraph J hconn htwo hU false).Walk u v) :
    subULevel J v ≤ subULevel J u + w.length := by
  have hlink_le : ∀ {a b : α ⊕ ℕ} {e : β ⊕ ℕ},
      (subURawGraph J hconn htwo hU false).IsLink e a b → subULevel J b ≤ subULevel J a + 1 := by
    intro a b e ⟨he, hab⟩
    rcases he with ⟨_, x, hxU, y, hl⟩ | ⟨s, hs, b₀, i, hi, rfl⟩
    · obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU hl hxU).1
      rw [subUEnds_inl_of_isLink J hl, mapSubUVert_of_mem_U J hU hxU] at hab
      obtain ⟨x₀, rfl⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hxU))
      have hy_ord := mem_subU_subset_ordVerts J hconn htwo hU
        (subU_edges_ordEdges J hconn htwo hU hl hxU).2
      obtain ⟨y₀, hy₀⟩ := J.ordVerts_eq_inl hy_ord
      have htri1 : J.graph.dist J.root y ≤ J.graph.dist J.root (Sum.inl x₀) + 1 :=
        ((J.connected.reachable J.root_mem hl.left_mem).dist_triangle_left _).trans
          (Nat.add_le_add_left
            ((Graph.Walk.dist_le hl.toWalk hl.left_mem).trans_eq hl.length_toWalk) _)
      have htri2 : J.graph.dist J.root (Sum.inl x₀) ≤ J.graph.dist J.root y + 1 :=
        ((J.connected.reachable J.root_mem hl.right_mem).dist_triangle_left _).trans
          (Nat.add_le_add_left
            ((Graph.Walk.dist_le hl.symm.toWalk hl.right_mem).trans_eq hl.symm.length_toWalk) _)
      have hxy_diff : subULevel J (mapSubUVert J U y) ≤ subULevel J (Sum.inl x₀) + 1 ∧
          subULevel J (Sum.inl x₀) ≤ subULevel J (mapSubUVert J U y) + 1 := by
        by_cases hy0 : y ∈ subUZeroAtts J U
        · rw [mapSubUVert_of_mem_zero J hy0, subULevel_subURoot, subULevel]
          have := subUZeroAtts_dist hy0; omega
        · rw [mapSubUVert_of_notMem_zero J hy0, hy₀, subULevel, subULevel, ← hy₀]
          have hy_pos : 1 ≤ J.graph.dist J.root y :=
            (J.connected.reachable J.root_mem (J.ordVerts_subset hy_ord)).pos_dist_of_ne
              (Ne.symm ((mem_ordVerts_iff J).mp hy_ord).2.1)
          have hx_pos : 1 ≤ J.graph.dist J.root (Sum.inl x₀) :=
            (J.connected.reachable J.root_mem hl.left_mem).pos_dist_of_ne
              (Ne.symm ((mem_ordVerts_iff J).mp
                (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hxU))).2.1)
          omega
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hxy_diff.1; exact hxy_diff.2]
    · rw [subUEnds_armEdgeCode J U false
          ((subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs)))] at hab
      have hl1 := subULevel_armNode J hconn htwo hU hs b₀ hi.le
      have hl2 := subULevel_armNode J hconn htwo hU hs b₀ hi
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hl1, hl2] <;> omega
  induction w with
  | nil => simp
  | cons _ he w' ih => have := hlink_le he; simp; omega

private lemma first_exit_of_walk_to_subA (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u z : α ⊕ ℕ} (P : J.graph.Walk u z) (huU : u ∈ V(U)) (hzA : z ∈ V(subA J)) :
    ∃ s ∈ subUAtts J U, ∃ (p₁ : J.graph.Walk u s) (p₂ : J.graph.Walk s z),
      p₁.length + p₂.length = P.length ∧
      (∀ w ∈ p₁.support, w ∈ V(U) ∨ w = s) ∧
      (∀ e ∈ p₁.edges, e ∈ subURetainedEdges J U) := by
  induction P with
  | nil => exact (notMem_subA_of_mem_subU hU huU hzA).elim
  | @cons u v z e hl q ih =>
    have he_ret : e ∈ subURetainedEdges J U := ⟨hl.edge_mem, u, huU, v, hl⟩
    rcases (subU_edges_ordEdges J hconn htwo hU hl huU).2 with hvU | hvA
    · obtain ⟨s, hs, p₁, p₂, hlen, hsup, hed⟩ := ih hvU hzA
      refine ⟨s, hs, .cons e hl p₁, p₂,
        by rw [Graph.Walk.length_cons, Graph.Walk.length_cons]; omega,
        fun w hw ↦ ?_, fun f hf ↦ ?_⟩
      · rw [Graph.Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (fun h ↦ Or.inl (h ▸ huU)) (hsup w)
      · rw [Graph.Walk.edges_cons, List.mem_cons] at hf
        exact hf.elim (· ▸ he_ret) (hed f)
    · exact ⟨v, hvA, hl.toWalk, q, by simp [Nat.add_comm], fun w hw ↦ by
        rw [Graph.IsLink.support_toWalk, List.mem_cons, List.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [huU], fun f hf ↦ by
        rw [Graph.IsLink.edges_toWalk, List.mem_singleton] at hf; exact hf ▸ he_ret⟩

private lemma transfer_real_walk_to_subURaw (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {a b : α ⊕ ℕ} (p : J.graph.Walk a b)
    (hed : ∀ e ∈ p.edges, e ∈ subURetainedEdges J U) :
    ∃ q : (subURawGraph J hconn htwo hU rule2).Walk (mapSubUVert J U a) (mapSubUVert J U b),
      q.length = p.length ∧
      q.support = p.support.map (mapSubUVert J U) ∧
      q.edges = p.edges := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp, by simp⟩
  | @cons a c b e hl p' ih =>
    have he_ret : e ∈ subURetainedEdges J U := hed e (by simp)
    obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU
      he_ret.2.choose_spec.2.choose_spec he_ret.2.choose_spec.1).1
    have hlink : (subURawGraph J hconn htwo hU rule2).IsLink (Sum.inl e₀)
        (mapSubUVert J U a) (mapSubUVert J U c) :=
      ⟨Or.inl he_ret, (subUEnds_inl_of_isLink J hl).symm⟩
    obtain ⟨q', hql, hqs, hqe⟩ := ih fun f hf ↦ hed f (by simp [hf])
    exact ⟨.cons (Sum.inl e₀) hlink q', by simp [hql], by simp [hqs], by simp [hqe]⟩

private lemma exists_walk_from_subURoot (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    ∀ u ∈ V(subURawGraph J hconn htwo hU rule2),
      ∃ w : (subURawGraph J hconn htwo hU rule2).Walk (subURoot J) u,
        (u ∈ V(U) ∪ subUPosAtts J U →
          w.length ≤ J.graph.dist J.root u - 1 ∧
          (rule2 = false → w.length = J.graph.dist J.root u - 1)) ∧
        (∀ s ∈ subUPosAtts J U, ∀ b i, 0 < i → i < subUArmLen J rule2 s →
          u = Sum.inr (subUArmVertCode J s b i) → w.length = i) := by
  intro u hu; rcases hu with ((rfl | huU) | huP) | ⟨s, hs, b, i, hi0, hil, rfl⟩
  · refine ⟨.nil, fun h ↦ ?_, fun s hs b i hi0 hil heq ↦ ?_⟩
    · exfalso; rcases h with huU | huP
      · obtain ⟨x, hx⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU))
        cases hx
      · obtain ⟨x, hx⟩ := J.ordVerts_eq_inl
          (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att huP)))
        cases hx
    · simp only [subURoot, Sum.inr.injEq, subUArmVertCode, subUArmEdgeCode] at heq; omega
  · have huV : u ∈ V(J.graph) := J.ordVerts_subset
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU))
    obtain ⟨s, hsA, p₁, p₂, hlen, hsup, hed⟩ := first_exit_of_walk_to_subA J hconn htwo hU
      (rootedTreeWalk J u huV).reverse huU (subA_root_mem J)
    have htw_len : (rootedTreeWalk J u huV).reverse.length = J.graph.dist J.root u := by
      rw [Graph.Walk.length_reverse, rootedTreeWalk_length J huV]
    have hsV : s ∈ V(J.graph) := (subA_le J).vertexSet_mono (subUAtts_mem_subA hsA)
    have hp2_ge : J.graph.dist J.root s ≤ p₂.length := by
      rw [J.graph.dist_comm]; exact Graph.Walk.dist_le p₂ hsV
    have htri : J.graph.dist J.root u ≤ J.graph.dist J.root s + p₁.length :=
      ((J.connected.reachable J.root_mem hsV).dist_triangle_left _).trans (Nat.add_le_add_left
          (by rw [J.graph.dist_comm]; exact Graph.Walk.dist_le p₁ huV) _)
    have hp1_len : p₁.length = J.graph.dist J.root u - J.graph.dist J.root s := by omega
    obtain ⟨q, hql, -, -⟩ := transfer_real_walk_to_subURaw J hconn htwo hU rule2 p₁.reverse
      fun e he ↦ hed e (by rwa [Graph.Walk.edges_reverse, List.mem_reverse] at he)
    by_cases hs0 : s ∈ subUZeroAtts J U
    · let q' := q.copy (mapSubUVert_of_mem_zero J hs0) (mapSubUVert_of_mem_U J hU huU)
      refine ⟨q', fun _ ↦ ?_, fun _ _ _ _ _ _ heq ↦ ?_⟩
      · have hd1 := subUZeroAtts_dist hs0
        have hq'l : q'.length = p₁.length := by
          rw [Graph.Walk.length_copy, hql, Graph.Walk.length_reverse]
        exact ⟨by omega, fun _ ↦ by omega⟩
      · obtain ⟨_, hx⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU))
        rw [hx] at heq; cases heq
    · have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
      have hs_pos : 2 ≤ J.graph.dist J.root s := by
        have h1 := (J.connected.reachable J.root_mem hsV).pos_dist_of_ne
          (Ne.symm ((mem_ordVerts_iff J).mp hs_ord).2.1)
        have hne1 : J.graph.dist J.root s ≠ 1 := fun h ↦ hs0 (mem_subUZeroAtts_iff.mpr ⟨hsA, h⟩)
        omega
      have hsP : s ∈ subUPosAtts J U := mem_subUPosAtts_iff.mpr ⟨hsA, hs_pos⟩
      let q' := q.copy (mapSubUVert_of_mem_pos J hsP) (mapSubUVert_of_mem_U J hU huU)
      let arm := buildSubUArmWalk J hconn htwo hU rule2 hsP false
      have harm_len := (buildSubUArmWalk_spec J hconn htwo hU rule2 hsP false).2.2.1
      refine ⟨arm.append q', fun _ ↦ ?_, fun _ _ _ _ _ _ heq ↦ ?_⟩
      · rw [Graph.Walk.length_append, harm_len, Graph.Walk.length_copy, hql,
          Graph.Walk.length_reverse, hp1_len]
        cases rule2 <;> simp only [subUArmLen_true, subUArmLen_false]
        · exact ⟨by omega, fun _ ↦ by omega⟩
        · exact ⟨by omega, fun h ↦ Bool.noConfusion h⟩
      · obtain ⟨_, hx⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU))
        rw [hx] at heq; cases heq
  · refine ⟨buildSubUArmWalk J hconn htwo hU rule2 huP false, fun _ ↦ ?_, fun _ _ _ _ _ _ heq ↦ ?_⟩
    · rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 huP false).2.2.1]
      cases hrule : rule2 <;> simp only [subUArmLen_true, subUArmLen_false]
      · exact ⟨by omega, fun _ ↦ by omega⟩
      · exact ⟨by have := subUPosAtts_dist huP; omega, fun h ↦ Bool.noConfusion h⟩
    · obtain ⟨_, hx⟩ := J.ordVerts_eq_inl
        (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att huP)))
      rw [hx] at heq; cases heq
  · have hn : subUArmNode J rule2 s b i = Sum.inr (subUArmVertCode J s b i) := by
      simp [subUArmNode, Nat.ne_of_gt hi0, hil]
    have hP := buildSubUArmPrefix J hconn htwo hU rule2 hs b i hil.le
    refine ⟨hP.1.copy rfl hn, fun h ↦ ?_, fun s' hs' b' i' _ _ heq ↦ ?_⟩
    · exfalso; rcases h with hU' | hP'
      · obtain ⟨_, hx⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hU'))
        cases hx
      · obtain ⟨_, hx⟩ := J.ordVerts_eq_inl
          (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hP')))
        cases hx
    · have hsV := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))
      have hs'V := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs'))
      obtain ⟨_, _, hi_eq⟩ := subUArmVertCode_inj J hsV hs'V (Sum.inr.inj heq)
      rw [Graph.Walk.length_copy, hP.2.2.2, hi_eq]

private lemma subURawGraph_connected_and_dist (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    (subURawGraph J hconn htwo hU rule2).Connected ∧
    (∀ u ∈ V(U) ∪ subUPosAtts J U,
      (subURawGraph J hconn htwo hU rule2).dist (subURoot J) u ≤ J.graph.dist J.root u - 1 ∧
      (rule2 = false →
        (subURawGraph J hconn htwo hU rule2).dist (subURoot J) u = J.graph.dist J.root u - 1)) ∧
    (rule2 = true → ∀ s ∈ subUPosAtts J U,
      (subURawGraph J hconn htwo hU rule2).dist (subURoot J) s = 1) := by
  have hcon : (subURawGraph J hconn htwo hU rule2).Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨subURoot J, Or.inl (Or.inl (Or.inl rfl))⟩, fun u v hu hv ↦ ?_⟩
    obtain ⟨wu, _⟩ := exists_walk_from_subURoot J hconn htwo hU rule2 u hu
    obtain ⟨wv, _⟩ := exists_walk_from_subURoot J hconn htwo hU rule2 v hv
    exact (Graph.reachable_def.mpr ⟨Or.inl (Or.inl (Or.inl rfl)), ⟨wu⟩⟩).symm.trans
      (Graph.reachable_def.mpr ⟨Or.inl (Or.inl (Or.inl rfl)), ⟨wv⟩⟩)
  refine ⟨hcon, fun u hu ↦ ?_, fun hr2 s hs ↦ ?_⟩
  · obtain ⟨w, hw, _⟩ := exists_walk_from_subURoot J hconn htwo hU rule2 u
      (hu.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) (fun h ↦ Or.inl (Or.inr h)))
    have hle := (Graph.Walk.dist_le w
      (Or.inl (Or.inl (Or.inl rfl)))).trans (hw hu).1
    refine ⟨hle, fun hr1 ↦ ?_⟩
    subst hr1
    obtain ⟨p₀, _, hp₀⟩ := (hcon.reachable (Or.inl (Or.inl (Or.inl rfl)))
      (hu.elim (fun h ↦ Or.inl (Or.inl (Or.inr h)))
        (fun h ↦ Or.inl (Or.inr h)))).exists_path_of_dist
    have hge := subULevel_walk_le J hconn htwo hU p₀
    rw [subULevel_subURoot, zero_add, hp₀] at hge
    have hu_lvl : subULevel J u = J.graph.dist J.root u - 1 := by
      have hu_ord : u ∈ J.ordVerts := mem_subU_subset_ordVerts J hconn htwo hU
        (hu.elim Or.inl fun h ↦ Or.inr (subUPosAtts_mem_att h))
      obtain ⟨x, rfl⟩ := J.ordVerts_eq_inl hu_ord; rfl
    rw [hu_lvl] at hge
    exact le_antisymm ((Graph.Walk.dist_le w
      (Or.inl (Or.inl (Or.inl rfl)))).trans_eq ((hw hu).2 rfl)) hge
  · subst hr2
    have hle := (Graph.Walk.dist_le
      (buildSubUArmWalk J hconn htwo hU true hs false) (Or.inl (Or.inl (Or.inl rfl)))).trans_eq
      ((buildSubUArmWalk_spec J hconn htwo hU true hs false).2.2.1.trans (subUArmLen_true J s))
    have hne : subURoot J ≠ s := by
      obtain ⟨s₀, hs₀⟩ := J.ordVerts_eq_inl
        (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
      rw [hs₀]; simp [subURoot]
    have hpos := (hcon.reachable (Or.inl (Or.inl (Or.inl rfl)))
      (Or.inl (Or.inr hs))).pos_dist_of_ne hne
    omega

private lemma subURawGraph_bridgeless (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) : ∀ e, ¬ (subURawGraph J hconn htwo hU rule2).IsBridge e := by
  classical
  rintro (e₀ | m) hbr
  · obtain ⟨S₀, hSV₀, hcut₀⟩ := hbr.isEdgeCut_singleton.exists_edgeCut
    obtain ⟨S, hSV, hcut, hr_not⟩ :
        ∃ S' ⊆ V(subURawGraph J hconn htwo hU rule2),
          (subURawGraph J hconn htwo hU rule2).edgeCut S' = {Sum.inl e₀} ∧ subURoot J ∉ S' :=
      if hr : subURoot J ∈ S₀ then
        ⟨V(subURawGraph J hconn htwo hU rule2) \ S₀, sdiff_subset,
          by rw [Graph.edgeCut_vertexSet_diff, hcut₀], fun h ↦ h.2 hr⟩
      else ⟨S₀, hSV₀, hcut₀, hr⟩
    have hpos_not : ∀ s ∈ subUPosAtts J U, s ∉ S := fun s hs hsS ↦ by
      obtain ⟨e, he_w, he_c⟩ :=
        (buildSubUArmWalk J hconn htwo hU rule2 hs false).reverse.exists_mem_edges_mem_edgeCut
          hsS hr_not
      rw [hcut, mem_singleton_iff] at he_c
      rw [Graph.Walk.edges_reverse, List.mem_reverse,
        (buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).1, List.mem_map] at he_w
      rcases he_w with ⟨_, _, hi⟩; rw [he_c] at hi; cases hi
    have hmap_mem : ∀ z, (z ∈ V(U) ∨ z ∈ subUAtts J U) →
        mapSubUVert J U z ∈ S → z ∈ V(U) ∧ z ∈ S := by
      rintro z (hzU | hzA) hmS
      · exact ⟨hzU, mapSubUVert_of_mem_U J hU hzU ▸ hmS⟩
      · by_cases hz0 : z ∈ subUZeroAtts J U
        · exact (hr_not (mapSubUVert_of_mem_zero J hz0 ▸ hmS)).elim
        · have hz_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hzA)
          have hdz := (J.connected.reachable J.root_mem
            (J.ordVerts_subset hz_ord)).pos_dist_of_ne
              (Ne.symm ((mem_ordVerts_iff J).mp hz_ord).2.1)
          have hne1 : J.graph.dist J.root z ≠ 1 := fun h ↦ hz0 (mem_subUZeroAtts_iff.mpr ⟨hzA, h⟩)
          exact (hpos_not z (mem_subUPosAtts_iff.mpr ⟨hzA, by omega⟩)
            (mapSubUVert_of_notMem_zero J hz0 ▸ hmS)).elim
    let T : Set (α ⊕ ℕ) := {x ∈ V(U) | x ∈ S}
    have hTcut : J.graph.edgeCut T = {Sum.inl e₀} := by
      ext f; rw [Graph.mem_edgeCut_iff, mem_singleton_iff]; constructor
      · rintro ⟨x, y, hl, hxT, hyT⟩
        have he_ret : f ∈ subURetainedEdges J U := ⟨hl.edge_mem, x, hxT.1, y, hl⟩
        obtain ⟨f₀, rfl⟩ := J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU hl hxT.1).1
        have hy_not : mapSubUVert J U y ∉ S := fun hmS ↦
          hyT (hmap_mem y (subU_edges_ordEdges J hconn htwo hU hl hxT.1).2 hmS)
        have hlink : (subURawGraph J hconn htwo hU rule2).IsLink (Sum.inl f₀)
            x (mapSubUVert J U y) :=
          ⟨Or.inl he_ret, by rw [subUEnds_inl_of_isLink J hl, mapSubUVert_of_mem_U J hU hxT.1]⟩
        have hm : Sum.inl f₀ ∈ (subURawGraph J hconn htwo hU rule2).edgeCut S :=
          Graph.mem_edgeCut_iff.mpr ⟨_, _, hlink, hxT.2, hy_not⟩
        rw [hcut, mem_singleton_iff] at hm; exact hm
      · rintro rfl
        obtain ⟨a, b, ⟨he_ed, hends⟩, huS, hvS⟩ :=
          Graph.mem_edgeCut_iff.mp (by rw [hcut]; rfl : Sum.inl e₀ ∈ _)
        rcases he_ed with ⟨_, x₀, hx₀U, y₀, hl₀⟩ | ⟨_, _, _, _, _, he⟩
        · rw [subUEnds_inl_of_isLink J hl₀, mapSubUVert_of_mem_U J hU hx₀U] at hends
          have hy_or := (subU_edges_ordEdges J hconn htwo hU hl₀ hx₀U).2
          have hin : ∀ z, (z ∈ V(U) ∨ z ∈ subUAtts J U) → mapSubUVert J U z ∈ S → z ∈ T :=
            fun z hz hm ↦ hmap_mem z hz hm
          have hout : ∀ z, mapSubUVert J U z ∉ S → z ∉ T := fun z hns hzT ↦ by
            have h' := hzT.2; rw [← mapSubUVert_of_mem_U J hU hzT.1] at h'; exact hns h'
          rcases Sym2.eq_iff.mp hends.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x₀, y₀, hl₀, ⟨hx₀U, huS⟩, hout y₀ hvS⟩
          · exact ⟨y₀, x₀, hl₀.symm, hin y₀ hy_or huS, fun h ↦ hvS h.2⟩
        · cases he
    obtain ⟨x, y, hl, hxT, hyT⟩ := Graph.mem_edgeCut_iff.mp (hTcut ▸ mem_singleton (Sum.inl e₀))
    exact J.bridgeless (Sum.inl e₀) (isBridge_of_edgeCut_eq_singleton hl hxT hyT hTcut)
  · obtain ⟨s, hs, b, i, hi, rfl⟩ :=
      (mem_subUEdges_inr_iff hconn htwo hU).mp hbr.mem_edgeSet
    obtain ⟨he0, hs0, hl0, hp0⟩ := buildSubUArmWalk_spec J hconn htwo hU rule2 hs false
    obtain ⟨he1, hs1, _, hp1⟩ := buildSubUArmWalk_spec J hconn htwo hU rule2 hs true
    have hinl := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
    have hcyc : ((buildSubUArmWalk J hconn htwo hU rule2 hs false).append
        (buildSubUArmWalk J hconn htwo hU rule2 hs true).reverse).IsCycle := by
      refine Graph.Walk.IsPath.isCycle_append hp0 ((Graph.Walk.isPath_reverse _).mpr hp1) ?_
        (fun e he_l he_r ↦ by
          rw [he0, List.mem_map] at he_l; rcases he_l with ⟨_, _, rfl⟩
          rw [Graph.Walk.edges_reverse, List.mem_reverse, he1, List.mem_map] at he_r
          rcases he_r with ⟨_, _, hj⟩
          have hsV := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))
          exact Bool.noConfusion (subUArmEdgeCode_inj J hsV hsV (Sum.inr.inj hj)).2.1)
        (Or.inl (hl0.symm ▸ one_le_subUArmLen J rule2 hs))
      intro u hu0 hu1; have hm0 := List.mem_of_mem_tail hu0
      have hm1 : u ∈ (buildSubUArmWalk J hconn htwo hU rule2 hs true).support := by
        have := List.mem_of_mem_tail hu1
        rwa [Graph.Walk.support_reverse, List.mem_reverse] at this
      rw [hs0, List.mem_map] at hm0; rcases hm0 with ⟨j₁, hj₁, rfl⟩
      rw [hs1, List.mem_map] at hm1; rcases hm1 with ⟨j₂, hj₂, hij⟩
      rw [List.mem_range] at hj₁ hj₂
      rcases subUArmNode_eq_cases J rule2 hs hs hinl hinl hij.symm with
        ⟨rfl, _⟩ | ⟨_, _, _, _, _, hb, _⟩ | ⟨hi0, hil, _, _, _⟩
      · have hnd := hp0.support_nodup
        rw [← (buildSubUArmWalk J hconn htwo hU rule2 hs false).cons_tail_support, List.nodup_cons]
          at hnd
        exact hnd.1 (by simpa [subUArmNode] using hu0)
      · exact Bool.noConfusion hb
      · have hnd := ((Graph.Walk.isPath_reverse _).mpr hp1).support_nodup
        rw [← (buildSubUArmWalk J hconn htwo hU rule2 hs true).reverse.cons_tail_support,
          List.nodup_cons] at hnd
        rw [show subUArmNode J rule2 s false j₁ = s by simp [subUArmNode, hi0, hil]] at hu1
        exact hnd.1 hu1
    have hnot := hbr.notMem_edges_of_isCycle hcyc
    rw [Graph.Walk.edges_append, Graph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse, he0, he1] at hnot
    cases b <;> [exact hnot (Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩));
      exact hnot (Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]

private lemma subUArm_interior (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) (b : Bool)
    {v : α ⊕ ℕ} (hv : v ∈ (buildSubUArmWalk J hconn htwo hU rule2 hs b).support)
    (hvr : v ≠ subURoot J) (hvs : v ≠ s) :
    (∃ k : ℕ, v = Sum.inr k) ∧ ∀ e w, (subURawGraph J hconn htwo hU rule2).IsLink e v w →
      e ∈ (buildSubUArmWalk J hconn htwo hU rule2 hs b).edges := by
  rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs b).2.1, List.mem_map] at hv
  rcases hv with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
  have hi0 : i ≠ 0 := fun h ↦ hvr (by simp [subUArmNode, h])
  have hil : i < subUArmLen J rule2 s :=
    by_contra fun h ↦ hvs (by simp [subUArmNode, hi0, h])
  have hn : subUArmNode J rule2 s b i = Sum.inr (subUArmVertCode J s b i) := by
    simp [subUArmNode, hi0, hil]
  rw [hn]; refine ⟨⟨_, rfl⟩, fun e w ⟨he_aux, hends⟩ ↦ ?_⟩
  rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs b).1, List.mem_map]
  rcases he_aux with ⟨_, x, hxU, y, hl⟩ | ⟨s', hs', b', j, hj, rfl⟩
  · obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU hl hxU).1
    rw [subUEnds_inl_of_isLink J hl] at hends
    have hx_inl := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hxU))
    rcases Sym2.mem_iff.mp (hends ▸ Sym2.mem_mk_left _ _) with heq | heq
    · rw [mapSubUVert_of_mem_U J hU hxU] at heq
      obtain ⟨_, hx⟩ := hx_inl; rw [hx] at heq; cases heq
    · by_cases hy0 : y ∈ subUZeroAtts J U
      · rw [mapSubUVert_of_mem_zero J hy0, subURoot] at heq
        simp only [Sum.inr.injEq, subUArmVertCode, subUArmEdgeCode] at heq; omega
      · rw [mapSubUVert_of_notMem_zero J hy0] at heq
        have hy_ord := mem_subU_subset_ordVerts J hconn htwo hU
          (subU_edges_ordEdges J hconn htwo hU hl hxU).2
        obtain ⟨_, hy⟩ := J.ordVerts_eq_inl hy_ord; rw [hy] at heq; cases heq
  · have hs'V := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs'))
    rw [subUEnds_armEdgeCode J U rule2 hs'V b' j] at hends
    have hinl := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
    have hinl' := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs')))
    have hmatch : ∀ k,
        subUArmNode J rule2 s' b' k = Sum.inr (subUArmVertCode J s b i) →
        s' = s ∧ b' = b ∧ k = i := fun k hk ↦ by
      rw [← hn] at hk
      rcases subUArmNode_eq_cases J rule2 hs' hs hinl' hinl hk with
        ⟨_, h0⟩ | ⟨_, _, _, _, hs_eq, hb_eq, hk_eq⟩ | ⟨_, _, _, hnl, _⟩
      · exact (hi0 h0).elim
      · exact ⟨hs_eq, hb_eq, hk_eq⟩
      · exact (hnl hil).elim
    rcases Sym2.mem_iff.mp (hends ▸ Sym2.mem_mk_left _ _) with heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := hmatch j heq.symm; exact ⟨j, List.mem_range.mpr hj, rfl⟩
    · obtain ⟨rfl, rfl, _⟩ := hmatch (j + 1) heq.symm; exact ⟨j, List.mem_range.mpr hj, rfl⟩

/-- Unified Case 3 child `ArmedRootedGraph` for an outside component `U` of `J - V(subA J)`
under Rule 1 (`rule2 = false`) or Rule 2 (`rule2 = true`) (`new.tex` lines 226–237). -/
noncomputable def subUChild (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) : ArmedRootedGraph α β where
  graph := subURawGraph J hconn htwo hU rule2
  loopless := loopless_mkGraphOfEnds fun e he ↦ by
    rcases e with e₀ | m
    · rcases he with ⟨_, x, hxU, y, hl⟩ | ⟨s, hs, b, i, hi, heq⟩
      · rw [subUEnds_inl_of_isLink J hl, Sym2.mk_isDiag_iff, mapSubUVert_of_mem_U J hU hxU]
        intro hxy
        by_cases hy0 : y ∈ subUZeroAtts J U
        · rw [mapSubUVert_of_mem_zero J hy0, subURoot] at hxy
          obtain ⟨_, hx⟩ := J.ordVerts_eq_inl
            (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hxU))
          rw [hx] at hxy; cases hxy
        · rw [mapSubUVert_of_notMem_zero J hy0] at hxy
          exact J.loopless.not_isLoopAt (Sum.inl e₀) x (hxy ▸ hl)
      · cases heq
    · obtain ⟨s, hs, b, i, hi, rfl⟩ := (mem_subUEdges_inr_iff hconn htwo hU).mp he
      rw [subUEnds_armEdgeCode J U rule2
          ((subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))),
        Sym2.mk_isDiag_iff]
      intro heq
      have hinl := J.ordVerts_eq_inl
        (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
      rcases subUArmNode_eq_cases J rule2 hs hs hinl hinl heq with
        ⟨_, h0⟩ | ⟨_, _, _, _, _, _, hi_eq⟩ | ⟨hi0, hil, _, _, _⟩
      · omega
      · omega
      · exact hil (by omega)
  finite_verts := by
    have hV : V(U).Finite := Set.Finite.subset J.finite_verts
      (hU.le.vertexSet_mono.trans (Graph.vertexSet_deleteVerts _ _ ▸ sdiff_subset))
    have hP : (subUPosAtts J U).Finite := Set.Finite.subset J.finite_verts fun s hs ↦
      (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))
    refine (((Set.finite_singleton _).union hV).union hP).union ?_
    refine (hP.biUnion fun s _ ↦ (Set.finite_univ (α := Bool)).biUnion fun b _ ↦
      (Set.finite_Iio (subUArmLen J rule2 s)).image fun i ↦
        Sum.inr (subUArmVertCode J s b i)).subset fun u hu ↦ ?_
    rcases hu with ⟨s, hs, b, i, _, hil, rfl⟩
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨b, mem_univ _, ⟨i, hil, rfl⟩⟩⟩
  finite_edges := by
    have h1 : (subURetainedEdges J U).Finite :=
      Set.Finite.subset J.finite_edges (subURetainedEdges_subset_edgeSet J U)
    have hP : (subUPosAtts J U).Finite := Set.Finite.subset J.finite_verts fun s hs ↦
      (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))
    refine h1.union ?_
    refine (hP.biUnion fun s _ ↦ (Set.finite_univ (α := Bool)).biUnion fun b _ ↦
      (Set.finite_Iio (subUArmLen J rule2 s)).image fun i ↦
        Sum.inr (subUArmEdgeCode J s b i)).subset fun e he ↦ ?_
    rcases he with ⟨s, hs, b, i, hil, rfl⟩
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨b, mem_univ _, ⟨i, hil, rfl⟩⟩⟩
  connected := (subURawGraph_connected_and_dist J hconn htwo hU rule2).1
  bridgeless := subURawGraph_bridgeless J hconn htwo hU rule2
  root := subURoot J
  root_mem := Or.inl (Or.inl (Or.inl rfl))
  armTargets := subUPosAtts J U
  armTargets_subset := fun s hs ↦ ⟨Or.inl (Or.inr hs), fun heq ↦ by
    obtain ⟨s₀, hs₀⟩ := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
    rw [hs₀] at heq; cases heq⟩
  armTargets_inl := fun s hs ↦ J.ordVerts_eq_inl
    (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
  mainArm := fun s hs ↦ buildSubUArmWalk J hconn htwo hU rule2 hs false
  secArm := fun s hs ↦ buildSubUArmWalk J hconn htwo hU rule2 hs true
  mainArm_isPath := fun s hs ↦ (buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).2.2.2
  secArm_isPath := fun s hs ↦ (buildSubUArmWalk_spec J hconn htwo hU rule2 hs true).2.2.2
  mainArm_length := fun s hs ↦ by
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).2.2.1]
    cases hrule : rule2
    · exact ((subURawGraph_connected_and_dist J hconn htwo hU false).2.1 s
        (Or.inr hs)).2 rfl |>.symm
    · rw [subUArmLen_true]
      exact ((subURawGraph_connected_and_dist J hconn htwo hU true).2.2 rfl s hs).symm
  secArm_length := fun s hs ↦ by
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs true).2.2.1]
    cases hrule : rule2
    · exact ((subURawGraph_connected_and_dist J hconn htwo hU false).2.1 s
        (Or.inr hs)).2 rfl |>.symm
    · rw [subUArmLen_true]
      exact ((subURawGraph_connected_and_dist J hconn htwo hU true).2.2 rfl s hs).symm
  mainArm_edges_inr := fun s hs e he ↦ by
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).1, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩; exact ⟨_, rfl⟩
  secArm_edges_inr := fun s hs e he ↦ by
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs true).1, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩; exact ⟨_, rfl⟩
  arms_disjoint_edges := fun s hs e he0 he1 ↦ by
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).1, List.mem_map] at he0
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs true).1, List.mem_map] at he1
    rcases he0 with ⟨_, _, rfl⟩; rcases he1 with ⟨_, _, hj⟩
    have hsV := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs))
    exact Bool.noConfusion (subUArmEdgeCode_inj J hsV hsV (Sum.inr.inj hj)).2.1
  arms_internallyDisjoint := fun s hs ↦ by
    rw [Graph.Walk.internallyDisjoint_def]; intro v hv0 hv1
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).2.1, List.mem_map] at hv0
    rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs true).2.1, List.mem_map] at hv1
    rcases hv0 with ⟨_, _, rfl⟩; rcases hv1 with ⟨_, _, hij⟩
    have hinl := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
    rcases subUArmNode_eq_cases J rule2 hs hs hinl hinl hij.symm with
      ⟨rfl, _⟩ | ⟨_, _, _, _, _, hb, _⟩ | ⟨hi0, hil, _, _, _⟩
    · left; simp [subUArmNode]
    · exact Bool.noConfusion hb
    · right; simp [subUArmNode, hi0, hil]
  arms_ne_disjoint_edges := fun s₁ hs₁ s₂ hs₂ hne e he₁ he₂ ↦ by
    rw [List.mem_append, (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₁ false).1,
      (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₁ true).1, List.mem_map, List.mem_map] at he₁
    rw [List.mem_append, (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₂ false).1,
      (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₂ true).1, List.mem_map, List.mem_map] at he₂
    have hs₁V := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs₁))
    have hs₂V := (subA_le J).vertexSet_mono (subUAtts_mem_subA (subUPosAtts_mem_att hs₂))
    rcases he₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases he₂ with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;>
      exact hne (subUArmEdgeCode_inj J hs₂V hs₁V (Sum.inr.inj hj)).1.symm
  arms_ne_disjoint_support := fun s₁ hs₁ s₂ hs₂ hne v hv₁ hv₂ ↦ by
    rw [List.mem_append, (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₁ false).2.1,
      (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₁ true).2.1, List.mem_map, List.mem_map] at hv₁
    rw [List.mem_append, (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₂ false).2.1,
      (buildSubUArmWalk_spec J hconn htwo hU rule2 hs₂ true).2.1, List.mem_map, List.mem_map] at hv₂
    have hinl₁ := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs₁)))
    have hinl₂ := J.ordVerts_eq_inl
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs₂)))
    rcases hv₁ with ⟨i₁, _, rfl⟩ | ⟨i₁, _, rfl⟩ <;> rcases hv₂ with ⟨i₂, _, hij⟩ | ⟨i₂, _, hij⟩ <;>
      rcases subUArmNode_eq_cases J rule2 hs₂ hs₁ hinl₂ hinl₁ hij with
        ⟨_, rfl⟩ | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, heq⟩ <;>
      first | (simp [subUArmNode]; done) | exact (hne heq.symm).elim
  mainArm_interior := fun s hs _ hv hnr hns ↦
    subUArm_interior J hconn htwo hU rule2 hs false hv hnr hns
  secArm_interior := fun s hs _ hv hnr hns ↦
    subUArm_interior J hconn htwo hU rule2 hs true hv hnr hns
  ordVerts_inl := fun v hv hnr harm ↦ by
    rcases hv with ((rfl | hvU) | hvP) | ⟨s, hs, b, i, hi0, hil, rfl⟩
    · exact (hnr rfl).elim
    · exact J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hvU))
    · exact J.ordVerts_eq_inl
        (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hvP)))
    · exfalso
      have hn : Sum.inr (subUArmVertCode J s b i) = subUArmNode J rule2 s b i := by
        simp [subUArmNode, Nat.ne_of_gt hi0, hil]
      have hsup : subUArmNode J rule2 s b i ∈
          (buildSubUArmWalk J hconn htwo hU rule2 hs b).support := by
        rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs b).2.1, List.mem_map]
        exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_lt hil), rfl⟩
      have heq : Sum.inr (subUArmVertCode J s b i) = s := by
        cases b
        · exact (harm s hs).1 (hn ▸ hsup)
        · exact (harm s hs).2 (hn ▸ hsup)
      obtain ⟨_, hs_inl⟩ := J.ordVerts_eq_inl
        (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
      rw [hs_inl] at heq; cases heq
  ordEdges_inl := fun e he harm ↦ by
    rcases he with hret | ⟨s, hs, b, i, hi, rfl⟩
    · exact J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU
        hret.2.choose_spec.2.choose_spec hret.2.choose_spec.1).1
    · exfalso; cases b
      · refine (harm s hs).1 ?_
        rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs false).1, List.mem_map]
        exact ⟨i, List.mem_range.mpr hi, rfl⟩
      · refine (harm s hs).2 ?_
        rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs true).1, List.mem_map]
        exact ⟨i, List.mem_range.mpr hi, rfl⟩

end SubUChildBuild

section SubUChildAPI
variable {α β : Type*}

private lemma subUChild_graph (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    (subUChild J hconn htwo hU rule2).graph = subURawGraph J hconn htwo hU rule2 := by
  unfold subUChild; rfl

lemma subUChild_root (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) : (subUChild J hconn htwo hU rule2).root = subURoot J := by
  unfold subUChild; rfl

lemma subUChild_armTargets (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) : (subUChild J hconn htwo hU rule2).armTargets = subUPosAtts J U := by
  unfold subUChild; rfl

lemma subUChild_armLength (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {s : α ⊕ ℕ} (hs : s ∈ (subUChild J hconn htwo hU rule2).armTargets) :
    ((subUChild J hconn htwo hU rule2).mainArm s hs).length = subUArmLen J rule2 s ∧
    ((subUChild J hconn htwo hU rule2).secArm s hs).length = subUArmLen J rule2 s := by
  have hsP : s ∈ subUPosAtts J U := (subUChild_armTargets J hconn htwo hU rule2) ▸ hs
  unfold subUChild
  exact ⟨(buildSubUArmWalk_spec J hconn htwo hU rule2 hsP false).2.2.1,
    (buildSubUArmWalk_spec J hconn htwo hU rule2 hsP true).2.2.1⟩

lemma inl_mem_edgeSet_subUChild_iff (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) (e₀ : β) :
    Sum.inl e₀ ∈ E((subUChild J hconn htwo hU rule2).graph) ↔
      Sum.inl e₀ ∈ subURetainedEdges J U := by
  rw [subUChild_graph, subURawGraph, edgeSet_mkGraphOfEnds, subUEdges]
  simp only [mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.resolve_right (fun ⟨_, _, _, _, _, he⟩ ↦ by cases he), Or.inl⟩

lemma subUChild_isLink_inl_of_retained (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {e₀ : β} (he : Sum.inl e₀ ∈ subURetainedEdges J U) {x y : α ⊕ ℕ}
    (hl : J.graph.IsLink (Sum.inl e₀) x y) :
    (subUChild J hconn htwo hU rule2).graph.IsLink (Sum.inl e₀)
      (mapSubUVert J U x) (mapSubUVert J U y) := by
  rw [subUChild_graph, subURawGraph, mkGraphOfEnds_isLink]
  exact ⟨Or.inl he, (subUEnds_inl_of_isLink J hl).symm⟩

lemma subUChild_isLink_inl_iff (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) (e₀ : β) (a b : α ⊕ ℕ) :
    (subUChild J hconn htwo hU rule2).graph.IsLink (Sum.inl e₀) a b ↔
      Sum.inl e₀ ∈ subURetainedEdges J U ∧ ∃ x y, J.graph.IsLink (Sum.inl e₀) x y ∧
        ((a = mapSubUVert J U x ∧ b = mapSubUVert J U y) ∨
         (a = mapSubUVert J U y ∧ b = mapSubUVert J U x)) := by
  constructor
  · intro hl
    have he := (inl_mem_edgeSet_subUChild_iff J hconn htwo hU rule2 e₀).mp hl.edge_mem
    have he' := he
    obtain ⟨_, x, _, y, hl_xy⟩ := he'
    rw [subUChild_graph, subURawGraph, mkGraphOfEnds_isLink, subUEnds_inl_of_isLink J hl_xy] at hl
    exact ⟨he, x, y, hl_xy, Sym2.eq_iff.mp hl.2⟩
  · rintro ⟨he, x, y, hl_xy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact subUChild_isLink_inl_of_retained J hconn htwo hU rule2 he hl_xy
    · exact (subUChild_isLink_inl_of_retained J hconn htwo hU rule2 he hl_xy).symm

lemma subUChild_ordVerts (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    (subUChild J hconn htwo hU rule2).ordVerts = V(U) ∪ subUPosAtts J U := by
  ext u
  have hl := mem_ordVerts_iff (subUChild J hconn htwo hU rule2) (u := u)
  simp only [subUChild_graph, subUChild_root] at hl
  rw [hl]; constructor
  · rintro ⟨huV, hnr, hni⟩
    rcases huV with ((rfl | huU) | huP) | ⟨s, hs, b, i, hi0, hil, rfl⟩
    · exact (hnr rfl).elim
    · exact Or.inl huU
    · exact Or.inr huP
    · exfalso; refine hni ((mem_armInteriors_iff _).mpr ⟨s, ?_, ?_, hnr, ?_⟩)
      · rw [subUChild_armTargets]; exact hs
      · have hs' : subUArmNode J rule2 s b i ∈
            (buildSubUArmWalk J hconn htwo hU rule2 hs b).support := by
          rw [(buildSubUArmWalk_spec J hconn htwo hU rule2 hs b).2.1, List.mem_map]
          exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_lt hil), rfl⟩
        have hs'' : subUArmNode J rule2 s b i = Sum.inr (subUArmVertCode J s b i) := by
          simp [subUArmNode, Nat.ne_of_gt hi0, hil]
        rw [hs''] at hs'; cases b
        · exact Or.inl (by unfold subUChild; exact hs')
        · exact Or.inr (by unfold subUChild; exact hs')
      · intro h
        obtain ⟨_, hs_inl⟩ := J.ordVerts_eq_inl
          (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs)))
        rw [hs_inl] at h; cases h
  · rintro (huU | huP)
    · obtain ⟨x, rfl⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU))
      refine ⟨Or.inl (Or.inl (Or.inr huU)), by simp [subURoot], ?_⟩
      exact (subUChild J hconn htwo hU rule2).notMem_armInteriors_inl x
    · obtain ⟨x, rfl⟩ := J.ordVerts_eq_inl
        (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att huP)))
      refine ⟨Or.inl (Or.inr huP), by simp [subURoot], ?_⟩
      exact (subUChild J hconn htwo hU rule2).notMem_armInteriors_inl x

lemma subUChild_dist_le (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {u : α ⊕ ℕ} (hu : u ∈ V(U) ∪ subUPosAtts J U) :
    (subUChild J hconn htwo hU rule2).graph.dist (subUChild J hconn htwo hU rule2).root u ≤
      J.graph.dist J.root u - 1 ∧
    (rule2 = false →
      (subUChild J hconn htwo hU rule2).graph.dist (subUChild J hconn htwo hU rule2).root u =
        J.graph.dist J.root u - 1) := by
  rw [subUChild_graph, subUChild_root]
  exact (subURawGraph_connected_and_dist J hconn htwo hU rule2).2.1 u hu

lemma subUChild_ecc_add_one_le (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    (subUChild J hconn htwo hU rule2).graph.ecc (subUChild J hconn htwo hU rule2).root + 1 ≤
      J.graph.ecc J.root := by
  have : Finite V((subUChild J hconn htwo hU rule2).graph) :=
    (subUChild J hconn htwo hU rule2).finite_verts
  have : Finite V(J.graph) := J.finite_verts
  obtain ⟨v₁, hv₁, _⟩ := id htwo
  have h1_ecc : 1 ≤ J.graph.ecc J.root := by
    rw [← dist_eq_one_of_mem_rootNeighbors J hv₁]
    exact J.connected.dist_le_ecc J.root_mem (rootNeighbors_subset J hv₁).1
  obtain ⟨w, hwV, hw_eq⟩ := (subUChild J hconn htwo hU rule2).connected.exists_dist_eq_ecc
    (subUChild J hconn htwo hU rule2).root_mem
  rw [← hw_eq]
  rw [subUChild_graph] at hwV ⊢; rw [subUChild_root]
  rcases hwV with ((rfl | hwU) | hwP) | ⟨s, hs, b, i, hi0, hil, rfl⟩
  · simp [h1_ecc]
  · have hd := ((subURawGraph_connected_and_dist J hconn htwo hU rule2).2.1 w (Or.inl hwU)).1
    have hw_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hwU)
    have hpos := (J.connected.reachable J.root_mem
      (J.ordVerts_subset hw_ord)).pos_dist_of_ne (Ne.symm ((mem_ordVerts_iff J).mp hw_ord).2.1)
    have hle := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hw_ord)
    omega
  · have hd := ((subURawGraph_connected_and_dist J hconn htwo hU rule2).2.1 w (Or.inr hwP)).1
    have hw_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hwP))
    have hpos := subUPosAtts_dist hwP
    have hle := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hw_ord)
    omega
  · obtain ⟨q, _, hq_arm⟩ := exists_walk_from_subURoot J hconn htwo hU rule2
      (Sum.inr (subUArmVertCode J s b i)) (Or.inr ⟨s, hs, b, i, hi0, hil, rfl⟩)
    have hq_len := hq_arm s hs b i hi0 hil rfl
    have hdl := Graph.Walk.dist_le q
      (Or.inl (Or.inl (Or.inl rfl)))
    have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hs))
    have hle := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hs_ord)
    cases rule2 <;> simp only [subUArmLen_true, subUArmLen_false] at hil <;> omega

lemma subUChild_lift_real_walk_raw (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {a b : α ⊕ ℕ} (w : J.graph.Walk a b)
    (hed : ∀ e ∈ w.edges, e ∈ subURetainedEdges J U) :
    ∃ q : (subUChild J hconn htwo hU rule2).graph.Walk (mapSubUVert J U a) (mapSubUVert J U b),
      q.length = w.length ∧ q.support = w.support.map (mapSubUVert J U) ∧ q.edges = w.edges := by
  rw [subUChild_graph]; exact transfer_real_walk_to_subURaw J hconn htwo hU rule2 w hed

end SubUChildAPI

end Papers.arxiv_2610_09648
