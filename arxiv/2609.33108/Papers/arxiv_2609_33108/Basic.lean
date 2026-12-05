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

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.SignedGraph.Basic
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Foundations for Signed Multigraph Edge Colorings

This module sets up the basic definitions and counting lemmas for edge colorings of signed
multigraphs `Sg : SignedGraph α β` on Mathlib's multigraph carrier `Graph α β`, following
Sections 1, 2, and 4 of You Lu, Jingru Zhao, and Li Zhang,
*Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`).

## Main declarations

- `signToInt`: maps `.pos` to `1 : ℤ` and `.neg` to `-1 : ℤ`.
- `colorSet`: the symmetric integer color palette `M_k` of size `k`
  (`[-r, -1] ∪ [1, r]` for `k = 2r` and `[-r, r]` for `k = 2r + 1`).
- `IsSignedEdgeColoring`, `IsZeroFreeSignedEdgeColoring`: half-edge `k`-edge-colorings of a
  signed multigraph satisfying `γ e u = -(signToInt (Sg.sign e)) * γ e v` on every edge `e = u v`
  and distinctness of half-edge colors at every vertex.
- `chromaticIndex`: the chromatic index `χ'(Sg)` as the infimum of `k : ℕ` admitting a
  `k`-edge-coloring.
- `presentColors`, `missingColors`: finite sets of colors present and missing at a vertex, with
  exact cardinality identities under edge deletion.
- `maxDegreeVertices`, `IsIndependentVertexSet`, `ceilEvenBound`: the maximum-degree vertex set
  `V_Δ(G)` and even upper bound `q(G) = 2 ⌈(Δ(G) + μ(G)) / 2⌉`.

## Source correspondence

- `20260927-ec-multigraphs.tex` (Section 1, Section 2, Section 4):
  color set `M_k`, `k`-edge-coloring, chromatic index `χ'(Σ)`, present/missing color sets
  `C_γ(v)` and `\overline{C}_γ(v)`, `q(G)`, and `V_Δ(G)`.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

/-! ### Edge signs and symmetric integer color sets -/

/-- Integer value of a multigraph edge sign: `+1` for `.pos` and `-1` for `.neg`. -/
def signToInt : Graph.Sign → ℤ
  | .pos => 1
  | .neg => -1

/-- Definitional unfolding of `signToInt` on `.pos`. -/
@[simp]
theorem signToInt_pos : signToInt .pos = 1 := (rfl)

/-- Definitional unfolding of `signToInt` on `.neg`. -/
@[simp]
theorem signToInt_neg : signToInt .neg = -1 := (rfl)

/-- Every edge sign has nonzero integer value. -/
theorem signToInt_ne_zero (s : Graph.Sign) : signToInt s ≠ 0 := by
  cases s <;> simp

/-- Squaring `signToInt s` yields `1`. -/
@[simp]
theorem signToInt_mul_self (s : Graph.Sign) : signToInt s * signToInt s = 1 := by
  cases s <;> simp

/-- Multiplying twice by `signToInt s` is the identity on `ℤ`. -/
@[simp]
theorem signToInt_mul_signToInt_mul (s : Graph.Sign) (z : ℤ) :
    signToInt s * (signToInt s * z) = z := by
  cases s <;> simp

/-- Negated sign multiplication is involutive on `ℤ`. -/
theorem neg_signToInt_mul_neg_signToInt (s : Graph.Sign) (z : ℤ) :
    -(signToInt s) * (-(signToInt s) * z) = z := by
  cases s <;> simp

/-- Every edge sign has absolute value `1`. -/
@[simp]
theorem abs_signToInt (s : Graph.Sign) : |signToInt s| = 1 := by
  cases s <;> simp

/-- Negated sign multiplication preserves absolute value on `ℤ`. -/
theorem abs_neg_signToInt_mul (s : Graph.Sign) (z : ℤ) :
    |-(signToInt s) * z| = |z| := by
  cases s <;> simp

/-- The symmetric integer color set `M_k` of cardinality `k`:
`[-r, -1] ∪ [1, r]` when `k = 2r`, and `[-r, r]` when `k = 2r + 1`. -/
def colorSet (k : ℕ) : Finset ℤ :=
  if Even k then
    (Finset.Icc (-(k / 2 : ℤ)) (k / 2 : ℤ)).erase 0
  else
    Finset.Icc (-(k / 2 : ℤ)) (k / 2 : ℤ)

/-- Definitional unfolding of `colorSet`. -/
theorem colorSet_def (k : ℕ) :
    colorSet k =
      if Even k then
        (Finset.Icc (-(k / 2 : ℤ)) (k / 2 : ℤ)).erase 0
      else
        Finset.Icc (-(k / 2 : ℤ)) (k / 2 : ℤ) :=
  (rfl)

/-- Membership characterization in `colorSet k` when `k` is even. -/
theorem mem_colorSet_iff_of_even {k : ℕ} (hk : Even k) {z : ℤ} :
    z ∈ colorSet k ↔ -(k / 2 : ℤ) ≤ z ∧ z ≤ (k / 2 : ℤ) ∧ z ≠ 0 := by
  rw [colorSet_def, ite_eq_left hk, Finset.mem_erase, Finset.mem_Icc]
  tauto

/-- Membership characterization in `colorSet k` when `k` is odd. -/
theorem mem_colorSet_iff_of_odd {k : ℕ} (hk : ¬ Even k) {z : ℤ} :
    z ∈ colorSet k ↔ -(k / 2 : ℤ) ≤ z ∧ z ≤ (k / 2 : ℤ) := by
  rw [colorSet_def, ite_eq_right hk, Finset.mem_Icc]

/-- The color set `M_k` is closed under negation. -/
@[simp]
theorem neg_mem_colorSet_iff {k : ℕ} {z : ℤ} : -z ∈ colorSet k ↔ z ∈ colorSet k := by
  by_cases hk : Even k
  · simp only [mem_colorSet_iff_of_even hk]
    omega
  · simp only [mem_colorSet_iff_of_odd hk]
    omega

/-- Multiplying by `signToInt s` preserves membership in `colorSet k`. -/
@[simp]
theorem signToInt_mul_mem_colorSet_iff {k : ℕ} (s : Graph.Sign) {z : ℤ} :
    signToInt s * z ∈ colorSet k ↔ z ∈ colorSet k := by
  cases s <;> simp

/-- Multiplying by `-(signToInt s)` preserves membership in `colorSet k`. -/
theorem neg_signToInt_mul_mem_colorSet_iff {k : ℕ} (s : Graph.Sign) {z : ℤ} :
    -(signToInt s) * z ∈ colorSet k ↔ z ∈ colorSet k := by
  cases s <;> simp

/-- Any integer with the same absolute value as a member of `colorSet k` lies in `colorSet k`. -/
theorem mem_colorSet_of_abs_eq {k : ℕ} {z w : ℤ} (hz : z ∈ colorSet k) (habs : |w| = |z|) :
    w ∈ colorSet k := by
  rcases abs_eq_abs.mp habs with rfl | rfl
  · exact hz
  · exact neg_mem_colorSet_iff.mpr hz

/-- `0` is not in `colorSet k` when `k` is even. -/
theorem zero_notMem_colorSet_of_even {k : ℕ} (hk : Even k) : (0 : ℤ) ∉ colorSet k := by
  rw [mem_colorSet_iff_of_even hk]
  omega

/-- Every color in `colorSet k` is nonzero when `k` is even. -/
theorem ne_zero_of_mem_colorSet_of_even {k : ℕ} (hk : Even k) {z : ℤ} (hz : z ∈ colorSet k) :
    z ≠ 0 :=
  ((mem_colorSet_iff_of_even hk).mp hz).2.2

/-- `0` belongs to `colorSet k` when `k` is odd. -/
theorem zero_mem_colorSet_of_odd {k : ℕ} (hk : ¬ Even k) : (0 : ℤ) ∈ colorSet k := by
  rw [mem_colorSet_iff_of_odd hk]
  omega

/-- The color set `M_0` is empty. -/
@[simp]
theorem colorSet_zero : colorSet 0 = ∅ := by
  ext z
  rw [mem_colorSet_iff_of_even Even.zero]
  simp only [Finset.notMem_empty, iff_false]
  omega

/-- The color set `colorSet k` has cardinality `k`. -/
@[simp]
theorem card_colorSet (k : ℕ) : (colorSet k).card = k := by
  by_cases hk : Even k
  · rw [colorSet_def, ite_eq_left hk,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr (by omega)), Int.card_Icc]
    obtain ⟨r, rfl⟩ := hk
    omega
  · rw [colorSet_def, ite_eq_right hk, Int.card_Icc]
    have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    obtain ⟨r, rfl⟩ := hodd
    omega

/-- Monotonicity of `colorSet` on even numbers. -/
theorem colorSet_subset_of_even_le {k₁ k₂ : ℕ} (hk₁ : Even k₁) (hk₂ : Even k₂) (h : k₁ ≤ k₂) :
    colorSet k₁ ⊆ colorSet k₂ := by
  intro z hz
  rw [mem_colorSet_iff_of_even hk₁] at hz
  rw [mem_colorSet_iff_of_even hk₂]
  omega

/-- For even `k`, `M_{k+1} = M_k ∪ {0}`. -/
theorem colorSet_succ_of_even {k : ℕ} (hk : Even k) :
    colorSet (k + 1) = insert 0 (colorSet k) := by
  have hk1 : ¬ Even (k + 1) := by
    obtain ⟨r, rfl⟩ := hk
    rintro ⟨m, hm⟩
    omega
  obtain ⟨r, rfl⟩ := hk
  ext z
  rw [Finset.mem_insert, mem_colorSet_iff_of_odd hk1, mem_colorSet_iff_of_even ⟨r, rfl⟩]
  omega

/-! ### Signed multigraph `k`-edge-colorings and chromatic index -/

/-- A `k`-edge-coloring of a signed multigraph `Sg = (G, σ)` assigns to each half-edge `(e, v)`
a color `γ e v ∈ colorSet k` such that half-edges at each vertex have pairwise distinct colors
and `γ e u = -(signToInt (Sg.sign e)) * γ e v` whenever `e` links `u` and `v`. -/
structure IsSignedEdgeColoring {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) (k : ℕ) (γ : β → α → ℤ) : Prop where
  /-- Every incident half-edge receives a color in `M_k`. -/
  mem_colorSet : ∀ ⦃e : β⦄ ⦃v : α⦄, Sg.graph.Inc e v → γ e v ∈ colorSet k
  /-- Half-edges incident with the same vertex receive pairwise distinct colors. -/
  inj_at_vertex : ∀ ⦃v : α⦄ ⦃e₁ e₂ : β⦄,
    Sg.graph.Inc e₁ v → Sg.graph.Inc e₂ v → γ e₁ v = γ e₂ v → e₁ = e₂
  /-- Half-edges of an edge `e = u v` satisfy `γ(h_e^u) = -σ(e) γ(h_e^v)`. -/
  sign_compat : ∀ ⦃e : β⦄ ⦃u v : α⦄,
    Sg.graph.IsLink e u v → γ e u = -(signToInt (Sg.sign e)) * γ e v

/-- A *zero-free* `k`-edge-coloring of `Sg` is a `k`-edge-coloring with `k` even (so `0 ∉ M_k`). -/
def IsZeroFreeSignedEdgeColoring {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) (k : ℕ) (γ : β → α → ℤ) : Prop :=
  Even k ∧ IsSignedEdgeColoring Sg k γ

/-- Definitional unfolding of `IsZeroFreeSignedEdgeColoring`. -/
theorem isZeroFreeSignedEdgeColoring_def {α : Type u} {β : Type v}
    (Sg : SignedGraph α β) (k : ℕ) (γ : β → α → ℤ) :
    IsZeroFreeSignedEdgeColoring Sg k γ ↔ Even k ∧ IsSignedEdgeColoring Sg k γ :=
  (Iff.rfl)

section ColoringAPI

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {k k₁ k₂ : ℕ} {γ : β → α → ℤ}

/-- The number of colors in a zero-free coloring is even. -/
theorem IsZeroFreeSignedEdgeColoring.even (hγ : IsZeroFreeSignedEdgeColoring Sg k γ) : Even k :=
  hγ.1

/-- Underlying `IsSignedEdgeColoring` of a zero-free coloring. -/
theorem IsZeroFreeSignedEdgeColoring.coloring (hγ : IsZeroFreeSignedEdgeColoring Sg k γ) :
    IsSignedEdgeColoring Sg k γ :=
  hγ.2

/-- In a `k`-edge-coloring with `k` even, every half-edge color is nonzero. -/
theorem IsSignedEdgeColoring.ne_zero_of_even (hγ : IsSignedEdgeColoring Sg k γ) (hk : Even k)
    {e : β} {v : α} (hev : Sg.graph.Inc e v) : γ e v ≠ 0 :=
  ne_zero_of_mem_colorSet_of_even hk (hγ.mem_colorSet hev)

/-- Half-edges of the same edge have equal absolute color values. -/
theorem IsSignedEdgeColoring.abs_eq_of_isLink (hγ : IsSignedEdgeColoring Sg k γ)
    {e : β} {u v : α} (hlink : Sg.graph.IsLink e u v) : |γ e u| = |γ e v| := by
  rw [hγ.sign_compat hlink, abs_neg_signToInt_mul]

/-- A zero-free `k₁`-edge-coloring is also a zero-free `k₂`-edge-coloring for even `k₂ ≥ k₁`. -/
theorem IsZeroFreeSignedEdgeColoring.of_le (hγ : IsZeroFreeSignedEdgeColoring Sg k₁ γ)
    (hk₂ : Even k₂) (hle : k₁ ≤ k₂) : IsZeroFreeSignedEdgeColoring Sg k₂ γ :=
  ⟨hk₂, ⟨fun _ _ hev ↦ colorSet_subset_of_even_le hγ.1 hk₂ hle (hγ.2.mem_colorSet hev),
    hγ.2.inj_at_vertex, hγ.2.sign_compat⟩⟩

/-- Restricting a `k`-edge-coloring of `Sg` to `Sg.deleteEdges F` preserves validity. -/
theorem IsSignedEdgeColoring.deleteEdges (hγ : IsSignedEdgeColoring Sg k γ) (F : Set β) :
    IsSignedEdgeColoring (Sg.deleteEdges F) k γ where
  mem_colorSet _ _ hev := hγ.mem_colorSet (hev.mono Graph.deleteEdges_le)
  inj_at_vertex _ _ _ he₁ he₂ hcol :=
    hγ.inj_at_vertex (he₁.mono Graph.deleteEdges_le) (he₂.mono Graph.deleteEdges_le) hcol
  sign_compat _ _ _ hlink := hγ.sign_compat (hlink.mono Graph.deleteEdges_le)

/-- Restricting a zero-free `k`-edge-coloring of `Sg` to `Sg.deleteEdges F` preserves validity. -/
theorem IsZeroFreeSignedEdgeColoring.deleteEdges
    (hγ : IsZeroFreeSignedEdgeColoring Sg k γ) (F : Set β) :
    IsZeroFreeSignedEdgeColoring (Sg.deleteEdges F) k γ :=
  ⟨hγ.1, hγ.2.deleteEdges F⟩

/-- A signed multigraph with no edges admits a zero-free `0`-edge-coloring. -/
theorem exists_isZeroFreeSignedEdgeColoring_zero_of_edgeSet_eq_empty
    (Sg : SignedGraph α β) (hE : E(Sg.graph) = ∅) :
    ∃ γ, IsZeroFreeSignedEdgeColoring Sg 0 γ := by
  refine ⟨fun _ _ ↦ 0, Even.zero, ?_⟩
  refine ⟨fun e _ hev ↦ ?_, fun _ e _ he _ _ ↦ ?_, fun e _ _ hlink ↦ ?_⟩
  · have hm := hev.edge_mem; rw [hE] at hm; exact hm.elim
  · have hm := he.edge_mem; rw [hE] at hm; exact hm.elim
  · have hm := hlink.edge_mem; rw [hE] at hm; exact hm.elim

/-- Extending a `k`-edge-coloring of `Sg - e₀` to `Sg` by coloring `e₀ = u v₀` with `a` at `u`
and `-σ(e₀) a` at `v₀` when both colors belong to `M_k` and are missing at `u` and `v₀`. -/
theorem IsSignedEdgeColoring.extend_single_edge [Sg.graph.Loopless]
    {e₀ : β} {u v₀ : α} {a : ℤ}
    (hγ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ)
    (hlink : Sg.graph.IsLink e₀ u v₀)
    (ha : a ∈ colorSet k)
    (ha_u : ∀ e, (Sg.deleteEdges {e₀}).graph.Inc e u → γ e u ≠ a)
    (ha_v : ∀ e, (Sg.deleteEdges {e₀}).graph.Inc e v₀ →
      γ e v₀ ≠ -(signToInt (Sg.sign e₀)) * a) :
    ∃ γ', IsSignedEdgeColoring Sg k γ' := by
  classical
  have huv : u ≠ v₀ := hlink.ne
  let γ' : β → α → ℤ := fun e w ↦
    if e = e₀ then (if w = u then a else -(signToInt (Sg.sign e₀)) * a) else γ e w
  refine ⟨γ', ?_, ?_, ?_⟩
  · intro e w hew
    dsimp only [γ']
    split_ifs with he hw
    · exact ha
    · exact (neg_signToInt_mul_mem_colorSet_iff (Sg.sign e₀)).mpr ha
    · have hew' : (Sg.deleteEdges {e₀}).graph.Inc e w := by
        simp [Graph.deleteEdges_inc, he, hew]
      exact hγ.mem_colorSet hew'
  · intro w e₁ e₂ he₁ he₂ hcol
    by_cases h1 : e₁ = e₀ <;> by_cases h2 : e₂ = e₀
    · exact h1.trans h2.symm
    · have he₂' : (Sg.deleteEdges {e₀}).graph.Inc e₂ w := by
        simp [Graph.deleteEdges_inc, h2, he₂]
      have hw : w = u ∨ w = v₀ := (h1 ▸ he₁).eq_or_eq_of_isLink hlink
      dsimp only [γ'] at hcol
      simp only [h1, ↓reduceIte, h2] at hcol
      rcases hw with rfl | rfl
      · simp only [↓reduceIte] at hcol
        exact False.elim (ha_u e₂ he₂' hcol.symm)
      · simp only [huv.symm, ↓reduceIte] at hcol
        exact False.elim (ha_v e₂ he₂' hcol.symm)
    · have he₁' : (Sg.deleteEdges {e₀}).graph.Inc e₁ w := by
        simp [Graph.deleteEdges_inc, h1, he₁]
      have hw : w = u ∨ w = v₀ := (h2 ▸ he₂).eq_or_eq_of_isLink hlink
      dsimp only [γ'] at hcol
      simp only [h1, ↓reduceIte, h2] at hcol
      rcases hw with rfl | rfl
      · simp only [↓reduceIte] at hcol
        exact False.elim (ha_u e₁ he₁' hcol)
      · simp only [huv.symm, ↓reduceIte] at hcol
        exact False.elim (ha_v e₁ he₁' hcol)
    · have he₁' : (Sg.deleteEdges {e₀}).graph.Inc e₁ w := by
        simp [Graph.deleteEdges_inc, h1, he₁]
      have he₂' : (Sg.deleteEdges {e₀}).graph.Inc e₂ w := by
        simp [Graph.deleteEdges_inc, h2, he₂]
      dsimp only [γ'] at hcol
      simp only [h1, h2, ↓reduceIte] at hcol
      exact hγ.inj_at_vertex he₁' he₂' hcol
  · intro e x y hxy
    by_cases he : e = e₀
    · subst he
      dsimp only [γ']
      simp only [↓reduceIte]
      rcases hxy.eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [↓reduceIte, huv.symm, neg_signToInt_mul_neg_signToInt]
      · simp only [huv.symm, ↓reduceIte]
    · have hxy' : (Sg.deleteEdges {e₀}).graph.IsLink e x y := by
        simp [Graph.deleteEdges_isLink, he, hxy]
      dsimp only [γ']
      simp only [he, ↓reduceIte]
      exact hγ.sign_compat hxy'

/-- Assigning color `0` to both half-edges of every edge in a matching `F` extends a zero-free
`k`-edge-coloring of `Sg - F` to a `(k + 1)`-edge-coloring of `Sg`. -/
theorem IsZeroFreeSignedEdgeColoring.extend_matching_zero
    {F : Set β} (hFsub : F ⊆ E(Sg.graph))
    (hmatch : Sg.graph.IsMatching {e : E(Sg.graph) | (e : β) ∈ F})
    (hγ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges F) k γ) :
    ∃ γ', IsSignedEdgeColoring Sg (k + 1) γ' := by
  classical
  let γ' : β → α → ℤ := fun e v ↦ if e ∈ F then 0 else γ e v
  have hk1 : ¬ Even (k + 1) := by
    obtain ⟨r, rfl⟩ := hγ.1
    rintro ⟨m, hm⟩
    omega
  refine ⟨γ', ?_, ?_, ?_⟩
  · intro e v hev
    dsimp only [γ']
    split_ifs with heF
    · exact zero_mem_colorSet_of_odd hk1
    · have hev' : (Sg.deleteEdges F).graph.Inc e v := by
        simp [Graph.deleteEdges_inc, heF, hev]
      have hcol := hγ.2.mem_colorSet hev'
      rw [colorSet_succ_of_even hγ.1]
      exact Finset.mem_insert_of_mem hcol
  · intro v e₁ e₂ he₁ he₂ hcol
    dsimp only [γ'] at hcol
    by_cases h1 : e₁ ∈ F <;> by_cases h2 : e₂ ∈ F
    · exact congrArg Subtype.val
        (hmatch.eq_of_inc (e := ⟨e₁, hFsub h1⟩) (f := ⟨e₂, hFsub h2⟩) h1 h2 he₁ he₂)
    · simp only [h1, h2, ↓reduceIte] at hcol
      have he₂' : (Sg.deleteEdges F).graph.Inc e₂ v := by
        simp [Graph.deleteEdges_inc, h2, he₂]
      exact False.elim (hγ.2.ne_zero_of_even hγ.1 he₂' hcol.symm)
    · simp only [h1, h2, ↓reduceIte] at hcol
      have he₁' : (Sg.deleteEdges F).graph.Inc e₁ v := by
        simp [Graph.deleteEdges_inc, h1, he₁]
      exact False.elim (hγ.2.ne_zero_of_even hγ.1 he₁' hcol)
    · simp only [h1, h2, ↓reduceIte] at hcol
      have he₁' : (Sg.deleteEdges F).graph.Inc e₁ v := by
        simp [Graph.deleteEdges_inc, h1, he₁]
      have he₂' : (Sg.deleteEdges F).graph.Inc e₂ v := by
        simp [Graph.deleteEdges_inc, h2, he₂]
      exact hγ.2.inj_at_vertex he₁' he₂' hcol
  · intro e x y hxy
    dsimp only [γ']
    by_cases heF : e ∈ F
    · simp [heF]
    · simp only [heF, ↓reduceIte]
      have hxy' : (Sg.deleteEdges F).graph.IsLink e x y := by
        simp [Graph.deleteEdges_isLink, heF, hxy]
      exact hγ.2.sign_compat hxy'

end ColoringAPI

/-- The chromatic index `χ'(Sg)` of a signed multigraph: the least `k : ℕ` for which `Sg`
admits a `k`-edge-coloring. -/
noncomputable def chromaticIndex {α : Type u} {β : Type v} (Sg : SignedGraph α β) : ℕ :=
  sInf {k : ℕ | ∃ γ, IsSignedEdgeColoring Sg k γ}

/-- Definitional unfolding of `chromaticIndex`. -/
theorem chromaticIndex_def {α : Type u} {β : Type v} (Sg : SignedGraph α β) :
    chromaticIndex Sg = sInf {k : ℕ | ∃ γ, IsSignedEdgeColoring Sg k γ} :=
  (rfl)

/-- If `Sg` has a `k`-edge-coloring, then `chromaticIndex Sg ≤ k`. -/
theorem chromaticIndex_le_of_isSignedEdgeColoring {α : Type u} {β : Type v}
    {Sg : SignedGraph α β} {k : ℕ} {γ : β → α → ℤ} (h : IsSignedEdgeColoring Sg k γ) :
    chromaticIndex Sg ≤ k :=
  Nat.sInf_le ⟨γ, h⟩

/-- Whenever `{k | ∃ γ, IsSignedEdgeColoring Sg k γ}` is nonempty, `chromaticIndex Sg` is
realized by a valid edge coloring. -/
theorem exists_isSignedEdgeColoring_chromaticIndex {α : Type u} {β : Type v}
    {Sg : SignedGraph α β} (hne : {k : ℕ | ∃ γ, IsSignedEdgeColoring Sg k γ}.Nonempty) :
    ∃ γ, IsSignedEdgeColoring Sg (chromaticIndex Sg) γ :=
  Nat.sInf_mem hne

/-- Any `k`-edge-coloring of a finite-edge signed multigraph requires at least `d_G(v)` colors. -/
theorem incidenceCount_le_of_isSignedEdgeColoring {α : Type u} {β : Type v}
    {Sg : SignedGraph α β} [Finite E(Sg.graph)] {k : ℕ} {γ : β → α → ℤ}
    (hγ : IsSignedEdgeColoring Sg k γ) (v : α) :
    Sg.graph.incidenceCount v ≤ k := by
  classical
  have _ : Fintype (Sg.graph.incidenceSet v) := (Sg.graph.finite_incidenceSet v).fintype
  have hinj : Function.Injective (fun e : Sg.graph.incidenceSet v ↦
      (⟨γ e.1 v, hγ.mem_colorSet e.2⟩ : colorSet k)) := by
    intro e₁ e₂ h
    exact Subtype.ext (hγ.inj_at_vertex e₁.2 e₂.2 (congrArg Subtype.val h))
  rw [Sg.graph.incidenceCount_def, ← Nat.card_coe_set_eq, ← card_colorSet k,
    ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ hinj

/-- For any finite signed multigraph admitting a coloring, `Δ(G) ≤ χ'(Sg)`. -/
theorem maxIncidenceCount_le_chromaticIndex {α : Type u} {β : Type v}
    {Sg : SignedGraph α β} [Finite V(Sg.graph)] [Finite E(Sg.graph)]
    (hne : {k : ℕ | ∃ γ, IsSignedEdgeColoring Sg k γ}.Nonempty) :
    Sg.graph.maxIncidenceCount ≤ chromaticIndex Sg := by
  obtain ⟨γ, hγ⟩ := exists_isSignedEdgeColoring_chromaticIndex hne
  rw [Sg.graph.maxIncidenceCount_le_iff]
  intro v _
  exact incidenceCount_le_of_isSignedEdgeColoring hγ v

/-! ### Present and missing color sets at vertices -/

/-- The finite set `C_γ(v)` of colors appearing on half-edges incident with `v`. -/
noncomputable def presentColors {α : Type u} {β : Type v}
    (G : Graph α β) (γ : β → α → ℤ) (v : α) : Finset ℤ := by
  classical
  by_cases hfin : (G.incidenceSet v).Finite
  · exact hfin.toFinset.image (fun e ↦ γ e v)
  · exact ∅

/-- Definitional unfolding of `presentColors` when `(G.incidenceSet v).Finite`. -/
theorem presentColors_def {α : Type u} {β : Type v}
    (G : Graph α β) (γ : β → α → ℤ) (v : α) :
    presentColors G γ v =
      @dite _ (G.incidenceSet v).Finite (Classical.propDecidable _)
        (fun hfin ↦ hfin.toFinset.image (fun e ↦ γ e v)) (fun _ ↦ ∅) :=
  (rfl)

/-- The finite set `\overline{C}_γ(v) = M_k \setminus C_γ(v)` of colors missing at `v`. -/
noncomputable def missingColors {α : Type u} {β : Type v}
    (G : Graph α β) (k : ℕ) (γ : β → α → ℤ) (v : α) : Finset ℤ :=
  colorSet k \ presentColors G γ v

/-- Definitional unfolding of `missingColors`. -/
theorem missingColors_def {α : Type u} {β : Type v}
    (G : Graph α β) (k : ℕ) (γ : β → α → ℤ) (v : α) :
    missingColors G k γ v = colorSet k \ presentColors G γ v :=
  (rfl)

section PresentMissing

variable {α : Type u} {β : Type v} {G : Graph α β} {Sg : SignedGraph α β}
variable {k : ℕ} {γ γ₁ γ₂ : β → α → ℤ} {e₀ : β} {v : α} {z : ℤ}

/-- Characterization of membership in `presentColors` when `E(G)` is finite. -/
theorem mem_presentColors_iff [Finite E(G)] :
    z ∈ presentColors G γ v ↔ ∃ e, G.Inc e v ∧ γ e v = z := by
  classical
  rw [presentColors_def, dite_eq_left (G.finite_incidenceSet v), Finset.mem_image]
  simp only [Set.Finite.mem_toFinset, Graph.mem_incidenceSet]

/-- Characterization of membership in `missingColors` when `E(G)` is finite. -/
theorem mem_missingColors_iff [Finite E(G)] :
    z ∈ missingColors G k γ v ↔ z ∈ colorSet k ∧ ∀ e, G.Inc e v → γ e v ≠ z := by
  rw [missingColors_def, Finset.mem_sdiff, mem_presentColors_iff]
  push Not
  rfl

/-- Every missing color at a vertex belongs to `colorSet k`. -/
theorem mem_colorSet_of_mem_missingColors (hz : z ∈ missingColors G k γ v) :
    z ∈ colorSet k :=
  (Finset.mem_sdiff.mp hz).1

/-- When `k` is even, every missing color at a vertex is nonzero. -/
theorem ne_zero_of_mem_missingColors_of_even (hk : Even k) (hz : z ∈ missingColors G k γ v) :
    z ≠ 0 :=
  ne_zero_of_mem_colorSet_of_even hk (mem_colorSet_of_mem_missingColors hz)

/-- A color in `colorSet k` is missing at `v` iff it is not present at `v`. -/
theorem mem_missingColors_iff_notMem_presentColors (hz : z ∈ colorSet k) :
    z ∈ missingColors G k γ v ↔ z ∉ presentColors G γ v := by
  rw [missingColors_def, Finset.mem_sdiff, and_iff_right hz]

/-- Every present color at `v` belongs to `colorSet k`. -/
theorem presentColors_subset_colorSet [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring Sg k γ) (v : α) :
    presentColors Sg.graph γ v ⊆ colorSet k := by
  intro z hz
  obtain ⟨e, hev, rfl⟩ := mem_presentColors_iff.mp hz
  exact hγ.mem_colorSet hev

/-- If two half-edge colorings agree on all edges incident to `v`, their present color sets at `v`
coincide. -/
theorem presentColors_eq_of_agree (h : ∀ e, G.Inc e v → γ₁ e v = γ₂ e v) :
    presentColors G γ₁ v = presentColors G γ₂ v := by
  classical
  rw [presentColors_def, presentColors_def]
  split_ifs with hfin
  · refine Finset.image_congr fun e he ↦ h e ?_
    exact (hfin.mem_toFinset.mp he)
  · rfl

/-- If two half-edge colorings agree on all edges incident to `v`, their missing color sets at `v`
coincide. -/
theorem missingColors_eq_of_agree (h : ∀ e, G.Inc e v → γ₁ e v = γ₂ e v) :
    missingColors G k γ₁ v = missingColors G k γ₂ v := by
  rw [missingColors_def, missingColors_def, presentColors_eq_of_agree h]

/-- In a valid coloring, an edge incident with `v` contributes its color at `v` to `presentColors`.
-/
theorem IsSignedEdgeColoring.mem_presentColors_of_inc [Finite E(Sg.graph)]
    (_ : IsSignedEdgeColoring Sg k γ) {e : β} (hev : Sg.graph.Inc e v) :
    γ e v ∈ presentColors Sg.graph γ v :=
  mem_presentColors_iff.mpr ⟨e, hev, rfl⟩

/-- In a valid coloring, any present color at `v` is realized by a unique incident edge. -/
theorem IsSignedEdgeColoring.existsUnique_edge_of_mem_presentColors [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring Sg k γ) (hz : z ∈ presentColors Sg.graph γ v) :
    ∃! e, Sg.graph.Inc e v ∧ γ e v = z := by
  obtain ⟨e, hev, rfl⟩ := mem_presentColors_iff.mp hz
  exact ⟨e, ⟨hev, rfl⟩, fun e' ⟨he'v, hcol⟩ ↦ hγ.inj_at_vertex he'v hev hcol⟩

/-- Deleting edges preserves finiteness of the edge set. -/
theorem finite_edgeSet_graph_deleteEdges [Finite E(G)] (F : Set β) :
    Finite E(G.deleteEdges F) :=
  Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp inferInstance).subset
    Graph.deleteEdges_le.edgeSet_mono)

/-- Deleting edges from a signed multigraph preserves finiteness of its edge set. -/
theorem finite_edgeSet_deleteEdges [Finite E(Sg.graph)] (F : Set β) :
    Finite E((Sg.deleteEdges F).graph) := by
  rw [SignedGraph.graph_deleteEdges]
  exact finite_edgeSet_graph_deleteEdges F

/-- Extending a `k`-edge-coloring of `Sg - e₀` to `Sg` by coloring `e₀ = u v₀` with `a` at `u`
and `-σ(e₀) a` at `v₀`. -/
theorem IsSignedEdgeColoring.extend_single_edge_missing [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {u v₀ : α} {a : ℤ}
    (hγ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ)
    (hlink : Sg.graph.IsLink e₀ u v₀)
    (ha_u : a ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ u)
    (ha_v : -(signToInt (Sg.sign e₀)) * a ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ v₀) :
    ∃ γ', IsSignedEdgeColoring Sg k γ' := by
  have _ : Finite E(Sg.graph.deleteEdges {e₀}) := finite_edgeSet_graph_deleteEdges {e₀}
  exact hγ.extend_single_edge hlink (mem_colorSet_of_mem_missingColors ha_u)
    (mem_missingColors_iff.mp ha_u).2 (mem_missingColors_iff.mp ha_v).2

/-- Extending a zero-free `k`-edge-coloring of `Sg - e₀` to `Sg` using missing colors `a` at `u`
and `-σ(e₀) a` at `v₀`. -/
theorem IsZeroFreeSignedEdgeColoring.extend_single_edge_missing [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {u v₀ : α} {a : ℤ}
    (hγ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ)
    (hlink : Sg.graph.IsLink e₀ u v₀)
    (ha_u : a ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ u)
    (ha_v : -(signToInt (Sg.sign e₀)) * a ∈ missingColors (Sg.graph.deleteEdges {e₀}) k γ v₀) :
    ∃ γ', IsZeroFreeSignedEdgeColoring Sg k γ' := by
  obtain ⟨γ', hγ'⟩ := hγ.2.extend_single_edge_missing hlink ha_u ha_v
  exact ⟨γ', hγ.1, hγ'⟩

/-- In a valid `k`-edge-coloring, `|C_γ(v)| = d_G(v)`. -/
theorem card_presentColors_eq_incidenceCount [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring Sg k γ) (v : α) :
    (presentColors Sg.graph γ v).card = Sg.graph.incidenceCount v := by
  classical
  rw [presentColors_def, dite_eq_left (Sg.graph.finite_incidenceSet v),
    Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hcol ↦
      hγ.inj_at_vertex ((Sg.graph.finite_incidenceSet v).mem_toFinset.mp he₁)
        ((Sg.graph.finite_incidenceSet v).mem_toFinset.mp he₂) hcol),
    Sg.graph.incidenceCount_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- In a valid `k`-edge-coloring, `|\overline{C}_γ(v)| = k - d_G(v)`. -/
theorem card_missingColors_eq [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring Sg k γ) (v : α) :
    (missingColors Sg.graph k γ v).card = k - Sg.graph.incidenceCount v := by
  rw [missingColors_def, Finset.card_sdiff_of_subset (presentColors_subset_colorSet hγ v),
    card_colorSet, card_presentColors_eq_incidenceCount hγ v]

/-- After deleting a single edge `e₀` incident with `u`, the number of missing colors at `u`
is `k + 1 - d_G(u)`. -/
theorem card_missingColors_deleteEdges_singleton_of_inc_eq_sub [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ) {u : α} (hu : Sg.graph.Inc e₀ u) :
    (missingColors (Sg.graph.deleteEdges {e₀}) k γ u).card =
      k + 1 - Sg.graph.incidenceCount u := by
  have _ : Finite E((Sg.deleteEdges {e₀}).graph) := finite_edgeSet_deleteEdges {e₀}
  have hfin : (Sg.graph.incidenceSet u).Finite := Sg.graph.finite_incidenceSet u
  have hdel := Sg.graph.incidenceCount_deleteEdges_add_ncard_inter {e₀} u hfin
  have hinter : Sg.graph.incidenceSet u ∩ {e₀} = {e₀} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hu)
  rw [hinter, Set.ncard_singleton] at hdel
  have hcard := card_missingColors_eq hγ u
  simp only [SignedGraph.graph_deleteEdges] at hcard
  have hpos : 1 ≤ Sg.graph.incidenceCount u := by omega
  rw [← SignedGraph.graph_deleteEdges Sg {e₀}, SignedGraph.graph_deleteEdges, hcard]
  omega

/-- After deleting a single edge `e₀` incident with `u`, when `d_G(u) ≤ k`, the number of
missing colors at `u` is `k - d_G(u) + 1`. -/
theorem card_missingColors_deleteEdges_singleton_of_inc [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ) {u : α} (hu : Sg.graph.Inc e₀ u)
    (hdeg : Sg.graph.incidenceCount u ≤ k) :
    (missingColors (Sg.graph.deleteEdges {e₀}) k γ u).card =
      k - Sg.graph.incidenceCount u + 1 := by
  rw [card_missingColors_deleteEdges_singleton_of_inc_eq_sub hγ hu]
  omega

/-- After deleting a single edge `e₀`, any vertex `v` has at least `k - d_G(v)` missing colors. -/
theorem card_missingColors_deleteEdges_singleton_ge [Finite E(Sg.graph)]
    (hγ : IsSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ) (v : α) :
    k - Sg.graph.incidenceCount v ≤ (missingColors (Sg.graph.deleteEdges {e₀}) k γ v).card := by
  have _ : Finite E((Sg.deleteEdges {e₀}).graph) := finite_edgeSet_deleteEdges {e₀}
  rw [← SignedGraph.graph_deleteEdges Sg {e₀}, card_missingColors_eq hγ v,
    SignedGraph.graph_deleteEdges]
  have hle : (Sg.graph.deleteEdges {e₀}).incidenceCount v ≤ Sg.graph.incidenceCount v := by
    rw [Graph.incidenceCount_deleteEdges, Sg.graph.incidenceCount_def]
    exact Set.ncard_le_ncard Set.sdiff_subset (Sg.graph.finite_incidenceSet v)
  omega

end PresentMissing

/-! ### Maximum-degree vertices, independent sets, and the even bound `q(G)` -/

/-- The set `V_Δ(G) = {v ∈ V(G) : d_G(v) = Δ(G)}` of maximum-degree vertices of `G`. -/
def maxDegreeVertices {α : Type u} {β : Type v} (G : Graph α β) : Set α :=
  {v ∈ V(G) | G.incidenceCount v = G.maxIncidenceCount}

/-- Definitional unfolding of `maxDegreeVertices`. -/
theorem maxDegreeVertices_def {α : Type u} {β : Type v} (G : Graph α β) :
    maxDegreeVertices G = {v ∈ V(G) | G.incidenceCount v = G.maxIncidenceCount} :=
  (rfl)

/-- Membership characterization for `maxDegreeVertices`. -/
@[simp]
theorem mem_maxDegreeVertices_iff {α : Type u} {β : Type v} {G : Graph α β} {v : α} :
    v ∈ maxDegreeVertices G ↔ v ∈ V(G) ∧ G.incidenceCount v = G.maxIncidenceCount :=
  (Iff.rfl)

/-- A set of vertices `S` is independent in `G` if no edge of `G` has both endpoints in `S`. -/
def IsIndependentVertexSet {α : Type u} {β : Type v} (G : Graph α β) (S : Set α) : Prop :=
  ∀ ⦃e : β⦄ ⦃x y : α⦄, G.IsLink e x y → x ∈ S → y ∈ S → False

/-- Definitional unfolding of `IsIndependentVertexSet`. -/
theorem isIndependentVertexSet_def {α : Type u} {β : Type v} (G : Graph α β) (S : Set α) :
    IsIndependentVertexSet G S ↔ ∀ ⦃e : β⦄ ⦃x y : α⦄, G.IsLink e x y → x ∈ S → y ∈ S → False :=
  (Iff.rfl)

/-- The least even integer at least `Δ(G) + μ(G)`: `q(G) = 2 ⌈(Δ(G) + μ(G)) / 2⌉`. -/
noncomputable def ceilEvenBound {α : Type u} {β : Type v} (G : Graph α β) : ℕ :=
  2 * ((G.maxIncidenceCount + G.maxMultiplicity + 1) / 2)

/-- Definitional unfolding of `ceilEvenBound`. -/
theorem ceilEvenBound_def {α : Type u} {β : Type v} (G : Graph α β) :
    ceilEvenBound G = 2 * ((G.maxIncidenceCount + G.maxMultiplicity + 1) / 2) :=
  (rfl)

/-- `ceilEvenBound G` is always even. -/
theorem even_ceilEvenBound {α : Type u} {β : Type v} (G : Graph α β) :
    Even (ceilEvenBound G) :=
  ⟨(G.maxIncidenceCount + G.maxMultiplicity + 1) / 2, by rw [ceilEvenBound_def]; omega⟩

/-- `Δ(G) + μ(G) ≤ ceilEvenBound G`. -/
theorem le_ceilEvenBound {α : Type u} {β : Type v} (G : Graph α β) :
    G.maxIncidenceCount + G.maxMultiplicity ≤ ceilEvenBound G := by
  rw [ceilEvenBound_def]
  omega

/-- Any even integer `k ≥ Δ(G) + μ(G)` satisfies `ceilEvenBound G ≤ k`. -/
theorem ceilEvenBound_le_of_even {α : Type u} {β : Type v} (G : Graph α β) {k : ℕ}
    (hk : Even k) (hle : G.maxIncidenceCount + G.maxMultiplicity ≤ k) :
    ceilEvenBound G ≤ k := by
  rw [ceilEvenBound_def]
  obtain ⟨r, rfl⟩ := hk
  omega

/-- `ceilEvenBound` is monotone under the subgraph order `H ≤ G`. -/
theorem ceilEvenBound_mono {α : Type u} {β : Type v} {H G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hHG : H ≤ G) :
    ceilEvenBound H ≤ ceilEvenBound G := by
  have hV : Finite V(H) := Set.finite_coe_iff.mpr
    ((Set.finite_coe_iff.mp inferInstance).subset hHG.vertexSet_mono)
  have hΔ : H.maxIncidenceCount ≤ G.maxIncidenceCount := Graph.maxIncidenceCount_ofLE hHG
  have hμ : H.maxMultiplicity ≤ G.maxMultiplicity := by
    rw [H.maxMultiplicity_le_iff]
    intro x _ y _
    exact (Graph.edgeMultiplicity_mono hHG (Set.finite_coe_iff.mp inferInstance) x y).trans
      (G.edgeMultiplicity_le_maxMultiplicity x y)
  rw [ceilEvenBound_def, ceilEvenBound_def]
  omega

/-- If `G` has at least one edge, then `2 ≤ ceilEvenBound G`. -/
theorem two_le_ceilEvenBound_of_nonempty_edgeSet {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hne : E(G).Nonempty) :
    2 ≤ ceilEvenBound G := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have h1 : 1 ≤ G.incidenceCount x := by
    rw [G.incidenceCount_def]
    exact (Set.ncard_pos (G.finite_incidenceSet x)).mpr ⟨e, hxy.inc_left⟩
  have h2 : 1 ≤ G.edgeMultiplicity x y := by
    rw [G.edgeMultiplicity_def]
    exact (Set.ncard_pos (G.finite_linkEdgeSet (Set.finite_coe_iff.mp inferInstance) x y)).mpr
      ⟨e, (G.mem_linkEdgeSet_iff x y e).mpr hxy⟩
  have hΔ : 1 ≤ G.maxIncidenceCount := h1.trans (G.incidenceCount_le_maxIncidenceCount x)
  have hμ : 1 ≤ G.maxMultiplicity := h2.trans (G.edgeMultiplicity_le_maxMultiplicity x y)
  rw [ceilEvenBound_def]
  omega

end Papers.arxiv_2609_33108
