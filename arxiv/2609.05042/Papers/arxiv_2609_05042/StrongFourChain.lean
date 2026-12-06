module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "$L_2$ Turán Problems for
   Small Tournaments and Stability", arXiv:2609.05042, https://arxiv.org/abs/2609.05042.
   Original paper copyright (c) 2026 Daniel Iľkovič, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2609_05042.Defs
public import PaperLib.Combinatorics.Digraph.Semicomplete

/-!
# Vertex Cloning, Semicomplete Quotient, and Macroscopic $T_3$-Block Chains for $R_4$

This module formalizes the extremality predicate, vertex-cloning second-difference identity,
semicomplete quotient, Camion--Moon component bound, and macroscopic $T_3$-block-chain
decomposition for the strongly connected $4$-vertex self-converse tournament $R_4$
(`r4Tournament`) from `arXiv:2609.05042`, proved under standard Lean axioms:

1. **Extremality characterization (`IsR4Extremal`)**:
   characterizing loopless $R_4$-free maximizers of `outDegreeSqSum` on any `m`-element finite
   vertex type via `exL2Out m r4Tournament` and digraph isomorphisms.
2. **Vertex cloning, second-difference identity, and the semicomplete quotient**:
   `cloneVertex D u v`, preservation of looplessness and $R_4$-freeness, the exact pure-`ℕ`
   degree-square sum identity
   `outDegreeSqSum (cloneVertex D u v) + outDegreeSqSum (cloneVertex D v u) =
     2 * outDegreeSqSum D + 2 * #{x : V | ¬ (D.Adj x u ↔ D.Adj x v)}`,
   in-neighborhood equality on non-adjacent pairs (`IsR4Extremal.inNeighborSet_eq_of_nonadj`),
   equivalence of non-adjacency (`IsR4Extremal.equivalence_nonadj`), the semicomplete $R_4$-free
   quotient `semicompleteQuotient`, and the degree-preserving blow-up `extremalBlowup`.
3. **Camion--Moon component bound and macroscopic $T_3$-block chains**:
   bounding every strongly connected component of a semicomplete $R_4$-free digraph to size at most
   `3` (`card_scc_le_three_of_isSemicomplete_isFree_r4`), defining `turanBlockChain sizes`, and
   proving via strict part-balancing (`(a + b + 4 * c + 4 * W) * (a - b - 1) > 0` for `b + 2 ≤ a`)
   that `extremalBlowup` is isomorphic to `turanBlockChain sizes` for positive block sizes summing
   to `Fintype.card V`.

## Main declarations

- `Papers.arxiv_2609_05042.IsR4Extremal`, `isR4Extremal_iff_outDegreeSqSum_eq_exL2Out`,
  `Iso.isR4Extremal_iff`
- `Papers.arxiv_2609_05042.cloneVertex`, `outDegreeSqSum_cloneVertex_add`,
  `IsR4Extremal.inNeighborSet_eq_of_nonadj`, `IsR4Extremal.equivalence_nonadj`,
  `semicompleteQuotient`, `extremalBlowup`
- `Papers.arxiv_2609_05042.card_scc_le_three_of_isSemicomplete_isFree_r4`, `turanBlockChain`,
  `IsR4Extremal.exists_block_decomposition`

## Source correspondence

- `main__5_.tex`:
  - Section 5, Part 1 (lines 394–404): `cloneVertex`, `outDegreeSqSum_cloneVertex_add`,
    `IsR4Extremal.inNeighborSet_eq_of_nonadj`, `IsR4Extremal.equivalence_nonadj`,
    `semicompleteQuotient`, `extremalBlowup`.
  - Section 5, Part 2 (lines 405–417): `card_scc_le_three_of_isSemicomplete_isFree_r4`,
    `turanBlockChain`, `IsR4Extremal.exists_block_decomposition`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2609_05042

/-! ### 1. Extremality Predicate for $R_4$-Free Digraphs -/

section ExtremalPredicate

/-- A finite digraph `D` on `V` is $R_4$-extremal if it is loopless, `r4Tournament`-free, and
maximizes `outDegreeSqSum` among all loopless `r4Tournament`-free digraphs on `V`. -/
def IsR4Extremal {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsLoopless ∧ r4Tournament.IsFree D ∧
    ∀ D' : Digraph V, D'.IsLoopless → r4Tournament.IsFree D' →
      outDegreeSqSum D' ≤ outDegreeSqSum D

/-- Definitional unfolding of `IsR4Extremal`. -/
lemma isR4Extremal_def {V : Type*} [Fintype V] (D : Digraph V) :
    IsR4Extremal D =
      (D.IsLoopless ∧ r4Tournament.IsFree D ∧
        ∀ D' : Digraph V, D'.IsLoopless → r4Tournament.IsFree D' →
          outDegreeSqSum D' ≤ outDegreeSqSum D) := by rfl

/-- Every $R_4$-extremal digraph is loopless. -/
theorem IsR4Extremal.isLoopless {V : Type*} [Fintype V] {D : Digraph V} (h : IsR4Extremal D) :
    D.IsLoopless := h.1

/-- Every $R_4$-extremal digraph is `r4Tournament`-free. -/
theorem IsR4Extremal.isFree {V : Type*} [Fintype V] {D : Digraph V} (h : IsR4Extremal D) :
    r4Tournament.IsFree D := h.2.1

/-- Every loopless `r4Tournament`-free digraph on `V` has `outDegreeSqSum` at most that of an
$R_4$-extremal digraph on `V`. -/
theorem IsR4Extremal.outDegreeSqSum_le {V : Type*} [Fintype V] {D D' : Digraph V}
    (h : IsR4Extremal D) (hloop : D'.IsLoopless) (hfree : r4Tournament.IsFree D') :
    outDegreeSqSum D' ≤ outDegreeSqSum D := h.2.2 D' hloop hfree

private lemma isR4Extremal_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) (h₁ : IsR4Extremal D₁) :
    IsR4Extremal D₂ := by
  refine ⟨φ.isLoopless_iff.mp h₁.isLoopless, ?_, fun D₂' hloop' hfree' ↦ ?_⟩
  · rw [Digraph.isFree_iff, ← φ.containsCopy_iff_right]
    exact Digraph.isFree_iff.mp h₁.isFree
  · let η := D₂'.isoMapEquiv φ.toEquiv.symm
    have hl : (D₂'.mapEquiv φ.toEquiv.symm).IsLoopless := η.isLoopless_iff.mp hloop'
    have hf : r4Tournament.IsFree (D₂'.mapEquiv φ.toEquiv.symm) := by
      rw [Digraph.isFree_iff, ← η.containsCopy_iff_right]
      exact Digraph.isFree_iff.mp hfree'
    calc
      outDegreeSqSum D₂' = outDegreeSqSum (D₂'.mapEquiv φ.toEquiv.symm) := outDegreeSqSum_iso_eq η
      _ ≤ outDegreeSqSum D₁ := h₁.outDegreeSqSum_le hl hf
      _ = outDegreeSqSum D₂ := outDegreeSqSum_iso_eq φ

/-- Digraph isomorphisms preserve and reflect $R_4$-extremality. -/
theorem Iso.isR4Extremal_iff {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    IsR4Extremal D₁ ↔ IsR4Extremal D₂ :=
  ⟨isR4Extremal_of_iso φ, isR4Extremal_of_iso φ.symm⟩

private lemma hasArc_r4Tournament : ∃ u v : Fin 4, r4Tournament.Adj u v :=
  ⟨0, 1, by decide⟩

/-- On an `m`-element finite vertex type `V`, `D` is $R_4$-extremal if and only if `D` is loopless,
`r4Tournament`-free, and satisfies `outDegreeSqSum D = exL2Out m r4Tournament`. -/
theorem isR4Extremal_iff_outDegreeSqSum_eq_exL2Out {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) {D : Digraph V} :
    IsR4Extremal D ↔
      D.IsLoopless ∧ r4Tournament.IsFree D ∧ outDegreeSqSum D = exL2Out m r4Tournament := by
  refine ⟨fun h ↦ ⟨h.isLoopless, h.isFree, ?_⟩, fun ⟨hloop, hfree, heq⟩ ↦ ⟨hloop, hfree, ?_⟩⟩
  · apply le_antisymm (outDegreeSqSum_le_exL2Out hcard h.isLoopless h.isFree)
    obtain ⟨D₀, hD₀_loop, hD₀_free, hD₀_eq⟩ :=
      exists_loopless_isFree_outDegreeSqSum_eq_exL2Out_of_exists_adj m hasArc_r4Tournament
    let e : Fin m ≃ V := Fintype.equivOfCardEq ((Fintype.card_fin m).trans hcard.symm)
    let η : D₀.Iso (D₀.mapEquiv e) := D₀.isoMapEquiv e
    have hl : (D₀.mapEquiv e).IsLoopless := η.isLoopless_iff.mp hD₀_loop
    have hf : r4Tournament.IsFree (D₀.mapEquiv e) := by
      rw [Digraph.isFree_iff, ← η.containsCopy_iff_right]
      exact Digraph.isFree_iff.mp hD₀_free
    calc
      exL2Out m r4Tournament = outDegreeSqSum D₀ := hD₀_eq.symm
      _ = outDegreeSqSum (D₀.mapEquiv e) := outDegreeSqSum_iso_eq η
      _ ≤ outDegreeSqSum D := h.outDegreeSqSum_le hl hf
  · exact fun _ hloop' hfree' ↦ heq ▸ outDegreeSqSum_le_exL2Out hcard hloop' hfree'

/-- Existence of an $R_4$-extremal digraph on `Fin m` for every `m : ℕ`. -/
theorem exists_isR4Extremal_fin (m : ℕ) : ∃ D : Digraph (Fin m), IsR4Extremal D := by
  obtain ⟨D, hloop, hfree, heq⟩ :=
    exists_loopless_isFree_outDegreeSqSum_eq_exL2Out_of_exists_adj m hasArc_r4Tournament
  exact ⟨D, (isR4Extremal_iff_outDegreeSqSum_eq_exL2Out (Fintype.card_fin m)).mpr
    ⟨hloop, hfree, heq⟩⟩

end ExtremalPredicate

/-! ### 2. Part 1: Vertex Cloning, Second-Difference Identity, and Semicomplete Quotient -/

section CloningAndQuotient

/-- Clone vertex `v`'s neighborhoods onto vertex `u` in `D`, deleting any loop at `u`:
out-arcs from `u` become `{y ≠ u | D.Adj v y}`, in-arcs to `u` become `{x ≠ u | D.Adj x v}`, and
all arcs not incident to `u` remain unchanged. -/
def cloneVertex {V : Type*} (D : Digraph V) (u v : V) : Digraph V where
  Adj x y :=
    (x = u ∧ y ≠ u ∧ D.Adj v y) ∨
      (x ≠ u ∧ y = u ∧ D.Adj x v) ∨
      (x ≠ u ∧ y ≠ u ∧ D.Adj x y)

/-- Definitional unfolding of `cloneVertex`. -/
lemma cloneVertex_def {V : Type*} (D : Digraph V) (u v : V) :
    cloneVertex D u v =
      ⟨fun x y ↦
        (x = u ∧ y ≠ u ∧ D.Adj v y) ∨
          (x ≠ u ∧ y = u ∧ D.Adj x v) ∨
          (x ≠ u ∧ y ≠ u ∧ D.Adj x y)⟩ := by rfl

/-- Conditional `if`-characterization of adjacency in `cloneVertex D u v`. -/
@[simp, grind =] theorem cloneVertex_adj {V : Type*} [DecidableEq V] (D : Digraph V)
    (u v x y : V) :
    (cloneVertex D u v).Adj x y ↔
      if x = u then y ≠ u ∧ D.Adj v y else if y = u then D.Adj x v else D.Adj x y := by
  rw [cloneVertex_def]; split_ifs <;> tauto

/-- Outgoing arcs from `u` in `cloneVertex D u v`. -/
theorem cloneVertex_adj_self_left {V : Type*} (D : Digraph V) (u v y : V) :
    (cloneVertex D u v).Adj u y ↔ y ≠ u ∧ D.Adj v y := by rw [cloneVertex_def]; tauto

/-- Incoming arcs to `u` from `x ≠ u` in `cloneVertex D u v`. -/
theorem cloneVertex_adj_self_right {V : Type*} (D : Digraph V) {u x : V} (v : V) (hx : x ≠ u) :
    (cloneVertex D u v).Adj x u ↔ D.Adj x v := by rw [cloneVertex_def]; tauto

/-- Arcs avoiding `u` in `cloneVertex D u v` coincide with those of `D`. -/
theorem cloneVertex_adj_of_ne {V : Type*} (D : Digraph V) {u x y : V} (v : V)
    (hx : x ≠ u) (hy : y ≠ u) :
    (cloneVertex D u v).Adj x y ↔ D.Adj x y := by rw [cloneVertex_def]; tauto

/-- Vertex cloning preserves looplessness. -/
theorem isLoopless_cloneVertex {V : Type*} {D : Digraph V} (hD : D.IsLoopless) (u v : V) :
    (cloneVertex D u v).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro x hx; rw [cloneVertex_def] at hx
  rcases hx with ⟨hxu, hne, -⟩ | ⟨hne, hxu, -⟩ | ⟨-, -, hxx⟩
  exacts [hne hxu, hne hxu, hD.not_adj_self x hxx]

/-- In `cloneVertex D u v`, there is no arc `u → v` whenever `D` is loopless. -/
theorem not_adj_cloneVertex_pair {V : Type*} {D : Digraph V} (hD : D.IsLoopless) (u v : V) :
    ¬ (cloneVertex D u v).Adj u v := by
  rw [cloneVertex_adj_self_left]; exact fun ⟨_, hvv⟩ ↦ hD.not_adj_self v hvv

/-- In `cloneVertex D u v`, there is no arc `v → u` whenever `D` is loopless. -/
theorem not_adj_cloneVertex_pair_rev {V : Type*} {D : Digraph V} (hD : D.IsLoopless) (u v : V) :
    ¬ (cloneVertex D u v).Adj v u := by
  by_cases hvu : v = u
  · exact hvu ▸ (isLoopless_cloneVertex hD v v).not_adj_self v
  · rw [cloneVertex_adj_self_right D v hvu]; exact hD.not_adj_self v

/-- Cloning any vertex onto another in a loopless digraph preserves `r4Tournament`-freeness. -/
theorem isFree_r4Tournament_cloneVertex {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    (u v : V) (hfree : r4Tournament.IsFree D) :
    r4Tournament.IsFree (cloneVertex D u v) := by
  classical
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]; rintro ⟨f⟩
  let g : Fin 4 → V := fun i ↦ if f i = u then v else f i
  have hginj : Injective g := by
    intro i j hij; by_contra hne
    have hfi_ne_fj : f i ≠ f j := f.injective.ne hne
    have hpair : (f i = u ∧ f j = v) ∨ (f i = v ∧ f j = u) := by
      dsimp only [g] at hij
      by_cases hiu : f i = u <;> by_cases hju : f j = u
      · exact absurd (hiu.trans hju.symm) hfi_ne_fj
      · simp only [hiu, hju, ↓reduceIte] at hij; exact .inl ⟨hiu, hij.symm⟩
      · simp only [hiu, hju, ↓reduceIte] at hij; exact .inr ⟨hij, hju⟩
      · simp only [hiu, hju, ↓reduceIte] at hij; exact absurd hij hfi_ne_fj
    rcases isTournament_r4Tournament.adj_or_adj hne with hadj | hadj
    · have hclone := f.map_adj hadj
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hclone; exact not_adj_cloneVertex_pair hD u v hclone
      · rw [h1, h2] at hclone; exact not_adj_cloneVertex_pair_rev hD u v hclone
    · have hclone := f.map_adj hadj
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hclone; exact not_adj_cloneVertex_pair_rev hD u v hclone
      · rw [h1, h2] at hclone; exact not_adj_cloneVertex_pair hD u v hclone
  have hgmap : ∀ {i j : Fin 4}, r4Tournament.Adj i j → D.Adj (g i) (g j) := by
    intro i j hij
    have hfi_ne_fj : f i ≠ f j := f.injective.ne (isLoopless_r4Tournament.ne_of_adj hij)
    have hclone := (cloneVertex_adj D u v (f i) (f j)).mp (f.map_adj hij)
    dsimp only [g]; split_ifs at hclone ⊢ with hiu hju
    exacts [absurd (hiu.trans hju.symm) hfi_ne_fj, hclone.2, hclone, hclone]
  exact (Digraph.isFree_iff.mp hfree) ⟨⟨⟨g, hgmap⟩, hginj⟩⟩

private lemma outDegree_cloneVertex_self {V : Type*} [Fintype V] {D : Digraph V}
    {u v : V} (hvu : ¬ D.Adj v u) :
    (cloneVertex D u v).outDegree u = D.outDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]; congr 1; ext y
  simp only [Digraph.mem_outNeighborSet_iff, cloneVertex_adj_self_left]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hyu ↦ hvu (hyu ▸ h), h⟩⟩

private lemma outDegree_cloneVertex_target {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {u v : V} (hne : u ≠ v) (hvu : ¬ D.Adj v u) :
    (cloneVertex D u v).outDegree v = D.outDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]; congr 1; ext y
  simp only [Digraph.mem_outNeighborSet_iff]
  by_cases hyu : y = u
  · subst hyu; rw [cloneVertex_adj_self_right D v hne.symm]
    exact ⟨fun hvv ↦ (hD.not_adj_self v hvv).elim, fun h ↦ (hvu h).elim⟩
  · exact cloneVertex_adj_of_ne D v hne.symm hyu

/-- **Exact pure-`ℕ` clone degree-square sum identity**: for any distinct non-adjacent pair
`u, v` in a finite loopless digraph `D`, summing `outDegreeSqSum` over `cloneVertex D u v` and
`cloneVertex D v u` yields `2 * outDegreeSqSum D + 2 * #{x : V | ¬ (D.Adj x u ↔ D.Adj x v)}`. -/
theorem outDegreeSqSum_cloneVertex_add {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (hD : D.IsLoopless) {u v : V} (hne : u ≠ v)
    (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) :
    outDegreeSqSum (cloneVertex D u v) + outDegreeSqSum (cloneVertex D v u) =
      2 * outDegreeSqSum D + 2 * #{x : V | ¬ (D.Adj x u ↔ D.Adj x v)} := by
  classical
  let R : Finset V := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  have hsplit : ∀ f : V → ℕ, ∑ x : V, f x = f u + (f v + ∑ x ∈ R, f x) := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) f hv_mem]
  have hdu₁ := outDegree_cloneVertex_self hvu
  have hdv₁ := outDegree_cloneVertex_target hD hne hvu
  have hdv₂ := outDegree_cloneVertex_self huv
  have hdu₂ := outDegree_cloneVertex_target hD hne.symm huv
  have hdeg_other : ∀ x ∈ R,
      ((cloneVertex D u v).outDegree x) ^ 2 + ((cloneVertex D v u).outDegree x) ^ 2 =
        2 * (D.outDegree x) ^ 2 + 2 * (if ¬ (D.Adj x u ↔ D.Adj x v) then 1 else 0) := by
    intro x hx
    have hxv_ne : x ≠ v := (Finset.mem_erase.mp hx).1
    have hxu_ne : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hout_split : ∀ G : Digraph V, [DecidableRel G.Adj] →
        G.outDegree x =
          (if G.Adj x u then 1 else 0) +
            ((if G.Adj x v then 1 else 0) + ∑ y ∈ R, if G.Adj x y then 1 else 0) := by
      intro G _
      rw [Digraph.outDegree_eq_card_filter, Finset.card_filter,
        hsplit (fun y ↦ if G.Adj x y then 1 else 0)]
    let t : ℕ := ∑ y ∈ R, if D.Adj x y then 1 else 0
    have ht₁ : (∑ y ∈ R, if (cloneVertex D u v).Adj x y then 1 else 0) = t :=
      Finset.sum_congr rfl fun y hy ↦ if_ctx_congr
        (cloneVertex_adj_of_ne D v hxu_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    have ht₂ : (∑ y ∈ R, if (cloneVertex D v u).Adj x y then 1 else 0) = t :=
      Finset.sum_congr rfl fun y hy ↦ if_ctx_congr
        (cloneVertex_adj_of_ne D u hxv_ne (Finset.mem_erase.mp hy).1)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hdD : D.outDegree x =
        (if D.Adj x u then 1 else 0) + ((if D.Adj x v then 1 else 0) + t) := hout_split D
    have hd₁ : (cloneVertex D u v).outDegree x =
        (if D.Adj x v then 1 else 0) + ((if D.Adj x v then 1 else 0) + t) := by
      rw [hout_split (cloneVertex D u v), ht₁,
        if_ctx_congr (cloneVertex_adj_self_right D v hxu_ne) (fun _ ↦ rfl) (fun _ ↦ rfl),
        if_ctx_congr (cloneVertex_adj_of_ne D v hxu_ne hne.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hd₂ : (cloneVertex D v u).outDegree x =
        (if D.Adj x u then 1 else 0) + ((if D.Adj x u then 1 else 0) + t) := by
      rw [hout_split (cloneVertex D v u), ht₂,
        if_ctx_congr (cloneVertex_adj_of_ne D u hxv_ne hne) (fun _ ↦ rfl) (fun _ ↦ rfl),
        if_ctx_congr (cloneVertex_adj_self_right D u hxv_ne) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rw [hd₁, hd₂, hdD]
    by_cases hxu : D.Adj x u <;> by_cases hxv : D.Adj x v <;> simp [hxu, hxv] <;> ring
  have hcard_diff :
      #{x : V | ¬ (D.Adj x u ↔ D.Adj x v)} =
        ∑ x ∈ R, if ¬ (D.Adj x u ↔ D.Adj x v) then 1 else 0 := by
    have h_iff_sum :
        #{x : V | ¬ (D.Adj x u ↔ D.Adj x v)} =
          ∑ x : V, if ¬ (D.Adj x u ↔ D.Adj x v) then 1 else 0 := by
      rw [← Finset.card_filter]
    rw [h_iff_sum, hsplit (fun x ↦ if ¬ (D.Adj x u ↔ D.Adj x v) then 1 else 0)]
    have hu_iff : D.Adj u u ↔ D.Adj u v :=
      ⟨fun h ↦ (hD.not_adj_self u h).elim, fun h ↦ (huv h).elim⟩
    have hv_iff : D.Adj v u ↔ D.Adj v v :=
      ⟨fun h ↦ (hvu h).elim, fun h ↦ (hD.not_adj_self v h).elim⟩
    simp [hu_iff, hv_iff]
  rw [outDegreeSqSum_def, outDegreeSqSum_def, outDegreeSqSum_def,
    hsplit (fun x ↦ (cloneVertex D u v).outDegree x ^ 2),
    hsplit (fun x ↦ (cloneVertex D v u).outDegree x ^ 2),
    hsplit (fun x ↦ D.outDegree x ^ 2),
    hdu₁, hdv₁, hdu₂, hdv₂, hcard_diff]
  have hsum_R :
      (∑ x ∈ R, (cloneVertex D u v).outDegree x ^ 2) +
          (∑ x ∈ R, (cloneVertex D v u).outDegree x ^ 2) =
        2 * (∑ x ∈ R, D.outDegree x ^ 2) +
          2 * (∑ x ∈ R, if ¬ (D.Adj x u ↔ D.Adj x v) then 1 else 0) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdeg_other, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  omega

/-- In an $R_4$-extremal digraph `D`, any two non-adjacent vertices have identical
in-neighborhoods. -/
theorem IsR4Extremal.inNeighborSet_eq_of_nonadj {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) {u v : V} (hnonadj : ¬ D.Adj u v ∧ ¬ D.Adj v u) :
    D.inNeighborSet u = D.inNeighborSet v := by
  classical
  by_cases hne : u = v
  · exact hne ▸ rfl
  · have hle₁ := hext.outDegreeSqSum_le (isLoopless_cloneVertex hext.isLoopless u v)
      (isFree_r4Tournament_cloneVertex hext.isLoopless u v hext.isFree)
    have hle₂ := hext.outDegreeSqSum_le (isLoopless_cloneVertex hext.isLoopless v u)
      (isFree_r4Tournament_cloneVertex hext.isLoopless v u hext.isFree)
    have hid := outDegreeSqSum_cloneVertex_add D hext.isLoopless hne hnonadj.1 hnonadj.2
    have hzero : #{x : V | ¬ (D.Adj x u ↔ D.Adj x v)} = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    ext x; rw [Digraph.mem_inNeighborSet_iff, Digraph.mem_inNeighborSet_iff]
    exact Decidable.not_not.mp (hzero (Finset.mem_univ x))

/-- In an $R_4$-extremal digraph `D`, non-adjacency `fun u v ↦ ¬ D.Adj u v ∧ ¬ D.Adj v u` is an
equivalence relation on `V`. -/
theorem IsR4Extremal.equivalence_nonadj {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    Equivalence (fun u v : V ↦ ¬ D.Adj u v ∧ ¬ D.Adj v u) := by
  refine ⟨fun u ↦ ⟨hext.isLoopless.not_adj_self u, hext.isLoopless.not_adj_self u⟩,
    fun h ↦ ⟨h.2, h.1⟩, fun {x y z} hxy hyz ↦ ?_⟩
  have hxy_in := hext.inNeighborSet_eq_of_nonadj hxy
  have hyz_in := hext.inNeighborSet_eq_of_nonadj hyz
  exact ⟨fun hxz ↦ hxy.1 (hyz_in ▸ hxz : x ∈ D.inNeighborSet y),
    fun hzx ↦ hyz.2 (hxy_in ▸ hzx : z ∈ D.inNeighborSet y)⟩

/-- The non-adjacency `Setoid` on `V` induced by an $R_4$-extremal digraph `D`. -/
def nonadjSetoid {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) : Setoid V where
  r u v := ¬ D.Adj u v ∧ ¬ D.Adj v u
  iseqv := hext.equivalence_nonadj

/-- Definitional unfolding of `nonadjSetoid`. -/
lemma nonadjSetoid_def {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) :
    nonadjSetoid hext = ⟨fun u v ↦ ¬ D.Adj u v ∧ ¬ D.Adj v u, hext.equivalence_nonadj⟩ := by rfl

/-- Equivalence characterization for `nonadjSetoid`. -/
theorem nonadjSetoid_rel {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (u v : V) :
    (nonadjSetoid hext).r u v ↔ ¬ D.Adj u v ∧ ¬ D.Adj v u := .rfl

/-- Quotient vertex type of non-adjacency equivalence classes of an $R_4$-extremal digraph `D`. -/
abbrev NonAdjQuotient {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) : Type _ :=
  Quotient (nonadjSetoid hext)

/-- Every non-adjacency equivalence class contains a vertex maximizing `D.outDegree`. -/
theorem exists_max_outDegree_in_nonadjClass {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (c : NonAdjQuotient hext) :
    ∃ r : V, @Quotient.mk _ (nonadjSetoid hext) r = c ∧
      ∀ x : V, @Quotient.mk _ (nonadjSetoid hext) x = c → D.outDegree x ≤ D.outDegree r := by
  classical
  let cls : Finset V := Finset.univ.filter (fun x ↦ @Quotient.mk _ (nonadjSetoid hext) x = c)
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep c
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image cls D.outDegree
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  exact ⟨r, (Finset.mem_filter.mp hr_mem).2,
    fun x hx ↦ hr_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

/-- Chosen out-degree-maximizing representative in each non-adjacency class of `D`. -/
noncomputable def nonadjRep {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D)
    (c : NonAdjQuotient hext) : V :=
  (exists_max_outDegree_in_nonadjClass hext c).choose

/-- Definitional unfolding of `nonadjRep`. -/
lemma nonadjRep_def {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D)
    (c : NonAdjQuotient hext) :
    nonadjRep hext c = (exists_max_outDegree_in_nonadjClass hext c).choose := by rfl

/-- `nonadjRep hext c` lies in the equivalence class `c`. -/
@[simp] theorem mk_nonadjRep {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D)
    (c : NonAdjQuotient hext) :
    @Quotient.mk _ (nonadjSetoid hext) (nonadjRep hext c) = c := by
  rw [nonadjRep_def]; exact (exists_max_outDegree_in_nonadjClass hext c).choose_spec.1

/-- `nonadjRep hext` is injective on `NonAdjQuotient hext`. -/
theorem injective_nonadjRep {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) :
    Injective (nonadjRep hext) :=
  fun c₁ c₂ h ↦ by rw [← mk_nonadjRep hext c₁, ← mk_nonadjRep hext c₂, h]

/-- `nonadjRep hext ⟦x⟧` maximizes `D.outDegree` across the equivalence class of `x`. -/
theorem outDegree_le_nonadjRep {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D)
    (x : V) :
    D.outDegree x ≤ D.outDegree (nonadjRep hext (@Quotient.mk _ (nonadjSetoid hext) x)) := by
  rw [nonadjRep_def]; exact (exists_max_outDegree_in_nonadjClass hext _).choose_spec.2 x rfl

/-- The quotient digraph `Q` on `NonAdjQuotient hext` induced by the chosen maximum-out-degree
representatives `nonadjRep hext`. -/
def semicompleteQuotient {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) :
    Digraph (NonAdjQuotient hext) where
  Adj c₁ c₂ := D.Adj (nonadjRep hext c₁) (nonadjRep hext c₂)

/-- Definitional unfolding of `semicompleteQuotient`. -/
lemma semicompleteQuotient_def {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) :
    semicompleteQuotient hext =
      ⟨fun c₁ c₂ ↦ D.Adj (nonadjRep hext c₁) (nonadjRep hext c₂)⟩ := by rfl

/-- Adjacency characterization for `semicompleteQuotient`. -/
@[simp, grind =] theorem semicompleteQuotient_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (c₁ c₂ : NonAdjQuotient hext) :
    (semicompleteQuotient hext).Adj c₁ c₂ ↔ D.Adj (nonadjRep hext c₁) (nonadjRep hext c₂) := .rfl

/-- The quotient digraph `semicompleteQuotient hext` is semicomplete. -/
theorem isSemicomplete_semicompleteQuotient {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    (semicompleteQuotient hext).IsSemicomplete := by
  rw [Digraph.isSemicomplete_iff, Digraph.isLoopless_iff]
  refine ⟨fun c hc ↦ hext.isLoopless.not_adj_self _ hc, fun c₁ c₂ hne ↦ ?_⟩
  have hnotrel : ¬ (nonadjSetoid hext).r (nonadjRep hext c₁) (nonadjRep hext c₂) := fun hrel ↦ by
    have heq : @Quotient.mk _ (nonadjSetoid hext) (nonadjRep hext c₁) =
        @Quotient.mk _ (nonadjSetoid hext) (nonadjRep hext c₂) := Quotient.sound hrel
    rw [mk_nonadjRep, mk_nonadjRep] at heq; exact hne heq
  rw [nonadjSetoid_rel] at hnotrel
  by_cases h12 : D.Adj (nonadjRep hext c₁) (nonadjRep hext c₂)
  exacts [.inl h12, .inr (Classical.not_not.mp fun h21 ↦ hnotrel ⟨h12, h21⟩)]

/-- The quotient digraph `semicompleteQuotient hext` is `r4Tournament`-free. -/
theorem isFree_r4Tournament_semicompleteQuotient {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    r4Tournament.IsFree (semicompleteQuotient hext) :=
  hext.isFree.anti ⟨⟨⟨nonadjRep hext, fun h ↦ h⟩, injective_nonadjRep hext⟩⟩

/-- The uniform blow-up digraph `D'` of `semicompleteQuotient hext` on `V`, replacing the
out-neighborhood of every vertex `x` by that of its class representative `nonadjRep hext ⟦x⟧`. -/
def extremalBlowup {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) :
    Digraph V where
  Adj x y :=
    (semicompleteQuotient hext).Adj
      (@Quotient.mk _ (nonadjSetoid hext) x)
      (@Quotient.mk _ (nonadjSetoid hext) y)

/-- Definitional unfolding of `extremalBlowup`. -/
lemma extremalBlowup_def {V : Type*} [Fintype V] {D : Digraph V} (hext : IsR4Extremal D) :
    extremalBlowup hext =
      ⟨fun x y ↦
        (semicompleteQuotient hext).Adj
          (@Quotient.mk _ (nonadjSetoid hext) x)
          (@Quotient.mk _ (nonadjSetoid hext) y)⟩ := by rfl

/-- Adjacency characterization for `extremalBlowup`. -/
@[simp, grind =] theorem extremalBlowup_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (x y : V) :
    (extremalBlowup hext).Adj x y ↔
      (semicompleteQuotient hext).Adj
        (@Quotient.mk _ (nonadjSetoid hext) x)
        (@Quotient.mk _ (nonadjSetoid hext) y) := .rfl

/-- Because `y` and `nonadjRep hext ⟦y⟧` share the same in-neighborhood in `D`, adjacency in
`extremalBlowup hext` from `x` to `y` is equivalent to `D.Adj (nonadjRep hext ⟦x⟧) y`. -/
theorem extremalBlowup_adj_iff_adj_rep {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (x y : V) :
    (extremalBlowup hext).Adj x y ↔
      D.Adj (nonadjRep hext (@Quotient.mk _ (nonadjSetoid hext) x)) y := by
  rw [extremalBlowup_adj, semicompleteQuotient_adj]
  let cy := @Quotient.mk _ (nonadjSetoid hext) y
  have hrel : (nonadjSetoid hext).r y (nonadjRep hext cy) :=
    @Quotient.exact _ (nonadjSetoid hext) _ _ (mk_nonadjRep hext cy).symm
  exact (Set.ext_iff.mp (hext.inNeighborSet_eq_of_nonadj hrel) _).symm

/-- Every vertex `x` has out-degree `D.outDegree (nonadjRep hext ⟦x⟧)` in `extremalBlowup hext`. -/
theorem outDegree_extremalBlowup_eq_rep {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (x : V) :
    (extremalBlowup hext).outDegree x =
      D.outDegree (nonadjRep hext (@Quotient.mk _ (nonadjSetoid hext) x)) := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]; congr 1; ext y
  exact extremalBlowup_adj_iff_adj_rep hext x y

/-- Replacing out-neighborhoods by class-maximizing representatives weakly increases every vertex
out-degree: `D.outDegree x ≤ (extremalBlowup hext).outDegree x`. -/
theorem outDegree_le_extremalBlowup {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (x : V) :
    D.outDegree x ≤ (extremalBlowup hext).outDegree x := by
  rw [outDegree_extremalBlowup_eq_rep]; exact outDegree_le_nonadjRep hext x

/-- `extremalBlowup hext` is loopless. -/
theorem isLoopless_extremalBlowup {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    (extremalBlowup hext).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro x hx
  exact (isSemicomplete_semicompleteQuotient hext).isLoopless.not_adj_self _ hx

/-- `extremalBlowup hext` is `r4Tournament`-free. -/
theorem isFree_r4Tournament_extremalBlowup {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    r4Tournament.IsFree (extremalBlowup hext) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]; rintro ⟨f⟩
  let q : Fin 4 → NonAdjQuotient hext := fun i ↦ @Quotient.mk _ (nonadjSetoid hext) (f i)
  have hqmap :
      ∀ {i j : Fin 4}, r4Tournament.Adj i j → (semicompleteQuotient hext).Adj (q i) (q j) :=
    fun hij ↦ f.map_adj hij
  have hqinj : Injective q := by
    intro i j hij; by_contra hne
    rcases isTournament_r4Tournament.adj_or_adj hne with hadj | hadj <;>
      { have hloop := hqmap hadj; rw [hij] at hloop
        exact (isSemicomplete_semicompleteQuotient hext).isLoopless.not_adj_self _ hloop }
  exact (Digraph.isFree_iff.mp (isFree_r4Tournament_semicompleteQuotient hext))
    ⟨⟨⟨q, hqmap⟩, hqinj⟩⟩

/-- By extremality of `D`, `extremalBlowup hext` has the exact same `outDegreeSqSum` as `D`. -/
theorem outDegreeSqSum_extremalBlowup_eq {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    outDegreeSqSum (extremalBlowup hext) = outDegreeSqSum D := by
  apply le_antisymm
  · exact hext.outDegreeSqSum_le (isLoopless_extremalBlowup hext)
      (isFree_r4Tournament_extremalBlowup hext)
  · rw [outDegreeSqSum_def, outDegreeSqSum_def]
    exact Finset.sum_le_sum fun x _ ↦ Nat.pow_le_pow_left (outDegree_le_extremalBlowup hext x) 2

/-- Every vertex has the exact same out-degree in `D` and in `extremalBlowup hext`. -/
theorem outDegree_eq_extremalBlowup {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) (x : V) :
    D.outDegree x = (extremalBlowup hext).outDegree x := by
  have hsum := (outDegreeSqSum_extremalBlowup_eq hext).symm
  rw [outDegreeSqSum_def, outDegreeSqSum_def] at hsum
  have hsq := (Finset.sum_eq_sum_iff_of_le fun y _ ↦
    Nat.pow_le_pow_left (outDegree_le_extremalBlowup hext y) 2).mp hsum x (Finset.mem_univ x)
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- `extremalBlowup hext` is itself $R_4$-extremal. -/
theorem isR4Extremal_extremalBlowup {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    IsR4Extremal (extremalBlowup hext) :=
  ⟨isLoopless_extremalBlowup hext, isFree_r4Tournament_extremalBlowup hext,
    fun _ hl hf ↦
      (hext.outDegreeSqSum_le hl hf).trans_eq (outDegreeSqSum_extremalBlowup_eq hext).symm⟩

end CloningAndQuotient

/-! ### 3. Part 2: Camion--Moon SCC Bound and Macroscopic $T_3$-Block Chains -/

section MacroscopicBlockChain

/-- **Camion--Moon component size bound**: in any finite semicomplete `r4Tournament`-free digraph
`Q`, every strongly connected component has at most `3` vertices. -/
theorem card_scc_le_three_of_isSemicomplete_isFree_r4 {W : Type*} [Fintype W] {Q : Digraph W}
    (hQ : Q.IsSemicomplete) (hfree : r4Tournament.IsFree Q) (C : Q.SCC) :
    C.finset.card ≤ 3 := by
  classical
  by_contra hlt
  have hcard4 : 4 ≤ Fintype.card C.carrier := by
    have heq : Fintype.card C.carrier = C.finset.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, C.card_finset_eq_ncard]
    omega
  obtain ⟨H, hH_tour, hH_strong, hcopy_ind⟩ :=
    (hQ.induce C.carrier).exists_tournament_containsCopy_isStronglyConnected
      (Digraph.isStronglyConnected_induce_scc C) (k := 4) (by decide) hcard4
  have hcopy_Q : H.ContainsCopy Q := hcopy_ind.trans ⟨Digraph.Copy.induce Q C.carrier⟩
  obtain ⟨φ⟩ := nonempty_iso_r4Tournament_of_isTournament_isStronglyConnected
    (Fintype.card_fin 4) hH_tour hH_strong
  exact (Digraph.isFree_iff.mp hfree) (φ.containsCopy_iff_left.mp hcopy_Q)

/-- Index-shift bound `x.val - u < tail.sum` for vertices beyond the head block of `(u :: tail)`. -/
theorem sub_lt_tail_sum {u : ℕ} {tail : List ℕ} (x : Fin (u :: tail).sum)
    (hx : ¬ x.val < u) : x.val - u < tail.sum := by
  have hlt : x.val < u + tail.sum := (@List.sum_cons ℕ _ _ u tail) ▸ x.isLt
  omega

/-- The canonical ordered $T_3$-block-chain digraph on `Fin sizes.sum`: block `i` of size `u_i`
induces `directedTuran u_i 3`, and every pair of vertices in distinct blocks `i < j` is joined by a
single forward arc from block `i` to block `j`. -/
def turanBlockChain : (sizes : List ℕ) → Digraph (Fin sizes.sum)
  | [] => ⊥
  | u :: tail =>
    { Adj := fun x y ↦
        if hx : x.val < u then
          if hy : y.val < u then (directedTuran u 3).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else True
        else
          if hy : y.val < u then False
          else (turanBlockChain tail).Adj
            ⟨x.val - u, sub_lt_tail_sum x hx⟩ ⟨y.val - u, sub_lt_tail_sum y hy⟩ }

/-- Definitional base case `turanBlockChain [] = ⊥`. -/
@[simp] theorem turanBlockChain_nil : turanBlockChain [] = ⊥ := by rfl

/-- Adjacency characterization for `turanBlockChain (u :: tail)`. -/
@[simp, grind =] theorem turanBlockChain_cons_adj (u : ℕ) (tail : List ℕ)
    (x y : Fin (u :: tail).sum) :
    (turanBlockChain (u :: tail)).Adj x y ↔
      if hx : x.val < u then
        if hy : y.val < u then (directedTuran u 3).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else True
      else
        if hy : y.val < u then False
        else (turanBlockChain tail).Adj
          ⟨x.val - u, sub_lt_tail_sum x hx⟩ ⟨y.val - u, sub_lt_tail_sum y hy⟩ := .rfl

/-- Every `turanBlockChain sizes` is loopless. -/
theorem isLoopless_turanBlockChain (sizes : List ℕ) : (turanBlockChain sizes).IsLoopless := by
  induction sizes with
  | nil => exact Digraph.isLoopless_bot
  | cons u tail ih =>
    rw [Digraph.isLoopless_iff]; intro x hx; rw [turanBlockChain_cons_adj] at hx
    split_ifs at hx with hxu
    exacts [(isLoopless_directedTuran u 3).not_adj_self ⟨x.val, hxu⟩ hx, ih.not_adj_self _ hx]

/-- Intra-head adjacency in `turanBlockChain (u :: tail)` when both indices are `< u`. -/
theorem turanBlockChain_cons_adj_of_lt {u : ℕ} {tail : List ℕ}
    {x y : Fin (u :: tail).sum} (hx : x.val < u) (hy : y.val < u) :
    (turanBlockChain (u :: tail)).Adj x y ↔ (directedTuran u 3).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  rw [turanBlockChain_cons_adj, dite_eq_left_of_eq_true (eq_true hx),
    dite_eq_left_of_eq_true (eq_true hy)]

/-- Forward inter-block adjacency from head (`< u`) to tail (`≥ u`) in `turanBlockChain`. -/
theorem turanBlockChain_cons_adj_of_lt_of_ge {u : ℕ} {tail : List ℕ}
    {x y : Fin (u :: tail).sum} (hx : x.val < u) (hy : ¬ y.val < u) :
    (turanBlockChain (u :: tail)).Adj x y := by
  rw [turanBlockChain_cons_adj, dite_eq_left_of_eq_true (eq_true hx),
    dite_eq_right_of_eq_false (eq_false hy)]
  trivial

/-- Absence of backward inter-block arcs from tail (`≥ u`) to head (`< u`) in `turanBlockChain`. -/
theorem not_turanBlockChain_cons_adj_of_ge_of_lt {u : ℕ} {tail : List ℕ}
    {x y : Fin (u :: tail).sum} (hx : ¬ x.val < u) (hy : y.val < u) :
    ¬ (turanBlockChain (u :: tail)).Adj x y := by
  rw [turanBlockChain_cons_adj, dite_eq_right_of_eq_false (eq_false hx),
    dite_eq_left_of_eq_true (eq_true hy)]
  exact not_false

/-- Tail-block adjacency in `turanBlockChain (u :: tail)` when both indices are `≥ u`. -/
theorem turanBlockChain_cons_adj_of_ge {u : ℕ} {tail : List ℕ}
    {x y : Fin (u :: tail).sum} (hx : ¬ x.val < u) (hy : ¬ y.val < u) :
    (turanBlockChain (u :: tail)).Adj x y ↔
      (turanBlockChain tail).Adj
        ⟨x.val - u, sub_lt_tail_sum x hx⟩ ⟨y.val - u, sub_lt_tail_sum y hy⟩ := by
  rw [turanBlockChain_cons_adj, dite_eq_right_of_eq_false (eq_false hx),
    dite_eq_right_of_eq_false (eq_false hy)]

/-- Every `turanBlockChain sizes` is `r4Tournament`-free. -/
theorem isFree_r4Tournament_turanBlockChain (sizes : List ℕ) :
    r4Tournament.IsFree (turanBlockChain sizes) := by
  induction sizes with
  | nil =>
    rw [Digraph.isFree_iff, Digraph.containsCopy_iff]; rintro ⟨f⟩; exact Fin.elim0 (f 0)
  | cons u tail ih =>
    rw [Digraph.isFree_iff, Digraph.containsCopy_iff]; rintro ⟨f⟩
    by_cases hall_lt : ∀ i : Fin 4, (f i).val < u
    · let g : Fin 4 → Fin u := fun i ↦ ⟨(f i).val, hall_lt i⟩
      have hginj : Injective g := fun i j hij ↦ f.injective (Fin.ext (Fin.mk.inj hij))
      have hgmap :
          ∀ {i j : Fin 4}, r4Tournament.Adj i j → (directedTuran u 3).Adj (g i) (g j) :=
        fun {i j} hij ↦ (turanBlockChain_cons_adj_of_lt (hall_lt i) (hall_lt j)).mp (f.map_adj hij)
      exact (Digraph.isFree_iff.mp
        (isFree_directedTuran_of_isTournament isTournament_r4Tournament (by decide) (by simp)))
        ⟨⟨⟨g, hgmap⟩, hginj⟩⟩
    · push Not at hall_lt; obtain ⟨i₁, hi₁⟩ := hall_lt
      have hclosed : ∀ {a b : Fin 4},
          ReflTransGen r4Tournament.Adj a b → u ≤ (f a).val → u ≤ (f b).val := by
        intro a b hab; induction hab with
        | refl => exact id
        | @tail x y _ hxy ih_step =>
          intro hux
          have hnx : ¬ (f x).val < u := Nat.not_lt_of_ge (ih_step hux)
          by_contra hy_lt
          exact not_turanBlockChain_cons_adj_of_ge_of_lt hnx (Nat.lt_of_not_ge hy_lt)
            (f.map_adj hxy)
      have hall_ge : ∀ j : Fin 4, u ≤ (f j).val := fun j ↦
        hclosed (isStronglyConnected_r4Tournament i₁ j) hi₁
      let g : Fin 4 → Fin tail.sum := fun j ↦
        ⟨(f j).val - u, sub_lt_tail_sum (f j) (Nat.not_lt_of_ge (hall_ge j))⟩
      have hginj : Injective g := by
        intro i j hij; have hval := Fin.mk.inj hij
        have hi := hall_ge i; have hj := hall_ge j
        exact f.injective (Fin.ext (by omega))
      have hgmap :
          ∀ {i j : Fin 4}, r4Tournament.Adj i j → (turanBlockChain tail).Adj (g i) (g j) :=
        fun {i j} hij ↦ (turanBlockChain_cons_adj_of_ge
          (Nat.not_lt_of_ge (hall_ge i)) (Nat.not_lt_of_ge (hall_ge j))).mp (f.map_adj hij)
      exact (Digraph.isFree_iff.mp ih) ⟨⟨⟨g, hgmap⟩, hginj⟩⟩

private def consSumEquiv (u : ℕ) (tail : List ℕ) : Fin u ⊕ Fin tail.sum ≃ Fin (u :: tail).sum where
  toFun
    | .inl i => ⟨i.val, by have := i.isLt; have h := @List.sum_cons ℕ _ _ u tail; omega⟩
    | .inr k => ⟨u + k.val, by have := k.isLt; have h := @List.sum_cons ℕ _ _ u tail; omega⟩
  invFun x :=
    if hx : x.val < u then .inl ⟨x.val, hx⟩ else .inr ⟨x.val - u, sub_lt_tail_sum x hx⟩
  left_inv
    | .inl i => by dsimp only; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
    | .inr k => by
      dsimp only
      have hnk : ¬ u + k.val < u := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnk)]; congr 1; ext; dsimp only; omega
  right_inv x := by
    dsimp only
    by_cases hx : x.val < u
    · rw [dite_eq_left_of_eq_true (eq_true hx)]
    · rw [dite_eq_right_of_eq_false (eq_false hx)]; ext; dsimp only; omega

private lemma val_consSumEquiv_inl (u : ℕ) (tail : List ℕ) (i : Fin u) :
    (consSumEquiv u tail (.inl i)).val = i.val := by rfl

private lemma val_consSumEquiv_inr (u : ℕ) (tail : List ℕ) (k : Fin tail.sum) :
    (consSumEquiv u tail (.inr k)).val = u + k.val := by rfl

private lemma outDegree_turanBlockChain_cons_inl (u : ℕ) (tail : List ℕ) (i : Fin u) :
    (turanBlockChain (u :: tail)).outDegree (consSumEquiv u tail (.inl i)) =
      (directedTuran u 3).outDegree i + tail.sum := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter,
    ← (consSumEquiv u tail).sum_comp, Fintype.sum_sum_type]
  have hleft :
      (∑ j : Fin u, if (turanBlockChain (u :: tail)).Adj
          (consSumEquiv u tail (.inl i)) (consSumEquiv u tail (.inl j)) then 1 else 0) =
        (directedTuran u 3).outDegree i := by
    rw [Digraph.outDegree_eq_card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ if_ctx_congr
      (turanBlockChain_cons_adj_of_lt i.isLt j.isLt) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hright :
      (∑ k : Fin tail.sum, if (turanBlockChain (u :: tail)).Adj
          (consSumEquiv u tail (.inl i)) (consSumEquiv u tail (.inr k)) then 1 else 0) =
        tail.sum := by
    have hall : ∀ k : Fin tail.sum,
        (turanBlockChain (u :: tail)).Adj
          (consSumEquiv u tail (.inl i)) (consSumEquiv u tail (.inr k)) := fun k ↦
      turanBlockChain_cons_adj_of_lt_of_ge i.isLt (by rw [val_consSumEquiv_inr]; omega)
    calc
      _ = ∑ _k : Fin tail.sum, 1 := Finset.sum_congr rfl fun k _ ↦ if_ctx_congr
          (iff_of_true (hall k) trivial) (fun _ ↦ rfl) (fun _ ↦ rfl)
      _ = tail.sum := by simp
  rw [hleft, hright]

private lemma outDegree_turanBlockChain_cons_inr (u : ℕ) (tail : List ℕ) (k : Fin tail.sum) :
    (turanBlockChain (u :: tail)).outDegree (consSumEquiv u tail (.inr k)) =
      (turanBlockChain tail).outDegree k := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter,
    ← (consSumEquiv u tail).sum_comp, Fintype.sum_sum_type]
  have hnk : ¬ (consSumEquiv u tail (.inr k)).val < u := by rw [val_consSumEquiv_inr]; omega
  have hleft :
      (∑ j : Fin u, if (turanBlockChain (u :: tail)).Adj
          (consSumEquiv u tail (.inr k)) (consSumEquiv u tail (.inl j)) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hadj ↦
      (not_turanBlockChain_cons_adj_of_ge_of_lt hnk j.isLt hadj).elim
  have hright :
      (∑ l : Fin tail.sum, if (turanBlockChain (u :: tail)).Adj
          (consSumEquiv u tail (.inr k)) (consSumEquiv u tail (.inr l)) then 1 else 0) =
        (turanBlockChain tail).outDegree k := by
    rw [Digraph.outDegree_eq_card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ ↦ if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hnl : ¬ (consSumEquiv u tail (.inr l)).val < u := by rw [val_consSumEquiv_inr]; omega
    rw [turanBlockChain_cons_adj_of_ge hnk hnl]
    have hmk₁ : (⟨(consSumEquiv u tail (.inr k)).val - u, sub_lt_tail_sum _ hnk⟩ : Fin tail.sum) =
        k := Fin.ext (by dsimp only; rw [val_consSumEquiv_inr]; omega)
    have hmk₂ : (⟨(consSumEquiv u tail (.inr l)).val - u, sub_lt_tail_sum _ hnl⟩ : Fin tail.sum) =
        l := Fin.ext (by dsimp only; rw [val_consSumEquiv_inr]; omega)
    rw [hmk₁, hmk₂]
  rw [hleft, zero_add, hright]

/-- Base case `outDegreeSqSum (turanBlockChain []) = 0`. -/
theorem outDegreeSqSum_turanBlockChain_nil : outDegreeSqSum (turanBlockChain []) = 0 := by
  have : IsEmpty (Fin [].sum) := ⟨Fin.elim0⟩
  exact outDegreeSqSum_isEmpty _

/-- Recursive degree-square sum formula for `turanBlockChain (u :: tail)` in terms of the head
$T_3(u)$ block and the downstream size `tail.sum`. -/
theorem outDegreeSqSum_turanBlockChain_cons (u : ℕ) (tail : List ℕ) :
    outDegreeSqSum (turanBlockChain (u :: tail)) =
      outDegreeSqSum (directedTuran u 3) +
        2 * tail.sum * (directedTuran u 3).arcCount +
        u * tail.sum ^ 2 +
        outDegreeSqSum (turanBlockChain tail) := by
  let e := consSumEquiv u tail
  rw [outDegreeSqSum_def, ← e.sum_comp, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin u, (turanBlockChain (u :: tail)).outDegree (e (.inl i)) ^ 2) =
        outDegreeSqSum (directedTuran u 3) +
          2 * tail.sum * (directedTuran u 3).arcCount +
          u * tail.sum ^ 2 := by
    have hpt : ∀ i : Fin u,
        (turanBlockChain (u :: tail)).outDegree (e (.inl i)) ^ 2 =
          (directedTuran u 3).outDegree i ^ 2 +
            (2 * tail.sum * (directedTuran u 3).outDegree i + tail.sum ^ 2) := fun i ↦ by
      rw [outDegree_turanBlockChain_cons_inl]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← outDegreeSqSum_def,
      ← Finset.mul_sum, Digraph.sum_outDegree_eq_arcCount]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hright :
      (∑ k : Fin tail.sum, (turanBlockChain (u :: tail)).outDegree (e (.inr k)) ^ 2) =
        outDegreeSqSum (turanBlockChain tail) := by
    rw [outDegreeSqSum_def]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg (· ^ 2) (outDegree_turanBlockChain_cons_inr u tail k)
  rw [hleft, hright, add_assoc]

/-- The out-degree $L_2$ contribution of a single $3$-partite block with part sizes `(a, b, c)` and
`W` downstream vertices: `a * (b + c + W)^2 + b * (a + c + W)^2 + c * (a + b + W)^2`. -/
def threePartBlockSqSum (a b c W : ℕ) : ℕ :=
  a * (b + c + W) ^ 2 + b * (a + c + W) ^ 2 + c * (a + b + W) ^ 2

/-- Definitional unfolding of `threePartBlockSqSum`. -/
lemma threePartBlockSqSum_def (a b c W : ℕ) :
    threePartBlockSqSum a b c W =
      a * (b + c + W) ^ 2 + b * (a + c + W) ^ 2 + c * (a + b + W) ^ 2 := by rfl

/-- Exact part-balancing identity for `threePartBlockSqSum`: when `b + 2 ≤ a`, transferring one
vertex from `a` to `b` increases `threePartBlockSqSum` by
`(a + b + 4 * c + 4 * W) * (a - b - 1) > 0`. -/
theorem threePartBlockSqSum_balance_step {a b : ℕ} (c W : ℕ) (hab : b + 2 ≤ a) :
    threePartBlockSqSum (a - 1) (b + 1) c W =
      threePartBlockSqSum a b c W + (a + b + 4 * c + 4 * W) * (a - b - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = b + 2 + d := ⟨a - (b + 2), by omega⟩
  have h1 : b + 2 + d - 1 = b + 1 + d := by omega
  have h2 : b + 2 + d - b - 1 = d + 1 := by omega
  rw [h1, h2, threePartBlockSqSum_def, threePartBlockSqSum_def]
  ring

/-- Strict positivity of the part-balancing increment when `b + 2 ≤ a`. -/
theorem threePartBlockSqSum_lt_of_unbalanced {a b : ℕ} (c W : ℕ) (hab : b + 2 ≤ a) :
    threePartBlockSqSum a b c W < threePartBlockSqSum (a - 1) (b + 1) c W := by
  rw [threePartBlockSqSum_balance_step c W hab]
  have hpos : 0 < (a + b + 4 * c + 4 * W) * (a - b - 1) := Nat.mul_pos (by omega) (by omega)
  omega

private def modThreePartCard (u : ℕ) (r : Fin 3) : ℕ :=
  #(Finset.univ.filter fun v : Fin u ↦ v.val % 3 = r.val)

private lemma modThreePartCard_balanced (u : ℕ) :
    modThreePartCard u 0 + modThreePartCard u 1 + modThreePartCard u 2 = u ∧
      modThreePartCard u 2 ≤ modThreePartCard u 1 ∧
      modThreePartCard u 1 ≤ modThreePartCard u 0 ∧
      modThreePartCard u 0 ≤ modThreePartCard u 2 + 1 := by
  induction u with
  | zero => simp [modThreePartCard]
  | succ u ih =>
    have hstep : ∀ (r : Fin 3),
        modThreePartCard (u + 1) r =
          modThreePartCard u r + if u % 3 = r.val then 1 else 0 := fun r ↦ by
      dsimp only [modThreePartCard]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    rw [hstep 0, hstep 1, hstep 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rcases ih with ⟨hsum, h21, h10, h02⟩
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with hm | hm | hm
    · rw [hm]; simp only [↓reduceIte]; norm_num; omega
    · rw [hm]; simp only [↓reduceIte]; norm_num; omega
    · rw [hm]; simp only [↓reduceIte]; norm_num; omega

private lemma exists_perm_fin_three_sorted (f : Fin 3 → ℕ) :
    ∃ τ : Fin 3 ≃ Fin 3, f (τ 2) ≤ f (τ 1) ∧ f (τ 1) ≤ f (τ 0) := by
  rcases le_total (f 1) (f 0) with h01 | h10
  · rcases le_total (f 2) (f 1) with h12 | h21
    · exact ⟨Equiv.refl _, h12, h01⟩
    · rcases le_total (f 2) (f 0) with h02 | h20
      · exact ⟨Equiv.swap 1 2, h21, h02⟩
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), h01, h20⟩
  · rcases le_total (f 2) (f 0) with h02 | h20
    · exact ⟨Equiv.swap 0 1, by simpa [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using h02,
        h10⟩
    · rcases le_total (f 2) (f 1) with h12 | h21
      · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), h20, h12⟩
      · exact ⟨Equiv.swap 0 2, by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using h10,
          by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using h21⟩

private lemma threePartBlockSqSum_eq_sum_fin3 (f : Fin 3 → ℕ) (W : ℕ) :
    threePartBlockSqSum (f 0) (f 1) (f 2) W =
      ∑ i : Fin 3, f i * ((∑ j : Fin 3, f j) - f i + W) ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, threePartBlockSqSum_def]
  have h0 : f 0 + f 1 + f 2 - f 0 = f 1 + f 2 := by omega
  have h1 : f 0 + f 1 + f 2 - f 1 = f 0 + f 2 := by omega
  have h2 : f 0 + f 1 + f 2 - f 2 = f 0 + f 1 := by omega
  rw [h0, h1, h2]

private lemma threePartBlockSqSum_perm_fin3 (f : Fin 3 → ℕ) (τ : Fin 3 ≃ Fin 3) (W : ℕ) :
    threePartBlockSqSum (f (τ 0)) (f (τ 1)) (f (τ 2)) W =
      threePartBlockSqSum (f 0) (f 1) (f 2) W := by
  rw [threePartBlockSqSum_eq_sum_fin3 (fun i ↦ f (τ i)) W, threePartBlockSqSum_eq_sum_fin3 f W]
  have hsum : ∑ j : Fin 3, f (τ j) = ∑ j : Fin 3, f j := τ.sum_comp f
  simp_rw [hsum]
  exact τ.sum_comp (fun i ↦ f i * ((∑ j : Fin 3, f j) - f i + W) ^ 2)

private lemma threePartBlockSqSum_directedTuran (u W : ℕ) :
    threePartBlockSqSum (modThreePartCard u 0) (modThreePartCard u 1) (modThreePartCard u 2) W =
      outDegreeSqSum (directedTuran u 3) +
        2 * W * (directedTuran u 3).arcCount +
        u * W ^ 2 := by
  obtain ⟨hsum_p, -, -, -⟩ := modThreePartCard_balanced u
  let cls : Fin u → Fin 3 := fun v ↦ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
  have hpt_sum :
      (∑ v : Fin u, ((directedTuran u 3).outDegree v + W) ^ 2) =
        outDegreeSqSum (directedTuran u 3) +
          2 * W * (directedTuran u 3).arcCount +
          u * W ^ 2 := by
    have hexp : ∀ v : Fin u,
        ((directedTuran u 3).outDegree v + W) ^ 2 =
          (directedTuran u 3).outDegree v ^ 2 +
            (2 * W * (directedTuran u 3).outDegree v + W ^ 2) := fun _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← outDegreeSqSum_def,
      ← Finset.mul_sum, Digraph.sum_outDegree_eq_arcCount]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [← hpt_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := cls) (fun _ _ ↦ Finset.mem_univ _),
    Fin.sum_univ_three]
  have hfib : ∀ r : Fin 3,
      (∑ v ∈ Finset.univ.filter (fun v : Fin u ↦ cls v = r),
          ((directedTuran u 3).outDegree v + W) ^ 2) =
        modThreePartCard u r * (u - modThreePartCard u r + W) ^ 2 := by
    intro r
    have hflt :
        Finset.univ.filter (fun v : Fin u ↦ cls v = r) =
          Finset.univ.filter (fun v : Fin u ↦ v.val % 3 = r.val) := by
      ext v; simp [cls, Fin.ext_iff]
    rw [hflt]
    calc
      ∑ v ∈ Finset.univ.filter (fun v : Fin u ↦ v.val % 3 = r.val),
          ((directedTuran u 3).outDegree v + W) ^ 2
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin u ↦ v.val % 3 = r.val),
            (u - modThreePartCard u r + W) ^ 2 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [outDegree_directedTuran, (Finset.mem_filter.mp hv).2]; rfl
      _ = modThreePartCard u r * (u - modThreePartCard u r + W) ^ 2 := by simp [modThreePartCard]
  rw [hfib 0, hfib 1, hfib 2, threePartBlockSqSum_def]
  have hu0 : u - modThreePartCard u 0 = modThreePartCard u 1 + modThreePartCard u 2 := by omega
  have hu1 : u - modThreePartCard u 1 = modThreePartCard u 0 + modThreePartCard u 2 := by omega
  have hu2 : u - modThreePartCard u 2 = modThreePartCard u 0 + modThreePartCard u 1 := by omega
  rw [hu0, hu1, hu2]

private lemma sq_sub_one_add_sq_add_one_lt {a b : ℕ} (h : b + 2 ≤ a) :
    (a - 1) ^ 2 + (b + 1) ^ 2 < a ^ 2 + b ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = b + 2 + d := ⟨a - (b + 2), by omega⟩
  have h1 : b + 2 + d - 1 = b + 1 + d := by omega
  rw [h1]
  nlinarith

private lemma threePartBlockSqSum_le_balanced {a b c u : ℕ} (W : ℕ) (hu : a + b + c = u) :
    threePartBlockSqSum a b c W ≤
      outDegreeSqSum (directedTuran u 3) +
        2 * W * (directedTuran u 3).arcCount +
        u * W ^ 2 ∧
    (threePartBlockSqSum a b c W =
        outDegreeSqSum (directedTuran u 3) +
          2 * W * (directedTuran u 3).arcCount +
          u * W ^ 2 →
      a ≤ b + 1 ∧ b ≤ a + 1 ∧ a ≤ c + 1 ∧ c ≤ a + 1 ∧ b ≤ c + 1 ∧ c ≤ b + 1) := by
  suffices hmain : ∀ s : ℕ, ∀ x y z : ℕ, x + y + z = u → x ^ 2 + y ^ 2 + z ^ 2 ≤ s →
      threePartBlockSqSum x y z W ≤
        outDegreeSqSum (directedTuran u 3) +
          2 * W * (directedTuran u 3).arcCount +
          u * W ^ 2 ∧
      (threePartBlockSqSum x y z W =
          outDegreeSqSum (directedTuran u 3) +
            2 * W * (directedTuran u 3).arcCount +
            u * W ^ 2 →
        x ≤ y + 1 ∧ y ≤ x + 1 ∧ x ≤ z + 1 ∧ z ≤ x + 1 ∧ y ≤ z + 1 ∧ z ≤ y + 1) by
    exact hmain (a ^ 2 + b ^ 2 + c ^ 2) a b c hu le_rfl
  intro s
  induction s with
  | zero =>
    intro x y z hxyz hsq
    have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    have hz0 : z = 0 := by nlinarith
    have hu0 : u = 0 := by omega
    rw [hx0, hy0, hz0, hu0, ← threePartBlockSqSum_directedTuran 0 W]
    have hm : ∀ r : Fin 3, modThreePartCard 0 r = 0 := fun r ↦ by simp [modThreePartCard]
    rw [hm 0, hm 1, hm 2]; exact ⟨le_rfl, fun _ ↦ by omega⟩
  | succ s ih =>
    intro x y z hxyz hsq
    by_cases hbal : x ≤ y + 1 ∧ y ≤ x + 1 ∧ x ≤ z + 1 ∧ z ≤ x + 1 ∧ y ≤ z + 1 ∧ z ≤ y + 1
    · let f : Fin 3 → ℕ := ![x, y, z]
      obtain ⟨τ, h21, h10⟩ := exists_perm_fin_three_sorted f
      obtain ⟨hsum_p, hp21, hp10, hp02⟩ := modThreePartCard_balanced u
      have hf_bal : f (τ 0) ≤ f (τ 2) + 1 := by
        have hpair : ∀ i j : Fin 3, f i ≤ f j + 1 := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> omega
        exact hpair (τ 0) (τ 2)
      have hf_sum : f (τ 0) + f (τ 1) + f (τ 2) = u := by
        have hsum_univ : ∑ i : Fin 3, f (τ i) = ∑ i : Fin 3, f i := τ.sum_comp f
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum_univ
        simpa [f] using hsum_univ.trans hxyz
      have hfp_eq : f (τ 0) = modThreePartCard u 0 ∧ f (τ 1) = modThreePartCard u 1 ∧
          f (τ 2) = modThreePartCard u 2 := by omega
      have hf_sq_eq :
          threePartBlockSqSum x y z W = threePartBlockSqSum (f (τ 0)) (f (τ 1)) (f (τ 2)) W :=
        (threePartBlockSqSum_perm_fin3 f τ W).symm
      rw [hf_sq_eq, hfp_eq.1, hfp_eq.2.1, hfp_eq.2.2, threePartBlockSqSum_directedTuran u W]
      exact ⟨le_rfl, fun _ ↦ hbal⟩
    · have hstep_ex : ∃ x' y' z' : ℕ, x' + y' + z' = u ∧
          x' ^ 2 + y' ^ 2 + z' ^ 2 < x ^ 2 + y ^ 2 + z ^ 2 ∧
          threePartBlockSqSum x y z W < threePartBlockSqSum x' y' z' W := by
        let f : Fin 3 → ℕ := ![x, y, z]
        obtain ⟨τ, h21, h10⟩ := exists_perm_fin_three_sorted f
        have hunbal : f (τ 2) + 2 ≤ f (τ 0) := by
          by_contra hc
          have h01 : f (τ 0) ≤ f (τ 1) + 1 := by omega
          have h02 : f (τ 0) ≤ f (τ 2) + 1 := by omega
          have h10' : f (τ 1) ≤ f (τ 0) + 1 := by omega
          have h12 : f (τ 1) ≤ f (τ 2) + 1 := by omega
          have h20 : f (τ 2) ≤ f (τ 0) + 1 := by omega
          have h21' : f (τ 2) ≤ f (τ 1) + 1 := by omega
          have hpair : ∀ i j : Fin 3, f (τ i) ≤ f (τ j) + 1 := by
            intro i j; fin_cases i <;> fin_cases j
            exacts [Nat.le_succ _, h01, h02, h10', Nat.le_succ _, h12, h20, h21', Nat.le_succ _]
          have hall : ∀ a b : Fin 3, f a ≤ f b + 1 := fun a b ↦ by
            simpa using hpair (τ.symm a) (τ.symm b)
          exact hbal ⟨hall 0 1, hall 1 0, hall 0 2, hall 2 0, hall 1 2, hall 2 1⟩
        let g : Fin 3 → ℕ := ![f (τ 0) - 1, f (τ 1), f (τ 2) + 1]
        let x' := g (τ.symm 0); let y' := g (τ.symm 1); let z' := g (τ.symm 2)
        have hf_sum : f (τ 0) + f (τ 1) + f (τ 2) = u := by
          have hs := τ.sum_comp f; rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
          exact hs.trans hxyz
        have hg_sum : g 0 + g 1 + g 2 = u := by
          change (f (τ 0) - 1) + f (τ 1) + (f (τ 2) + 1) = u; omega
        have hsum_xyz' : x' + y' + z' = u := by
          have hs := τ.symm.sum_comp g; rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
          exact hs.trans hg_sum
        have hsq_g : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 < f (τ 0) ^ 2 + f (τ 1) ^ 2 + f (τ 2) ^ 2 := by
          have hlt := sq_sub_one_add_sq_add_one_lt hunbal
          change (f (τ 0) - 1) ^ 2 + f (τ 1) ^ 2 + (f (τ 2) + 1) ^ 2 < _; omega
        have hsq_xyz' : x' ^ 2 + y' ^ 2 + z' ^ 2 < x ^ 2 + y ^ 2 + z ^ 2 := by
          have hs1 := τ.symm.sum_comp (fun i ↦ g i ^ 2)
          have hs2 := τ.sum_comp (fun i ↦ f i ^ 2)
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs1 hs2
          change x' ^ 2 + y' ^ 2 + z' ^ 2 = g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 at hs1
          change f (τ 0) ^ 2 + f (τ 1) ^ 2 + f (τ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 at hs2
          omega
        have h3_lt : threePartBlockSqSum x y z W < threePartBlockSqSum x' y' z' W := by
          have heq1 : threePartBlockSqSum x y z W =
              threePartBlockSqSum (f (τ 0)) (f (τ 1)) (f (τ 2)) W :=
            (threePartBlockSqSum_perm_fin3 f τ W).symm
          have heq2 : threePartBlockSqSum x' y' z' W = threePartBlockSqSum (g 0) (g 1) (g 2) W :=
            threePartBlockSqSum_perm_fin3 g τ.symm W
          have hswap23 : ∀ a b c : ℕ, threePartBlockSqSum a b c W = threePartBlockSqSum a c b W :=
            fun _ _ _ ↦ by simp only [threePartBlockSqSum_def]; ring
          rw [heq1, heq2, hswap23 (f (τ 0)) (f (τ 1)) (f (τ 2)), hswap23 (g 0) (g 1) (g 2)]
          exact threePartBlockSqSum_lt_of_unbalanced (f (τ 1)) W hunbal
        exact ⟨x', y', z', hsum_xyz', hsq_xyz', h3_lt⟩
      obtain ⟨x', y', z', hsum', hsq', hlt'⟩ := hstep_ex
      obtain ⟨hle', -⟩ := ih x' y' z' hsum' (by omega)
      exact ⟨(hlt'.trans_le hle').le, fun heq ↦ absurd (hlt'.trans_le hle') (by rw [heq]; omega)⟩

private lemma nonempty_iso_directedTuran_of_balanced_threePart {X : Type*} [Fintype X]
    {G : Digraph X} {u : ℕ} (hcard : Fintype.card X = u) (partOf : X → Fin 3)
    (hadj : ∀ x y : X, G.Adj x y ↔ partOf x ≠ partOf y)
    (hbal : ∀ r s : Fin 3,
      #(Finset.univ.filter fun x : X ↦ partOf x = r) ≤
        #(Finset.univ.filter fun x : X ↦ partOf x = s) + 1) :
    Nonempty (G.Iso (directedTuran u 3)) := by
  classical
  let c : Fin 3 → ℕ := fun r ↦ #(Finset.univ.filter fun x : X ↦ partOf x = r)
  obtain ⟨τ, h21, h10⟩ := exists_perm_fin_three_sorted c
  obtain ⟨hsum_p, hp21, hp10, hp02⟩ := modThreePartCard_balanced u
  have hc_sum : c (τ 0) + c (τ 1) + c (τ 2) = u := by
    have hsum_c : ∑ r : Fin 3, c r = u := by
      rw [← hcard, ← Finset.card_univ,
        ← Finset.card_eq_sum_card_fiberwise (f := partOf) (fun _ _ ↦ Finset.mem_univ _)]
    have hcomp : ∑ r : Fin 3, c (τ r) = ∑ r : Fin 3, c r := τ.sum_comp c
    rw [Fin.sum_univ_three] at hcomp; exact hcomp.trans hsum_c
  have hc02 : c (τ 0) ≤ c (τ 2) + 1 := hbal (τ 0) (τ 2)
  have hcp0 : c (τ 0) = modThreePartCard u 0 := by omega
  have hcp1 : c (τ 1) = modThreePartCard u 1 := by omega
  have hcp2 : c (τ 2) = modThreePartCard u 2 := by omega
  have hcp_eq : ∀ r : Fin 3, c (τ r) = modThreePartCard u r := by
    intro r; fin_cases r; exacts [hcp0, hcp1, hcp2]
  let part' : X → Fin 3 := fun x ↦ τ.symm (partOf x)
  let mod3 : Fin u → Fin 3 := fun v ↦ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
  have hfib_card : ∀ r : Fin 3,
      Fintype.card {x : X // part' x = r} = Fintype.card {v : Fin u // mod3 v = r} := by
    intro r; rw [Fintype.card_subtype, Fintype.card_subtype]
    have hleft : #(Finset.univ.filter fun x : X ↦ part' x = r) = c (τ r) := by
      dsimp only [c, part']; congr 1; ext x; simp [Equiv.symm_apply_eq]
    have hright : #(Finset.univ.filter fun v : Fin u ↦ mod3 v = r) = modThreePartCard u r := by
      dsimp only [modThreePartCard, mod3]
      exact congrArg Finset.card (Finset.filter_congr fun v _ ↦ Fin.ext_iff)
    rw [hleft, hright, hcp_eq r]
  let eFib : ∀ r : Fin 3, {x : X // part' x = r} ≃ {v : Fin u // mod3 v = r} :=
    fun r ↦ Fintype.equivOfCardEq (hfib_card r)
  let eX : (Σ r : Fin 3, {x : X // part' x = r}) ≃ X := Equiv.sigmaFiberEquiv part'
  let eU : (Σ r : Fin 3, {v : Fin u // mod3 v = r}) ≃ Fin u := Equiv.sigmaFiberEquiv mod3
  let e : X ≃ Fin u := eX.symm.trans ((Equiv.sigmaCongrRight eFib).trans eU)
  have hmod_e : ∀ x : X, mod3 (e x) = part' x := fun x ↦ (eFib (part' x) ⟨x, rfl⟩).2
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  rw [directedTuran_adj]
  have hmod_iff : (e x).val % 3 ≠ (e y).val % 3 ↔ mod3 (e x) ≠ mod3 (e y) := by
    simp [mod3, Fin.ext_iff]
  rw [hmod_iff, hmod_e, hmod_e]; dsimp only [part']
  rw [τ.symm.injective.ne_iff, ← hadj x y]

private lemma nonempty_iso_turanBlockChain_of_blocks :
    ∀ (p : ℕ) {W : Type*} [Fintype W] (E : Digraph W) (blk : W → Fin p) (u : Fin p → ℕ),
      (∀ i : Fin p, Fintype.card {x : W // blk x = i} = u i) →
      (∀ ⦃x y : W⦄, blk x < blk y → E.Adj x y ∧ ¬ E.Adj y x) →
      (∀ i : Fin p, Nonempty ((E.induce {x : W | blk x = i}).Iso (directedTuran (u i) 3))) →
      Nonempty (E.Iso (turanBlockChain (List.ofFn u)))
  | 0, W, _, E, blk, u, _, _, _ => by
    have : IsEmpty W := ⟨fun x ↦ Fin.elim0 (blk x)⟩
    have : IsEmpty (Fin (List.ofFn u).sum) := ⟨fun x ↦ Fin.elim0 x⟩
    exact ⟨⟨Equiv.equivOfIsEmpty W (Fin (List.ofFn u).sum), fun {x _} ↦ isEmptyElim x⟩⟩
  | p + 1, W, _, E, blk, u, hcard, hinter, hind => by
    classical
    obtain ⟨φ₀⟩ := hind 0
    let W₀ : Set W := {x : W | blk x = 0}
    let W' : Set W := {x : W | ¬ blk x = 0}
    let blk' : W' → Fin p := fun x ↦ (blk x.1).pred x.2
    let u' : Fin p → ℕ := fun j ↦ u j.succ
    have hcard' : ∀ j : Fin p, Fintype.card {x : W' // blk' x = j} = u' j := by
      intro j; dsimp only [u']; rw [← hcard j.succ]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1.1, by simpa [blk'] using congrArg Fin.succ x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, by
              change ¬ blk y.1 = 0; rw [y.2]; exact Fin.succ_ne_zero j⟩, by
            dsimp [blk']; simp [y.2]⟩
          left_inv := fun x ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
    have hinter' : ∀ ⦃x y : W'⦄, blk' x < blk' y →
        (E.induce W').Adj x y ∧ ¬ (E.induce W').Adj y x := by
      intro x y hlt
      have hltW : blk x.1 < blk y.1 := by
        rw [← Fin.succ_pred (blk x.1) x.2, ← Fin.succ_pred (blk y.1) y.2]
        exact Fin.succ_lt_succ_iff.mpr hlt
      simpa [Digraph.induce_adj] using hinter hltW
    have hind' : ∀ j : Fin p,
        Nonempty (((E.induce W').induce {x : W' | blk' x = j}).Iso (directedTuran (u' j) 3)) := by
      intro j; obtain ⟨ψ⟩ := hind j.succ
      let eqvSub : {x : W' | blk' x = j} ≃ {y : W | blk y = j.succ} :=
        { toFun := fun x ↦ ⟨x.1.1, by simpa [blk'] using congrArg Fin.succ x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, by
              change ¬ blk y.1 = 0; rw [y.2]; exact Fin.succ_ne_zero j⟩, by
            have hy_eq : blk y.1 = j.succ := y.2
            change (blk y.1).pred _ = j; simp [hy_eq]⟩
          left_inv := fun x ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
      let isoSub : ((E.induce W').induce {x : W' | blk' x = j}).Iso
          (E.induce {y : W | blk y = j.succ}) :=
        ⟨eqvSub, by intro a b; simp [Digraph.induce_adj, eqvSub]⟩
      exact ⟨isoSub.trans ψ⟩
    obtain ⟨φ'⟩ :=
      nonempty_iso_turanBlockChain_of_blocks p (E.induce W') blk' u' hcard' hinter' hind'
    have hofFn : List.ofFn u = u 0 :: List.ofFn u' := List.ofFn_succ
    let tail := List.ofFn u'
    let eSum : W ≃ W₀ ⊕ W' := (Equiv.sumCompl (fun x : W ↦ blk x = 0)).symm
    let castIso : (turanBlockChain (u 0 :: tail)).Iso (turanBlockChain (List.ofFn u)) :=
      hofFn ▸ RelIso.refl _
    refine ⟨(RelIso.mk
      (eSum.trans ((Equiv.sumCongr φ₀.toEquiv φ'.toEquiv).trans (consSumEquiv (u 0) tail)))
      ?_).trans castIso⟩
    intro x y
    simp only [Equiv.trans_apply]
    rcases hx : eSum x with x₀ | x' <;> rcases hy : eSum y with y₀ | y'
    · have hxx₀ : x = x₀.1 := by have := eSum.symm_apply_apply x; rw [hx] at this; exact this.symm
      have hyy₀ : y = y₀.1 := by have := eSum.symm_apply_apply y; rw [hy] at this; exact this.symm
      simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv]
      have hx_lt : (consSumEquiv (u 0) tail (.inl (φ₀ x₀))).val < u 0 := (φ₀ x₀).isLt
      have hy_lt : (consSumEquiv (u 0) tail (.inl (φ₀ y₀))).val < u 0 := (φ₀ y₀).isLt
      rw [turanBlockChain_cons_adj_of_lt hx_lt hy_lt]
      have hmk₁ : (⟨(consSumEquiv (u 0) tail (.inl (φ₀ x₀))).val, hx_lt⟩ : Fin (u 0)) = φ₀ x₀ := rfl
      have hmk₂ : (⟨(consSumEquiv (u 0) tail (.inl (φ₀ y₀))).val, hy_lt⟩ : Fin (u 0)) = φ₀ y₀ := rfl
      rw [hmk₁, hmk₂]
      exact φ₀.map_rel_iff.trans (Digraph.induce_adj.trans (by rw [← hxx₀, ← hyy₀]))
    · have hxx₀ : x = x₀.1 := by have := eSum.symm_apply_apply x; rw [hx] at this; exact this.symm
      have hyy' : y = y'.1 := by have := eSum.symm_apply_apply y; rw [hy] at this; exact this.symm
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, RelIso.coe_fn_toEquiv]
      have hx_lt : (consSumEquiv (u 0) tail (.inl (φ₀ x₀))).val < u 0 := (φ₀ x₀).isLt
      have hny_lt : ¬ (consSumEquiv (u 0) tail (.inr (φ' y'))).val < u 0 := by
        rw [val_consSumEquiv_inr]; omega
      have hblk_lt : blk x < blk y := by
        rw [hxx₀, hyy', x₀.2]; exact Nat.pos_iff_ne_zero.mpr (Fin.val_ne_of_ne y'.2)
      exact iff_of_true (turanBlockChain_cons_adj_of_lt_of_ge hx_lt hny_lt) (hinter hblk_lt).1
    · have hxx' : x = x'.1 := by have := eSum.symm_apply_apply x; rw [hx] at this; exact this.symm
      have hyy₀ : y = y₀.1 := by have := eSum.symm_apply_apply y; rw [hy] at this; exact this.symm
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, RelIso.coe_fn_toEquiv]
      have hnx_lt : ¬ (consSumEquiv (u 0) tail (.inr (φ' x'))).val < u 0 := by
        rw [val_consSumEquiv_inr]; omega
      have hy_lt : (consSumEquiv (u 0) tail (.inl (φ₀ y₀))).val < u 0 := (φ₀ y₀).isLt
      have hblk_lt : blk y < blk x := by
        rw [hxx', hyy₀, y₀.2]; exact Nat.pos_iff_ne_zero.mpr (Fin.val_ne_of_ne x'.2)
      exact iff_of_false (not_turanBlockChain_cons_adj_of_ge_of_lt hnx_lt hy_lt) (hinter hblk_lt).2
    · have hxx' : x = x'.1 := by have := eSum.symm_apply_apply x; rw [hx] at this; exact this.symm
      have hyy' : y = y'.1 := by have := eSum.symm_apply_apply y; rw [hy] at this; exact this.symm
      simp only [Equiv.sumCongr_apply, Sum.map_inr, RelIso.coe_fn_toEquiv]
      have hnx_lt : ¬ (consSumEquiv (u 0) tail (.inr (φ' x'))).val < u 0 := by
        rw [val_consSumEquiv_inr]; omega
      have hny_lt : ¬ (consSumEquiv (u 0) tail (.inr (φ' y'))).val < u 0 := by
        rw [val_consSumEquiv_inr]; omega
      rw [turanBlockChain_cons_adj_of_ge hnx_lt hny_lt]
      have hmk₁ : (⟨(consSumEquiv (u 0) tail (.inr (φ' x'))).val - u 0,
          sub_lt_tail_sum _ hnx_lt⟩ : Fin tail.sum) = φ' x' :=
        Fin.ext (by dsimp only; rw [val_consSumEquiv_inr]; omega)
      have hmk₂ : (⟨(consSumEquiv (u 0) tail (.inr (φ' y'))).val - u 0,
          sub_lt_tail_sum _ hny_lt⟩ : Fin tail.sum) = φ' y' :=
        Fin.ext (by dsimp only; rw [val_consSumEquiv_inr]; omega)
      rw [hmk₁, hmk₂]
      exact φ'.map_rel_iff.trans (Digraph.induce_adj.trans (by rw [← hxx', ← hyy']))

private lemma sum_blockContrib_ofFn :
    ∀ (p : ℕ) (u : Fin p → ℕ),
      outDegreeSqSum (turanBlockChain (List.ofFn u)) =
        ∑ i : Fin p,
          (outDegreeSqSum (directedTuran (u i) 3) +
            2 * ((List.ofFn u).drop (i.val + 1)).sum * (directedTuran (u i) 3).arcCount +
            u i * ((List.ofFn u).drop (i.val + 1)).sum ^ 2)
  | 0, u => by simp [outDegreeSqSum_isEmpty]
  | p + 1, u => by
    rw [List.ofFn_succ, outDegreeSqSum_turanBlockChain_cons,
      sum_blockContrib_ofFn p (fun j ↦ u j.succ), Fin.sum_univ_succ]
    simp

/-- **Macroscopic $T_3$-block-chain decomposition of `extremalBlowup`**: for every $R_4$-extremal
digraph `D` on `V`, `extremalBlowup hext` partitions `V` into `p` nonempty ordered blocks of sizes
`sizes = [u_0, ..., u_{p - 1}]` summing to `Fintype.card V` such that `extremalBlowup hext` is
isomorphic to `turanBlockChain sizes`, inter-block arcs are strictly forward, and intra-block arcs
connect precisely the distinct `nonadjSetoid` classes. -/
theorem IsR4Extremal.exists_block_decomposition {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    ∃ (p : ℕ) (blk : V → Fin p) (u : Fin p → ℕ),
      (∀ i : Fin p, 1 ≤ u i) ∧
      (∀ i : Fin p, {x : V | blk x = i}.ncard = u i) ∧
      (List.ofFn u).sum = Fintype.card V ∧
      Nonempty ((extremalBlowup hext).Iso (turanBlockChain (List.ofFn u))) ∧
      (∀ ⦃x y : V⦄, blk x < blk y →
        (extremalBlowup hext).Adj x y ∧ ¬ (extremalBlowup hext).Adj y x ∧
          ¬ (nonadjSetoid hext).r x y) ∧
      (∀ ⦃x y : V⦄, blk x = blk y →
        ((extremalBlowup hext).Adj x y ↔ ¬ (nonadjSetoid hext).r x y)) := by
  classical
  let Q := semicompleteQuotient hext
  let D' := extremalBlowup hext
  have hQ_semi : Q.IsSemicomplete := isSemicomplete_semicompleteQuotient hext
  have hQ_free : r4Tournament.IsFree Q := isFree_r4Tournament_semicompleteQuotient hext
  obtain ⟨p, eSCC, -, hadj_scc⟩ := hQ_semi.exists_scc_equiv_fin_strictMono
  let π : V → NonAdjQuotient hext := @Quotient.mk _ (nonadjSetoid hext)
  let blk : V → Fin p := fun x ↦ eSCC.symm (Q.toSCC (π x))
  let U : Fin p → Finset V := fun i ↦ Finset.univ.filter (fun x : V ↦ blk x = i)
  let u : Fin p → ℕ := fun i ↦ #(U i)
  have hu_pos : ∀ i : Fin p, 1 ≤ u i := by
    intro i; obtain ⟨c, hc⟩ := (eSCC i).carrier_nonempty; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      dsimp [blk]; rw [Digraph.SCC.mem_carrier.mp hc, eSCC.symm_apply_apply]⟩⟩
  have hu_ncard : ∀ i : Fin p, {x : V | blk x = i}.ncard = u i := by
    intro i; have hcoe : ((U i : Finset V) : Set V) = {x : V | blk x = i} := by ext x; simp [U]
    rw [← hcoe, Set.ncard_coe_finset]
  have hsum_u : (List.ofFn u).sum = Fintype.card V := by
    rw [List.sum_ofFn, ← Finset.card_univ,
      ← Finset.card_eq_sum_card_fiberwise (f := blk) (fun _ _ ↦ Finset.mem_univ _)]
  have hinter : ∀ ⦃x y : V⦄, blk x < blk y →
      D'.Adj x y ∧ ¬ D'.Adj y x ∧ ¬ (nonadjSetoid hext).r x y := by
    intro x y hlt
    have hx_mem : π x ∈ (eSCC (blk x)).carrier := by rw [Digraph.SCC.mem_carrier]; simp [blk]
    have hy_mem : π y ∈ (eSCC (blk y)).carrier := by rw [Digraph.SCC.mem_carrier]; simp [blk]
    obtain ⟨hxy, hnyx⟩ := hadj_scc hlt hx_mem hy_mem
    refine ⟨hxy, hnyx, fun hrel ↦ hlt.ne ?_⟩
    have hπeq : π x = π y := Quotient.sound hrel
    dsimp [blk]; rw [hπeq]
  have hscc_le3 : ∀ i : Fin p, (eSCC i).finset.card ≤ 3 :=
    fun i ↦ card_scc_le_three_of_isSemicomplete_isFree_r4 hQ_semi hQ_free (eSCC i)
  let clsIdx : ∀ i : Fin p, (eSCC i).finset → Fin 3 := fun i ↦
    Fin.castLE (hscc_le3 i) ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe (eSCC i).finset))
  have hclsIdx_inj : ∀ i : Fin p, Injective (clsIdx i) := fun i ↦
    (Fin.castLE_injective (hscc_le3 i)).comp (Equiv.injective _)
  have hπ_mem : ∀ (i : Fin p) (x : V), blk x = i → π x ∈ (eSCC i).finset := fun i x hbx ↦ by
    rw [Digraph.SCC.mem_finset]; simpa [blk] using congrArg eSCC hbx
  let partOf : ∀ i : Fin p, {x : V // blk x = i} → Fin 3 :=
    fun i x ↦ clsIdx i ⟨π x.1, hπ_mem i x.1 x.2⟩
  have hpartOf_eq_iff : ∀ (i : Fin p) (x y : {x : V // blk x = i}),
      partOf i x = partOf i y ↔ π x.1 = π y.1 := fun i x y ↦
    ⟨fun h ↦ Subtype.ext_iff.mp (hclsIdx_inj i h),
      fun h ↦ by dsimp only [partOf]; congr 1; exact Subtype.ext h⟩
  let W_down : Fin p → ℕ := fun i ↦ ((List.ofFn u).drop (i.val + 1)).sum
  have hW_down_eq : ∀ i : Fin p, W_down i = #(Finset.univ.filter fun y : V ↦ i < blk y) := by
    intro i
    have hall_sum : ∀ (m : ℕ) (f : Fin m → ℕ) (k : ℕ),
        ((List.ofFn f).drop k).sum = ∑ j : Fin m, if k ≤ j.val then f j else 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        intro f k; rcases k with _ | k
        · rw [List.drop_zero, List.sum_ofFn]; simp
        · rw [List.ofFn_succ, List.drop_succ_cons, ihm (fun j ↦ f j.succ) k, Fin.sum_univ_succ]
          simp
    have hdrop : W_down i = ∑ j : Fin p with i < j, u j := by
      dsimp [W_down]; rw [hall_sum p u (i.val + 1), Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦
        if_ctx_congr (Nat.succ_le_iff.trans Fin.lt_def.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hdrop]
    have hbiU : Finset.univ.filter (fun y : V ↦ i < blk y) =
        (Finset.univ.filter (fun j : Fin p ↦ i < j)).biUnion U := by ext y; simp [U]
    rw [hbiU, Finset.card_biUnion]
    exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  let pCard : Fin p → Fin 3 → ℕ := fun i r ↦
    #(Finset.univ.filter fun x : {x : V // blk x = i} ↦ partOf i x = r)
  have hpCard_sum : ∀ i : Fin p, pCard i 0 + pCard i 1 + pCard i 2 = u i := fun i ↦
    (Fin.sum_univ_three (pCard i)).symm.trans <|
      (Finset.card_eq_sum_card_fiberwise (f := partOf i)
        (fun _ _ ↦ Finset.mem_univ _)).symm.trans
        (Finset.card_univ.trans (Fintype.card_subtype _))
  have hout_le_part : ∀ (i : Fin p) (x : {x : V // blk x = i}),
      D'.outDegree x.1 ≤ u i - pCard i (partOf i x) + W_down i ∧
        (D'.outDegree x.1 = u i - pCard i (partOf i x) + W_down i →
          ∀ y : {y : V // blk y = i}, partOf i x ≠ partOf i y → D'.Adj x.1 y.1) := by
    intro i x
    let S_in : Finset V := (U i).filter (fun y ↦ D'.Adj x.1 y)
    let S_out : Finset V := Finset.univ.filter (fun y ↦ i < blk y)
    have hdisj : Disjoint S_in S_out := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
      (Finset.mem_filter.mp hy₂).2.ne (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2.symm
    have hunion : Finset.univ.filter (fun y : V ↦ D'.Adj x.1 y) = S_in ∪ S_out := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_in, S_out, U]
      rcases lt_trichotomy (blk y) i with hlt | heq | hgt
      · have hnot : ¬ D'.Adj x.1 y :=
          (hinter (x := y) (y := x.1) (by rw [x.2]; exact hlt)).2.1
        simp [hnot, hlt.ne, not_lt_of_gt hlt]
      · simp [heq]
      · have hadj : D'.Adj x.1 y :=
          (hinter (x := x.1) (y := y) (by rw [x.2]; exact hgt)).1
        simp [hadj, hgt.ne', hgt]
    have hout_eq : D'.outDegree x.1 = #S_in + W_down i := by
      rw [Digraph.outDegree_eq_card_filter, hunion, Finset.card_union_of_disjoint hdisj, hW_down_eq]
    let diffSet : Finset V := (U i).filter (fun y ↦ ¬ π x.1 = π y)
    have hSin_sub : S_in ⊆ diffSet := by
      intro y hy; obtain ⟨hyU, hadj⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyU, fun hπ ↦ ?_⟩
      change Q.Adj (π x.1) (π y) at hadj; rw [hπ] at hadj
      exact hQ_semi.isLoopless.not_adj_self _ hadj
    have hdiff_card : #diffSet = u i - pCard i (partOf i x) := by
      have hpart_same : #((U i).filter (fun y ↦ π x.1 = π y)) = pCard i (partOf i x) := by
        dsimp only [pCard]
        refine Finset.card_bij
          (fun y hy ↦ ⟨y, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hpartOf_eq_iff i ⟨y, _⟩ x).mpr (Finset.mem_filter.mp hy).2.symm⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩,
            (hpartOf_eq_iff i x z).mp (Finset.mem_filter.mp hz).2.symm⟩, rfl⟩)
      have htot := Finset.card_filter_add_card_filter_not (s := U i) (p := fun y ↦ π x.1 = π y)
      change #((U i).filter (fun y ↦ π x.1 = π y)) + #diffSet = u i at htot; omega
    refine ⟨by
      rw [hout_eq, ← hdiff_card]; exact Nat.add_le_add_right (Finset.card_le_card hSin_sub) _,
      fun heq y hne_part ↦ ?_⟩
    have hSet_eq : S_in = diffSet := Finset.eq_of_subset_of_card_le hSin_sub (by omega)
    have hy_diff : y.1 ∈ diffSet := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩,
        fun hπ ↦ hne_part ((hpartOf_eq_iff i x y).mpr hπ)⟩
    rw [← hSet_eq] at hy_diff; exact (Finset.mem_filter.mp hy_diff).2
  have hcap_sum : ∀ i : Fin p,
      (∑ z : {z : V // blk z = i}, (u i - pCard i (partOf i z) + W_down i) ^ 2) =
        threePartBlockSqSum (pCard i 0) (pCard i 1) (pCard i 2) (W_down i) := by
    intro i
    rw [← Finset.sum_fiberwise_of_maps_to (g := partOf i) (fun _ _ ↦ Finset.mem_univ _),
      Fin.sum_univ_three, threePartBlockSqSum_def]
    have hf : ∀ r : Fin 3,
        (∑ z ∈ Finset.univ.filter (fun z : {z : V // blk z = i} ↦ partOf i z = r),
            (u i - pCard i (partOf i z) + W_down i) ^ 2) =
          pCard i r * (u i - pCard i r + W_down i) ^ 2 := fun r ↦
      (Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]).trans (by simp [pCard])
    rw [hf 0, hf 1, hf 2]; have hsum_i := hpCard_sum i
    have h0 : u i - pCard i 0 = pCard i 1 + pCard i 2 := by omega
    have h1 : u i - pCard i 1 = pCard i 0 + pCard i 2 := by omega
    have h2 : u i - pCard i 2 = pCard i 0 + pCard i 1 := by omega
    rw [h0, h1, h2]
  have hsub_sum : ∀ i : Fin p,
      (∑ x ∈ U i, D'.outDegree x ^ 2) = ∑ x : {x : V // blk x = i}, D'.outDegree x.1 ^ 2 := by
    intro i
    have hU_eq : U i = (Finset.univ : Finset {x : V // blk x = i}).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by ext z; simp [U]
    rw [hU_eq, Finset.sum_map]; rfl
  have hblock_le : ∀ i : Fin p,
      (∑ x ∈ U i, D'.outDegree x ^ 2) ≤
        threePartBlockSqSum (pCard i 0) (pCard i 1) (pCard i 2) (W_down i) := fun i ↦ by
    rw [hsub_sum i, ← hcap_sum i]
    exact Finset.sum_le_sum fun x _ ↦ Nat.pow_le_pow_left (hout_le_part i x).1 2
  let sizes := List.ofFn u
  have hchain_ub : outDegreeSqSum (turanBlockChain sizes) ≤ outDegreeSqSum D' := by
    let eV : Fin sizes.sum ≃ V := Fintype.equivOfCardEq ((Fintype.card_fin _).trans hsum_u)
    let η := (turanBlockChain sizes).isoMapEquiv eV
    have hl := η.isLoopless_iff.mp (isLoopless_turanBlockChain sizes)
    have hf : r4Tournament.IsFree ((turanBlockChain sizes).mapEquiv eV) := by
      rw [Digraph.isFree_iff, ← η.containsCopy_iff_right]
      exact Digraph.isFree_iff.mp (isFree_r4Tournament_turanBlockChain sizes)
    calc
      outDegreeSqSum (turanBlockChain sizes)
          = outDegreeSqSum ((turanBlockChain sizes).mapEquiv eV) := outDegreeSqSum_iso_eq η
      _ ≤ outDegreeSqSum D := hext.outDegreeSqSum_le hl hf
      _ = outDegreeSqSum D' := (outDegreeSqSum_extremalBlowup_eq hext).symm
  have htot_split : outDegreeSqSum D' = ∑ i : Fin p, ∑ x ∈ U i, D'.outDegree x ^ 2 := by
    rw [outDegreeSqSum_def,
      ← Finset.sum_fiberwise_of_maps_to (g := blk) (fun _ _ ↦ Finset.mem_univ _)]
  let idealContrib : Fin p → ℕ := fun i ↦
    outDegreeSqSum (directedTuran (u i) 3) +
      2 * W_down i * (directedTuran (u i) 3).arcCount +
      u i * W_down i ^ 2
  have hchain_sum_eq : outDegreeSqSum (turanBlockChain sizes) = ∑ i : Fin p, idealContrib i :=
    sum_blockContrib_ofFn p u
  have h3le_ideal : ∀ i : Fin p,
      threePartBlockSqSum (pCard i 0) (pCard i 1) (pCard i 2) (W_down i) ≤ idealContrib i :=
    fun i ↦ (threePartBlockSqSum_le_balanced (W_down i) (hpCard_sum i)).1
  have hblock_le_ideal : ∀ i : Fin p, (∑ x ∈ U i, D'.outDegree x ^ 2) ≤ idealContrib i :=
    fun i ↦ (hblock_le i).trans (h3le_ideal i)
  have hall_eq_ideal : ∀ i : Fin p, (∑ x ∈ U i, D'.outDegree x ^ 2) = idealContrib i := by
    have hsum_eq : (∑ i : Fin p, ∑ x ∈ U i, D'.outDegree x ^ 2) = ∑ i : Fin p, idealContrib i :=
      le_antisymm (Finset.sum_le_sum fun i _ ↦ hblock_le_ideal i)
        (by rw [← htot_split, ← hchain_sum_eq]; exact hchain_ub)
    exact fun i ↦ (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hblock_le_ideal j).mp
      hsum_eq i (Finset.mem_univ i)
  have hpart_bal : ∀ (i : Fin p) (r s : Fin 3), pCard i r ≤ pCard i s + 1 := by
    intro i r s
    have h3eq :
        threePartBlockSqSum (pCard i 0) (pCard i 1) (pCard i 2) (W_down i) = idealContrib i :=
      le_antisymm (h3le_ideal i) ((hall_eq_ideal i).symm.trans_le (hblock_le i))
    obtain ⟨hb01, hb10, hb02, hb20, hb12, hb21⟩ :=
      (threePartBlockSqSum_le_balanced (W_down i) (hpCard_sum i)).2 h3eq
    fin_cases r <;> fin_cases s
    exacts [Nat.le_succ _, hb01, hb02, hb10, Nat.le_succ _, hb12, hb20, hb21, Nat.le_succ _]
  have hintra_complete : ∀ (i : Fin p) (x y : {x : V // blk x = i}),
      D'.Adj x.1 y.1 ↔ partOf i x ≠ partOf i y := by
    intro i x y
    refine ⟨fun hadj heq ↦ ?_, fun hne ↦ ?_⟩
    · have hπ := (hpartOf_eq_iff i x y).mp heq
      change Q.Adj (π x.1) (π y.1) at hadj; rw [hπ] at hadj
      exact hQ_semi.isLoopless.not_adj_self _ hadj
    · have hsum_sq_eq :
          (∑ z : {z : V // blk z = i}, D'.outDegree z.1 ^ 2) =
            ∑ z : {z : V // blk z = i}, (u i - pCard i (partOf i z) + W_down i) ^ 2 :=
        le_antisymm (Finset.sum_le_sum fun z _ ↦ Nat.pow_le_pow_left (hout_le_part i z).1 2)
          (by rw [hcap_sum i, ← hsub_sum i, hall_eq_ideal i]; exact h3le_ideal i)
      have hx_sq := (Finset.sum_eq_sum_iff_of_le fun z _ ↦
        Nat.pow_le_pow_left (hout_le_part i z).1 2).mp hsum_sq_eq x (Finset.mem_univ x)
      exact (hout_le_part i x).2 (Nat.pow_left_injective (by decide : 2 ≠ 0) hx_sq) y hne
  have hind_iso : ∀ i : Fin p,
      Nonempty ((D'.induce {x : V | blk x = i}).Iso (directedTuran (u i) 3)) := fun i ↦
    nonempty_iso_directedTuran_of_balanced_threePart (Fintype.card_subtype _) (partOf i)
      (fun x y ↦ Digraph.induce_adj.trans (hintra_complete i x y)) (hpart_bal i)
  obtain ⟨Φ⟩ := nonempty_iso_turanBlockChain_of_blocks p D' blk u
    (fun _ ↦ Fintype.card_subtype _) (fun _ _ hlt ↦ ⟨(hinter hlt).1, (hinter hlt).2.1⟩) hind_iso
  refine ⟨p, blk, u, hu_pos, hu_ncard, hsum_u, ⟨Φ⟩, hinter, fun x y hblk ↦ ?_⟩
  have h := hintra_complete (blk x) ⟨x, rfl⟩ ⟨y, hblk.symm⟩
  rw [ne_eq, hpartOf_eq_iff] at h
  exact h.trans (not_congr Quotient.eq)

end MacroscopicBlockChain

end Papers.arxiv_2609_05042
