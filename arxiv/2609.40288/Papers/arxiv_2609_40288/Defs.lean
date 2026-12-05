module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Person, "Another proof that the two
   color bipartite Ramsey number is $O(2^t)$", arXiv:2609.40288,
   https://arxiv.org/abs/2609.40288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Definitions and Combinatorial Invariants for Bipartite Ramsey Density Bounds

This module formalizes the foundational definitions, bipartite graph constructions, book/core
combinatorial invariants, logarithmic target-step function, and multi-color bipartite Ramsey
numbers from Sections 1–3 of Yury Person, *Another proof that the two color bipartite Ramsey
number is $O(2^t)$* (`arXiv:2609.40288`):

1. **Positive part and logarithmic step function**: `posPart` ($x_+ = \max\{x, 0\}$) and
   `gStep` ($g_b(r) = 1 + \lceil 3 \log_b r \rceil$, equation `\eqref{eq:g}`).
2. **Bipartite common neighborhoods, edge density, and bicliques**: `commonNeighborsLeft`,
   `commonNeighborsRight`, `bipartiteEdgeDensity` ($\mathrm{d}(V_1, V_2) = e(G)/(n_1 n_2)$),
   `HasBiclique` ($K_{r,s}$ with $r$ vertices in $V_1$ and $s$ vertices in $V_2$), equivalence with
   canonical `completeBipartiteGraph (Fin t) (Fin t) ⊑ G`, `inducedBipartite`, and `swapBipartite`.
3. **Combinatorial book/core invariant (Section 3)**: `BookCoreInvariant` (equation
   `\eqref{eq:invariant}`), completion of $K_{t,t}$ from a residual $K_{r,s}$
   (`BookCoreInvariant.hasBiclique_of_residual`), and invariant preservation under spine extension
   and class exchange (`BookCoreInvariant.step`).
4. **Asymmetric and multi-color bipartite Ramsey numbers**: `IsAsymBipartiteRamsey` and
   `asymBipartiteRamsey` ($b(s,t)$), `IsMultiBipartiteRamsey` and `multiBipartiteRamsey`
   ($b_q(t)$), and consistency with canonical `SimpleGraph.bipartiteRamsey` at $q = 2$.
-/

public section

open Finset SimpleGraph
open PaperLib

namespace Papers.arxiv_2609_40288

/-! ### 1. Positive Part and Logarithmic Target Step Function -/

/-- The positive part $x_+ := \max\{x, 0\}$ of a real number $x$ (Section 2, L127). -/
def posPart (x : ℝ) : ℝ := max x 0

theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

@[simp]
theorem posPart_apply (x : ℝ) : posPart x = max x 0 := by rfl

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0

theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

theorem posPart_zero : posPart 0 = 0 := max_self 0

theorem posPart_mono {x y : ℝ} (hxy : x ≤ y) : posPart x ≤ posPart y :=
  max_le_max_right 0 hxy

/-- Algebraic identity $x_+ - x = (-x)_+$ used in the proof of Lemma 2.2 (L191). -/
theorem posPart_sub_self (x : ℝ) : posPart x - x = posPart (-x) := by
  simp only [posPart, max_def]
  split_ifs <;> linarith

/-- Pointwise identity $(1 - x)_+ + x = \max\{x, 1\}$ used in the proof of Lemma 2.2 (L186–191). -/
theorem posPart_one_sub_add (x : ℝ) : posPart (1 - x) + x = max x 1 := by
  simp only [posPart, max_def]
  split_ifs <;> linarith

/-- The logarithmic target step function $g_b(r) := 1 + \lceil 3 \log_b r \rceil$
(Section 3, equation `\eqref{eq:g}`, L223). -/
noncomputable def gStep (b : ℝ) (r : ℕ) : ℕ :=
  1 + ⌈3 * Real.logb b (r : ℝ)⌉₊

theorem gStep_def (b : ℝ) (r : ℕ) :
    gStep b r = 1 + ⌈3 * Real.logb b (r : ℝ)⌉₊ := by rfl

@[simp]
theorem gStep_pos (b : ℝ) (r : ℕ) : 0 < gStep b r := by
  rw [gStep_def]
  omega

theorem one_le_gStep (b : ℝ) (r : ℕ) : 1 ≤ gStep b r :=
  gStep_pos b r

/-! ### 2. Common Neighborhoods, Edge Density, and Bipartite Bicliques -/

section BipartiteCarriers

variable {V₁ V₂ : Type*}

/-- The common neighborhood $N(U) \subseteq V_2$ of a subset $U \subseteq V_1$ in a bipartite graph
$G$ on `V₁ ⊕ V₂` (Section 2, L127). -/
def commonNeighborsLeft [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (U : Finset V₁) : Finset V₂ :=
  Finset.univ.filter fun y : V₂ ↦ ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y)

theorem commonNeighborsLeft_def [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (U : Finset V₁) :
    commonNeighborsLeft G U =
      Finset.univ.filter fun y : V₂ ↦ ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y) := by rfl

@[simp]
theorem mem_commonNeighborsLeft [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    {U : Finset V₁} {y : V₂} :
    y ∈ commonNeighborsLeft G U ↔ ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y) := by
  simp [commonNeighborsLeft_def]

/-- The common neighborhood $N(U) \subseteq V_1$ of a subset $U \subseteq V_2$ in a bipartite graph
$G$ on `V₁ ⊕ V₂` (Section 2, L127). -/
def commonNeighborsRight [Fintype V₁] (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (U : Finset V₂) : Finset V₁ :=
  Finset.univ.filter fun x : V₁ ↦ ∀ y ∈ U, G.Adj (Sum.inl x) (Sum.inr y)

theorem commonNeighborsRight_def [Fintype V₁] (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (U : Finset V₂) :
    commonNeighborsRight G U =
      Finset.univ.filter fun x : V₁ ↦ ∀ y ∈ U, G.Adj (Sum.inl x) (Sum.inr y) := by rfl

@[simp]
theorem mem_commonNeighborsRight [Fintype V₁] {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    {U : Finset V₂} {x : V₁} :
    x ∈ commonNeighborsRight G U ↔ ∀ y ∈ U, G.Adj (Sum.inl x) (Sum.inr y) := by
  simp [commonNeighborsRight_def]

/-- The bipartite edge density $\mathrm{d}(V_1, V_2) := \frac{e(G)}{n_1 n_2}$ of a bipartite graph
$G$ on `V₁ ⊕ V₂` (Theorem 1.1, L98). -/
noncomputable def bipartiteEdgeDensity [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] : ℝ :=
  (#G.edgeFinset : ℝ) / ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))

theorem bipartiteEdgeDensity_def [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] :
    bipartiteEdgeDensity G =
      (#G.edgeFinset : ℝ) / ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) := by rfl

theorem bipartiteEdgeDensity_nonneg [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] :
    0 ≤ bipartiteEdgeDensity G := by
  rw [bipartiteEdgeDensity_def]
  positivity

/-- Oriented biclique containment: `HasBiclique G r s` holds if $G$ contains a copy of $K_{r,s}$
with $r$ vertices in the first class $V_1$ and $s$ vertices in the second class $V_2$
(Section 1, L62; Section 2, L136; Lemma 4.1, L252). -/
def HasBiclique (G : SimpleGraph (V₁ ⊕ V₂)) (r s : ℕ) : Prop :=
  ∃ (A : Finset V₁) (B : Finset V₂),
    #A = r ∧ #B = s ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)

theorem hasBiclique_def (G : SimpleGraph (V₁ ⊕ V₂)) (r s : ℕ) :
    HasBiclique G r s =
      (∃ (A : Finset V₁) (B : Finset V₂),
        #A = r ∧ #B = s ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) := by rfl

@[simp]
theorem hasBiclique_iff (G : SimpleGraph (V₁ ⊕ V₂)) (r s : ℕ) :
    HasBiclique G r s ↔
      ∃ (A : Finset V₁) (B : Finset V₂),
        #A = r ∧ #B = s ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b) := by rfl

/-- Characterization of `HasBiclique G r s` via a subset $U \subseteq V_1$ of size $r$ whose common
neighborhood $N(U) \subseteq V_2$ has size at least $s$. -/
theorem hasBiclique_iff_exists_commonNeighborsLeft_card_ge [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (r s : ℕ) :
    HasBiclique G r s ↔ ∃ U : Finset V₁, #U = r ∧ s ≤ #(commonNeighborsLeft G U) := by
  constructor
  · rintro ⟨A, B, hA, hB, hAB⟩
    refine ⟨A, hA, ?_⟩
    rw [← hB]
    apply Finset.card_le_card
    intro y hy
    rw [mem_commonNeighborsLeft]
    exact fun x hx ↦ hAB x hx y hy
  · rintro ⟨U, hU, hcard⟩
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨U, B, hU, hBcard, fun x hx y hy ↦ (mem_commonNeighborsLeft.mp (hBsub hy)) x hx⟩

/-- Every oriented $K_{r,s}$ in $G$ gives a canonical subgraph copy
`completeBipartiteGraph (Fin r) (Fin s) ⊑ G`. -/
theorem HasBiclique.isContained_completeBipartiteGraph
    {G : SimpleGraph (V₁ ⊕ V₂)} {r s : ℕ} (h : HasBiclique G r s) :
    completeBipartiteGraph (Fin r) (Fin s) ⊑ G := by
  classical
  rcases h with ⟨A, B, hA, hB, hAB⟩
  rw [completeBipartiteGraph_isContained_iff]
  refine ⟨A.map ⟨Sum.inl, Sum.inl_injective⟩, B.map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ?_, ?_⟩
  · simp [hA]
  · simp [hB]
  · intro x hx y hy
    rw [mem_coe, mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hAB a ha b hb

/-- Consequently, if `completeBipartiteGraph (Fin r) (Fin s)` is free in $G$, then $G$ has no
oriented $K_{r,s}$. -/
theorem not_hasBiclique_of_free_completeBipartiteGraph
    {G : SimpleGraph (V₁ ⊕ V₂)} {r s : ℕ}
    (hfree : (completeBipartiteGraph (Fin r) (Fin s)).Free G) :
    ¬ HasBiclique G r s :=
  fun h ↦ hfree h.isContained_completeBipartiteGraph

private lemma card_preimage_eq_of_forall_mem {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {S : Finset β} (hS : ∀ y ∈ S, ∃ x : α, y = f x) :
    #(S.preimage f hf.injOn) = #S := by
  have hmap : (S.preimage f hf.injOn).map ⟨f, hf⟩ = S := by
    ext y
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ by obtain ⟨x, rfl⟩ := hS y hy; exact ⟨x, hy, rfl⟩⟩
  rw [← Finset.card_map ⟨f, hf⟩, hmap]

private lemma hasBiclique_of_isCompleteBetween_inl {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {L R : Finset (V₁ ⊕ V₂)} {t : ℕ}
    (hL : #L = t) (hR : #R = t) (hcomp : G.IsCompleteBetween L R)
    {v₀ : V₁} (hv₀ : Sum.inl v₀ ∈ L) {y₀ : V₁ ⊕ V₂} (hy₀ : y₀ ∈ R) :
    HasBiclique G t t := by
  have hRinr : ∀ y ∈ R, ∃ w : V₂, y = Sum.inr w := fun y hy ↦ by
    have hadj := hG (hcomp hv₀ hy)
    cases y with
    | inl _ => simp [completeBipartiteGraph_adj] at hadj
    | inr w => exact ⟨w, rfl⟩
  obtain ⟨w₀, hw₀⟩ := hRinr y₀ hy₀
  have hLinl : ∀ x ∈ L, ∃ v : V₁, x = Sum.inl v := fun x hx ↦ by
    have hadj := hG (hcomp hx hy₀)
    rw [hw₀] at hadj
    cases x with
    | inl v => exact ⟨v, rfl⟩
    | inr _ => simp [completeBipartiteGraph_adj] at hadj
  exact ⟨L.preimage Sum.inl Sum.inl_injective.injOn,
    R.preimage Sum.inr Sum.inr_injective.injOn,
    (card_preimage_eq_of_forall_mem Sum.inl_injective hLinl).trans hL,
    (card_preimage_eq_of_forall_mem Sum.inr_injective hRinr).trans hR,
    fun _ ha _ hb ↦ hcomp (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)⟩

/-- For symmetric targets $r = s = t$, `HasBiclique G t t` is equivalent to the canonical Mathlib
subgraph containment `completeBipartiteGraph (Fin t) (Fin t) ⊑ G` whenever
`G ≤ completeBipartiteGraph V₁ V₂`. -/
theorem hasBiclique_self_iff_isContained {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (t : ℕ) :
    HasBiclique G t t ↔ completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  classical
  refine ⟨fun h ↦ h.isContained_completeBipartiteGraph, fun hcont ↦ ?_⟩
  cases t with
  | zero => exact ⟨∅, ∅, rfl, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k =>
    rw [completeBipartiteGraph_isContained_iff] at hcont
    rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
    simp only [Fintype.card_fin] at hLcard hRcard
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #L)
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #R)
    cases hx₀' : x₀ with
    | inl v₀ =>
      exact hasBiclique_of_isCompleteBetween_inl hG hLcard hRcard hcomp (hx₀' ▸ hx₀) hy₀
    | inr w₀ =>
      have hadj := hG (hcomp hx₀ hy₀)
      rw [hx₀'] at hadj
      cases hy₀' : y₀ with
      | inr _ =>
        rw [hy₀'] at hadj
        simp [completeBipartiteGraph_adj] at hadj
      | inl v₀ =>
        exact hasBiclique_of_isCompleteBetween_inl hG hRcard hLcard
          (fun _ hy _ hx ↦ (hcomp hx hy).symm) (hy₀' ▸ hy₀) hx₀

/-- The bipartite graph obtained by swapping the two vertex classes $V_1$ and $V_2$. -/
def swapBipartite (G : SimpleGraph (V₁ ⊕ V₂)) : SimpleGraph (V₂ ⊕ V₁) :=
  G.comap (Equiv.sumComm V₂ V₁)

theorem swapBipartite_def (G : SimpleGraph (V₁ ⊕ V₂)) :
    swapBipartite G = G.comap (Equiv.sumComm V₂ V₁) := by rfl

@[simp]
theorem swapBipartite_adj_inl_inr (G : SimpleGraph (V₁ ⊕ V₂)) (y : V₂) (x : V₁) :
    (swapBipartite G).Adj (Sum.inl y) (Sum.inr x) ↔ G.Adj (Sum.inl x) (Sum.inr y) := by
  simp [swapBipartite_def, adj_comm]

@[simp]
theorem swapBipartite_adj_inr_inl (G : SimpleGraph (V₁ ⊕ V₂)) (x : V₁) (y : V₂) :
    (swapBipartite G).Adj (Sum.inr x) (Sum.inl y) ↔ G.Adj (Sum.inl x) (Sum.inr y) := by
  simp [swapBipartite_def]

instance instDecidableRelSwapBipartite (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] :
    DecidableRel (swapBipartite G).Adj :=
  inferInstanceAs (DecidableRel (G.comap (Equiv.sumComm V₂ V₁)).Adj)

theorem swapBipartite_le_completeBipartiteGraph {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) :
    swapBipartite G ≤ completeBipartiteGraph V₂ V₁ := by
  rintro (y₁ | x₁) (y₂ | x₂) hadj
  · have := hG hadj; simp [completeBipartiteGraph_adj] at this
  · simp [completeBipartiteGraph_adj]
  · simp [completeBipartiteGraph_adj]
  · have := hG hadj; simp [completeBipartiteGraph_adj] at this

theorem hasBiclique_swapBipartite_iff (G : SimpleGraph (V₁ ⊕ V₂)) (r s : ℕ) :
    HasBiclique (swapBipartite G) s r ↔ HasBiclique G r s := by
  constructor
  · rintro ⟨B, A, hB, hA, hBA⟩
    exact ⟨A, B, hA, hB, fun a ha b hb ↦ (swapBipartite_adj_inl_inr G b a).mp (hBA b hb a ha)⟩
  · rintro ⟨A, B, hA, hB, hAB⟩
    exact ⟨B, A, hB, hA, fun b hb a ha ↦ (swapBipartite_adj_inl_inr G b a).mpr (hAB a ha b hb)⟩

theorem card_edgeFinset_swapBipartite [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] :
    #(swapBipartite G).edgeFinset = #G.edgeFinset :=
  Iso.card_edgeFinset_eq (G := swapBipartite G) (G' := G)
    { toEquiv := Equiv.sumComm V₂ V₁, map_rel_iff' := Iff.rfl }

@[simp]
theorem bipartiteEdgeDensity_swapBipartite [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] :
    bipartiteEdgeDensity (swapBipartite G) = bipartiteEdgeDensity G := by
  simp only [bipartiteEdgeDensity_def, card_edgeFinset_swapBipartite,
    mul_comm (Fintype.card V₂ : ℝ)]

/-- The induced bipartite subgraph $G[A \dot\cup B]$ on vertex subsets $A \subseteq V_1$ and
$B \subseteq V_2$ (Section 4, L414, L544). -/
def inducedBipartite (G : SimpleGraph (V₁ ⊕ V₂)) (A : Finset V₁) (B : Finset V₂) :
    SimpleGraph (↥A ⊕ ↥B) :=
  G.comap (Sum.map (fun x : ↥A ↦ x.1) (fun y : ↥B ↦ y.1))

theorem inducedBipartite_def (G : SimpleGraph (V₁ ⊕ V₂)) (A : Finset V₁) (B : Finset V₂) :
    inducedBipartite G A B = G.comap (Sum.map (fun x : ↥A ↦ x.1) (fun y : ↥B ↦ y.1)) := by rfl

instance instDecidableRelInducedBipartite (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (A : Finset V₁) (B : Finset V₂) :
    DecidableRel (inducedBipartite G A B).Adj :=
  inferInstanceAs (DecidableRel (G.comap (Sum.map (fun x : ↥A ↦ x.1) (fun y : ↥B ↦ y.1))).Adj)

@[simp]
theorem inducedBipartite_adj_inl_inr (G : SimpleGraph (V₁ ⊕ V₂)) (A : Finset V₁) (B : Finset V₂)
    (x : ↥A) (y : ↥B) :
    (inducedBipartite G A B).Adj (Sum.inl x) (Sum.inr y) ↔ G.Adj (Sum.inl x.1) (Sum.inr y.1) := by
  rfl

@[simp]
theorem inducedBipartite_adj_inr_inl (G : SimpleGraph (V₁ ⊕ V₂)) (A : Finset V₁) (B : Finset V₂)
    (y : ↥B) (x : ↥A) :
    (inducedBipartite G A B).Adj (Sum.inr y) (Sum.inl x) ↔ G.Adj (Sum.inr y.1) (Sum.inl x.1) := by
  rfl

theorem inducedBipartite_le_completeBipartiteGraph {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (A : Finset V₁) (B : Finset V₂) :
    inducedBipartite G A B ≤ completeBipartiteGraph ↥A ↥B := by
  rintro (x₁ | y₁) (x₂ | y₂) hadj
  · have := hG hadj; simp [completeBipartiteGraph_adj] at this
  · simp [completeBipartiteGraph_adj]
  · simp [completeBipartiteGraph_adj]
  · have := hG hadj; simp [completeBipartiteGraph_adj] at this

/-- An oriented $K_{r,s}$ in `inducedBipartite G A B` lifts to an oriented $K_{r,s}$ in $G$. -/
theorem HasBiclique.of_inducedBipartite {G : SimpleGraph (V₁ ⊕ V₂)}
    {A : Finset V₁} {B : Finset V₂} {r s : ℕ}
    (h : HasBiclique (inducedBipartite G A B) r s) :
    HasBiclique G r s := by
  rcases h with ⟨A', B', hA', hB', hAB'⟩
  refine ⟨A'.map ⟨Subtype.val, Subtype.val_injective⟩,
    B'.map ⟨Subtype.val, Subtype.val_injective⟩,
    by simp [hA'], by simp [hB'], ?_⟩
  intro a ha b hb
  rw [mem_map] at ha hb
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  exact hAB' x hx y hy

/-- Adjoining a spine $U \subseteq V_1$ of size $a$ that is disjoint from $A \subseteq V_1$ and
complete to $B \subseteq V_2$ upgrades a $K_{k, s}$ in `inducedBipartite G A B` to a
$K_{k + a, s}$ in $G$ (Section 4, L414, L502). -/
theorem HasBiclique.adjoin_spine_left {G : SimpleGraph (V₁ ⊕ V₂)}
    {A U : Finset V₁} {B : Finset V₂} {k a s : ℕ}
    (hdisj : Disjoint A U) (hU : #U = a)
    (hUB : ∀ u ∈ U, ∀ y ∈ B, G.Adj (Sum.inl u) (Sum.inr y))
    (h : HasBiclique (inducedBipartite G A B) k s) :
    HasBiclique G (k + a) s := by
  classical
  rcases h with ⟨A', B', hA', hB', hAB'⟩
  let A₀ : Finset V₁ := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let B₀ : Finset V₂ := B'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hA₀_sub : A₀ ⊆ A := by
    intro x hx
    rw [mem_map] at hx
    rcases hx with ⟨x', _, rfl⟩
    exact x'.2
  have hB₀_sub : B₀ ⊆ B := by
    intro y hy
    rw [mem_map] at hy
    rcases hy with ⟨y', _, rfl⟩
    exact y'.2
  refine ⟨A₀ ∪ U, B₀, ?_, by simp [B₀, hB'], ?_⟩
  · rw [Finset.card_union_of_disjoint (Disjoint.mono_left hA₀_sub hdisj)]
    simp [A₀, hA', hU]
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hxA | hxU
    · rw [mem_map] at hxA hy
      rcases hxA with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hAB' x' hx' y' hy'
    · exact hUB x hxU y (hB₀_sub hy)

/-- Adjoining a spine $U \subseteq V_2$ of size $a$ that is disjoint from $B \subseteq V_2$ and
complete to $A \subseteq V_1$ upgrades a $K_{r, s}$ in `inducedBipartite G A B` to a
$K_{r, s + a}$ in $G$ (Section 4, L502). -/
theorem HasBiclique.adjoin_spine_right {G : SimpleGraph (V₁ ⊕ V₂)}
    {A : Finset V₁} {B U : Finset V₂} {r s a : ℕ}
    (hdisj : Disjoint B U) (hU : #U = a)
    (hAU : ∀ x ∈ A, ∀ u ∈ U, G.Adj (Sum.inl x) (Sum.inr u))
    (h : HasBiclique (inducedBipartite G A B) r s) :
    HasBiclique G r (s + a) := by
  classical
  rcases h with ⟨A', B', hA', hB', hAB'⟩
  let A₀ : Finset V₁ := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let B₀ : Finset V₂ := B'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hA₀_sub : A₀ ⊆ A := by
    intro x hx
    rw [mem_map] at hx
    rcases hx with ⟨x', _, rfl⟩
    exact x'.2
  have hB₀_sub : B₀ ⊆ B := by
    intro y hy
    rw [mem_map] at hy
    rcases hy with ⟨y', _, rfl⟩
    exact y'.2
  refine ⟨A₀, B₀ ∪ U, by simp [A₀, hA'], ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Disjoint.mono_left hB₀_sub hdisj)]
    simp [B₀, hB', hU]
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hyB | hyU
    · rw [mem_map] at hx hyB
      rcases hx with ⟨x', hx', rfl⟩
      rcases hyB with ⟨y', hy', rfl⟩
      exact hAB' x' hx' y' hy'
    · exact hAU x (hA₀_sub hx) y hyU

end BipartiteCarriers

/-! ### 3. Section 3 Combinatorial Book/Core Invariant -/

section BookCoreInvariant

variable {V₁ V₂ : Type*}

/-- The combinatorial invariant of Section 3 (equation `\eqref{eq:invariant}`, L212–218):
chosen cores $C_1 \subseteq V_1, C_2 \subseteq V_2$ and available classes
$A_1 \subseteq V_1, A_2 \subseteq V_2$ satisfy $|C_1| = t - r$, $|C_2| = t - s$,
$C_i \cap A_i = \varnothing$, $C_1$ is complete to $C_2 \cup A_2$, and $C_2$ is complete to $A_1$.
-/
structure BookCoreInvariant (G : SimpleGraph (V₁ ⊕ V₂)) (t r s : ℕ) where
  /-- Accumulated core $C_1 \subseteq V_1$ of size $t - r$. -/
  core₁ : Finset V₁
  /-- Accumulated core $C_2 \subseteq V_2$ of size $t - s$. -/
  core₂ : Finset V₂
  /-- Available vertex subset $A_1 \subseteq V_1$ disjoint from $C_1$. -/
  avail₁ : Finset V₁
  /-- Available vertex subset $A_2 \subseteq V_2$ disjoint from $C_2$. -/
  avail₂ : Finset V₂
  /-- Target bound $r \le t$. -/
  r_le_t : r ≤ t
  /-- Target bound $s \le t$. -/
  s_le_t : s ≤ t
  /-- Size condition $|C_1| = t - r$. -/
  card_core₁ : #core₁ = t - r
  /-- Size condition $|C_2| = t - s$. -/
  card_core₂ : #core₂ = t - s
  /-- Disjointness $C_1 \cap A_1 = \varnothing$. -/
  disjoint₁ : Disjoint core₁ avail₁
  /-- Disjointness $C_2 \cap A_2 = \varnothing$. -/
  disjoint₂ : Disjoint core₂ avail₂
  /-- Completeness between $C_1$ and $C_2$. -/
  complete_core₁_core₂ : ∀ x ∈ core₁, ∀ y ∈ core₂, G.Adj (Sum.inl x) (Sum.inr y)
  /-- Completeness between $C_1$ and $A_2$. -/
  complete_core₁_avail₂ : ∀ x ∈ core₁, ∀ y ∈ avail₂, G.Adj (Sum.inl x) (Sum.inr y)
  /-- Completeness between $A_1$ and $C_2$. -/
  complete_core₂_avail₁ : ∀ x ∈ avail₁, ∀ y ∈ core₂, G.Adj (Sum.inl x) (Sum.inr y)

/-- Section 3 (L219): A $K_{r,s}$ between the available classes $A_1$ and $A_2$ completes the
desired $K_{t,t}$ in $G$. -/
theorem BookCoreInvariant.hasBiclique_of_residual {G : SimpleGraph (V₁ ⊕ V₂)} {t r s : ℕ}
    (inv : BookCoreInvariant G t r s)
    (hres : HasBiclique (inducedBipartite G inv.avail₁ inv.avail₂) r s) :
    HasBiclique G t t := by
  classical
  rcases hres with ⟨A', B', hA', hB', hAB'⟩
  let A₀ : Finset V₁ := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let B₀ : Finset V₂ := B'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hA₀_sub : A₀ ⊆ inv.avail₁ := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨x', _, rfl⟩; exact x'.2
  have hB₀_sub : B₀ ⊆ inv.avail₂ := fun y hy ↦ by
    rcases mem_map.mp hy with ⟨y', _, rfl⟩; exact y'.2
  refine ⟨inv.core₁ ∪ A₀, inv.core₂ ∪ B₀, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Disjoint.mono_right hA₀_sub inv.disjoint₁),
      inv.card_core₁]
    have hcard : #A₀ = r := by simp [A₀, hA']
    have := inv.r_le_t
    omega
  · rw [Finset.card_union_of_disjoint (Disjoint.mono_right hB₀_sub inv.disjoint₂),
      inv.card_core₂]
    have hcard : #B₀ = s := by simp [B₀, hB']
    have := inv.s_le_t
    omega
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hxC | hxA <;>
      rcases Finset.mem_union.mp hy with hyC | hyB
    · exact inv.complete_core₁_core₂ x hxC y hyC
    · exact inv.complete_core₁_avail₂ x hxC y (hB₀_sub hyB)
    · exact inv.complete_core₂_avail₁ x (hA₀_sub hxA) y hyC
    · rcases mem_map.mp hxA with ⟨x', hx', rfl⟩
      rcases mem_map.mp hyB with ⟨y', hy', rfl⟩
      exact hAB' x' hx' y' hy'

/-- Section 3 (L231–237): The spine-extension and class-exchange update
$(C_1, C_2; V_1, V_2) \mapsto (C_2, C_1 \cup U; W, V_1 \setminus U)$ with $(r, s) \mapsto (s, k)$
preserves `BookCoreInvariant` (in `swapBipartite G`). -/
def BookCoreInvariant.step [DecidableEq V₁]
    {G : SimpleGraph (V₁ ⊕ V₂)} {t r s k : ℕ}
    (inv : BookCoreInvariant G t r s) {U : Finset V₁} {W : Finset V₂}
    (hk : k ≤ r) (hU_sub : U ⊆ inv.avail₁) (hU_card : #U = r - k)
    (hW_sub : W ⊆ inv.avail₂)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, G.Adj (Sum.inl u) (Sum.inr w)) :
    BookCoreInvariant (swapBipartite G) t s k where
  core₁ := inv.core₂
  core₂ := inv.core₁ ∪ U
  avail₁ := W
  avail₂ := inv.avail₁ \ U
  r_le_t := inv.s_le_t
  s_le_t := hk.trans inv.r_le_t
  card_core₁ := inv.card_core₂
  card_core₂ := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hU_sub inv.disjoint₁),
      inv.card_core₁, hU_card]
    have := inv.r_le_t
    omega
  disjoint₁ := Disjoint.mono_right hW_sub inv.disjoint₂
  disjoint₂ := by
    rw [Finset.disjoint_union_left]
    exact ⟨Disjoint.mono_right sdiff_subset inv.disjoint₁, disjoint_sdiff_self_right⟩
  complete_core₁_core₂ := by
    intro y hy x hx
    rw [swapBipartite_adj_inl_inr]
    rcases Finset.mem_union.mp hx with hxC | hxU
    · exact inv.complete_core₁_core₂ x hxC y hy
    · exact inv.complete_core₂_avail₁ x (hU_sub hxU) y hy
  complete_core₁_avail₂ := by
    intro y hy x hx
    rw [swapBipartite_adj_inl_inr]
    exact inv.complete_core₂_avail₁ x (sdiff_subset hx) y hy
  complete_core₂_avail₁ := by
    intro w hw x hx
    rw [swapBipartite_adj_inl_inr]
    rcases Finset.mem_union.mp hx with hxC | hxU
    · exact inv.complete_core₁_avail₂ x hxC w (hW_sub hw)
    · exact hUW x hxU w hw

end BookCoreInvariant

/-! ### 4. Asymmetric and Multi-Color Bipartite Ramsey Numbers -/

section MultiColorBipartiteRamsey

/-- Asymmetric two-color bipartite Ramsey predicate `IsAsymBipartiteRamsey N s t`: every 2-coloring
of the edges of $K_{N,N}$ yields a monochromatic copy of $K_{s,t}$ (Section 1, L59). -/
def IsAsymBipartiteRamsey (N s t : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G ∨
      completeBipartiteGraph (Fin s) (Fin t) ⊑ (completeBipartiteGraph (Fin N) (Fin N) \ G)

theorem isAsymBipartiteRamsey_def (N s t : ℕ) :
    IsAsymBipartiteRamsey N s t =
      (∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
        completeBipartiteGraph (Fin s) (Fin t) ⊑ G ∨
          completeBipartiteGraph (Fin s) (Fin t) ⊑
            (completeBipartiteGraph (Fin N) (Fin N) \ G)) := by
  rfl

/-- The asymmetric two-color bipartite Ramsey number $b(s,t)$ (Section 1, L59). -/
noncomputable def asymBipartiteRamsey (s t : ℕ) : ℕ :=
  sInf {N : ℕ | IsAsymBipartiteRamsey N s t}

theorem asymBipartiteRamsey_def (s t : ℕ) :
    asymBipartiteRamsey s t = sInf {N : ℕ | IsAsymBipartiteRamsey N s t} := by rfl

@[simp]
theorem isAsymBipartiteRamsey_self_iff (N t : ℕ) :
    IsAsymBipartiteRamsey N t t ↔ SimpleGraph.IsBipartiteRamsey N t := by
  rw [isAsymBipartiteRamsey_def, SimpleGraph.isBipartiteRamsey_iff_isContained]

/-- For $s = t$, $b(t,t) = b(t)$ coincides with canonical `SimpleGraph.bipartiteRamsey t`
(Section 1, L76). -/
@[simp]
theorem asymBipartiteRamsey_self (t : ℕ) :
    asymBipartiteRamsey t t = SimpleGraph.bipartiteRamsey t := by
  simp only [asymBipartiteRamsey_def, SimpleGraph.bipartiteRamsey_def,
    isAsymBipartiteRamsey_self_iff]

/-- Multi-color bipartite Ramsey predicate `IsMultiBipartiteRamsey q N t`: every $q$-coloring of the
edges of $K_{N,N}$ contains a monochromatic $K_{t,t}$ (Abstract, L40; Section 1, L76;
Corollary 5.1, L580). -/
def IsMultiBipartiteRamsey (q N t : ℕ) : Prop :=
  ∀ c : Fin N × Fin N → Fin q,
    ∃ (color : Fin q) (A B : Finset (Fin N)),
      #A = t ∧ #B = t ∧ ∀ a ∈ A, ∀ b ∈ B, c (a, b) = color

theorem isMultiBipartiteRamsey_def (q N t : ℕ) :
    IsMultiBipartiteRamsey q N t =
      (∀ c : Fin N × Fin N → Fin q,
        ∃ (color : Fin q) (A B : Finset (Fin N)),
          #A = t ∧ #B = t ∧ ∀ a ∈ A, ∀ b ∈ B, c (a, b) = color) := by rfl

@[simp]
theorem isMultiBipartiteRamsey_iff (q N t : ℕ) :
    IsMultiBipartiteRamsey q N t ↔
      ∀ c : Fin N × Fin N → Fin q,
        ∃ (color : Fin q) (A B : Finset (Fin N)),
          #A = t ∧ #B = t ∧ ∀ a ∈ A, ∀ b ∈ B, c (a, b) = color := by rfl

/-- The $q$-color bipartite Ramsey number $b_q(t)$: the smallest integer $N$ such that every
$q$-coloring of the edges of $K_{N,N}$ contains a monochromatic $K_{t,t}$
(Abstract, L40; Section 1, L76; Corollary 5.1, L580). -/
noncomputable def multiBipartiteRamsey (q t : ℕ) : ℕ :=
  sInf {N : ℕ | IsMultiBipartiteRamsey q N t}

theorem multiBipartiteRamsey_def (q t : ℕ) :
    multiBipartiteRamsey q t = sInf {N : ℕ | IsMultiBipartiteRamsey q N t} := by rfl

/-- Monotonicity of `IsMultiBipartiteRamsey` in the host class size $N$. -/
theorem IsMultiBipartiteRamsey.mono_left {q N N' t : ℕ}
    (h : IsMultiBipartiteRamsey q N t) (hN : N ≤ N') :
    IsMultiBipartiteRamsey q N' t := by
  intro c
  let emb : Fin N ↪ Fin N' := Fin.castLEEmb hN
  obtain ⟨color, A, B, hA, hB, hAB⟩ := h (fun p ↦ c (emb p.1, emb p.2))
  refine ⟨color, A.map emb, B.map emb, by simp [hA], by simp [hB], ?_⟩
  intro a ha b hb
  rcases mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
  rcases mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
  exact hAB a₀ ha₀ b₀ hb₀

/-- Upper-bound threshold rule: if `IsMultiBipartiteRamsey q N t`, then
`multiBipartiteRamsey q t ≤ N`. -/
theorem multiBipartiteRamsey_le_of_isMultiBipartiteRamsey {q N t : ℕ}
    (h : IsMultiBipartiteRamsey q N t) :
    multiBipartiteRamsey q t ≤ N := by
  rw [multiBipartiteRamsey_def]
  exact Nat.sInf_le h

/-- Equivalence between `IsMultiBipartiteRamsey 2 N t` and canonical
`SimpleGraph.IsBipartiteRamsey N t`. -/
theorem isMultiBipartiteRamsey_two_iff (N t : ℕ) :
    IsMultiBipartiteRamsey 2 N t ↔ SimpleGraph.IsBipartiteRamsey N t := by
  classical
  rw [SimpleGraph.isBipartiteRamsey_iff_forall_rel, isMultiBipartiteRamsey_iff]
  constructor
  · intro h R
    obtain ⟨color, A, B, hA, hB, hAB⟩ := h (fun p ↦ if R p.1 p.2 then 0 else 1)
    refine ⟨A, B, hA, hB, ?_⟩
    fin_cases color
    · left
      intro a ha b hb
      have h0 := hAB a ha b hb
      by_contra hnr
      simp [hnr] at h0
    · right
      intro a ha b hb
      have h1 := hAB a ha b hb
      intro hr
      simp [hr] at h1
  · intro h c
    obtain ⟨A, B, hA, hB, hAB⟩ := h (fun a b ↦ c (a, b) = 0)
    rcases hAB with hpos | hneg
    · exact ⟨0, A, B, hA, hB, hpos⟩
    · refine ⟨1, A, B, hA, hB, fun a ha b hb ↦ ?_⟩
      have hne := hneg a ha b hb
      revert hne
      rcases c (a, b) with ⟨_ | _ | n, hlt⟩ <;> intro hne
      · exact (hne rfl).elim
      · rfl
      · omega

/-- For $q = 2$, $b_2(t)$ equals the canonical `SimpleGraph.bipartiteRamsey t`. -/
@[simp]
theorem multiBipartiteRamsey_two (t : ℕ) :
    multiBipartiteRamsey 2 t = SimpleGraph.bipartiteRamsey t := by
  simp only [multiBipartiteRamsey_def, SimpleGraph.bipartiteRamsey_def,
    isMultiBipartiteRamsey_two_iff]

end MultiColorBipartiteRamsey

end Papers.arxiv_2609_40288
