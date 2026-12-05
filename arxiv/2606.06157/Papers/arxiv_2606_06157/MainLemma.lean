module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Tang, Wenqian Zhang, "Spectral
   radius and maximum matching covered graphs with bounded matching number", arXiv:2606.06157
   (v1), https://arxiv.org/abs/2606.06157v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.EigenvectorTransfer
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2606_06157.ComponentReduction
public import Papers.arxiv_2606_06157.Defs
public import Papers.arxiv_2606_06157.SpectralComparison

import Mathlib.Tactic.Linarith

/-!
# Spectral Tools and Extremal Spectral Lemma in `\mathcal{G}_{n,k}` for `arXiv:2606.06157`

This module formalizes the spectral-radius lemmas from Section 2 and the main extremal spectral
lemma from Section 3 of Tang–Zhang (`arXiv:2606.06157`, `paper.tex:160-431`) under standard Lean
axioms:

## Main declarations

- `lemma_subgraph`: subgraph spectral-radius monotonicity and connected equality
  (`paper.tex:164-166`).
- `lemma_eigenvector_trans`: strict spectral-radius increase under single-vertex eigenvector edge
  transfer (`paper.tex:170-172`), repaired with `(hW : W.Nonempty)`.
- `erratumEigenvectorTrans_counterexample`: concrete counterexample on `K₂` with `U = W = ∅`
  refuting literal `paper.tex:170-172` without `W.Nonempty`.
- `theorem_interlacing`: equitable quotient-matrix largest-eigenvalue characterization
  (`paper.tex:178-180`).
- `card_add_card_induce_compl_le`, `two_mul_card_add_le_of_compl_components`: vertex-partition
  bound `2 * S.card + k ≤ n` (`paper.tex:200`).
- `claim1_extremal`: extremal characterization in `\mathcal{G}_{n,k}` via `HbGraph`
  (`paper.tex:204`, `Claim 1`).
- `main_lemma_case1`, `main_lemma_case2`, `main_lemma`, `main_lemma_parity_exhaustive`:
  unique extremal spectral-radius maximizers `G0Graph n k` for `n ≤ 3 * k + 6` and
  `H0Graph n k` for `3 * k + 8 ≤ n` (`paper.tex:194-198`).

## Source correspondence

- `\label{subgraph}` (`paper.tex:164-166`): `lemma_subgraph`.
- `\label{eigenvector trans}` (`paper.tex:170-172`): `lemma_eigenvector_trans`,
  `erratumEigenvectorTrans_counterexample`.
- `\label{interlacing}` (`paper.tex:178-180`): `theorem_interlacing`.
- `\label{main lemma}` (`paper.tex:194-198`): `main_lemma`, `main_lemma_case1`,
  `main_lemma_case2`, `claim1_extremal`.
-/

public section

namespace Papers.arxiv_2606_06157

open SimpleGraph Matrix

/-! ### 1. Section 2 Spectral Tools -/

section SpectralTools

/-- For a connected finite simple graph `G` and a nonempty subgraph `H : G.Subgraph`,
`H.coe.adjSpectralRadius ≤ G.adjSpectralRadius`, with equality if and only if `H = ⊤`
(`paper.tex:164-166`). -/
theorem lemma_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : G.Subgraph} [Fintype H.verts] [DecidableRel H.coe.Adj]
    (hH : H.verts.Nonempty) :
    H.coe.adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (H.coe.adjSpectralRadius = G.adjSpectralRadius ↔ H = ⊤) :=
  ⟨H.adjSpectralRadius_coe_le, hG.adjSpectralRadius_coe_eq_iff hH⟩

private lemma transferEdges_erase_self {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (U W : Finset V) :
    G.transferEdges v ((U.erase v : Finset V) : Set V) (W : Set V) =
      G.transferEdges v (U : Set V) (W : Set V) := by
  ext a b
  simp only [SimpleGraph.transferEdges_adj, Finset.mem_coe, Finset.mem_erase, ne_eq]
  constructor
  · rintro (⟨hab, hnd⟩ | h | h)
    · refine Or.inl ⟨hab, fun h' ↦ hnd ?_⟩
      rcases h' with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact Or.inl ⟨rfl, (G.ne_of_adj hab).symm, hb⟩
      · exact Or.inr ⟨rfl, G.ne_of_adj hab, ha⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨hab, hnd⟩ | h | h)
    · refine Or.inl ⟨hab, fun h' ↦ hnd ?_⟩
      rcases h' with ⟨rfl, _, hb⟩ | ⟨rfl, _, ha⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, ha⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Deleting incident edges between `v` and `U \ {v}` and adding all edges between `v` and
nonempty `W` (disjoint from `{v}` and non-adjacent to `v`) strictly increases the adjacency
spectral radius of a connected graph `G` when `∑ u ∈ U, x u ≤ ∑ w ∈ W, x w` for a Perron vector
`x` (`paper.tex:170-172`). Note that `hW : W.Nonempty` is required to repair the literal source
statement (see `erratumEigenvectorTrans_counterexample`), while omitting `Disjoint U W` generalizes
it. -/
theorem lemma_eigenvector_trans {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v : V} {U W : Finset V}
    [DecidableRel (G.transferEdges v ((U.erase v : Finset V) : Set V) (W : Set V)).Adj]
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvW : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w) (hW : W.Nonempty)
    (hsum : ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w) :
    G.adjSpectralRadius <
      (G.transferEdges v ((U.erase v : Finset V) : Set V) (W : Set V)).adjSpectralRadius := by
  classical
  let e : G.transferEdges v ((U.erase v : Finset V) : Set V) (W : Set V) ≃g
      G.transferEdges v (U : Set V) (W : Set V) :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := fun {a b} ↦ by simp only [Equiv.refl_apply, transferEdges_erase_self] }
  rw [e.adjSpectralRadius_eq]
  exact hG.adjSpectralRadius_lt_transferEdges hx_nn hx_ne hx_eig hvW hno hW hsum

/-- Erratum 3 concrete counterexample (`paper.tex:170-172`): without `W.Nonempty`, the literal
statement of Lemma `\label{eigenvector trans}` fails on `G = K₂` (`⊤ : SimpleGraph (Fin 2)`),
`v = 0`, `U = ∅`, `W = ∅`, and positive Perron eigenvector `x = Function.const (Fin 2) 1`: all
literal hypotheses (including `Disjoint U W`) hold, yet `G' = G` and
`¬ (G.adjSpectralRadius < G'.adjSpectralRadius)`. -/
theorem erratumEigenvectorTrans_counterexample
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).transferEdges 0
      (((∅ : Finset (Fin 2)).erase 0 : Finset (Fin 2)) : Set (Fin 2))
      ((∅ : Finset (Fin 2)) : Set (Fin 2))).Adj] :
    let G : SimpleGraph (Fin 2) := ⊤
    let v : Fin 2 := 0
    let U : Finset (Fin 2) := ∅
    let W : Finset (Fin 2) := ∅
    let x : Fin 2 → ℝ := Function.const (Fin 2) 1
    let G' := G.transferEdges v ((U.erase v : Finset (Fin 2)) : Set (Fin 2)) (W : Set (Fin 2))
    G.Connected ∧ (∀ i, 0 < x i) ∧ x ≠ 0 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      Disjoint U W ∧ v ∉ W ∧ (∀ w ∈ W, ¬ G.Adj v w) ∧
      ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w ∧
      G' = G ∧ ¬ (G.adjSpectralRadius < G'.adjSpectralRadius) := by
  classical
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊤
  let v : Fin 2 := 0
  let U : Finset (Fin 2) := ∅
  let W : Finset (Fin 2) := ∅
  let x : Fin 2 → ℝ := Function.const (Fin 2) 1
  have hw := SimpleGraph.not_adjSpectralRadius_lt_transferEdges_top_fin_two_empty
  have hG' :
      G.transferEdges v ((U.erase v : Finset (Fin 2)) : Set (Fin 2)) (W : Set (Fin 2)) = G := by
    simp [G, v, U, W]
  refine ⟨SimpleGraph.connected_top, hw.1, fun h ↦ one_ne_zero (congrFun h 0), hw.2.1,
    Finset.disjoint_empty_left _, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hG', ?_⟩
  let e :
      G.transferEdges v ((U.erase v : Finset (Fin 2)) : Set (Fin 2)) (W : Set (Fin 2)) ≃g G :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by rw [hG']; rfl }
  rw [e.adjSpectralRadius_eq]
  exact lt_irrefl _

/-- If `Q` is the quotient matrix of a surjective equitable vertex partition `π : V → k` of a
nonempty finite simple graph `G`, then `G.adjSpectralRadius` is the greatest real root (and the
supremum of all real roots) of `Q.charpoly` (`paper.tex:178-180`). -/
theorem theorem_interlacing {V k : Type*} [Fintype V] [Nonempty V] [Fintype k] [DecidableEq k]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} (hπ : Function.Surjective π)
    {Q : Matrix k k ℝ} (h : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ)) :
    IsGreatest {μ : ℝ | Q.charpoly.IsRoot μ} G.adjSpectralRadius ∧
      G.adjSpectralRadius = sSup {μ : ℝ | Q.charpoly.IsRoot μ} := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hg := h.isGreatest_isRoot_charpoly_maxEigenvalue hπ G.isHermitian_adjMatrix_real hnn
  have hs := h.csSup_isRoot_charpoly_eq_maxEigenvalue hπ G.isHermitian_adjMatrix_real hnn
  rw [← G.adjSpectralRadius_eq_maxEigenvalue] at hg hs
  exact ⟨hg, hs.symm⟩

end SpectralTools

/-! ### 2. Main Lemma in `\mathcal{G}_{n,k}` -/

section MainLemma

/-- Vertex-count bound on a vertex subset `S` and the connected components of `G - S`:
`S.card + Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ Fintype.card V`. -/
theorem card_add_card_induce_compl_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S.card + Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ Fintype.card V := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  let φ : H.ConnectedComponent → ↥((S : Set V)ᶜ) := fun c ↦ c.exists_rep.choose
  have hφ_inj : Function.Injective φ := fun c₁ c₂ heq ↦ by
    have h1 : H.connectedComponentMk (φ c₁) = c₁ := c₁.exists_rep.choose_spec
    have h2 : H.connectedComponentMk (φ c₂) = c₂ := c₂.exists_rep.choose_spec
    rw [← h1, ← h2, heq]
  have hle_comp :
      Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ Fintype.card ↥((S : Set V)ᶜ) := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective φ hφ_inj
  have hcompl : S.card + Fintype.card ↥((S : Set V)ᶜ) = Fintype.card V := by
    have hs : Fintype.card ↥((S : Set V)ᶜ) = Fintype.card {x : V // x ∉ S} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hs, Fintype.card_subtype_compl, Fintype.card_coe]
    have hleS : S.card ≤ Fintype.card V := S.card_le_univ
    omega
  omega

/-- Any `S : Finset V` with `S.card + k ≤ c(G - S)` satisfies `2 * S.card + k ≤ Fintype.card V`
(`paper.tex:200`). -/
theorem two_mul_card_add_le_of_compl_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {n k : ℕ} (hcard : Fintype.card V = n)
    (hcomp : S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    2 * S.card + k ≤ n := by
  have hle := card_add_card_induce_compl_le G S
  omega

private lemma inFamilyG_reduction_data {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hpar : n ≡ k [MOD 2]) (hG : InFamilyG G n k) :
    2 ∣ n - k ∧ ∃ S : Finset V, 2 ≤ S.card ∧ 2 * S.card + k ≤ n ∧ S.card ≤ (n - k) / 2 ∧
      G.adjSpectralRadius ≤ (HbGraph n k S.card).adjSpectralRadius ∧
      (G.adjSpectralRadius = (HbGraph n k S.card).adjSpectralRadius ↔
        Nonempty (G ≃g HbGraph n k S.card)) := by
  have hdiv : 2 ∣ n - k := by rw [Nat.ModEq] at hpar; omega
  rw [inFamilyG_iff] at hG
  rcases hG with ⟨hcard, _, S, hS2, hcomp⟩
  have h2sk : 2 * S.card + k ≤ n := two_mul_card_add_le_of_compl_components hcard hcomp
  refine ⟨hdiv, S, hS2, h2sk, by omega, claim1_reduction hcard S hS2 hcomp⟩

section
universe u

/-- Every graph maximizing the adjacency spectral radius in `\mathcal{G}_{n,k}` is isomorphic to
`HbGraph n k b` for some `2 ≤ b ≤ (n - k) / 2` (`paper.tex:204`). -/
theorem claim1_extremal {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 ≤ k) (hpar : n ≡ k [MOD 2]) (hG : InFamilyG G n k)
    (hmax : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      InFamilyG H n k → H.adjSpectralRadius ≤ G.adjSpectralRadius) :
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ (n - k) / 2 ∧ Nonempty (G ≃g HbGraph n k b) := by
  obtain ⟨hdiv, S, hS2, h2sk, hS_le, hle, hiff⟩ := inFamilyG_reduction_data hpar hG
  let H := (HbGraph n k S.card).comap ULift.down
  let _ : DecidableRel H.Adj := fun a b ↦
    inferInstanceAs (Decidable ((HbGraph n k S.card).Adj a.down b.down))
  let eLift : H ≃g HbGraph n k S.card :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  have hH_in : InFamilyG H n k :=
    (Iso.inFamilyG_iff eLift n k).mpr (HbGraph_mem_inFamilyG hk hS2 h2sk hdiv)
  have hge : (HbGraph n k S.card).adjSpectralRadius ≤ G.adjSpectralRadius := by
    rw [← eLift.adjSpectralRadius_eq]
    exact hmax H hH_in
  exact ⟨S.card, hS2, hS_le, hiff.mp (le_antisymm hle hge)⟩

end

private lemma hbGraph_iso_G0Graph_of_eq {n k s : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hdiv : 2 ∣ n - k) (hs : s = (n - k) / 2) :
    Nonempty (HbGraph n k s ≃g G0Graph n k) := by
  subst hs
  exact ⟨HbGraphTopIsoG0Graph hk hn hdiv⟩

private lemma hbGraph_iso_H0Graph_of_eq (n k : ℕ) {s : ℕ} (hs : s = 2) :
    Nonempty (HbGraph n k s ≃g H0Graph n k) := by
  subst hs
  rw [H0Graph_def]
  exact ⟨SimpleGraph.Iso.refl⟩

/-- Parity dichotomy between the two parameter regimes in `\mathcal{G}_{n,k}`: under
`n ≡ k [MOD 2]`, either `n ≤ 3 * k + 6` or `3 * k + 8 ≤ n`. -/
theorem main_lemma_parity_exhaustive {n k : ℕ} (hpar : n ≡ k [MOD 2]) :
    n ≤ 3 * k + 6 ∨ 3 * k + 8 ≤ n := by
  rw [Nat.ModEq] at hpar
  omega

/-- Case 1 extremal spectral-radius lemma (`paper.tex:196`): for `1 ≤ k`, `k + 4 ≤ n ≤ 3 * k + 6`,
and `n ≡ k [MOD 2]`, every `G` in `\mathcal{G}_{n,k}` satisfies
`G.adjSpectralRadius ≤ (G0Graph n k).adjSpectralRadius`, with equality if and only if
`Nonempty (G ≃g G0Graph n k)`. -/
theorem main_lemma_case1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 ≤ k) (hn_lb : k + 4 ≤ n) (hn_ub : n ≤ 3 * k + 6)
    (hpar : n ≡ k [MOD 2]) (hG : InFamilyG G n k) :
    G.adjSpectralRadius ≤ (G0Graph n k).adjSpectralRadius ∧
      (G.adjSpectralRadius = (G0Graph n k).adjSpectralRadius ↔ Nonempty (G ≃g G0Graph n k)) := by
  obtain ⟨hdiv, S, hS2, -, hS_le, hle_Hb, hiff_Hb⟩ := inFamilyG_reduction_data hpar hG
  rcases hS_le.lt_or_eq with hS_lt | hS_eq
  · have hlt_Hb := adjSpectralRadius_HbGraph_lt_G0Graph hk hS2 hS_lt hn_ub hdiv
    have hlt : G.adjSpectralRadius < (G0Graph n k).adjSpectralRadius := lt_of_le_of_lt hle_Hb hlt_Hb
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun ⟨e⟩ ↦ absurd e.adjSpectralRadius_eq hlt.ne⟩⟩
  · obtain ⟨eTop⟩ := hbGraph_iso_G0Graph_of_eq hk hn_lb hdiv hS_eq
    have hle : G.adjSpectralRadius ≤ (G0Graph n k).adjSpectralRadius := by
      simpa [eTop.adjSpectralRadius_eq] using hle_Hb
    refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩⟩
    rw [← eTop.adjSpectralRadius_eq] at heq
    obtain ⟨eG⟩ := hiff_Hb.mp heq
    exact ⟨eG.trans eTop⟩

/-- Case 2 extremal spectral-radius lemma (`paper.tex:197`): for `1 ≤ k`, `3 * k + 8 ≤ n`, and
`n ≡ k [MOD 2]`, every `G` in `\mathcal{G}_{n,k}` satisfies
`G.adjSpectralRadius ≤ (H0Graph n k).adjSpectralRadius`, with equality if and only if
`Nonempty (G ≃g H0Graph n k)`. -/
theorem main_lemma_case2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 ≤ k) (hn_lb : 3 * k + 8 ≤ n) (hpar : n ≡ k [MOD 2])
    (hG : InFamilyG G n k) :
    G.adjSpectralRadius ≤ (H0Graph n k).adjSpectralRadius ∧
      (G.adjSpectralRadius = (H0Graph n k).adjSpectralRadius ↔ Nonempty (G ≃g H0Graph n k)) := by
  obtain ⟨-, S, hS2, -, hS_le, hle_Hb, hiff_Hb⟩ := inFamilyG_reduction_data hpar hG
  rcases hS2.eq_or_lt with hS_eq | hS_gt
  · obtain ⟨e2⟩ := hbGraph_iso_H0Graph_of_eq n k hS_eq.symm
    have hle : G.adjSpectralRadius ≤ (H0Graph n k).adjSpectralRadius := by
      simpa [e2.adjSpectralRadius_eq] using hle_Hb
    refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩⟩
    rw [← e2.adjSpectralRadius_eq] at heq
    obtain ⟨eG⟩ := hiff_Hb.mp heq
    exact ⟨eG.trans e2⟩
  · have hlt_Hb := adjSpectralRadius_HbGraph_lt_H0Graph hk hS_gt hS_le hn_lb
    have hlt : G.adjSpectralRadius < (H0Graph n k).adjSpectralRadius := lt_of_le_of_lt hle_Hb hlt_Hb
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun ⟨e⟩ ↦ absurd e.adjSpectralRadius_eq hlt.ne⟩⟩

/-- Combined extremal spectral-radius lemma in `\mathcal{G}_{n,k}` (`paper.tex:194-198`):
both `G0Graph n k` and `H0Graph n k` belong to `\mathcal{G}_{n,k}`, and each is the unique
spectral-radius maximizer in `\mathcal{G}_{n,k}` in its respective regime `n ≤ 3 * k + 6` or
`3 * k + 8 ≤ n`. -/
theorem main_lemma {n k : ℕ} (hk : 1 ≤ k) (hn_lb : k + 4 ≤ n) (hpar : n ≡ k [MOD 2]) :
    InFamilyG (G0Graph n k) n k ∧ InFamilyG (H0Graph n k) n k ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj], InFamilyG G n k →
        (n ≤ 3 * k + 6 → G.adjSpectralRadius ≤ (G0Graph n k).adjSpectralRadius ∧
          (G.adjSpectralRadius = (G0Graph n k).adjSpectralRadius ↔ Nonempty (G ≃g G0Graph n k))) ∧
        (3 * k + 8 ≤ n → G.adjSpectralRadius ≤ (H0Graph n k).adjSpectralRadius ∧
          (G.adjSpectralRadius = (H0Graph n k).adjSpectralRadius ↔
            Nonempty (G ≃g H0Graph n k))) := by
  have hdiv : 2 ∣ n - k := by rw [Nat.ModEq] at hpar; omega
  refine ⟨G0Graph_mem_inFamilyG hk hn_lb hdiv, H0Graph_mem_inFamilyG hk hn_lb hdiv,
    fun hG ↦ ⟨fun hn_ub ↦ main_lemma_case1 hk hn_lb hn_ub hpar hG,
      fun hn_3k8 ↦ main_lemma_case2 hk hn_3k8 hpar hG⟩⟩

end MainLemma

end Papers.arxiv_2606_06157
