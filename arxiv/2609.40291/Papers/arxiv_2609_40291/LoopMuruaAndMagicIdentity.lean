module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.GeneralMagnusShuffle
public import Papers.arxiv_2609_40291.MuruaTreeCoefficients
public import Papers.arxiv_2609_40291.MuruaTreeCoefficientsBase
public import Papers.arxiv_2609_40291.SpanningTreeSurvivalBase
public import Papers.arxiv_2609_40291.TreePosets
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.EulerianIdentity

/-!
# Loop-Level Murua Coefficients, Banana Reduction, and Linear-Extension Magic Identity

This module formalizes Sections 5.4 and 5.5 of `arXiv:2609.40291v1`, proved under standard Lean
axioms:

- **Loop-level Murua coefficients (`Sec 5.4`)**: `loopNumber`, `loopMurua`, linear-extension
  projection `loopMurua_eq_wordPairing`, general loop formula `loopMurua_eq_sum_eulerianWeight`
  (`eq: Murua Loop`), agreement `loopMurua_eq_treeMurua` with `treeMurua` on simple trees (`L = 0`),
  general multigraph word-algebra expansion `adjointEulerianProj_signWordSum_eq_loopMurua`, and
  loop-level QFT/WQFT matching (`qft_wqft_loop_matching`, `magnusGraphCoeff_loop_eq_wqft`).
- **Banana reduction rules (`eq:banana-rule`, `eq:banana-reduction`)**: parallel-pair addition
  `addTwoEdges`, factor-of-4 reduction `loopMurua_add_two_edges` / `loopMurua_add_two_edges_of_pos`,
  mod-2 edge reduction `loopMurua_eq_two_pow_mul_toEdgeReducedDirected`, parity-disconnected
  vanishing `loopMurua_eq_zero_of_not_connected_edgeReduced`, and worked 2-vertex double- and
  triple-banana evaluations.
- **Linear-extension magic identity (`Sec 5.5`, `eq:magic-identity-from-linear-extensions`)**:
  annihilation of the symmetric-group sum under the Eulerian projector
  (`eulerianProj_sum_wordOfPerm_eq_zero`) via `sum_perm_eulerianWeight_raw`, implying
  `∑_{g ∈ A(G)} (-1)^{s(g₀, g)} φ(g) ω(g) = 0` for all multigraphs (`loopMurua`) and simple trees
  (`treeMurua`).

## Main declarations

- `Papers.«arxiv-2609.40291».loopNumber`,
  `Papers.«arxiv-2609.40291».le_edgeCount_of_connected`,
  `Papers.«arxiv-2609.40291».add_loopNumber_eq_edgeCount`,
  `Papers.«arxiv-2609.40291».loopNumber_eq_zero_of_isTree`.
- `Papers.«arxiv-2609.40291».loopMurua`,
  `Papers.«arxiv-2609.40291».loopMurua_eq_wordPairing`,
  `Papers.«arxiv-2609.40291».loopMurua_eq_sum_eulerianWeight`,
  `Papers.«arxiv-2609.40291».loopMurua_eq_sum_eulerianWeight_of_id`,
  `Papers.«arxiv-2609.40291».loopMurua_eq_treeMurua`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_signWordSum_eq_loopMurua`,
  `Papers.«arxiv-2609.40291».qft_wqft_loop_matching`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_loop_eq_wqft_of_orientation`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_loop_eq_wqft`.
- `Papers.«arxiv-2609.40291».addTwoEdges`,
  `Papers.«arxiv-2609.40291».loopMurua_add_two_edges`,
  `Papers.«arxiv-2609.40291».loopMurua_add_two_edges_of_pos`,
  `Papers.«arxiv-2609.40291».toEdgeReducedDirected`,
  `Papers.«arxiv-2609.40291».loopMurua_eq_two_pow_mul_toEdgeReducedDirected`,
  `Papers.«arxiv-2609.40291».loopMurua_eq_zero_of_not_connected_edgeReduced`,
  `Papers.«arxiv-2609.40291».twoVertexDoubleBanana`,
  `Papers.«arxiv-2609.40291».twoVertexTripleBanana`,
  `Papers.«arxiv-2609.40291».loopMurua_twoVertexDoubleBanana`,
  `Papers.«arxiv-2609.40291».loopMurua_twoVertexTripleBanana`.
- `Papers.«arxiv-2609.40291».eulerianProj_sum_wordOfPerm_eq_zero`,
  `Papers.«arxiv-2609.40291».wordPairing_sum_wordOfPerm_adjointEulerianProj_eq_zero`,
  `Papers.«arxiv-2609.40291».sum_orientationsOf_loopMurua_eq_zero`,
  `Papers.«arxiv-2609.40291».sum_orientationsOf_treeMurua_eq_zero`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 5.4 (`eq: Murua Loop`, `eq:banana-rule`, `eq:banana-reduction`,
  lines 3260–3329) and Section 5.5 (`eq:magic-identity-from-linear-extensions`, lines 3332–3361).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open Complex
open scoped BigOperators

/-! ### Loop number and loop-level Murua coefficients (`Sec 5.4`) -/

/-- Independent loop number `L = |E(g)| - (n - 1)` of an oriented multigraph `g` on `n`
vertices. -/
def loopNumber {n : ℕ} (g : OrientedMultigraph n) : ℕ :=
  g.underlying.edgeCount - (n - 1)

/-- Unfolding characterization of `loopNumber`. -/
lemma loopNumber_def {n : ℕ} (g : OrientedMultigraph n) :
    loopNumber g = g.underlying.edgeCount - (n - 1) := by
  rfl

/-- Every connected undirected multigraph on `n ≥ 1` vertices has at least `n - 1` edges. -/
theorem le_edgeCount_of_connected {n : ℕ} (_hn : 1 ≤ n) {G : UndirectedMultigraph n}
    (hconn : G.toSimpleGraph.Connected) : n - 1 ≤ G.edgeCount := by
  classical
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card] at hcard
  let up : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ 0 < G.mult p.1 p.2
  have hbij : G.toSimpleGraph.edgeFinset.card = up.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        UndirectedMultigraph.toSimpleGraph_adj]
      exact (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1 := (Finset.mem_filter.mp hp₁).2.1
      have hp2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (hp1.trans (h2 ▸ h1 ▸ hp2)) (lt_irrefl _)
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        have hadj := SimpleGraph.mem_edgeFinset.mp hs
        have hpos := (UndirectedMultigraph.toSimpleGraph_adj G a b).mp hadj
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hpos⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, G.symm a b ▸ hpos⟩,
            Sym2.eq_swap⟩
  have hle : up.card ≤ G.edgeCount := by
    rw [UndirectedMultigraph.edgeCount_def]
    have hsum : up.card = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        if 0 < G.mult i j then 1 else 0 := by
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp_all
    rw [hsum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hp
    · exact hp
    · exact Nat.zero_le _
  omega

/-- When `n - 1 ≤ g.underlying.edgeCount` (in particular for connected graphs with `1 ≤ n`),
`(n - 1) + loopNumber g = g.underlying.edgeCount`. -/
theorem add_loopNumber_eq_edgeCount {n : ℕ} {g : OrientedMultigraph n}
    (hle : n - 1 ≤ g.underlying.edgeCount) : (n - 1) + loopNumber g = g.underlying.edgeCount := by
  rw [loopNumber_def]; omega

/-- Simple trees have loop number `0`. -/
theorem loopNumber_eq_zero_of_isTree {n : ℕ} (hn : 1 ≤ n) {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g : OrientedMultigraph n} (hg : g ∈ orientationsOf G) : loopNumber g = 0 := by
  classical
  have hg_under : g.underlying = G :=
    ((OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)).1
  let up : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ 0 < G.mult p.1 p.2
  have hsum : G.edgeCount = up.card := by
    rw [UndirectedMultigraph.edgeCount_def, Finset.card_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle := hSimple i j
    change (if i < j then G.mult i j else 0) = if i < j ∧ 0 < G.mult i j then 1 else 0
    split_ifs <;> omega
  have hbij : up.card = G.toSimpleGraph.edgeFinset.card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        UndirectedMultigraph.toSimpleGraph_adj]
      exact (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1 := (Finset.mem_filter.mp hp₁).2.1
      have hp2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (hp1.trans (h2 ▸ h1 ▸ hp2)) (lt_irrefl _)
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        have hadj := SimpleGraph.mem_edgeFinset.mp hs
        have hpos := (UndirectedMultigraph.toSimpleGraph_adj G a b).mp hadj
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hpos⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, G.symm a b ▸ hpos⟩,
            Sym2.eq_swap⟩
  have htc := hTree.card_edgeFinset
  rw [Fintype.card_fin] at htc
  rw [loopNumber_def, hg_under, hsum, hbij]
  omega

/-- Every oriented multigraph admitting at least one linear extension is a pure orientation. -/
theorem isPureOrientation_of_mem_linearExtensionFinset {n : ℕ} {g : OrientedMultigraph n}
    {γ : Equiv.Perm (Fin n)} (hγ : γ ∈ linearExtensionFinset g) : g.IsPureOrientation := by
  rw [OrientedMultigraph.isPureOrientation_iff]
  intro i j
  by_contra hnot
  push Not at hnot
  have hij : γ⁻¹ i < γ⁻¹ j :=
    (isGraphLinearExtension_iff g γ).mp ((mem_linearExtensionFinset g γ).mp hγ) i j
      ((OrientedMultigraph.hasArc_iff g i j).mpr (Nat.pos_of_ne_zero hnot.1))
  have hji : γ⁻¹ j < γ⁻¹ i :=
    (isGraphLinearExtension_iff g γ).mp ((mem_linearExtensionFinset g γ).mp hγ) j i
      ((OrientedMultigraph.hasArc_iff g j i).mpr (Nat.pos_of_ne_zero hnot.2))
  exact lt_asymm hij hji

/-- General loop-level Murua coefficient `ω(g)` of an oriented multigraph `g`:
`2^{-|E(g)|} ⟨w_γ, π₁*(F_g)⟩` for any linear extension `γ ∈ LE(g)`, and `0` when `LE(g)` is empty
(cyclic `g`, for which `Θ_g = 0`). For connected graphs on `n ≥ 1` vertices,
`|E(g)| = n - 1 + loopNumber g`. -/
noncomputable def loopMurua {n : ℕ} (g : OrientedMultigraph n) : ℝ :=
  if h : (linearExtensionFinset g).Nonempty then
    (2 : ℝ)⁻¹ ^ g.underlying.edgeCount *
      wordPairing (wordOfPerm ℝ h.choose) (adjointEulerianProj (signWordSum ℝ g))
  else 0

/-- Unfolding characterization of `loopMurua`. -/
lemma loopMurua_def {n : ℕ} (g : OrientedMultigraph n) :
    loopMurua g =
      if h : (linearExtensionFinset g).Nonempty then
        (2 : ℝ)⁻¹ ^ g.underlying.edgeCount *
          wordPairing (wordOfPerm ℝ h.choose) (adjointEulerianProj (signWordSum ℝ g))
      else 0 := by
  rfl

/-- `loopMurua g = 0` whenever `g` has no linear extensions (contains a directed cycle). -/
@[simp]
theorem loopMurua_eq_zero_of_empty {n : ℕ} {g : OrientedMultigraph n}
    (hemp : linearExtensionFinset g = ∅) : loopMurua g = 0 := by
  rw [loopMurua_def]
  split_ifs with h
  · exact absurd h (Finset.not_nonempty_iff_eq_empty.mpr hemp)
  · rfl

/-- `loopMurua g` equals `2^{-|E(g)|} ⟨w_γ, π₁*(F_g)⟩` for every `γ ∈ linearExtensionFinset g`. -/
theorem loopMurua_eq_wordPairing {n : ℕ} {g : OrientedMultigraph n} {γ : Equiv.Perm (Fin n)}
    (hγ : γ ∈ linearExtensionFinset g) :
    loopMurua g =
      (2 : ℝ)⁻¹ ^ g.underlying.edgeCount *
        wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (signWordSum ℝ g)) := by
  have hne : (linearExtensionFinset g).Nonempty := ⟨γ, hγ⟩
  have hg_mem : g ∈ orientationsOf g.underlying :=
    (mem_orientationsOf_iff).mpr
      ((OrientedMultigraph.isOrientationOf_iff g g.underlying).mpr
        ⟨rfl, (OrientedMultigraph.isPureOrientation_iff g).mp
          (isPureOrientation_of_mem_linearExtensionFinset hγ)⟩)
  rw [loopMurua_def]
  split_ifs
  congr 1
  exact wordPairing_adjointEulerianProj_signWordSum_eq_of_mem hg_mem hg_mem hne.choose_spec hγ

/-- **General loop-level Murua formula** (`eq: Murua Loop` for arbitrary `γ ∈ LE(g)`):
`ω(g) = 2^{-|E(g)|} ∑_{f ∈ S_n} (-1)^{d(γ⁻¹ f)} / (n choose(n - 1, d(γ⁻¹ f))) ε_g(f)`. -/
theorem loopMurua_eq_sum_eulerianWeight {n : ℕ} (hn : 1 ≤ n) {g : OrientedMultigraph n}
    {γ : Equiv.Perm (Fin n)} (hγ : γ ∈ linearExtensionFinset g) :
    loopMurua g =
      (2 : ℝ)⁻¹ ^ g.underlying.edgeCount *
        ∑ f : Equiv.Perm (Fin n),
          eulerianWeight ℝ n (γ⁻¹ * f).descentCount * signOrderGraph ℝ g f := by
  classical
  rw [loopMurua_eq_wordPairing hγ, signWordSum_def, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, adjointEulerianProj_wordOfPerm hn, map_sum]
  have huniq : ∀ ρ : Equiv.Perm (Fin n), γ = f * ρ⁻¹ ↔ ρ = γ⁻¹ * f := fun ρ ↦
    ⟨fun h ↦ by have := congr_arg (fun τ ↦ γ⁻¹ * τ * ρ) h; simpa [mul_assoc] using this,
     fun h ↦ by simp [h, mul_inv_rev]⟩
  rw [Finset.sum_eq_single (γ⁻¹ * f)]
  · rw [map_smul, wordPairing_wordOfPerm,
      ite_eq_left_iff.mpr fun h ↦ absurd ((huniq (γ⁻¹ * f)).mpr rfl) h, smul_eq_mul, mul_one,
      mul_comm]
  · intro ρ _ hne
    rw [map_smul, wordPairing_wordOfPerm,
      ite_eq_right_iff.mpr fun h ↦ absurd ((huniq ρ).mp h) hne, smul_eq_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Connected-graph specialization of `loopMurua_eq_sum_eulerianWeight` in terms of `loopNumber`:
`ω(g) = 2^{-(n - 1 + L)} ∑_{f ∈ S_n} eulerianWeight ℝ n (γ⁻¹ * f).descentCount * ε_g(f)`. -/
theorem loopMurua_eq_sum_eulerianWeight_connected {n : ℕ} (hn : 1 ≤ n)
    {g : OrientedMultigraph n} (hconn : g.underlying.toSimpleGraph.Connected)
    {γ : Equiv.Perm (Fin n)} (hγ : γ ∈ linearExtensionFinset g) :
    loopMurua g =
      (2 : ℝ)⁻¹ ^ (n - 1 + loopNumber g) *
        ∑ f : Equiv.Perm (Fin n),
          eulerianWeight ℝ n (γ⁻¹ * f).descentCount * signOrderGraph ℝ g f := by
  rw [add_loopNumber_eq_edgeCount (le_edgeCount_of_connected hn hconn)]
  exact loopMurua_eq_sum_eulerianWeight hn hγ

/-- Identity-extension loop Murua formula (`eq: Murua Loop`, line 3283): when `1 ∈ LE(g)`,
`ω(g) = 2^{-|E(g)|} ∑_{f ∈ S_n} (-1)^{d(f)} / (n choose(n - 1, d(f))) ε_g(f)`. -/
theorem loopMurua_eq_sum_eulerianWeight_of_id {n : ℕ} (hn : 1 ≤ n) {g : OrientedMultigraph n}
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ linearExtensionFinset g) :
    loopMurua g =
      (2 : ℝ)⁻¹ ^ g.underlying.edgeCount *
        ∑ f : Equiv.Perm (Fin n), eulerianWeight ℝ n f.descentCount * signOrderGraph ℝ g f := by
  simpa using loopMurua_eq_sum_eulerianWeight hn h1

/-- Connected-graph identity-extension loop Murua formula (`eq: Murua Loop`) written explicitly with
the exponent `n - 1 + loopNumber g`. -/
theorem loopMurua_eq_sum_eulerianWeight_of_id_connected {n : ℕ} (hn : 1 ≤ n)
    {g : OrientedMultigraph n} (hconn : g.underlying.toSimpleGraph.Connected)
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ linearExtensionFinset g) :
    loopMurua g =
      (2 : ℝ)⁻¹ ^ (n - 1 + loopNumber g) *
        ∑ f : Equiv.Perm (Fin n), eulerianWeight ℝ n f.descentCount * signOrderGraph ℝ g f := by
  rw [add_loopNumber_eq_edgeCount (le_edgeCount_of_connected hn hconn)]
  exact loopMurua_eq_sum_eulerianWeight_of_id hn h1

/-- Compatibility at tree level (`L = 0`): on every pure orientation `g ∈ orientationsOf G` of a
simple tree `G` (`1 ≤ n`), `loopMurua g = treeMurua g`. -/
theorem loopMurua_eq_treeMurua {n : ℕ} (hn : 1 ≤ n) {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g : OrientedMultigraph n} (hg : g ∈ orientationsOf G) : loopMurua g = treeMurua g := by
  have hg_under : g.underlying = G :=
    ((OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)).1
  have hAcyc : g.IsAcyclic :=
    OrientedMultigraph.IsOrientationOf.isAcyclic ((mem_orientationsOf_iff).mp hg) hTree.isAcyclic
  obtain ⟨γ, hγ⟩ := linearExtensionFinset_nonempty hAcyc
  have hloop0 := loopNumber_eq_zero_of_isTree hn hTree hSimple hg
  have hedge : g.underlying.edgeCount = n - 1 := by
    have hle := le_edgeCount_of_connected hn (hg_under ▸ hTree.connected)
    rw [loopNumber_def] at hloop0
    omega
  rw [loopMurua_eq_wordPairing hγ, treeMurua_eq_wordPairing hγ,
    adjointEulerianProj_signWordSum_eq ℝ hn hTree hSimple hg, map_smul, smul_eq_mul, hedge,
    ← mul_assoc, ← mul_pow]
  norm_num

/-! ### Loop-level QFT/WQFT matching (`Sec 5.4`, lines 3271–3277) -/

/-- General multigraph Eulerian linear-extension expansion of `signWordSum`: for `1 ≤ n`, any
undirected multigraph `G`, and any `g₀ ∈ orientationsOf G`,
`π₁*(F_{g₀}) = 2^{|E(G)|} ∑_{g ∈ A(G)} (-1)^{s(g₀, g)} loopMurua g L_g`. -/
theorem adjointEulerianProj_signWordSum_eq_loopMurua {n : ℕ} (hn : 1 ≤ n)
    (G : UndirectedMultigraph n) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) :
    adjointEulerianProj (signWordSum ℝ g₀) =
      (2 : ℝ) ^ G.edgeCount •
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) •
            linearExtWordPoly ℝ g := by
  have hLHS_mem : adjointEulerianProj (signWordSum ℝ g₀) ∈ multilinearSubspace ℝ n := by
    rw [signWordSum_def, map_sum]
    refine Submodule.sum_mem _ fun ρ _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (adjointEulerianProj_wordOfPerm_mem_multilinearSubspace hn ρ)
  have hRHS_mem : ((2 : ℝ) ^ G.edgeCount •
      ∑ g ∈ orientationsOf G,
        ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) •
          linearExtWordPoly ℝ g) ∈ multilinearSubspace ℝ n :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (linearExtWordPoly_mem_multilinearSubspace ℝ g))
  suffices hpair : ∀ γ : Equiv.Perm (Fin n),
      wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (signWordSum ℝ g₀)) =
        wordPairing (wordOfPerm ℝ γ)
          ((2 : ℝ) ^ G.edgeCount •
            ∑ g ∈ orientationsOf G,
              ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) •
                linearExtWordPoly ℝ g) by
    have hsub : (⟨_, hLHS_mem⟩ : multilinearSubspace ℝ n) = ⟨_, hRHS_mem⟩ := by
      apply (multilinearEquiv ℝ n).symm.injective
      ext γ
      rw [multilinearEquiv_symm_apply, multilinearEquiv_symm_apply]
      exact hpair γ
    exact congr_arg Subtype.val hsub
  intro γ
  have hmem_uni : γ ∈ (orientationsOf G).biUnion linearExtensionFinset := by
    rw [biUnion_linearExtensionFinset_eq_univ]; exact Finset.mem_univ γ
  obtain ⟨g, hg, hγ⟩ := Finset.mem_biUnion.mp hmem_uni
  have hg_under : g.underlying = G :=
    ((OrientedMultigraph.isOrientationOf_iff g G).mp ((mem_orientationsOf_iff).mp hg)).1
  have hL : wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (signWordSum ℝ g₀)) =
      (2 : ℝ) ^ G.edgeCount * ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) := by
    have hinv :
        signWordSum ℝ g₀ = (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g • signWordSum ℝ g := by
      rw [signWordSum_orientationsOf ℝ hg₀ hg, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow,
        one_smul]
    rw [hinv, map_smul, map_smul, smul_eq_mul, loopMurua_eq_wordPairing hγ, hg_under]
    have hcancel : (2 : ℝ) ^ G.edgeCount * (2 : ℝ)⁻¹ ^ G.edgeCount = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (signWordSum ℝ g))
        = (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
            (((2 : ℝ) ^ G.edgeCount * (2 : ℝ)⁻¹ ^ G.edgeCount) *
              wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (signWordSum ℝ g))) := by
            rw [hcancel, one_mul]
      _ = (2 : ℝ) ^ G.edgeCount * ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
            ((2 : ℝ)⁻¹ ^ G.edgeCount *
              wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (signWordSum ℝ g)))) := by
            ring
  rw [hL, map_smul, smul_eq_mul, map_sum, Finset.sum_eq_single g]
  · rw [map_smul, wordPairing_wordOfPerm_linearExtWordPoly, ite_eq_left_iff.mpr fun h ↦ absurd hγ h,
      smul_eq_mul, mul_one]
  · intro g' hg' hne
    rw [map_smul, wordPairing_wordOfPerm_linearExtWordPoly_disjoint ℝ hg hg' hne.symm hγ, smul_zero]
  · intro h; exact absurd hg h

/-- **QFT/WQFT loop-level proper-time matching** (`Sec 5.4`, lines 3272–3276): on pairwise
distinct proper times `τ`, for `1 ≤ n`, any undirected multigraph `G`, and `g₀ ∈ orientationsOf G`,
`∑_{ρ ∈ S_n} Θ_ρ^M(τ) ε_{g₀}(ρ) = 2^{|E(G)|} ∑_{g ∈ A(G)} (-1)^{s(g₀, g)} ω(g) Θ_g(τ)`. -/
theorem qft_wqft_loop_matching {n : ℕ} (hn : 1 ≤ n) (G : UndirectedMultigraph n)
    {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ g₀ ρ =
      (2 : ℝ) ^ G.edgeCount *
        ∑ g ∈ orientationsOf G,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g * graphRegion g τ := by
  let FFun : DistinctProperTimes n → ℝ :=
    ∑ ρ : Equiv.Perm (Fin n), signOrderGraph ℝ g₀ ρ • dressedThetaNFun n ρ
  have hFFun_mem : FFun ∈ RegionSpace n :=
    Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ (dressedThetaN_mem_regionSpace n ρ)
  let WFun : DistinctProperTimes n → ℝ :=
    (2 : ℝ) ^ G.edgeCount •
      ∑ g ∈ orientationsOf G,
        ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) • graphRegionFun n g
  have hWFun_mem : WFun ∈ RegionSpace n :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (graphRegion_mem_regionSpace n g))
  have hT_F : regionWordEquiv n ⟨FFun, hFFun_mem⟩ =
      ⟨adjointEulerianProj (signWordSum ℝ g₀), by
        rw [signWordSum_def, map_sum]
        refine Submodule.sum_mem _ fun ρ _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _
          (adjointEulerianProj_wordOfPerm_mem_multilinearSubspace hn ρ)⟩ := by
    have hcoe : (⟨FFun, hFFun_mem⟩ : RegionSpace n) =
        ∑ ρ : Equiv.Perm (Fin n),
          signOrderGraph ℝ g₀ ρ • ⟨dressedThetaNFun n ρ, dressedThetaN_mem_regionSpace n ρ⟩ := by
      ext1; simp [FFun]
    ext1
    rw [hcoe, map_sum, Submodule.coe_sum]
    simp only [map_smul, SetLike.val_smul, regionWordEquiv_dressedThetaN hn, signWordSum_def,
      map_sum]
  have hT_W : regionWordEquiv n ⟨WFun, hWFun_mem⟩ =
      ⟨(2 : ℝ) ^ G.edgeCount •
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) •
            linearExtWordPoly ℝ g,
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦
          Submodule.smul_mem _ _ (linearExtWordPoly_mem_multilinearSubspace ℝ g))⟩ := by
    have hcoe : (⟨WFun, hWFun_mem⟩ : RegionSpace n) =
        (2 : ℝ) ^ G.edgeCount •
          ∑ g ∈ orientationsOf G,
            ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) •
              ⟨graphRegionFun n g, graphRegion_mem_regionSpace n g⟩ := by
      ext1; simp [WFun]
    ext1
    rw [hcoe, map_smul, SetLike.val_smul, map_sum, Submodule.coe_sum]
    simp only [map_smul, SetLike.val_smul, regionWordEquiv_graphRegion]
  have hFun_eq : FFun = WFun := by
    have hR : regionWordEquiv n ⟨FFun, hFFun_mem⟩ = regionWordEquiv n ⟨WFun, hWFun_mem⟩ := by
      rw [hT_F, hT_W]
      ext1
      exact adjointEulerianProj_signWordSum_eq_loopMurua hn G hg₀
    exact congr_arg Subtype.val ((regionWordEquiv n).injective hR)
  have hev := congr_fun hFun_eq ⟨τ, hτ⟩
  simp only [FFun, WFun, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, dressedThetaNFun_apply,
    graphRegionFun_apply] at hev
  calc
    ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ g₀ ρ
      = ∑ ρ : Equiv.Perm (Fin n), signOrderGraph ℝ g₀ ρ * dressedThetaN ρ τ :=
          Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _
    _ = (2 : ℝ) ^ G.edgeCount *
          ∑ g ∈ orientationsOf G,
            (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g * graphRegion g τ := by
          simpa only [mul_assoc] using hev

private lemma prod_orderSign_eq_signOrderGraph_upper {n : ℕ} (G : UndirectedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), orderSign ρ i j ^ G.mult i j) =
      signOrderGraph ℝ (orientationFromSubset G (upperEdgeFinset G)) ρ := by
  let gUp := orientationFromSubset G (upperEdgeFinset G)
  rw [signOrderGraph_def]
  have hsplit : (∏ i : Fin n, ∏ j : Fin n,
        (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (¬ i < ·),
        (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hrest : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (¬ i < ·),
      (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
    have hnot : ¬ i < j := (Finset.mem_filter.mp hj).2
    have hdir0 : gUp.dirMult i j = 0 := by
      simp only [gUp, orientationFromSubset_dirMult, hnot, ite_false]
      split_ifs with hji hmem
      · rfl
      · have hsymm := G.symm j i
        rw [mem_upperEdgeFinset] at hmem
        dsimp only at hmem
        omega
      · rfl
    rw [hdir0, pow_zero]
  rw [hsplit, hrest, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [orderSign_def]
  by_cases hpos : 0 < G.mult i j
  · have hmem : (i, j) ∈ upperEdgeFinset G := (mem_upperEdgeFinset G (i, j)).mpr ⟨hij, hpos⟩
    simp [gUp, hij, hmem]
  · have hm0 : G.mult i j = 0 := by omega
    simp [gUp, hij, hm0]

/-- **QFT/WQFT complex coefficient matching at arbitrary loop order** with arbitrary reference
orientation `g₀ ∈ orientationsOf G`. -/
theorem magnusGraphCoeff_loop_eq_wqft_of_orientation {n : ℕ} (hn : 1 ≤ n)
    (G : UndirectedMultigraph n) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    magnusGraphCoeff G τ =
      ((-1 : ℂ) ^ OrientedMultigraph.flipCount (orientationFromSubset G (upperEdgeFinset G)) g₀ *
          (2 * Complex.I) ^ G.edgeCount /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g * graphRegion g τ : ℂ) := by
  let gUp := orientationFromSubset G (upperEdgeFinset G)
  have hgUp : gUp ∈ orientationsOf G := by
    rw [orientationsOf_def, Finset.mem_image]
    exact ⟨upperEdgeFinset G, Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩
  have hsum_real : magnusGraphSum G τ =
      (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
        ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ g₀ ρ := by
    rw [magnusGraphSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [prod_orderSign_eq_signOrderGraph_upper G ρ, signOrderGraph_orientationsOf ℝ hgUp hg₀ ρ]
    have hsq : (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
        (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
    calc
      dressedThetaN ρ τ * signOrderGraph ℝ gUp ρ
        = (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
            (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
            (dressedThetaN ρ τ * signOrderGraph ℝ gUp ρ) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
            (dressedThetaN ρ τ *
              ((-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ * signOrderGraph ℝ gUp ρ)) := by
          ring
  rw [magnusGraphCoeff_eq_mul_magnusGraphSum, hsum_real, qft_wqft_loop_matching hn G hg₀ hτ]
  push_cast
  rw [mul_pow]
  ring

/-- **QFT/WQFT complex coefficient matching at arbitrary loop order**
(`eq:initial-QFT-WQFT-equality` and Sec 5.4, lines 3272–3276) with canonical `i < j` reference
orientation `g₀`. -/
theorem magnusGraphCoeff_loop_eq_wqft {n : ℕ} (hn : 1 ≤ n) (G : UndirectedMultigraph n)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    let g₀ := orientationFromSubset G (upperEdgeFinset G)
    magnusGraphCoeff G τ =
      ((2 * Complex.I) ^ G.edgeCount /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g * graphRegion g τ : ℂ) := by
  intro g₀
  have hg₀ : g₀ ∈ orientationsOf G := by
    rw [orientationsOf_def, Finset.mem_image]
    exact ⟨upperEdgeFinset G, Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩
  have hfc : OrientedMultigraph.flipCount g₀ g₀ = 0 :=
    OrientedMultigraph.flipCount_self ((OrientedMultigraph.isPureOrientation_iff g₀).mpr
      ((OrientedMultigraph.isOrientationOf_iff g₀ G).mp ((mem_orientationsOf_iff).mp hg₀)).2)
  have h := magnusGraphCoeff_loop_eq_wqft_of_orientation hn G hg₀ hτ
  rwa [hfc, pow_zero, one_mul] at h

/-- Connected `L`-loop form of `magnusGraphCoeff_loop_eq_wqft` (`lines 3272–3276`), writing the
prefactor exponent explicitly as `n - 1 + L` where `L = G.edgeCount - (n - 1)`. -/
theorem magnusGraphCoeff_loop_eq_wqft_connected {n : ℕ} (hn : 1 ≤ n)
    {G : UndirectedMultigraph n} (hconn : G.toSimpleGraph.Connected)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    let L : ℕ := G.edgeCount - (n - 1)
    let g₀ := orientationFromSubset G (upperEdgeFinset G)
    magnusGraphCoeff G τ =
      ((2 * Complex.I) ^ (n - 1 + L) /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g * graphRegion g τ : ℂ) := by
  have hle := le_edgeCount_of_connected hn hconn
  have hexp : n - 1 + (G.edgeCount - (n - 1)) = G.edgeCount := by omega
  simpa [hexp] using magnusGraphCoeff_loop_eq_wqft hn G hτ

/-! ### Banana reduction rules and worked examples (`eq:banana-rule`, `eq:banana-reduction`) -/

/-- Oriented multigraph obtained by adding two parallel directed edges `u → v` (`u ≠ v`). -/
def addTwoEdges {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) : OrientedMultigraph n where
  dirMult i j := if i = u ∧ j = v ∧ u ≠ v then g.dirMult u v + 2 else g.dirMult i j
  loopless i := by
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2.1) h.2.2
    · exact g.loopless i

lemma addTwoEdges_def {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) :
    addTwoEdges g u v =
      { dirMult := fun i j ↦
          if i = u ∧ j = v ∧ u ≠ v then g.dirMult u v + 2 else g.dirMult i j
        loopless := fun i ↦ by
          split_ifs with h
          · exact absurd (h.1.symm.trans h.2.1) h.2.2
          · exact g.loopless i } := by
  rfl

@[simp]
lemma addTwoEdges_dirMult {n : ℕ} (g : OrientedMultigraph n) (u v i j : Fin n) :
    (addTwoEdges g u v).dirMult i j =
      if i = u ∧ j = v ∧ u ≠ v then g.dirMult u v + 2 else g.dirMult i j := by
  rfl

/-- Adding two parallel edges between distinct vertices increases `underlying.edgeCount` by `2`. -/
theorem underlying_edgeCount_addTwoEdges {n : ℕ} (g : OrientedMultigraph n) {u v : Fin n}
    (huv : u ≠ v) : (addTwoEdges g u v).underlying.edgeCount = g.underlying.edgeCount + 2 := by
  classical
  let upper : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hsum (h : OrientedMultigraph n) :
      h.underlying.edgeCount = ∑ p ∈ upper, h.underlying.mult p.1 p.2 := by
    rw [UndirectedMultigraph.edgeCount_def]
    simp only [upper, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  let p₀ : Fin n × Fin n := if u < v then (u, v) else (v, u)
  have hp₀ : p₀ ∈ upper := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [p₀, hlt]
    · simp [p₀, not_lt.mpr hgt.le, hgt]
  have hmult_p₀ :
      (addTwoEdges g u v).underlying.mult p₀.1 p₀.2 = g.underlying.mult p₀.1 p₀.2 + 2 := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [p₀, hlt, huv, huv.symm, OrientedMultigraph.underlying_mult]; omega
    · simp [p₀, not_lt.mpr hgt.le, huv, huv.symm, OrientedMultigraph.underlying_mult]; omega
  have hmult_ne : ∀ p ∈ upper.erase p₀,
      (addTwoEdges g u v).underlying.mult p.1 p.2 = g.underlying.mult p.1 p.2 := by
    intro ⟨a, b⟩ hp
    rw [Finset.mem_erase, Finset.mem_filter] at hp
    have hab : a < b := hp.2.2
    have hnot1 : ¬ (a = u ∧ b = v ∧ u ≠ v) := by
      rintro ⟨rfl, rfl, _⟩; exact hp.1 (by simp [p₀, hab])
    have hnot2 : ¬ (b = u ∧ a = v ∧ u ≠ v) := by
      rintro ⟨rfl, rfl, _⟩; exact hp.1 (by simp [p₀, not_lt.mpr hab.le])
    simp [OrientedMultigraph.underlying_mult, hnot1, hnot2]
  rw [hsum (addTwoEdges g u v), hsum g, ← Finset.add_sum_erase _ _ hp₀,
    ← Finset.add_sum_erase _ _ hp₀, hmult_p₀, Finset.sum_congr rfl hmult_ne]
  omega

/-- Adding two parallel edges leaves `signOrderGraph` unchanged because `(±1)^2 = 1`. -/
@[simp]
theorem signOrderGraph_addTwoEdges (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (u v : Fin n) (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R (addTwoEdges g u v) ρ = signOrderGraph R g ρ := by
  rw [signOrderGraph_def, signOrderGraph_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [addTwoEdges_dirMult]
  by_cases hij : i = u ∧ j = v ∧ u ≠ v
  · rcases hij with ⟨rfl, rfl, huv⟩
    simp only [and_self, huv, ne_eq, not_false_eq_true, ↓reduceIte, pow_add]
    have hsq : (if ρ⁻¹ i < ρ⁻¹ j then (1 : R) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [hsq, mul_one]
  · simp [hij]

/-- Adding two parallel edges leaves `signWordSum` unchanged. -/
@[simp]
theorem signWordSum_addTwoEdges (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (u v : Fin n) : signWordSum R (addTwoEdges g u v) = signWordSum R g := by
  simp only [signWordSum_def, signOrderGraph_addTwoEdges]

/-- **Banana reduction rule** (`eq:banana-rule`): whenever `addTwoEdges g u v` (`u ≠ v`) remains
acyclic (`(linearExtensionFinset (addTwoEdges g u v)).Nonempty`, automatically true when
`0 < g.dirMult u v`), `ω(g_{r+2}) = (1 / 4) ω(g_r)`. -/
theorem loopMurua_add_two_edges {n : ℕ} (g : OrientedMultigraph n) {u v : Fin n} (huv : u ≠ v)
    (hne : (linearExtensionFinset (addTwoEdges g u v)).Nonempty) :
    loopMurua (addTwoEdges g u v) = (1 / 4 : ℝ) * loopMurua g := by
  obtain ⟨γ, hγ'⟩ := hne
  have hγ : γ ∈ linearExtensionFinset g := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff] at hγ' ⊢
    intro i j hij
    refine hγ' i j ?_
    rw [OrientedMultigraph.hasArc_iff] at hij ⊢
    rw [addTwoEdges_dirMult]
    split_ifs <;> omega
  rw [loopMurua_eq_wordPairing hγ', loopMurua_eq_wordPairing hγ,
    underlying_edgeCount_addTwoEdges g huv, signWordSum_addTwoEdges ℝ g u v, pow_add]
  norm_num; ring

/-- Unconditional **banana reduction rule** when the edge `u → v` already has multiplicity `r ≥ 1`
(`0 < g.dirMult u v`): `loopMurua (addTwoEdges g u v) = (1 / 4) * loopMurua g`. -/
theorem loopMurua_add_two_edges_of_pos {n : ℕ} (g : OrientedMultigraph n) {u v : Fin n}
    (hpos : 0 < g.dirMult u v) :
    loopMurua (addTwoEdges g u v) = (1 / 4 : ℝ) * loopMurua g := by
  have huv : u ≠ v := fun heq ↦ by subst heq; simp [g.loopless] at hpos
  have hle_eq : linearExtensionFinset (addTwoEdges g u v) = linearExtensionFinset g := by
    ext γ
    simp only [mem_linearExtensionFinset, isGraphLinearExtension_iff, OrientedMultigraph.hasArc_iff,
      addTwoEdges_dirMult]
    refine forall₂_congr fun i j ↦ imp_congr ?_ Iff.rfl
    split_ifs with h
    · rw [h.1, h.2.1]; constructor <;> intro _ <;> omega
    · rfl
  by_cases hne : (linearExtensionFinset g).Nonempty
  · exact loopMurua_add_two_edges g huv (hle_eq ▸ hne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [loopMurua_eq_zero_of_empty (hle_eq ▸ hne), loopMurua_eq_zero_of_empty hne, mul_zero]

/-- Mod-2 reduced oriented multigraph keeping a single arc `i → j` wherever `Odd (g.dirMult i j)`
and deleting all pairs of even multiplicity. -/
def toEdgeReducedDirected {n : ℕ} (g : OrientedMultigraph n) : OrientedMultigraph n where
  dirMult i j := if Odd (g.dirMult i j) then 1 else 0
  loopless i := by simp [g.loopless]

lemma toEdgeReducedDirected_def {n : ℕ} (g : OrientedMultigraph n) :
    toEdgeReducedDirected g =
      { dirMult := fun i j ↦ if Odd (g.dirMult i j) then 1 else 0
        loopless := fun i ↦ by simp [g.loopless] } := by
  rfl

@[simp]
lemma toEdgeReducedDirected_dirMult {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) :
    (toEdgeReducedDirected g).dirMult i j = if Odd (g.dirMult i j) then 1 else 0 := by
  rfl

private lemma signOrderGraph_toEdgeReducedDirected (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R (toEdgeReducedDirected g) ρ = signOrderGraph R g ρ := by
  rw [signOrderGraph_def, signOrderGraph_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [toEdgeReducedDirected_dirMult]
  rcases Nat.even_or_odd (g.dirMult i j) with ⟨k, hk⟩ | hodd
  · have hnot : ¬ Odd (g.dirMult i j) := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, pow_zero, show g.dirMult i j = 2 * k by omega,
      pow_mul]
    have hsq : (if ρ⁻¹ i < ρ⁻¹ j then (1 : R) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [hsq, one_pow]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h, pow_one]
    rcases hodd with ⟨k, hk⟩
    rw [hk, pow_add, pow_mul, pow_one]
    have hsq : (if ρ⁻¹ i < ρ⁻¹ j then (1 : R) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [hsq, one_pow, one_mul]

/-- Removing all even-multiplicity edge pairs reduces `loopMurua` by `2^{-k}` where `k` is the
difference in edge counts (`lines 3294–3295`). -/
theorem loopMurua_eq_two_pow_mul_toEdgeReducedDirected {n : ℕ} {g : OrientedMultigraph n}
    (hne : (linearExtensionFinset g).Nonempty) :
    loopMurua g =
      (2 : ℝ)⁻¹ ^ (g.underlying.edgeCount - (toEdgeReducedDirected g).underlying.edgeCount) *
        loopMurua (toEdgeReducedDirected g) := by
  obtain ⟨γ, hγ⟩ := hne
  have hγ_red : γ ∈ linearExtensionFinset (toEdgeReducedDirected g) := by
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff] at hγ ⊢
    intro i j hij
    refine hγ i j ?_
    rw [OrientedMultigraph.hasArc_iff, toEdgeReducedDirected_dirMult] at hij
    rw [OrientedMultigraph.hasArc_iff]
    split_ifs at hij with hodd
    · exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
    · simp at hij
  have hF : signWordSum ℝ (toEdgeReducedDirected g) = signWordSum ℝ g := by
    simp only [signWordSum_def, signOrderGraph_toEdgeReducedDirected]
  have hle : (toEdgeReducedDirected g).underlying.edgeCount ≤ g.underlying.edgeCount := by
    rw [UndirectedMultigraph.edgeCount_def, UndirectedMultigraph.edgeCount_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [OrientedMultigraph.underlying_mult, toEdgeReducedDirected_dirMult]
    have h1 : (if Odd (g.dirMult i j) then 1 else 0) ≤ g.dirMult i j := by
      split_ifs with hodd
      · exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
      · exact Nat.zero_le _
    have h2 : (if Odd (g.dirMult j i) then 1 else 0) ≤ g.dirMult j i := by
      split_ifs with hodd
      · exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
      · exact Nat.zero_le _
    exact Nat.add_le_add h1 h2
  rw [loopMurua_eq_wordPairing hγ, loopMurua_eq_wordPairing hγ_red, hF, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

/-- **Mod-2 disconnected vanishing** (`lines 3294–3295`): for `2 ≤ n`, if the parity-reduced
undirected graph `g.underlying.edgeReducedGraph` is disconnected, then `loopMurua g = 0`. -/
theorem loopMurua_eq_zero_of_not_connected_edgeReduced {n : ℕ} (hn : 2 ≤ n)
    (g : OrientedMultigraph n) (hdisc : ¬ g.underlying.edgeReducedGraph.Connected) :
    loopMurua g = 0 := by
  by_cases hne : (linearExtensionFinset g).Nonempty
  · obtain ⟨γ, hγ⟩ := hne
    have hg_mem : g ∈ orientationsOf g.underlying :=
      (mem_orientationsOf_iff).mpr
        ((OrientedMultigraph.isOrientationOf_iff g g.underlying).mpr
          ⟨rfl, (OrientedMultigraph.isPureOrientation_iff g).mp
            (isPureOrientation_of_mem_linearExtensionFinset hγ)⟩)
    let τ : Fin n → ℝ := fun i ↦ ((γ⁻¹ i : ℕ) : ℝ)
    have hτ : Pairwise fun i j ↦ τ i ≠ τ j := fun _ _ hij h ↦
      hij (γ⁻¹.injective (Fin.ext (Nat.cast_injective h)))
    have hcoeff0 : magnusGraphCoeff g.underlying τ = 0 :=
      magnusGraphCoeff_eq_zero_of_not_connected_edgeReduced hn g.underlying hdisc hτ
    have hsum0 : magnusGraphSum g.underlying τ = 0 :=
      (magnusGraphCoeff_eq_zero_iff g.underlying τ).mp hcoeff0
    let gUp := orientationFromSubset g.underlying (upperEdgeFinset g.underlying)
    have hgUp : gUp ∈ orientationsOf g.underlying := by
      rw [orientationsOf_def, Finset.mem_image]
      exact ⟨upperEdgeFinset g.underlying, Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩
    have hmatch := qft_wqft_loop_matching (by omega : 1 ≤ n) g.underlying hgUp hτ
    have hLHS0 : ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ gUp ρ = 0 := by
      rw [← hsum0, magnusGraphSum_def]
      exact Finset.sum_congr rfl fun ρ _ ↦ by
        rw [prod_orderSign_eq_signOrderGraph_upper g.underlying ρ]
    rw [hLHS0] at hmatch
    have htau_val : τ = (distinctProperTimesOfPerm n γ).1 :=
      funext fun i ↦ (distinctProperTimesOfPerm_apply n γ i).symm
    have hreg (h : OrientedMultigraph n) :
        graphRegion h τ = if γ ∈ linearExtensionFinset h then 1 else 0 := by
      rw [graphRegion_eq_sum_orderedRegion h hτ]
      have hord (f : Equiv.Perm (Fin n)) : orderedRegion f τ = if f = γ then 1 else 0 := by
        simpa [orderedRegionFun_apply, htau_val] using
          orderedRegionFun_distinctProperTimesOfPerm n f γ
      simp only [hord, Finset.sum_ite_eq']
    have hsum_single :
        (∑ h ∈ orientationsOf g.underlying,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp h * loopMurua h * graphRegion h τ) =
          (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g * loopMurua g := by
      rw [Finset.sum_eq_single g]
      · rw [hreg g, ite_eq_left_iff.mpr fun hc ↦ absurd hγ hc, mul_one]
      · intro h hh hne'
        have hnot : γ ∉ linearExtensionFinset h :=
          Finset.disjoint_left.mp (disjoint_linearExtensionFinset hg_mem hh hne'.symm) hγ
        rw [hreg h, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, mul_zero]
      · intro hc; exact absurd hg_mem hc
    rw [hsum_single] at hmatch
    have hpow_ne : (2 : ℝ) ^ g.underlying.edgeCount ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsgn_ne : (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmatch.symm).resolve_left hpow_ne)).resolve_left hsgn_ne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact loopMurua_eq_zero_of_empty hne

/-- Two-vertex double-banana graph `0 ⇒ 1` (two parallel arcs `0 → 1`). -/
def twoVertexDoubleBanana : OrientedMultigraph 2 :=
  addTwoEdges { dirMult := fun _ _ ↦ 0, loopless := fun _ ↦ rfl } 0 1

lemma twoVertexDoubleBanana_def :
    twoVertexDoubleBanana =
      addTwoEdges { dirMult := fun _ _ ↦ 0, loopless := fun _ ↦ rfl } 0 1 := by
  rfl

/-- Two-vertex triple-banana graph `0 ⇛ 1` (three parallel arcs `0 → 1`). -/
def twoVertexTripleBanana : OrientedMultigraph 2 :=
  addTwoEdges (directedChain 1) 0 1

lemma twoVertexTripleBanana_def :
    twoVertexTripleBanana = addTwoEdges (directedChain 1) 0 1 := by
  rfl

/-- Worked double-banana evaluation (`eq:banana-reduction`): `ω(0 ⇒ 1) = 0`. -/
theorem loopMurua_twoVertexDoubleBanana : loopMurua twoVertexDoubleBanana = 0 := by
  refine loopMurua_eq_zero_of_not_connected_edgeReduced (by omega : 2 ≤ 2) _ ?_
  intro hconn
  obtain ⟨w⟩ := hconn (0 : Fin 2) (1 : Fin 2)
  have hno : ∀ a b : Fin 2, ¬ twoVertexDoubleBanana.underlying.edgeReducedGraph.Adj a b := by
    intro a b hadj
    rw [UndirectedMultigraph.edgeReducedGraph_adj, OrientedMultigraph.underlying_mult,
      twoVertexDoubleBanana_def] at hadj
    simp only [addTwoEdges_dirMult] at hadj
    fin_cases a <;> fin_cases b <;> exact absurd hadj (by decide)
  rcases w with _ | @⟨_, b, _, hadj, _⟩
  exact hno 0 b hadj

/-- Worked triple-banana evaluation (`eq:banana-reduction`):
`ω(0 ⇛ 1) = (1 / 4) ω(0 → 1) = 1 / 8`. -/
theorem loopMurua_twoVertexTripleBanana :
    loopMurua twoVertexTripleBanana = (1 / 4 : ℝ) * loopMurua (directedChain 1) ∧
      loopMurua twoVertexTripleBanana = 1 / 8 := by
  have hpos : 0 < (directedChain 1).dirMult 0 1 := by simp [directedChain_dirMult]
  have hred := loopMurua_add_two_edges_of_pos (directedChain 1) hpos
  have htree1 : (directedChain 1).underlying.toSimpleGraph.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have h01 : (directedChain 1).underlying.toSimpleGraph.Adj 0 1 := by
      simp [UndirectedMultigraph.toSimpleGraph_adj, OrientedMultigraph.underlying_mult]
    refine ⟨⟨fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        first
        | exact SimpleGraph.Reachable.refl _
        | exact h01.reachable
        | exact h01.symm.reachable⟩, ?_⟩
    have hedge : (directedChain 1).underlying.toSimpleGraph.edgeFinset = {s((0 : Fin 2), 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;>
          simp [UndirectedMultigraph.toSimpleGraph_adj, OrientedMultigraph.underlying_mult]
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge, Finset.card_singleton,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hSimple1 : ∀ i j : Fin 2, (directedChain 1).underlying.mult i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [OrientedMultigraph.underlying_mult]
  have hmem1 : directedChain 1 ∈ orientationsOf (directedChain 1).underlying := by
    rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
    refine ⟨rfl, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp
  have hbase : loopMurua (directedChain 1) = 1 / 2 := by
    rw [loopMurua_eq_treeMurua (by omega : 1 ≤ 2) htree1 hSimple1 hmem1, treeMurua_directedChain 1]
    norm_num
  refine ⟨hred, ?_⟩
  rw [twoVertexTripleBanana_def, hred, hbase]
  norm_num

/-! ### Magic identity (`Sec 5.5`, `eq:magic-identity-from-linear-extensions`) -/

/-- Annihilation of the full permutation sum `∑_{σ ∈ S_n} w_σ` by `eulerianProj` for `n ≥ 2`
(`lines 3342–3350`), proved via `sum_perm_eulerianWeight_raw`. -/
theorem eulerianProj_sum_wordOfPerm_eq_zero (R : Type*) [Field R] [CharZero R] {n : ℕ}
    (hn : 2 ≤ n) : eulerianProj (∑ σ : Equiv.Perm (Fin n), wordOfPerm R σ) = 0 := by
  rw [map_sum]
  simp_rw [eulerianProj_wordOfPerm (by omega : 1 ≤ n)]
  rw [Finset.sum_comm]
  have hterm : ∀ ρ : Equiv.Perm (Fin n),
      (∑ σ : Equiv.Perm (Fin n), eulerianWeight R n ρ.descentCount • wordOfPerm R (σ * ρ)) =
        eulerianWeight R n ρ.descentCount • ∑ τ : Equiv.Perm (Fin n), wordOfPerm R τ := by
    intro ρ
    rw [← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight ρ) (wordOfPerm R)
  simp_rw [hterm, ← Finset.sum_smul, sum_perm_eulerianWeight_raw R hn, zero_smul]

/-- For `n ≥ 2`, `⟨∑_{σ ∈ S_n} w_σ, π₁*(Q)⟩ = 0` for every polynomial `Q : FreeAlgebra R (Fin n)`
(`eq:magic-identity-from-linear-extensions`, line 3340). -/
theorem wordPairing_sum_wordOfPerm_adjointEulerianProj_eq_zero (R : Type*) [Field R] [CharZero R]
    {n : ℕ} (hn : 2 ≤ n) (Q : FreeAlgebra R (Fin n)) :
    wordPairing (∑ σ : Equiv.Perm (Fin n), wordOfPerm R σ) (adjointEulerianProj Q) = 0 := by
  rw [wordPairing_adjointEulerianProj, eulerianProj_sum_wordOfPerm_eq_zero R hn, map_zero,
    LinearMap.zero_apply]

/-- **Magic identity for arbitrary multigraphs** (`Sec 5.5`): for `2 ≤ n`, any undirected
multigraph `G`, and any `g₀ ∈ orientationsOf G`,
`∑_{g ∈ A(G)} (-1)^{s(g₀, g)} φ(g) loopMurua g = 0`. -/
theorem sum_orientationsOf_loopMurua_eq_zero {n : ℕ} (hn : 2 ≤ n) (G : UndirectedMultigraph n)
    {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) :
    ∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * loopMurua g = 0 := by
  classical
  have hzero := wordPairing_sum_wordOfPerm_adjointEulerianProj_eq_zero ℝ hn (signWordSum ℝ g₀)
  rw [adjointEulerianProj_signWordSum_eq_loopMurua (by omega : 1 ≤ n) G hg₀, map_smul,
    smul_eq_mul, map_sum] at hzero
  have hpair_L (g : OrientedMultigraph n) :
      wordPairing (∑ σ : Equiv.Perm (Fin n), wordOfPerm ℝ σ) (linearExtWordPoly ℝ g) =
        ((linearExtensionFinset g).card : ℝ) := by
    rw [linearExtWordPoly_def, map_sum]
    have hσ (f : Equiv.Perm (Fin n)) :
        wordPairing (∑ σ : Equiv.Perm (Fin n), wordOfPerm ℝ σ) (wordOfPerm ℝ f) = 1 := by
      rw [map_sum, LinearMap.sum_apply]
      simp only [wordPairing_wordOfPerm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hσ, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_eq :
      (∑ g ∈ orientationsOf G,
        wordPairing (∑ σ : Equiv.Perm (Fin n), wordOfPerm ℝ σ)
          (((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * loopMurua g) •
            linearExtWordPoly ℝ g)) =
      ∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
          ((linearExtensionFinset g).card : ℝ) * loopMurua g := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, smul_eq_mul, hpair_L g]
    ring
  rw [hsum_eq] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero G.edgeCount two_ne_zero)

/-- **Linear-extension magic identity for spanning trees**
(`eq:magic-identity-from-linear-extensions`): for `2 ≤ n`, any simple tree `G`, and
`g₀ ∈ orientationsOf G`, `∑_{g ∈ A(G)} (-1)^{s(g₀, g)} φ(g) treeMurua g = 0`. -/
theorem sum_orientationsOf_treeMurua_eq_zero {n : ℕ} (hn : 2 ≤ n) {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) :
    ∑ g ∈ orientationsOf G,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g *
        ((linearExtensionFinset g).card : ℝ) * treeMurua g = 0 := by
  have hsum := sum_orientationsOf_loopMurua_eq_zero hn G hg₀
  refine (Finset.sum_congr rfl fun g hg ↦ ?_).trans hsum
  rw [loopMurua_eq_treeMurua (by omega : 1 ≤ n) hTree hSimple hg]

end Papers.arxiv_2609_40291
