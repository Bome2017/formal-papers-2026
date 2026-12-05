module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Julian Golak, Arne Schulz,
   "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds", arXiv:2611.20957,
   https://arxiv.org/abs/2611.20957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_20957.Formulation

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic

/-!
# Combinatorial Cuts for the Fixed-Size Clique Formulation

This module formalizes Section 3 ("Combinatorial cuts") of Aida Abiad, Julian Golak, and
Arne Schulz, "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds"
(`arXiv:2611.20957v1`):

1. **Valid cuts, rank certificates, and $z$-scaling** (`\eqref{eq:rank-certificate}`,
   `\label{prop:z-scaling}`, `\eqref{eq:z-scaled-cut}`): validity predicates for $q$-cliques and
   all cliques, rank certificates via $\omega(H[W]) = \alpha_1(\overline{H}[W])$, $z$-scaling
   for mixed-binary solutions (including $r = 0$ and empty $U$), dominance over unscaled cuts on
   $0 \le z \le 1$, and the $z = 0 \implies y = 0$ LP separation property.
2. **Anticlique inequalities** (`\eqref{pi}`, `\eqref{ac}`, `\eqref{pi-scaled}`,
   `\eqref{ac-scaled}`): pairwise non-adjacency cuts, general independent-set cuts in both
   unscaled and $z$-scaled forms, and LP validity for singletons.
3. **Bounded-degree insertion sets and lifted rank inequalities** (`\label{prop:rank-lifting}`,
   `\eqref{cvi}`, `\eqref{cvi-scaled}`): greedy $(a + 1)$-colorability and clique-number bound for
   bounded-predecessor-degree insertion lists, the coloring-sum implication, coefficient lifting
   from general local clique-number bounds $u_i \ge \omega(H[N_H(i) \cap S])$, its degree-based
   specialization $b_i = |N_H(i) \cap S|$, and coefficient dominance.
4. **Shortest-path and parity cuts** (`\eqref{SPcut}`, `\eqref{SPcut-scaled}`,
   `\eqref{eq:path-parity-cuts}`, `fig:SP`): shortest walks are chordless paths, cliques meet
   chordless paths in at most $2$ vertices, subgraph invariance under edge/vertex deletion,
   even/odd parity independent sets dominating the shortest-path cut, and the $5$-vertex path
   witness (`SimpleGraph.pathGraph 5`).

## Main declarations

* **Rank certificates & $z$-scaling**: `Arxiv261120957.ValidForCliques`,
  `Arxiv261120957.ValidForAllCliques`, `Arxiv261120957.ValidUnscaledCut`,
  `Arxiv261120957.ValidScaledCut`, `Arxiv261120957.cliqueNum_induce_eq_indepNum_compl`,
  `Arxiv261120957.card_inter_le_cliqueNum_induce`, `Arxiv261120957.rank_certificate_iff`,
  `Arxiv261120957.rank_certificate_cut`, `Arxiv261120957.rank_certificate_scaled_cut`,
  `Arxiv261120957.validScaledCut_of_validForCliques`,
  `Arxiv261120957.validUnscaledCut_of_validScaledCut`,
  `Arxiv261120957.eq_zero_of_fixedSizeLPFeasible_z_eq_zero`.
* **Anticlique inequalities**: `Arxiv261120957.pairwise_validScaledCut`,
  `Arxiv261120957.pairwise_validUnscaledCut`, `Arxiv261120957.anticlique_validForAllCliques`,
  `Arxiv261120957.anticlique_validScaledCut`, `Arxiv261120957.anticlique_validUnscaledCut`,
  `Arxiv261120957.singleton_anticlique_lp`.
* **Lifted rank inequalities**: `Arxiv261120957.HasBoundedPredDeg`,
  `Arxiv261120957.colorable_induce_of_hasBoundedPredDeg`,
  `Arxiv261120957.cliqueNum_induce_le_of_hasBoundedPredDeg`,
  `Arxiv261120957.liftedRankCut_validForAllCliques`,
  `Arxiv261120957.liftedRankCut_validScaledCut`, `Arxiv261120957.rankLifting_validForAllCliques`,
  `Arxiv261120957.rankLifting_validUnscaledCut`, `Arxiv261120957.rankLifting_validScaledCut`.
* **Shortest-path & parity cuts**: `Arxiv261120957.isPath_of_length_eq_edist`,
  `Arxiv261120957.isChordless_of_length_eq_edist`,
  `Arxiv261120957.card_inter_support_le_two_of_isChordless`,
  `Arxiv261120957.spCut_validScaledCut`, `Arxiv261120957.evenSupport`,
  `Arxiv261120957.oddSupport`, `Arxiv261120957.isIndepSet_evenSupport`,
  `Arxiv261120957.isIndepSet_oddSupport`, `Arxiv261120957.evenSupport_validScaledCut`,
  `Arxiv261120957.oddSupport_validScaledCut`, `Arxiv261120957.pathGraph_five_sp_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.20957v1`), Section 3:

* `\label{eq:rank-certificate}`: `Arxiv261120957.cliqueNum_induce_eq_indepNum_compl`,
  `Arxiv261120957.card_inter_le_cliqueNum_induce`, `Arxiv261120957.rank_certificate_iff`,
  `Arxiv261120957.rank_certificate_cut`.
* `\label{prop:z-scaling}` and `\label{eq:z-scaled-cut}`:
  `Arxiv261120957.validScaledCut_of_validForCliques`,
  `Arxiv261120957.validUnscaledCut_of_validScaledCut`,
  `Arxiv261120957.rank_certificate_scaled_cut`,
  `Arxiv261120957.eq_zero_of_fixedSizeLPFeasible_z_eq_zero`.
* `\label{pi}`, `\label{ac}`, `\label{pi-scaled}`, `\label{ac-scaled}`:
  `Arxiv261120957.pairwise_validUnscaledCut`, `Arxiv261120957.pairwise_validScaledCut`,
  `Arxiv261120957.anticlique_validUnscaledCut`, `Arxiv261120957.anticlique_validScaledCut`,
  `Arxiv261120957.singleton_anticlique_lp`.
* `\label{sec:cvi}`, `\label{prop:rank-lifting}`, `\label{cvi}`, `\label{cvi-scaled}`:
  `Arxiv261120957.HasBoundedPredDeg`,
  `Arxiv261120957.colorable_induce_of_hasBoundedPredDeg`,
  `Arxiv261120957.cliqueNum_induce_le_of_hasBoundedPredDeg`,
  `Arxiv261120957.liftedRankCut_validForAllCliques`,
  `Arxiv261120957.liftedRankCut_validScaledCut`, `Arxiv261120957.rankLifting_validForAllCliques`,
  `Arxiv261120957.rankLifting_validUnscaledCut`, `Arxiv261120957.rankLifting_validScaledCut`,
  `Arxiv261120957.liftedRankCoeff_exact_ge_deg`.
* `\label{sec:sp}`, `\label{SPcut}`, `\label{SPcut-scaled}`, `\label{eq:path-parity-cuts}`,
  `\label{fig:SP}`: `Arxiv261120957.isPath_of_length_eq_edist`,
  `Arxiv261120957.isChordless_of_length_eq_edist`,
  `Arxiv261120957.card_inter_support_le_two_of_isChordless`,
  `Arxiv261120957.spCut_validUnscaledCut`, `Arxiv261120957.spCut_validScaledCut`,
  `Arxiv261120957.evenSupport`, `Arxiv261120957.oddSupport`,
  `Arxiv261120957.isIndepSet_evenSupport`, `Arxiv261120957.isIndepSet_oddSupport`,
  `Arxiv261120957.evenSupport_validScaledCut`, `Arxiv261120957.oddSupport_validScaledCut`,
  `Arxiv261120957.pathGraph_five_sp_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Arxiv261120957

/-! ### 1. Valid Cuts, Rank Certificates, and `z`-Scaling -/

section RankAndZScaling

/-- Validity of a linear inequality $\sum_{i \in C} c_i \le r$ on all $q$-cliques $C$ of $H$. -/
def ValidForCliques {U : Type*} (H : SimpleGraph U) (q : ℕ) (c : U → ℝ) (r : ℝ) : Prop :=
  ∀ C : Finset U, H.IsNClique q C → ∑ i ∈ C, c i ≤ r

/-- Definitional unfolding of `Arxiv261120957.ValidForCliques`. -/
theorem validForCliques_def {U : Type*} (H : SimpleGraph U) (q : ℕ) (c : U → ℝ) (r : ℝ) :
    ValidForCliques H q c r = (∀ C : Finset U, H.IsNClique q C → ∑ i ∈ C, c i ≤ r) := rfl

/-- Validity of a linear inequality $\sum_{i \in C} c_i \le r$ on every finite clique $C$ of
$H$ (of arbitrary cardinality). -/
def ValidForAllCliques {U : Type*} (H : SimpleGraph U) (c : U → ℝ) (r : ℝ) : Prop :=
  ∀ C : Finset U, H.IsClique (C : Set U) → ∑ i ∈ C, c i ≤ r

/-- Definitional unfolding of `Arxiv261120957.ValidForAllCliques`. -/
theorem validForAllCliques_def {U : Type*} (H : SimpleGraph U) (c : U → ℝ) (r : ℝ) :
    ValidForAllCliques H c r =
      (∀ C : Finset U, H.IsClique (C : Set U) → ∑ i ∈ C, c i ≤ r) :=
  rfl

/-- An inequality valid on all cliques of $H$ is valid on all $q$-cliques of $H$. -/
theorem ValidForAllCliques.validForCliques {U : Type*} {H : SimpleGraph U} {c : U → ℝ} {r : ℝ}
    (h : ValidForAllCliques H c r) (q : ℕ) : ValidForCliques H q c r :=
  fun C hC ↦ h C hC.isClique

/-- Validity of an unscaled cut $\sum_{i \in U} c_i y_i \le r$ for all mixed-binary feasible
solutions of the fixed-size formulation on $H$ at target size $q$. -/
def ValidUnscaledCut {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (q : ℕ) (c : U → ℝ) (r : ℝ) : Prop :=
  ∀ y z, FixedSizeIntFeasible H q y z → ∑ i : U, c i * y i ≤ r

/-- Definitional unfolding of `Arxiv261120957.ValidUnscaledCut`. -/
theorem validUnscaledCut_def {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (q : ℕ) (c : U → ℝ) (r : ℝ) :
    ValidUnscaledCut H q c r =
      (∀ y z, FixedSizeIntFeasible H q y z → ∑ i : U, c i * y i ≤ r) := rfl

/-- Validity of a $z$-scaled cut $\sum_{i \in U} c_i y_i \le r z$ (`\eqref{eq:z-scaled-cut}`) for
all mixed-binary feasible solutions of the fixed-size formulation on $H$ at target size $q$. -/
def ValidScaledCut {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (q : ℕ) (c : U → ℝ) (r : ℝ) : Prop :=
  ∀ y z, FixedSizeIntFeasible H q y z → ∑ i : U, c i * y i ≤ r * z

/-- Definitional unfolding of `Arxiv261120957.ValidScaledCut`. -/
theorem validScaledCut_def {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (q : ℕ) (c : U → ℝ) (r : ℝ) :
    ValidScaledCut H q c r =
      (∀ y z, FixedSizeIntFeasible H q y z → ∑ i : U, c i * y i ≤ r * z) := rfl

/-- Clique number of an induced subgraph $H[W]$ equals the independence number of the induced
subgraph $\overline{H}[W]$ of the complement. -/
theorem cliqueNum_induce_eq_indepNum_compl {U : Type*} (H : SimpleGraph U) (W : Set U) :
    (H.induce W).cliqueNum = (Hᶜ.induce W).indepNum := by
  have hind : Hᶜ.induce W = (H.induce W)ᶜ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp [SimpleGraph.compl_adj, Subtype.ext_iff]
  rw [hind, SimpleGraph.indepNum_compl]

/-- Any finite clique $C$ of $H$ meets a finite subset $W$ in at most $\omega(H[W])$ vertices. -/
theorem card_inter_le_cliqueNum_induce {U : Type*} [DecidableEq U] {H : SimpleGraph U}
    {C W : Finset U} (hC : H.IsClique (C : Set U)) :
    (C ∩ W).card ≤ (H.induce (W : Set U)).cliqueNum := by
  let S : Finset (W : Set U) := W.attach.filter fun x ↦ (x : U) ∈ C
  have hS_clique : (H.induce (W : Set U)).IsClique (S : Set (W : Set U)) := by
    rw [SimpleGraph.isClique_induce_iff]
    refine hC.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  have hS_card : S.card = (C ∩ W).card := by
    let f : { x // x ∈ (W : Set U) } ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map f]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_inter, f, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨(Finset.mem_filter.mp hyS).2, y.2⟩
    · rintro ⟨hxC, hxW⟩
      exact ⟨⟨x, hxW⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxC⟩, rfl⟩
  have hfin : Finite (W : Set U) := Set.Finite.to_subtype W.finite_toSet
  exact hS_card ▸ hS_clique.card_le_cliqueNum

/-- Rank certificate equivalence: $r \ge \omega(H[W])$ holds if and only if every finite clique
$C$ of $H$ satisfies $|C \cap W| \le r$. -/
theorem rank_certificate_iff {U : Type*} [DecidableEq U] (H : SimpleGraph U) (W : Finset U)
    (r : ℝ) :
    ((H.induce (W : Set U)).cliqueNum : ℝ) ≤ r ↔
      ∀ C : Finset U, H.IsClique (C : Set U) → ((C ∩ W).card : ℝ) ≤ r := by
  constructor
  · intro hr C hC
    have hle : ((C ∩ W).card : ℝ) ≤ ((H.induce (W : Set U)).cliqueNum : ℝ) := by
      exact_mod_cast card_inter_le_cliqueNum_induce (H := H) (W := W) hC
    exact hle.trans hr
  · intro h
    obtain ⟨S, hS⟩ := (H.induce (W : Set U)).exists_isNClique_cliqueNum
    let C : Finset U := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hC_clique : H.IsClique (C : Set U) := by
      have h1 := hS.isClique
      rw [SimpleGraph.isClique_induce_iff] at h1
      simpa [C, Set.image_eq_range] using h1
    have hCW : C ∩ W = C := by
      rw [Finset.inter_eq_left]
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hcard : C.card = (H.induce (W : Set U)).cliqueNum := by
      simpa [C] using hS.card_eq
    have hle := h C hC_clique
    rwa [hCW, hcard] at hle

/-- Scaling a valid inequality by $z$ (`\label{prop:z-scaling}`): if
$\sum_{i \in C} c_i \le r$ for every $q$-clique $C$ of $H$ ($q \ge 1$), then
$\sum_{i \in U} c_i y_i \le r z$ (`\eqref{eq:z-scaled-cut}`) is valid for every mixed-binary
feasible solution of the fixed-size formulation (including $r = 0$ and empty $U$). -/
theorem validScaledCut_of_validForCliques {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {c : U → ℝ} {r : ℝ}
    (hc : ValidForCliques H q c r) : ValidScaledCut H q c r := by
  classical
  intro y z hfeas
  rcases (fixedSizeIntFeasible_iff hq).mp hfeas with ⟨rfl, rfl⟩ | ⟨C, hC, rfl, rfl⟩
  · simp
  · have hsum : ∑ i : U, c i * (if i ∈ C then (1 : ℝ) else 0) = ∑ i ∈ C, c i := by
      have hite :
          ∀ i : U, c i * (if i ∈ C then (1 : ℝ) else 0) = if i ∈ C then c i else 0 :=
        fun i ↦ by split_ifs <;> ring
      simp [hite]
    rw [hsum, mul_one]
    exact hc C hC

/-- Dominance of the $z$-scaled cut over the unscaled cut when $r \ge 0$ and $z \le 1$:
any valid $z$-scaled cut is also a valid unscaled cut. -/
theorem validUnscaledCut_of_validScaledCut {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} {c : U → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hscaled : ValidScaledCut H q c r) : ValidUnscaledCut H q c r := by
  intro y z hfeas
  have hz1 : z ≤ 1 := (fixedSizeIntFeasible_def H q y z ▸ hfeas).2.2.2.2
  exact (hscaled y z hfeas).trans (by nlinarith)

/-- Combined statement of Proposition `prop:z-scaling`: when $r \ge 0$ and $c$ satisfies
$\sum_{i \in C} c_i \le r$ on all $q$-cliques ($q \ge 1$), both the $z$-scaled cut and the
unscaled cut are valid. -/
theorem zScaling_validCuts {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {c : U → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ValidForCliques H q c r) : ValidScaledCut H q c r ∧ ValidUnscaledCut H q c r :=
  ⟨validScaledCut_of_validForCliques hq hc,
    validUnscaledCut_of_validScaledCut hr (validScaledCut_of_validForCliques hq hc)⟩

/-- Dominance throughout the LP relaxation domain (`main.tex:308`): for $r \ge 0$ and any LP
feasible $(y, z)$ (which satisfies $0 \le z \le 1$), $\sum c_i y_i \le r z$ implies
$\sum c_i y_i \le r$. -/
theorem scaled_cut_dominates_unscaled_lp {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} {c : U → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeLPFeasible H q y z)
    (hcut : ∑ i : U, c i * y i ≤ r * z) : ∑ i : U, c i * y i ≤ r := by
  have hz1 : z ≤ 1 := (fixedSizeLPFeasible_def H q y z ▸ hfeas).2.2.2.2
  nlinarith

/-- Rank certificate cut (`\eqref{eq:rank-certificate}`): if $r \ge \omega(H[W])$, then
$y(W) \le r$ holds for every mixed-binary feasible solution ($q \ge 1$). -/
theorem rank_certificate_cut {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {W : Finset U} {r : ℝ}
    (hr : ((H.induce (W : Set U)).cliqueNum : ℝ) ≤ r) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ W, y i ≤ r := by
  classical
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg _) hr
  have hvalid : ValidForCliques H q (fun i ↦ if i ∈ W then 1 else 0) r := by
    intro C hC
    have hsum : ∑ i ∈ C, (if i ∈ W then (1 : ℝ) else 0) = ((C ∩ W).card : ℝ) := by
      simp [Finset.inter_comm]
    rw [hsum]
    exact (rank_certificate_iff H W r).mp hr C hC.isClique
  have hunscaled := validUnscaledCut_of_validScaledCut hr0
    (validScaledCut_of_validForCliques hq hvalid) y z hfeas
  have hsumW : ∑ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = ∑ i ∈ W, y i := by
    have hite : ∀ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = if i ∈ W then y i else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp [hite]
  rwa [hsumW] at hunscaled

/-- Scaled rank certificate cut: if $r \ge \omega(H[W])$, then $y(W) \le r z$ holds for every
mixed-binary feasible solution ($q \ge 1$). -/
theorem rank_certificate_scaled_cut {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {W : Finset U} {r : ℝ}
    (hr : ((H.induce (W : Set U)).cliqueNum : ℝ) ≤ r) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ W, y i ≤ r * z := by
  classical
  have hvalid : ValidForCliques H q (fun i ↦ if i ∈ W then 1 else 0) r := by
    intro C hC
    have hsum : ∑ i ∈ C, (if i ∈ W then (1 : ℝ) else 0) = ((C ∩ W).card : ℝ) := by
      simp [Finset.inter_comm]
    rw [hsum]
    exact (rank_certificate_iff H W r).mp hr C hC.isClique
  have hscaled := validScaledCut_of_validForCliques hq hvalid y z hfeas
  have hsumW : ∑ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = ∑ i ∈ W, y i := by
    have hite : ∀ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = if i ∈ W then y i else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp [hite]
  rwa [hsumW] at hscaled

/-- Separation property at $z = 0$: for any LP feasible solution $(y, z)$ with $z = 0$ and
$q \ge 1$, every vertex variable satisfies $y = 0$, so no cut $\sum c_i y_i \le r z$ with
$r \ge 0$ is violated. -/
theorem eq_zero_of_fixedSizeLPFeasible_z_eq_zero {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeLPFeasible H q y z) (hz : z = 0) : y = 0 := by
  ext i
  have hb := fixedSizeLPFeasible_zero_le_and_le_z hfeas hq i
  subst hz
  rw [Pi.zero_apply]
  linarith

end RankAndZScaling

/-! ### 2. Anticlique Inequalities -/

section Anticlique

/-- Any clique $C$ of $H$ meets an independent set $S$ in at most one vertex, so the
characteristic vector of $S$ satisfies $\sum_{i \in C} \mathbf{1}_S(i) \le 1$. -/
theorem anticlique_validForAllCliques {U : Type*} [DecidableEq U] (H : SimpleGraph U)
    {S : Finset U} (hS : H.IsIndepSet (S : Set U)) :
    ValidForAllCliques H (fun i ↦ if i ∈ S then 1 else 0) 1 := by
  intro C hC
  have hcard : (C ∩ S).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro u v hu hv
    rw [Finset.mem_inter] at hu hv
    by_contra hne
    exact hS (Finset.mem_coe.mpr hu.2) (Finset.mem_coe.mpr hv.2) hne
      (hC (Finset.mem_coe.mpr hu.1) (Finset.mem_coe.mpr hv.1) hne)
  have hsum : ∑ i ∈ C, (if i ∈ S then (1 : ℝ) else 0) = ((C ∩ S).card : ℝ) := by
    simp [Finset.inter_comm]
  rw [hsum]
  exact_mod_cast hcard

/-- Scaled anticlique inequality (`\eqref{ac-scaled}`): for any independent set $S$ of $H$ and
$q \ge 1$, $\sum_{i \in S} y_i \le z$ holds for every mixed-binary feasible solution. -/
theorem anticlique_validScaledCut {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {S : Finset U} (hS : H.IsIndepSet (S : Set U))
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ S, y i ≤ z := by
  classical
  have hvalid := (anticlique_validForAllCliques H hS).validForCliques q
  have hscaled := validScaledCut_of_validForCliques hq hvalid y z hfeas
  have hsum : ∑ i : U, (if i ∈ S then (1 : ℝ) else 0) * y i = ∑ i ∈ S, y i := by
    have hite : ∀ i : U, (if i ∈ S then (1 : ℝ) else 0) * y i = if i ∈ S then y i else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp [hite]
  simpa [hsum] using hscaled

/-- Unscaled anticlique inequality (`\eqref{ac}`): for any independent set $S$ of $H$ and
$q \ge 1$, $\sum_{i \in S} y_i \le 1$ holds for every mixed-binary feasible solution. -/
theorem anticlique_validUnscaledCut {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {S : Finset U} (hS : H.IsIndepSet (S : Set U))
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ S, y i ≤ 1 := by
  have hz1 : z ≤ 1 := (fixedSizeIntFeasible_def H q y z ▸ hfeas).2.2.2.2
  exact (anticlique_validScaledCut hq hS hfeas).trans hz1

/-- Scaled pairwise non-adjacency inequality (`\eqref{pi-scaled}`): for distinct nonadjacent
vertices $i \ne j$ in $H$ and $q \ge 1$, $y_i + y_j \le z$ holds for every mixed-binary
feasible solution. -/
theorem pairwise_validScaledCut {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {i j : U} (hne : i ≠ j) (hnadj : ¬ H.Adj i j)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) : y i + y j ≤ z := by
  classical
  have hS : H.IsIndepSet (({i, j} : Finset U) : Set U) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact False.elim (hab rfl)
  simpa [Finset.sum_pair hne] using anticlique_validScaledCut hq hS hfeas

/-- Unscaled pairwise non-adjacency inequality (`\eqref{pi}`): for distinct nonadjacent
vertices $i \ne j$ in $H$ and $q \ge 1$, $y_i + y_j \le 1$ holds for every mixed-binary
feasible solution. -/
theorem pairwise_validUnscaledCut {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {i j : U} (hne : i ≠ j) (hnadj : ¬ H.Adj i j)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) : y i + y j ≤ 1 := by
  have hz1 : z ≤ 1 := (fixedSizeIntFeasible_def H q y z ▸ hfeas).2.2.2.2
  exact (pairwise_validScaledCut hq hne hnadj hfeas).trans hz1

/-- Singleton anticlique inequality (`\eqref{ac-scaled}` for $|S| = 1$) already holds for every
LP feasible solution ($q \ge 1$) by `\eqref{eq:y-bounded-by-z}`. -/
theorem singleton_anticlique_lp {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) (i : U) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeLPFeasible H q y z) : ∑ j ∈ ({i} : Finset U), y j ≤ z := by
  simpa using (fixedSizeLPFeasible_zero_le_and_le_z hfeas hq i).2

end Anticlique

/-! ### 3. Bounded-Degree Insertion Sets and Lifted Rank Inequalities -/

section LiftedRank

/-- Insertion-order bounded predecessor degree: in a vertex list $L$, every vertex $L[k]$ has at
most $a$ neighbors in $H$ among its predecessors $L[0], \ldots, L[k - 1]$. -/
def HasBoundedPredDeg {U : Type*} (H : SimpleGraph U) (a : ℕ) (L : List U) : Prop := by
  classical
  exact ∀ (k : ℕ) (hk : k < L.length),
    ((L.take k).toFinset.filter fun v ↦ H.Adj (L[k]'hk) v).card ≤ a

/-- Definitional unfolding of `Arxiv261120957.HasBoundedPredDeg`. -/
theorem hasBoundedPredDeg_def {U : Type*} (H : SimpleGraph U) (a : ℕ) (L : List U) :
    HasBoundedPredDeg H a L =
      (by
        classical
        exact ∀ (k : ℕ) (hk : k < L.length),
          ((L.take k).toFinset.filter fun v ↦ H.Adj (L[k]'hk) v).card ≤ a) :=
  rfl

private lemma hasBoundedPredDeg_append_singleton {U : Type*} {H : SimpleGraph U} {a : ℕ}
    {L : List U} {u : U} (h : HasBoundedPredDeg H a (L ++ [u])) :
    HasBoundedPredDeg H a L ∧
      (by classical exact (L.toFinset.filter fun v ↦ H.Adj u v).card ≤ a) := by
  classical
  rw [hasBoundedPredDeg_def] at h ⊢
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hlen : k < (L ++ [u]).length := Nat.lt_trans hk (by simp)
    have htake : (L ++ [u]).take k = L.take k := List.take_append_of_le_length hk.le
    have hget : (L ++ [u])[k]'hlen = L[k]'hk := List.getElem_append_left hk
    simpa [htake, hget] using h k hlen
  · have hlen : L.length < (L ++ [u]).length := by simp
    have htake : (L ++ [u]).take L.length = L := by simp
    have hget : (L ++ [u])[L.length]'hlen = u := by simp
    simpa [htake, hget] using h L.length hlen

/-- Greedy $(a + 1)$-colorability of a bounded-predecessor-degree insertion list: if $L$ has no
duplicates and every vertex has at most $a$ neighbors among its predecessors, then $H[L]$ is
$(a + 1)$-colorable. -/
theorem colorable_induce_of_hasBoundedPredDeg {U : Type*} {H : SimpleGraph U} {a : ℕ} :
    ∀ L : List U, L.Nodup → HasBoundedPredDeg H a L →
      (H.induce (by classical exact (L.toFinset : Set U))).Colorable (a + 1) := by
  classical
  intro L
  refine List.reverseRecOn L (fun _ _ ↦ ?_) (fun L u ih hnodup hdeg ↦ ?_)
  · refine ⟨SimpleGraph.Coloring.mk (fun v ↦ False.elim (by simpa using v.2))
      fun {v} _ ↦ False.elim (by simpa using v.2)⟩
  · have hnodup' : L.Nodup ∧ u ∉ L := by
      rw [List.nodup_append] at hnodup
      refine ⟨hnodup.1, fun hu ↦ hnodup.2.2 u hu u (List.mem_singleton.mpr rfl) rfl⟩
    obtain ⟨hdegL, hdegu⟩ := hasBoundedPredDeg_append_singleton hdeg
    obtain ⟨col⟩ := ih hnodup'.1 hdegL
    let used : Finset (Fin (a + 1)) :=
      (L.toFinset.attach.filter fun v ↦ H.Adj u v.1).image
        fun v ↦ col ⟨v.1, Finset.mem_coe.mpr v.2⟩
    have hcard_lt : used.card < Fintype.card (Fin (a + 1)) := by
      have hcard_image : used.card ≤ (L.toFinset.attach.filter fun v ↦ H.Adj u v.1).card :=
        Finset.card_image_le
      have hcard_filter :
          (L.toFinset.attach.filter fun v ↦ H.Adj u v.1).card =
            (L.toFinset.filter fun v ↦ H.Adj u v).card := by
        let f : { x // x ∈ L.toFinset } ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
        rw [← Finset.card_map f]
        congr 1
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, f,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ ⟨y.2, hy⟩,
          fun ⟨hx, hadj⟩ ↦ ⟨⟨x, hx⟩, hadj, rfl⟩⟩
      have hlt : (L.toFinset.filter fun v ↦ H.Adj u v).card < a + 1 :=
        Nat.lt_succ_of_le hdegu
      rw [Fintype.card_fin]
      exact (hcard_image.trans_eq hcard_filter).trans_lt hlt
    have hne_univ : used ≠ Finset.univ := fun h ↦ by
      rw [h, Finset.card_univ] at hcard_lt
      exact lt_irrefl _ hcard_lt
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (a + 1), c₀ ∉ used := by
      by_contra! hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    let col' : ((L ++ [u]).toFinset : Set U) → Fin (a + 1) := fun v ↦
      if hv : (v : U) ∈ L then col ⟨v.1, by simpa using hv⟩ else c₀
    refine ⟨SimpleGraph.Coloring.mk col' fun {v w} hadj ↦ ?_⟩
    have hv_mem : v.1 ∈ L ∨ v.1 = u := by
      simpa [or_comm] using v.2
    have hw_mem : w.1 ∈ L ∨ w.1 = u := by
      simpa [or_comm] using w.2
    rcases hv_mem with hvL | hvu <;> rcases hw_mem with hwL | hwu
    · simp only [col', hvL, hwL, ↓reduceDIte]
      exact col.valid hadj
    · have hwnL : w.1 ∉ L := fun h ↦ hnodup'.2 (hwu ▸ h)
      simp only [col', hvL, hwnL, ↓reduceDIte]
      intro heq
      apply hc₀
      rw [← heq]
      refine Finset.mem_image.mpr ⟨⟨v.1, List.mem_toFinset.mpr hvL⟩, ?_, rfl⟩
      have hadj' : H.Adj u v.1 := by
        change H.Adj v.1 w.1 at hadj
        rw [hwu] at hadj
        exact hadj.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj'⟩
    · have hvnL : v.1 ∉ L := fun h ↦ hnodup'.2 (hvu ▸ h)
      simp only [col', hwL, hvnL, ↓reduceDIte]
      intro heq
      apply hc₀
      rw [heq]
      refine Finset.mem_image.mpr ⟨⟨w.1, List.mem_toFinset.mpr hwL⟩, ?_, rfl⟩
      have hadj' : H.Adj u w.1 := by
        change H.Adj v.1 w.1 at hadj
        rw [hvu] at hadj
        exact hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj'⟩
    · exact absurd (hvu.trans hwu.symm) (H.ne_of_adj hadj)

/-- Clique-number bound for bounded-predecessor-degree insertion lists (`main.tex:364`):
$\omega(H[L]) \le a + 1$. -/
theorem cliqueNum_induce_le_of_hasBoundedPredDeg {U : Type*} {H : SimpleGraph U} {a : ℕ}
    {L : List U} (hnodup : L.Nodup) (hdeg : HasBoundedPredDeg H a L) :
    (H.induce (by classical exact (L.toFinset : Set U))).cliqueNum ≤ a + 1 := by
  classical
  obtain ⟨S, hS⟩ := (H.induce (L.toFinset : Set U)).exists_isNClique_cliqueNum
  have hcol := colorable_induce_of_hasBoundedPredDeg L hnodup hdeg
  exact hS.card_eq ▸ hS.isClique.card_le_of_colorable hcol

/-- Coloring-sum implication (`main.tex:365`): an $m$-coloring of $H[S]$ partitions $S$ into $m$
independent color classes whose anticlique cuts sum to $y(S) \le m z$ (and $y(S) \le m$). -/
theorem sum_le_of_colorable_induce {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q m : ℕ} (hq : 1 ≤ q) {S : Finset U}
    (col : (H.induce (S : Set U)).Coloring (Fin m)) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ i ∈ S, y i ≤ (m : ℝ) * z := by
  classical
  let colorClass : Fin m → Finset U := fun c ↦
    (S.attach.filter fun v ↦ col v = c).map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint colorClass := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨v₂, hv₂, heq⟩
    have hv_eq : v₁ = v₂ := Subtype.ext (by simpa using heq.symm)
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    exact hne (h1.symm.trans (hv_eq ▸ h2))
  have hunion : (Finset.univ : Finset (Fin m)).biUnion colorClass = S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colorClass, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, y, hy, rfl⟩
      exact y.2
    · intro hxS
      exact ⟨col ⟨x, hxS⟩, ⟨x, hxS⟩, ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hsum_part : ∑ i ∈ S, y i = ∑ c : Fin m, ∑ i ∈ colorClass c, y i := by
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hindep : ∀ c : Fin m, H.IsIndepSet (colorClass c : Set U) := by
    intro c u hu v hv hne hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨v', hv', rfl⟩
    have hcol_ne : col u' ≠ col v' := col.valid hadj
    have hu_eq : col u' = c := (Finset.mem_filter.mp hu').2
    have hv_eq : col v' = c := (Finset.mem_filter.mp hv').2
    exact hcol_ne (hu_eq.trans hv_eq.symm)
  calc
    ∑ i ∈ S, y i = ∑ c : Fin m, ∑ i ∈ colorClass c, y i := hsum_part
    _ ≤ ∑ _c : Fin m, z :=
      Finset.sum_le_sum fun c _ ↦ anticlique_validScaledCut hq (hindep c) hfeas
    _ = (m : ℝ) * z := by simp

/-- Clique number of an induced subgraph on a finite subset $T$ is at most $|T|$. -/
theorem cliqueNum_induce_le_card {U : Type*} (H : SimpleGraph U) (T : Finset U) :
    (H.induce (T : Set U)).cliqueNum ≤ T.card := by
  obtain ⟨S, hS⟩ := (H.induce (T : Set U)).exists_isNClique_cliqueNum
  let f : { x // x ∈ (T : Set U) } ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : S.map f ⊆ T := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  calc
    (H.induce (T : Set U)).cliqueNum = S.card := hS.card_eq.symm
    _ = (S.map f).card := (Finset.card_map f).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- General lifted rank inequality (`\label{prop:rank-lifting}`, `main.tex:406`): for
$S \subseteq U$ with $\omega(H[S]) \le a + 1$, an independent subset $L \subseteq S$, and
certified bounds $u_i \le a$ with $\omega(H[N_H(i) \cap S]) \le u_i$ for $i \in L$, the lifted
inequality $\sum_{i \in S} c_i y_i \le a + 1$ (`\eqref{cvi}`) is valid for every clique of $H$. -/
theorem liftedRankCut_validForAllCliques {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {a : ℕ} {S L : Finset U}
    (hS : (H.induce (S : Set U)).cliqueNum ≤ a + 1) (hLS : L ⊆ S)
    (hL_indep : H.IsIndepSet (L : Set U)) {u : U → ℕ}
    (hu : ∀ i ∈ L, u i ≤ a ∧
      (H.induce ((H.neighborFinset i ∩ S : Finset U) : Set U)).cliqueNum ≤ u i) :
    ValidForAllCliques H
      (fun i ↦ if i ∈ L then ((a + 1 - u i : ℕ) : ℝ) else if i ∈ S then 1 else 0)
      ((a + 1 : ℕ) : ℝ) := by
  intro C hC
  let c : U → ℝ :=
    fun i ↦ if i ∈ L then ((a + 1 - u i : ℕ) : ℝ) else if i ∈ S then 1 else 0
  have hsum_CS : ∑ i ∈ C, c i = ∑ i ∈ C ∩ S, c i := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun i ↦ i ∈ S)]
    have h1 : ∑ i ∈ C.filter (fun i ↦ i ∈ S), c i = ∑ i ∈ C ∩ S, c i := by
      rw [Finset.filter_mem_eq_inter]
    have h2 : ∑ i ∈ C.filter (fun i ↦ i ∉ S), c i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiS : i ∉ S := (Finset.mem_filter.mp hi).2
      have hiL : i ∉ L := fun hL ↦ hiS (hLS hL)
      simp [c, hiL, hiS]
    linarith
  rw [hsum_CS]
  have hCL_card : (C ∩ L).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_inter] at hx hy
    by_contra hne
    exact hL_indep (Finset.mem_coe.mpr hx.2) (Finset.mem_coe.mpr hy.2) hne
      (hC (Finset.mem_coe.mpr hx.1) (Finset.mem_coe.mpr hy.1) hne)
  by_cases hCL : (C ∩ L).Nonempty
  · obtain ⟨i₀, hi₀⟩ :=
      Finset.card_eq_one.mp (le_antisymm hCL_card (Finset.card_pos.mpr hCL))
    have hi₀_mem : i₀ ∈ C ∩ L := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    rw [Finset.mem_inter] at hi₀_mem
    have hi₀C : i₀ ∈ C := hi₀_mem.1
    have hi₀L : i₀ ∈ L := hi₀_mem.2
    have hi₀S : i₀ ∈ S := hLS hi₀L
    have hi₀CS : i₀ ∈ C ∩ S := Finset.mem_inter.mpr ⟨hi₀C, hi₀S⟩
    have hsplit : ∑ i ∈ C ∩ S, c i = c i₀ + ∑ i ∈ (C ∩ S).erase i₀, c i :=
      (Finset.add_sum_erase (C ∩ S) c hi₀CS).symm
    have hrest_one : ∑ i ∈ (C ∩ S).erase i₀, c i = (((C ∩ S).erase i₀).card : ℝ) := by
      have hterm : ∀ i ∈ (C ∩ S).erase i₀, c i = 1 := fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_inter] at hi
        have hiL : i ∉ L := fun hL ↦ by
          have hin : i ∈ C ∩ L := Finset.mem_inter.mpr ⟨hi.2.1, hL⟩
          rw [hi₀, Finset.mem_singleton] at hin
          exact hi.1 hin
        simp [c, hiL, hi.2.2]
      calc
        ∑ i ∈ (C ∩ S).erase i₀, c i = ∑ _i ∈ (C ∩ S).erase i₀, (1 : ℝ) :=
          Finset.sum_congr rfl hterm
        _ = (((C ∩ S).erase i₀).card : ℝ) := by simp
    have hsub : (C ∩ S).erase i₀ ⊆ C ∩ (H.neighborFinset i₀ ∩ S) := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_inter] at hi
      rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨hi.2.1,
        hC (Finset.mem_coe.mpr hi₀C) (Finset.mem_coe.mpr hi.2.1) hi.1.symm, hi.2.2⟩
    have hcard_rest : ((C ∩ S).erase i₀).card ≤ u i₀ := by
      calc
        ((C ∩ S).erase i₀).card ≤ (C ∩ (H.neighborFinset i₀ ∩ S)).card :=
          Finset.card_le_card hsub
        _ ≤ (H.induce ((H.neighborFinset i₀ ∩ S : Finset U) : Set U)).cliqueNum :=
          card_inter_le_cliqueNum_induce hC
        _ ≤ u i₀ := (hu i₀ hi₀L).2
    have hci₀ : c i₀ = ((a + 1 : ℕ) : ℝ) - (u i₀ : ℝ) := by
      have hu_le : u i₀ ≤ a + 1 := (hu i₀ hi₀L).1.trans (Nat.le_succ a)
      simp only [c, hi₀L, ↓reduceIte]
      rw [Nat.cast_sub hu_le]
    rw [hsplit, hrest_one, hci₀]
    have hcard_cast : (((C ∩ S).erase i₀).card : ℝ) ≤ (u i₀ : ℝ) :=
      Nat.cast_le.mpr hcard_rest
    linarith
  · have hCL_empty : C ∩ L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCL
    have hterm : ∀ i ∈ C ∩ S, c i = 1 := fun i hi ↦ by
      rw [Finset.mem_inter] at hi
      have hiL : i ∉ L := fun hL ↦ by
        have hin : i ∈ C ∩ L := Finset.mem_inter.mpr ⟨hi.1, hL⟩
        rw [hCL_empty] at hin
        exact Finset.notMem_empty i hin
      simp [c, hiL, hi.2]
    have hsum1 : ∑ i ∈ C ∩ S, c i = ((C ∩ S).card : ℝ) := by
      calc
        ∑ i ∈ C ∩ S, c i = ∑ _i ∈ C ∩ S, (1 : ℝ) := Finset.sum_congr rfl hterm
        _ = ((C ∩ S).card : ℝ) := by simp
    have hcard : ((C ∩ S).card : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
      have h1 : (C ∩ S).card ≤ (H.induce (S : Set U)).cliqueNum :=
        card_inter_le_cliqueNum_induce hC
      exact_mod_cast h1.trans hS
    rwa [hsum1]

/-- Scaled general lifted rank inequality (`\eqref{cvi-scaled}`, `main.tex:406`) for
mixed-binary feasible solutions ($q \ge 1$). -/
theorem liftedRankCut_validScaledCut {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q a : ℕ} (hq : 1 ≤ q) {S L : Finset U}
    (hS : (H.induce (S : Set U)).cliqueNum ≤ a + 1) (hLS : L ⊆ S)
    (hL_indep : H.IsIndepSet (L : Set U)) {u : U → ℕ}
    (hu : ∀ i ∈ L, u i ≤ a ∧
      (H.induce ((H.neighborFinset i ∩ S : Finset U) : Set U)).cliqueNum ≤ u i)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ i ∈ S, (if i ∈ L then ((a + 1 - u i : ℕ) : ℝ) else 1) * y i ≤
      ((a + 1 : ℕ) : ℝ) * z := by
  let c : U → ℝ :=
    fun i ↦ if i ∈ L then ((a + 1 - u i : ℕ) : ℝ) else if i ∈ S then 1 else 0
  have hvalid := (liftedRankCut_validForAllCliques H hS hLS hL_indep hu).validForCliques q
  have hscaled := validScaledCut_of_validForCliques hq hvalid y z hfeas
  have hsum :
      ∑ i : U, c i * y i =
        ∑ i ∈ S, (if i ∈ L then ((a + 1 - u i : ℕ) : ℝ) else 1) * y i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ S)]
    have h1 :
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ S), c i * y i =
          ∑ i ∈ S, (if i ∈ L then ((a + 1 - u i : ℕ) : ℝ) else 1) * y i := by
      have hfin : Finset.univ.filter (fun i ↦ i ∈ S) = S := by ext i; simp
      rw [hfin]
      refine Finset.sum_congr rfl fun i hiS ↦ ?_
      by_cases hiL : i ∈ L <;> simp [c, hiL, hiS]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), c i * y i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiS : i ∉ S := (Finset.mem_filter.mp hi).2
      have hiL : i ∉ L := fun hL ↦ hiS (hLS hL)
      simp [c, hiL, hiS]
    linarith
  rwa [← hsum]

/-- Degree-based lifted rank inequality (`\label{prop:rank-lifting}`, `\eqref{cvi}`):
with $b_i = |N_H(i) \cap S|$ and an independent set $L \subseteq \{i \in S : b_i < a\}$,
$\sum_{i \in S} c_i y_i \le a + 1$ is valid for every clique of $H$. -/
theorem rankLifting_validForAllCliques {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {a : ℕ} {S L : Finset U}
    (hS : (H.induce (S : Set U)).cliqueNum ≤ a + 1)
    (hL_sub : L ⊆ S.filter fun i ↦ (H.neighborFinset i ∩ S).card < a)
    (hL_indep : H.IsIndepSet (L : Set U)) :
    ValidForAllCliques H
      (fun i ↦ if i ∈ L then ((a + 1 - (H.neighborFinset i ∩ S).card : ℕ) : ℝ)
        else if i ∈ S then 1 else 0)
      ((a + 1 : ℕ) : ℝ) := by
  have hLS : L ⊆ S := fun i hi ↦ (Finset.mem_filter.mp (hL_sub hi)).1
  refine liftedRankCut_validForAllCliques H hS hLS hL_indep
    (u := fun i ↦ (H.neighborFinset i ∩ S).card) fun i hi ↦ ?_
  refine ⟨(Finset.mem_filter.mp (hL_sub hi)).2.le, ?_⟩
  exact cliqueNum_induce_le_card H (H.neighborFinset i ∩ S)

/-- Scaled degree-based lifted rank inequality (`\label{prop:rank-lifting}`, `\eqref{cvi-scaled}`):
valid for all mixed-binary feasible solutions of the fixed-size formulation ($q \ge 1$). -/
theorem rankLifting_validScaledCut {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q a : ℕ} (hq : 1 ≤ q) {S L : Finset U}
    (hS : (H.induce (S : Set U)).cliqueNum ≤ a + 1)
    (hL_sub : L ⊆ S.filter fun i ↦ (H.neighborFinset i ∩ S).card < a)
    (hL_indep : H.IsIndepSet (L : Set U)) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ i ∈ S,
        (if i ∈ L then ((a + 1 - (H.neighborFinset i ∩ S).card : ℕ) : ℝ) else 1) * y i ≤
      ((a + 1 : ℕ) : ℝ) * z := by
  have hLS : L ⊆ S := fun i hi ↦ (Finset.mem_filter.mp (hL_sub hi)).1
  refine liftedRankCut_validScaledCut hq hS hLS hL_indep
    (u := fun i ↦ (H.neighborFinset i ∩ S).card) (fun i hi ↦ ?_) hfeas
  exact ⟨(Finset.mem_filter.mp (hL_sub hi)).2.le, cliqueNum_induce_le_card H _⟩

/-- Unscaled degree-based lifted rank inequality (`\label{prop:rank-lifting}`, `\eqref{cvi}`):
valid for all mixed-binary feasible solutions of the fixed-size formulation ($q \ge 1$). -/
theorem rankLifting_validUnscaledCut {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q a : ℕ} (hq : 1 ≤ q) {S L : Finset U}
    (hS : (H.induce (S : Set U)).cliqueNum ≤ a + 1)
    (hL_sub : L ⊆ S.filter fun i ↦ (H.neighborFinset i ∩ S).card < a)
    (hL_indep : H.IsIndepSet (L : Set U)) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ i ∈ S,
        (if i ∈ L then ((a + 1 - (H.neighborFinset i ∩ S).card : ℕ) : ℝ) else 1) * y i ≤
      ((a + 1 : ℕ) : ℝ) := by
  have hz1 : z ≤ 1 := (fixedSizeIntFeasible_def H q y z ▸ hfeas).2.2.2.2
  have hscaled := rankLifting_validScaledCut hq hS hL_sub hL_indep hfeas
  have hnonneg : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact hscaled.trans (by nlinarith)

/-- Coefficient dominance remark (`main.tex:407`): the exact local clique-number coefficient
$a + 1 - \omega(H[N_H(i) \cap S])$ is always at least the degree-based coefficient
$a + 1 - |N_H(i) \cap S|$. -/
theorem liftedRankCoeff_exact_ge_deg {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (a : ℕ) (S : Finset U) (i : U) :
    ((a + 1 - (H.neighborFinset i ∩ S).card : ℕ) : ℝ) ≤
      ((a + 1 - (H.induce ((H.neighborFinset i ∩ S : Finset U) : Set U)).cliqueNum : ℕ) :
        ℝ) := by
  exact_mod_cast
    Nat.sub_le_sub_left (cliqueNum_induce_le_card H (H.neighborFinset i ∩ S)) (a + 1)

end LiftedRank

/-! ### 4. Shortest-Path and Parity Cuts -/

section ShortestPathCuts

/-- Every shortest walk $p : G.\mathrm{Walk}\ u\ v$ with
$\mathrm{length}(p) = G.\mathrm{edist}\ u\ v$ is a simple path. -/
theorem isPath_of_length_eq_edist {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : (p.length : ℕ∞) = G.edist u v) : p.IsPath := by
  have hdist : p.length = G.dist u v := by
    rw [SimpleGraph.dist, ← hp, ENat.toNat_natCast]
  exact SimpleGraph.Walk.isPath_of_length_eq_dist p hdist

private lemma getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hpath : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hi' : i < p.support.length := by rw [p.length_support]; omega
  have hj' : j < p.support.length := by rw [p.length_support]; omega
  have hget : p.support[i] = p.support[j] := by
    rw [← p.getVert_eq_support_getElem hi, ← p.getVert_eq_support_getElem hj, heq]
  exact (List.Nodup.getElem_inj_iff hpath.support_nodup).mp hget

private lemma isChordless_of_length_eq_edist_ordered {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (hadj : G.Adj x y)
    (hidx : (by classical exact p.support.idxOf x) ≤ (by classical exact p.support.idxOf y)) :
    s(x, y) ∈ p.edges := by
  classical
  let ix := p.support.idxOf x
  let iy := p.support.idxOf y
  have hix_lt : ix < p.support.length := List.idxOf_lt_length_of_mem hx
  have hiy_lt : iy < p.support.length := List.idxOf_lt_length_of_mem hy
  have hix_le : ix ≤ p.length := by rw [p.length_support] at hix_lt; omega
  have hiy_le : iy ≤ p.length := by rw [p.length_support] at hiy_lt; omega
  have hne : ix ≠ iy := fun heq ↦ by
    have hxy : x = y := by
      rw [← p.getVert_support_idxOf hx, ← p.getVert_support_idxOf hy]
      exact congrArg p.getVert heq
    exact hadj.ne hxy
  rcases Nat.lt_or_eq_of_le (Nat.lt_of_le_of_ne hidx hne) with hgap | hadj_idx
  · let q : G.Walk u v := (p.takeUntil x hx).append (SimpleGraph.Walk.cons hadj (p.dropUntil y hy))
    have hq_len : q.length = ix + 1 + (p.length - iy) := by
      simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_takeUntil, SimpleGraph.Walk.length_dropUntil]
      change ix + (p.length - iy + 1) = ix + 1 + (p.length - iy)
      omega
    have hq_lt : q.length < p.length := by omega
    have hle : (p.length : ℕ∞) ≤ (q.length : ℕ∞) := hp ▸ q.edist_le
    exact False.elim (Nat.not_le_of_lt hq_lt (Nat.cast_le.mp hle))
  · have hix_lt_len : ix < p.length := by omega
    refine (SimpleGraph.Walk.mk_mem_edges_iff_exists p).mpr ⟨ix, hix_lt_len, ?_⟩
    have h1 : p.getVert ix = x := p.getVert_support_idxOf hx
    have h2 : p.getVert (ix + 1) = y := by
      change p.getVert ix.succ = y
      rw [hadj_idx]
      exact p.getVert_support_idxOf hy
    rw [h1, h2]

/-- Every shortest walk $p : G.\mathrm{Walk}\ u\ v$ with
$\mathrm{length}(p) = G.\mathrm{edist}\ u\ v$ is chordless (`SimpleGraph.Walk.IsChordless`). -/
theorem isChordless_of_length_eq_edist {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : (p.length : ℕ∞) = G.edist u v) : p.IsChordless := by
  classical
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  rcases le_total (p.support.idxOf x) (p.support.idxOf y) with hxy | hyx
  · exact isChordless_of_length_eq_edist_ordered hp hx hy hadj hxy
  · rw [Sym2.eq_swap]
    exact isChordless_of_length_eq_edist_ordered hp hy hx hadj.symm hyx

/-- Clique intersection bound on chordless paths (`\eqref{SPcut}`): any clique $C$ of $G$ meets
the vertex support of a chordless path $p$ in at most $2$ vertices. -/
theorem card_inter_support_le_two_of_isChordless {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hpath : p.IsPath) (hchord : p.IsChordless)
    {C : Finset V} (hC : G.IsClique (C : Set V)) : (C ∩ p.support.toFinset).card ≤ 2 := by
  by_contra! hgt
  let I : Finset ℕ := (Finset.range p.support.length).filter fun i ↦ p.getVert i ∈ C
  have hI_card : I.card = (C ∩ p.support.toFinset).card := by
    let f : ℕ → V := p.getVert
    have hinj : Set.InjOn f I := by
      intro i hi j hj heq
      have hi' : i ≤ p.length := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [p.length_support] at hlt
        omega
      have hj' : j ≤ p.length := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rw [p.length_support] at hlt
        omega
      exact getVert_inj_of_isPath hpath hi' hj' heq
    rw [← Finset.card_image_of_injOn hinj]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_inter, List.mem_toFinset, f]
    constructor
    · rintro ⟨i, hiI, rfl⟩
      exact ⟨(Finset.mem_filter.mp hiI).2, p.getVert_mem_support _⟩
    · rintro ⟨hxC, hx_supp⟩
      refine ⟨p.support.idxOf x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (List.idxOf_lt_length_of_mem hx_supp), ?_⟩, p.getVert_support_idxOf hx_supp⟩
      rwa [p.getVert_support_idxOf hx_supp]
  have hI_gt : 2 < I.card := hI_card.symm ▸ hgt
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let iMin := I.min' hI_ne
  let iMax := I.max' hI_ne
  have hiMin_mem : iMin ∈ I := Finset.min'_mem I hI_ne
  have hiMax_mem : iMax ∈ I := Finset.max'_mem I hI_ne
  have hiMin_le : iMin ≤ p.length := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hiMin_mem).1
    rw [p.length_support] at hlt
    omega
  have hiMax_le : iMax ≤ p.length := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hiMax_mem).1
    rw [p.length_support] at hlt
    omega
  have hgap : iMin + 1 < iMax := by
    by_contra! hle
    have hsub : I ⊆ Finset.Icc iMin iMax := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le I k hk, Finset.le_max' I k hk⟩
    have hle2 : I.card ≤ (Finset.Icc iMin iMax).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle2
    omega
  have hne : p.getVert iMin ≠ p.getVert iMax := fun heq ↦ by
    have hij := getVert_inj_of_isPath hpath hiMin_le hiMax_le heq
    omega
  have hadj : G.Adj (p.getVert iMin) (p.getVert iMax) :=
    hC (Finset.mem_coe.mpr (Finset.mem_filter.mp hiMin_mem).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hiMax_mem).2) hne
  have hedge : s(p.getVert iMin, p.getVert iMax) ∈ p.edges :=
    hchord.mem_edges (p.getVert_mem_support iMin) (p.getVert_mem_support iMax) hadj
  obtain ⟨k, hk_len, hkeq⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists p).mp hedge
  rw [Sym2.eq_iff] at hkeq
  rcases hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk1 := getVert_inj_of_isPath hpath hk_len.le hiMin_le h1
    have hk2 := getVert_inj_of_isPath hpath (by omega) hiMax_le h2
    omega
  · have hk1 := getVert_inj_of_isPath hpath hk_len.le hiMax_le h1
    have hk2 := getVert_inj_of_isPath hpath (by omega) hiMin_le h2
    omega

/-- Scaled shortest-path inequality (`\eqref{SPcut-scaled}`): for any shortest walk $p$ in $G$
and any subgraph $H \le G$, $\sum_{\ell \in p} y_\ell \le 2 z$ holds for every mixed-binary
feasible solution of the fixed-size formulation on $H$ ($q \ge 1$). -/
theorem spCut_validScaledCut {U : Type*} [Fintype U] [DecidableEq U] {G H : SimpleGraph U}
    (hHG : H ≤ G) [DecidableRel H.Adj] {u v : U} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ p.support.toFinset, y i ≤ 2 * z := by
  have hvalid : ValidForCliques H q (fun i ↦ if i ∈ p.support.toFinset then 1 else 0) 2 := by
    intro C hC
    have hsum : ∑ i ∈ C, (if i ∈ p.support.toFinset then (1 : ℝ) else 0) =
        ((C ∩ p.support.toFinset).card : ℝ) := by
      simp only [Finset.sum_boole]
      rw [Finset.filter_mem_eq_inter]
    rw [hsum]
    have hle := card_inter_support_le_two_of_isChordless (isPath_of_length_eq_edist p hp)
      (isChordless_of_length_eq_edist p hp) (hC.isClique.mono hHG)
    exact_mod_cast hle
  have hscaled := validScaledCut_of_validForCliques hq hvalid y z hfeas
  have hsum : ∑ i : U, (if i ∈ p.support.toFinset then (1 : ℝ) else 0) * y i =
      ∑ i ∈ p.support.toFinset, y i := by
    have hite : ∀ i : U, (if i ∈ p.support.toFinset then (1 : ℝ) else 0) * y i =
        if i ∈ p.support.toFinset then y i else 0 := fun i ↦ by split_ifs <;> ring
    simp only [hite, Finset.sum_ite_mem, Finset.univ_inter]
  rwa [← hsum]

/-- Unscaled shortest-path inequality (`\eqref{SPcut}`): for any shortest walk $p$ in $G$ and any
subgraph $H \le G$, $\sum_{\ell \in p} y_\ell \le 2$ holds for every mixed-binary feasible
solution on $H$ ($q \ge 1$). -/
theorem spCut_validUnscaledCut {U : Type*} [Fintype U] [DecidableEq U] {G H : SimpleGraph U}
    (hHG : H ≤ G) [DecidableRel H.Adj] {u v : U} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ p.support.toFinset, y i ≤ 2 := by
  have hz1 : z ≤ 1 := (fixedSizeIntFeasible_def H q y z ▸ hfeas).2.2.2.2
  exact (spCut_validScaledCut hHG hp hq hfeas).trans (by nlinarith)

/-- Shortest-path inequality under vertex deletion (`main.tex:425-426`): for an embedding
$f : H \hookrightarrow_g G$ (modeling a reduced working graph $H$ with deleted vertices
assigned value $0$), $\sum_{j : f(j) \in p} y_j \le 2 z$ holds for mixed-binary feasible
solutions on $H$ ($q \ge 1$). -/
theorem spCut_validScaledCut_of_embedding {U V : Type*} [Fintype U]
    [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel H.Adj]
    (f : H ↪g G) {u v : V} {p : G.Walk u v} (hp : (p.length : ℕ∞) = G.edist u v)
    {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ f j ∈ p.support.toFinset), y j ≤ 2 * z := by
  classical
  have hvalid :
      ValidForCliques H q (fun j ↦ if f j ∈ p.support.toFinset then 1 else 0) 2 := by
    intro C hC
    have hC_map : G.IsClique ((C.map f.toEmbedding : Finset V) : Set V) := by
      intro x hx y hy hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ hne (congrArg f h)
      exact f.map_rel_iff.mpr (hC.isClique (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)
    have hle := card_inter_support_le_two_of_isChordless (isPath_of_length_eq_edist p hp)
      (isChordless_of_length_eq_edist p hp) hC_map
    have hcard_eq :
        (C.filter (fun j ↦ f j ∈ p.support.toFinset)).card =
          (C.map f.toEmbedding ∩ p.support.toFinset).card := by
      have hinj : Set.InjOn f (C.filter (fun j ↦ f j ∈ p.support.toFinset)) :=
        fun _ _ _ _ h ↦ f.injective h
      rw [← Finset.card_image_of_injOn hinj]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨haC, haP⟩, hax⟩ ↦ ⟨⟨a, haC, hax⟩, hax ▸ haP⟩,
        fun ⟨⟨a, haC, hax⟩, hxP⟩ ↦ ⟨a, ⟨haC, hax ▸ hxP⟩, hax⟩⟩
    have hsum : ∑ j ∈ C, (if f j ∈ p.support.toFinset then (1 : ℝ) else 0) =
        ((C.filter (fun j ↦ f j ∈ p.support.toFinset)).card : ℝ) := by
      simp
    rw [hsum, hcard_eq]
    exact_mod_cast hle
  have hscaled := validScaledCut_of_validForCliques hq hvalid y z hfeas
  have hsum :
      ∑ j : U, (if f j ∈ p.support.toFinset then (1 : ℝ) else 0) * y j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ f j ∈ p.support.toFinset), y j := by
    have hite : ∀ j : U, (if f j ∈ p.support.toFinset then (1 : ℝ) else 0) * y j =
        if f j ∈ p.support.toFinset then y j else 0 := fun j ↦ by split_ifs <;> ring
    simp only [hite, Finset.sum_filter]
  rwa [← hsum]

/-- Vertices at even positions along a walk $p : G.\mathrm{Walk}\ u\ v$. -/
def evenSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Finset V :=
  ((Finset.range p.support.length).filter Even).image p.getVert

/-- Definitional unfolding of `Arxiv261120957.evenSupport`. -/
theorem evenSupport_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    evenSupport p = ((Finset.range p.support.length).filter Even).image p.getVert := rfl

/-- Vertices at odd positions along a walk $p : G.\mathrm{Walk}\ u\ v$. -/
def oddSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Finset V :=
  ((Finset.range p.support.length).filter Odd).image p.getVert

/-- Definitional unfolding of `Arxiv261120957.oddSupport`. -/
theorem oddSupport_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    oddSupport p = ((Finset.range p.support.length).filter Odd).image p.getVert := rfl

/-- The even and odd parity classes cover the vertex support of any walk. -/
theorem evenSupport_union_oddSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : evenSupport p ∪ oddSupport p = p.support.toFinset := by
  ext x
  simp only [evenSupport_def, oddSupport_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact p.getVert_mem_support _
  · intro hx
    refine (Nat.even_or_odd (p.support.idxOf x)).imp (fun he ↦ ?_) (fun ho ↦ ?_)
    · exact ⟨p.support.idxOf x, ⟨List.idxOf_lt_length_of_mem hx, he⟩,
        p.getVert_support_idxOf hx⟩
    · exact ⟨p.support.idxOf x, ⟨List.idxOf_lt_length_of_mem hx, ho⟩,
        p.getVert_support_idxOf hx⟩

/-- Along any simple path, the even and odd parity classes are disjoint. -/
theorem disjoint_evenSupport_oddSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hpath : p.IsPath) : Disjoint (evenSupport p) (oddSupport p) := by
  rw [Finset.disjoint_left]
  intro x hxe hxo
  simp only [evenSupport_def, oddSupport_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hxe hxo
  rcases hxe with ⟨i, ⟨hi, hei⟩, rfl⟩
  rcases hxo with ⟨j, ⟨hj, hoj⟩, heq⟩
  have hi' : i ≤ p.length := by rw [p.length_support] at hi; omega
  have hj' : j ≤ p.length := by rw [p.length_support] at hj; omega
  have hij := getVert_inj_of_isPath hpath hj' hi' heq
  subst hij
  exact (Nat.not_odd_iff_even.mpr hei) hoj

/-- The even parity class of a chordless path (in particular, any shortest walk) is an independent
set in $G$. -/
theorem isIndepSet_evenSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hpath : p.IsPath) (hchord : p.IsChordless) :
    G.IsIndepSet (evenSupport p : Set V) := by
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, evenSupport_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx hy
  rcases hx with ⟨i, ⟨hi, hei⟩, rfl⟩
  rcases hy with ⟨j, ⟨hj, hej⟩, rfl⟩
  have hi' : i ≤ p.length := by rw [p.length_support] at hi; omega
  have hj' : j ≤ p.length := by rw [p.length_support] at hj; omega
  have hedge := hchord.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj
  obtain ⟨k, hk_len, hkeq⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists p).mp hedge
  rw [Sym2.eq_iff] at hkeq
  rcases hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk1 := getVert_inj_of_isPath hpath hk_len.le hi' h1
    have hk2 := getVert_inj_of_isPath hpath (by omega) hj' h2
    have hsucc : j = i + 1 := by omega
    rw [hsucc, Nat.even_add_one] at hej
    exact hej hei
  · have hk1 := getVert_inj_of_isPath hpath hk_len.le hj' h1
    have hk2 := getVert_inj_of_isPath hpath (by omega) hi' h2
    have hsucc : i = j + 1 := by omega
    rw [hsucc, Nat.even_add_one] at hei
    exact hei hej

/-- The odd parity class of a chordless path (in particular, any shortest walk) is an independent
set in $G$. -/
theorem isIndepSet_oddSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hpath : p.IsPath) (hchord : p.IsChordless) :
    G.IsIndepSet (oddSupport p : Set V) := by
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, oddSupport_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx hy
  rcases hx with ⟨i, ⟨hi, hoi⟩, rfl⟩
  rcases hy with ⟨j, ⟨hj, hoj⟩, rfl⟩
  have hi' : i ≤ p.length := by rw [p.length_support] at hi; omega
  have hj' : j ≤ p.length := by rw [p.length_support] at hj; omega
  have hedge := hchord.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj
  obtain ⟨k, hk_len, hkeq⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists p).mp hedge
  rw [Sym2.eq_iff] at hkeq
  rcases hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk1 := getVert_inj_of_isPath hpath hk_len.le hi' h1
    have hk2 := getVert_inj_of_isPath hpath (by omega) hj' h2
    have hsucc : j = i + 1 := by omega
    rw [hsucc, Nat.odd_add_one] at hoj
    exact hoj hoi
  · have hk1 := getVert_inj_of_isPath hpath hk_len.le hj' h1
    have hk2 := getVert_inj_of_isPath hpath (by omega) hi' h2
    have hsucc : i = j + 1 := by omega
    rw [hsucc, Nat.odd_add_one] at hoi
    exact hoi hoj

/-- Even-parity path cut (`\eqref{eq:path-parity-cuts}`): for any shortest walk $p$ in $G$ and
any subgraph $H \le G$, $y(S_0) \le z$ holds for every mixed-binary feasible solution on $H$
($q \ge 1$). -/
theorem evenSupport_validScaledCut {U : Type*} [Fintype U] [DecidableEq U] {G H : SimpleGraph U}
    (hHG : H ≤ G) [DecidableRel H.Adj] {u v : U} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ evenSupport p, y i ≤ z := by
  have hindep : H.IsIndepSet (evenSupport p : Set U) :=
    fun a ha b hb hne hadj ↦ isIndepSet_evenSupport (isPath_of_length_eq_edist p hp)
      (isChordless_of_length_eq_edist p hp) ha hb hne (hHG hadj)
  exact anticlique_validScaledCut hq hindep hfeas

/-- Odd-parity path cut (`\eqref{eq:path-parity-cuts}`): for any shortest walk $p$ in $G$ and
any subgraph $H \le G$, $y(S_1) \le z$ holds for every mixed-binary feasible solution on $H$
($q \ge 1$). -/
theorem oddSupport_validScaledCut {U : Type*} [Fintype U] [DecidableEq U] {G H : SimpleGraph U}
    (hHG : H ≤ G) [DecidableRel H.Adj] {u v : U} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) : ∑ i ∈ oddSupport p, y i ≤ z := by
  have hindep : H.IsIndepSet (oddSupport p : Set U) :=
    fun a ha b hb hne hadj ↦ isIndepSet_oddSupport (isPath_of_length_eq_edist p hp)
      (isChordless_of_length_eq_edist p hp) ha hb hne (hHG hadj)
  exact anticlique_validScaledCut hq hindep hfeas

/-- Dominance of the parity cuts over `\eqref{SPcut-scaled}`: for any simple path $p$ and any
vector $y : V \to \mathbb{R}$, $y(S_0) \le z$ and $y(S_1) \le z$ imply $y(p) \le 2 z$. -/
theorem spCut_of_parity_cuts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hpath : p.IsPath) {y : V → ℝ} {z : ℝ}
    (heven : ∑ i ∈ evenSupport p, y i ≤ z) (hodd : ∑ i ∈ oddSupport p, y i ≤ z) :
    ∑ i ∈ p.support.toFinset, y i ≤ 2 * z := by
  rw [← evenSupport_union_oddSupport p,
    Finset.sum_union (disjoint_evenSupport_oddSupport hpath)]
  linarith

/-- Concrete five-vertex shortest-path witness (`\label{fig:SP}`): in `SimpleGraph.pathGraph 5`,
the walk $0 - 1 - 2 - 3 - 4$ is a shortest walk of length $4$, hence a chordless path with even
independent set $\{0, 2, 4\}$, odd independent set $\{1, 3\}$, and clique intersection at most
$2$. -/
theorem pathGraph_five_sp_witness :
    ∃ p : (SimpleGraph.pathGraph 5).Walk 0 4,
      (p.length : ℕ∞) = (SimpleGraph.pathGraph 5).edist 0 4 ∧
        p.IsPath ∧ p.IsChordless ∧
        evenSupport p = ({0, 2, 4} : Finset (Fin 5)) ∧
        oddSupport p = ({1, 3} : Finset (Fin 5)) ∧
        (SimpleGraph.pathGraph 5).IsIndepSet ({0, 2, 4} : Set (Fin 5)) ∧
        (SimpleGraph.pathGraph 5).IsIndepSet ({1, 3} : Set (Fin 5)) := by
  let h01 : (SimpleGraph.pathGraph 5).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  let h12 : (SimpleGraph.pathGraph 5).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  let h23 : (SimpleGraph.pathGraph 5).Adj 2 3 := by simp [SimpleGraph.pathGraph_adj]
  let h34 : (SimpleGraph.pathGraph 5).Adj 3 4 := by simp [SimpleGraph.pathGraph_adj]
  let p : (SimpleGraph.pathGraph 5).Walk 0 4 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 .nil)))
  have hlen : (p.length : ℕ∞) = (SimpleGraph.pathGraph 5).edist 0 4 := by
    rw [SimpleGraph.edist_pathGraph]
    simp [p]
  have hpath := isPath_of_length_eq_edist p hlen
  have hchord := isChordless_of_length_eq_edist p hlen
  have heven : evenSupport p = ({0, 2, 4} : Finset (Fin 5)) := by
    ext x
    simp only [evenSupport_def, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Nat.even_iff]
    have hlen_supp : p.support.length = 5 := by simp [p]
    rw [hlen_supp]
    fin_cases x
    · exact Iff.intro (fun _ ↦ Or.inl rfl) fun _ ↦ ⟨0, ⟨by decide, by decide⟩, rfl⟩
    · refine Iff.intro (fun h ↦ ?_) (fun h ↦ by simp at h)
      rcases h with ⟨k, ⟨hk, hmod⟩, hget⟩
      interval_cases k <;> simp_all [p]
    · exact Iff.intro (fun _ ↦ Or.inr (Or.inl rfl))
        fun _ ↦ ⟨2, ⟨by decide, by decide⟩, rfl⟩
    · refine Iff.intro (fun h ↦ ?_) (fun h ↦ by simp at h)
      rcases h with ⟨k, ⟨hk, hmod⟩, hget⟩
      interval_cases k <;> simp_all [p]
    · exact Iff.intro (fun _ ↦ Or.inr (Or.inr rfl))
        fun _ ↦ ⟨4, ⟨by decide, by decide⟩, rfl⟩
  have hodd : oddSupport p = ({1, 3} : Finset (Fin 5)) := by
    ext x
    simp only [oddSupport_def, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Nat.odd_iff]
    have hlen_supp : p.support.length = 5 := by simp [p]
    rw [hlen_supp]
    fin_cases x
    · refine Iff.intro (fun h ↦ ?_) (fun h ↦ by simp at h)
      rcases h with ⟨k, ⟨hk, hmod⟩, hget⟩
      interval_cases k <;> simp_all [p]
    · exact Iff.intro (fun _ ↦ Or.inl rfl) fun _ ↦ ⟨1, ⟨by decide, by decide⟩, rfl⟩
    · refine Iff.intro (fun h ↦ ?_) (fun h ↦ by simp at h)
      rcases h with ⟨k, ⟨hk, hmod⟩, hget⟩
      interval_cases k <;> simp_all [p]
    · exact Iff.intro (fun _ ↦ Or.inr rfl) fun _ ↦ ⟨3, ⟨by decide, by decide⟩, rfl⟩
    · refine Iff.intro (fun h ↦ ?_) (fun h ↦ by simp at h)
      rcases h with ⟨k, ⟨hk, hmod⟩, hget⟩
      interval_cases k <;> simp_all [p]
  refine ⟨p, hlen, hpath, hchord, heven, hodd, ?_, ?_⟩
  · simpa [heven] using isIndepSet_evenSupport hpath hchord
  · simpa [hodd] using isIndepSet_oddSupport hpath hchord

end ShortestPathCuts

end Arxiv261120957

