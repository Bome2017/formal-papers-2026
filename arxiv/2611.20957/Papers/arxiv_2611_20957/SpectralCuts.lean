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

public import PaperLib.Combinatorics.SpectralGraph.RatioIndependence
public import Papers.arxiv_2611_20957.CombinatorialCuts
public import Papers.arxiv_2611_20957.Reduction

import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.BasisSpan

/-!
# Spectral Bound Cuts and Non-Selected Vertex Inequalities

This module formalizes Section 4.2 (`\label{sec:sb}`) and Section 4.3 (`\label{sec:nonSelected}`)
of Aida Abiad, Julian Golak, and Arne Schulz, "Branch-and-Cut for Maximum $k$-Independent Sets
with Spectral Bounds" (`arXiv:2611.20957v1`).

Specifically, it provides:

1. **Spectral rank bound inequalities (`\label{sec:sb}`)**:
   - `Arxiv261120957.spectralRankBound` ($\beta(H, W) = n_{\mathrm{in}}(\overline{H}[W])$), prefix
     sets `Arxiv261120957.prefixSet`, pre-peeling identification with $G^k[W_\ell]$, post-peeling
     non-equality witness via `twoTrianglesBridge`, and validity/dominance of `\eqref{sb-cut}` and
     `\eqref{sb-cut-scaled}` (including arbitrary certified upper bounds `b_cert`).
   - Exact separation on $C_5$: `Arxiv261120957.adjInertiaBound_cycleGraph_five` ($\beta(C_5) = 2$)
     versus `Arxiv261120957.compl_cycleGraph_five_chromaticNumber` ($\chi(\overline{C_5}) = 3$).
   - `C_5` plus apex (`Arxiv261120957.c5ApexGraph`): survives `Alg:GR` at $q = 3$, admits an LP
     feasible point satisfying $\bar y_3 + \bar y_4 \le 1$ that violates both `\eqref{sb-cut}` and
     `\eqref{sb-cut-scaled}`.
   - Cauchy interlacing monotonicity (`Arxiv261120957.spectralRankBound_mono`), safe pruning rules,
     dominance when $\beta_\ell = \beta_{\ell+1}$, violation comparisons, and counterexamples for
     non-monotone upper bounds and unscaled pruning when $\bar z < 1$.
   - Bounded-degree vertex extension (`Arxiv261120957.cliqueNum_induce_insert_le`) and coefficient
     lifting (`Arxiv261120957.spectralRankLifting_validScaledCut`).
2. **Non-selected vertex inequalities (`\label{sec:nonSelected}`)**:
   - $y_i = 1$ forcing remark (`Arxiv261120957.fixedSizeLPFeasible_eq_one_forcing`).
   - Candidate sets `Arxiv261120957.nsvSetP` and `Arxiv261120957.nsvSetR`,
     `Arxiv261120957.nonselected_validity` (`\label{prop:nonselected-validity}`,
     `\eqref{nsv-scaled}`), unscaled `\eqref{nsv}`, $z$-scaling dominance, and rank-cut violation.
   - Restricted-set extension (`Arxiv261120957.cliqueNum_induce_le_of_subset`) with an explicit
     counterexample showing $c_0$ alone is insufficient, redundancy of `\eqref{nsv-legacy}`, and an
     LP-violation witness on `c5ApexGraph`.

## Main declarations

* **Spectral rank cuts**: `Arxiv261120957.spectralRankBound`, `Arxiv261120957.prefixSet`,
  `Arxiv261120957.spectralRankBound_le_card`,
  `Arxiv261120957.cliqueNum_induce_le_spectralRankBound`,
  `Arxiv261120957.compl_auxGraph_induce_eq`, `Arxiv261120957.post_peeling_compl_induce_witness`,
  `Arxiv261120957.spectralRankCut_validUnscaledCut`,
  `Arxiv261120957.spectralRankCut_validScaledCut`,
  `Arxiv261120957.certifiedRankCut_validUnscaledCut`,
  `Arxiv261120957.certifiedRankCut_validScaledCut`.
* **$C_5$ separation & `C_5 + apex` witness**:
  `Arxiv261120957.adjInertiaBound_cycleGraph_five`,
  `Arxiv261120957.compl_cycleGraph_five_chromaticNumber`, `Arxiv261120957.c5ApexGraph`,
  `Arxiv261120957.c5ApexGraph_isPeelingTerminal`, `Arxiv261120957.c5Apex_heuristic_skip_witness`.
* **Monotonicity, pruning, extension, & lifting**: `Arxiv261120957.spectralRankBound_mono`,
  `Arxiv261120957.spectralRankBound_prefixSet_mono`, `Arxiv261120957.safe_unscaled_pruning`,
  `Arxiv261120957.safe_scaled_pruning`,
  `Arxiv261120957.unscaled_pruning_invalid_for_scaled_witness`,
  `Arxiv261120957.cliqueNum_induce_insert_le`,
  `Arxiv261120957.spectralRankLifting_validScaledCut`.
* **Non-selected vertex inequalities**: `Arxiv261120957.fixedSizeLPFeasible_eq_one_forcing`,
  `Arxiv261120957.nsvSetP`, `Arxiv261120957.nsvSetR`,
  `Arxiv261120957.nonselected_validity`, `Arxiv261120957.nonselected_unscaled_valid`,
  `Arxiv261120957.nsv_scaled_dominates_unscaled`, `Arxiv261120957.cliqueNum_induce_le_of_subset`,
  `Arxiv261120957.restricted_bound_insufficient_witness`, `Arxiv261120957.nsv_legacy_redundant`,
  `Arxiv261120957.c5Apex_nsv_violation_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.20957v1`), Section 4.2 and
Section 4.3:

* `\label{sb}`, `\label{sb-cut}`, `\label{sb-cut-scaled}`: `Arxiv261120957.spectralRankBound`,
  `Arxiv261120957.spectralRankCut_validUnscaledCut`,
  `Arxiv261120957.spectralRankCut_validScaledCut`,
  `Arxiv261120957.certifiedRankCut_validUnscaledCut`,
  `Arxiv261120957.certifiedRankCut_validScaledCut`.
* Pre- vs. post-peeling (`main.tex:563`): `Arxiv261120957.compl_auxGraph_induce_eq`,
  `Arxiv261120957.post_peeling_compl_induce_witness`.
* $C_5$ inertia vs. coloring separation (`main.tex:583`):
  `Arxiv261120957.adjInertiaBound_cycleGraph_five`,
  `Arxiv261120957.compl_cycleGraph_five_chromaticNumber`.
* `C_5 + apex` heuristic-skip counterexample (`main.tex:588`):
  `Arxiv261120957.c5ApexGraph`, `Arxiv261120957.c5ApexGraph_isPeelingTerminal`,
  `Arxiv261120957.c5Apex_heuristic_skip_witness`.
* Interlacing monotonicity, pruning, and dominance (`main.tex:590-608`):
  `Arxiv261120957.spectralRankBound_mono`, `Arxiv261120957.spectralRankBound_prefixSet_mono`,
  `Arxiv261120957.safe_unscaled_pruning`, `Arxiv261120957.safe_scaled_pruning`,
  `Arxiv261120957.cut_dominance_of_spectralRankBound_eq`,
  `Arxiv261120957.unscaled_violation_comparison`, `Arxiv261120957.scaled_violation_comparison`,
  `Arxiv261120957.nonmonotone_upper_bound_witness`,
  `Arxiv261120957.unscaled_pruning_invalid_for_scaled_witness`.
* Extension and lifting (`main.tex:609-612`): `Arxiv261120957.cliqueNum_induce_insert_le`,
  `Arxiv261120957.spectralRankLifting_validScaledCut`,
  `Arxiv261120957.spectralRankLifting_validUnscaledCut`.
* $y_i = 1$ forcing (`main.tex:618`): `Arxiv261120957.fixedSizeLPFeasible_eq_one_forcing`.
* `\label{prop:nonselected-validity}`, `\label{nsv-scaled}`, `\label{nsv}`:
  `Arxiv261120957.nsvSetP`, `Arxiv261120957.nsvSetR`,
  `Arxiv261120957.nonselected_validity`, `Arxiv261120957.nonselected_unscaled_valid`,
  `Arxiv261120957.nsv_scaled_dominates_unscaled`,
  `Arxiv261120957.nsv_separation_implies_rankCut_violated`.
* Restricted-set extension and legacy redundancy (`main.tex:647-653`):
  `Arxiv261120957.cliqueNum_induce_le_of_subset`,
  `Arxiv261120957.restricted_bound_insufficient_witness`,
  `Arxiv261120957.nsv_legacy_redundant`, `Arxiv261120957.c5Apex_nsv_violation_witness`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Arxiv261120957

/-! ### 1. Spectral Rank Bounds, Prefix Sets, and Cut Validity (`sec:sb`) -/

section SpectralRankCuts

/-- The spectral inertia rank bound $\beta(H, W) := n_{\mathrm{in}}(\overline{H}[W])$ on the
clique number $\omega(H[W]) = \alpha_1(\overline{H}[W])$ (`\eqref{sb}`). -/
noncomputable def spectralRankBound {U : Type*} (H : SimpleGraph U) (W : Finset U) : ℕ :=
  (Hᶜ.induce (W : Set U)).adjInertiaBound

/-- Definitional unfolding of `Arxiv261120957.spectralRankBound`. -/
theorem spectralRankBound_def {U : Type*} (H : SimpleGraph U) (W : Finset U) :
    spectralRankBound H W = (Hᶜ.induce (W : Set U)).adjInertiaBound :=
  rfl

/-- The spectral rank bound on $W$ never exceeds $|W|$. -/
theorem spectralRankBound_le_card {U : Type*} (H : SimpleGraph U) (W : Finset U) :
    spectralRankBound H W ≤ W.card := by
  rw [spectralRankBound_def]
  simpa using (Hᶜ.induce (W : Set U)).adjInertiaBound_le_card

/-- By Cvetković's inertia bound, $\omega(H[W]) \le \beta(H, W)$. -/
theorem cliqueNum_induce_le_spectralRankBound {U : Type*} (H : SimpleGraph U) (W : Finset U) :
    (H.induce (W : Set U)).cliqueNum ≤ spectralRankBound H W := by
  rw [spectralRankBound_def, cliqueNum_induce_eq_indepNum_compl]
  exact (Hᶜ.induce (W : Set U)).indepNum_le_adjInertiaBound

/-- Every nonempty subset $W$ has spectral rank bound at least $1$. -/
theorem one_le_spectralRankBound_of_nonempty {U : Type*} (H : SimpleGraph U) {W : Finset U}
    (hW : W.Nonempty) : 1 ≤ spectralRankBound H W := by
  obtain ⟨v, hv⟩ := hW
  have hcl : (H.induce (W : Set U)).IsClique
      (({⟨v, hv⟩} : Finset (W : Set U)) : Set (W : Set U)) := by simp
  have h1 : 1 ≤ (H.induce (W : Set U)).cliqueNum := by
    simpa using hcl.card_le_cliqueNum
  exact h1.trans (cliqueNum_induce_le_spectralRankBound H W)

/-- Prefix subset $W_\ell = \{\pi_1, \ldots, \pi_\ell\}$ associated with an ordering
$\pi : \mathrm{Fin}\,|U| \simeq U$ and prefix length $\ell \in \mathbb{N}$. -/
def prefixSet {U : Type*} [Fintype U] (π : Fin (Fintype.card U) ≃ U) (ℓ : ℕ) : Finset U :=
  Finset.univ.filter fun i ↦ (π.symm i).val < ℓ

/-- Definitional unfolding of `Arxiv261120957.prefixSet`. -/
theorem prefixSet_def {U : Type*} [Fintype U] (π : Fin (Fintype.card U) ≃ U) (ℓ : ℕ) :
    prefixSet π ℓ = Finset.univ.filter fun i ↦ (π.symm i).val < ℓ :=
  rfl

/-- Membership characterization for `Arxiv261120957.prefixSet`. -/
@[simp, grind =]
theorem mem_prefixSet_iff {U : Type*} [Fintype U] (π : Fin (Fintype.card U) ≃ U) (ℓ : ℕ)
    {i : U} : i ∈ prefixSet π ℓ ↔ (π.symm i).val < ℓ := by
  simp [prefixSet_def]

/-- Prefix sets are monotone in the prefix length $\ell$. -/
theorem prefixSet_subset_of_le {U : Type*} [Fintype U] (π : Fin (Fintype.card U) ≃ U)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    prefixSet π ℓ₁ ⊆ prefixSet π ℓ₂ := fun _ hi ↦
  mem_prefixSet_iff π ℓ₂ |>.mpr (lt_of_lt_of_le (mem_prefixSet_iff π ℓ₁ |>.mp hi) hℓ)

/-- Pre-peeling identification (`main.tex:563`): when $H = \overline{G^k}$,
$\overline{H}[W] = G^k[W]$. -/
theorem compl_auxGraph_induce_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) (W : Finset V) :
    (auxGraph G k)ᶜ.induce (W : Set V) = (G.graphPower k).induce (W : Set V) := by
  rw [auxGraph_def, compl_compl]

/-- After peeling (`H ≤ auxGraph G k`), $(G^k)[W] \le \overline{H}[W]$. -/
theorem graphPower_induce_le_compl_induce {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hH : H ≤ auxGraph G k) (W : Finset V) :
    (G.graphPower k).induce (W : Set V) ≤ Hᶜ.induce (W : Set V) := by
  intro u v huv
  have h1 : (G.graphPower k).Adj u.1 v.1 := huv
  rw [SimpleGraph.induce_adj, SimpleGraph.compl_adj]
  refine ⟨h1.ne, fun hadj ↦ ?_⟩
  have haux : (auxGraph G k).Adj u.1 v.1 := hH hadj
  rw [auxGraph_def, SimpleGraph.compl_adj] at haux
  exact haux.2 h1

/-- Post-peeling inequality witness (`main.tex:563`): on `twoTrianglesBridge` viewed as
`auxGraph twoTrianglesBridgeᶜ 1`, peeling at $q = 3$ deletes the bridge $\{2, 3\}$, so
$H = (\mathrm{qTruss}\ (\mathrm{twoTrianglesBridge})\ 3).\mathrm{spanningCoe}$ satisfies
$H \le \mathrm{auxGraph}\ G\ 1$ while $\overline{H}[\{2, 3\}] \ne G^1[\{2, 3\}]$. -/
theorem post_peeling_compl_induce_witness :
    let G : SimpleGraph (Fin 6) := twoTrianglesBridgeᶜ
    let H : SimpleGraph (Fin 6) := (qTruss twoTrianglesBridge 3).spanningCoe
    let W : Finset (Fin 6) := {2, 3}
    H ≤ auxGraph G 1 ∧
      Hᶜ.induce (W : Set (Fin 6)) ≠ (G.graphPower 1).induce (W : Set (Fin 6)) := by
  intro G H W
  have haux : auxGraph G 1 = twoTrianglesBridge := by
    rw [auxGraph_def, SimpleGraph.graphPower_one, compl_compl]
  have hle : H ≤ auxGraph G 1 := by
    rw [haux]
    exact SimpleGraph.Subgraph.spanningCoe_le _
  refine ⟨hle, fun heq ↦ ?_⟩
  have h2W : (2 : Fin 6) ∈ (W : Set (Fin 6)) := by simp [W]
  have h3W : (3 : Fin 6) ∈ (W : Set (Fin 6)) := by simp [W]
  have hw := twoTrianglesBridge_qTruss_witness
  dsimp only at hw
  have hadj_compl : (Hᶜ.induce (W : Set (Fin 6))).Adj ⟨2, h2W⟩ ⟨3, h3W⟩ := by
    simp only [SimpleGraph.induce_adj, SimpleGraph.compl_adj, ne_eq, Fin.reduceEq,
      not_false_eq_true, true_and]
    intro hH23
    exact hw.2.1 hH23
  rw [heq, SimpleGraph.induce_adj, SimpleGraph.graphPower_one] at hadj_compl
  have h23 : twoTrianglesBridge.Adj 2 3 :=
    hw.2.2.2.1.isClique (by simp) (by simp) (by decide)
  rw [SimpleGraph.compl_adj] at hadj_compl
  exact hadj_compl.2 h23

/-- Validity of the unscaled cut $y(W) \le b_{\mathrm{cert}}$ for any certified integer upper
bound $b_{\mathrm{cert}} \ge \alpha_1(\overline{H}[W])$. -/
theorem certifiedRankCut_validUnscaledCut {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {W : Finset U}
    {b_cert : ℕ} (hcert : (Hᶜ.induce (W : Set U)).indepNum ≤ b_cert) :
    ValidUnscaledCut H q (fun i ↦ if i ∈ W then 1 else 0) b_cert := by
  intro y z hfeas
  have hω : ((H.induce (W : Set U)).cliqueNum : ℝ) ≤ (b_cert : ℝ) := by
    rw [cliqueNum_induce_eq_indepNum_compl]
    exact_mod_cast hcert
  have hsum : ∑ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = ∑ i ∈ W, y i := by
    have hite : ∀ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = if i ∈ W then y i else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp [hite]
  rw [hsum]
  exact rank_certificate_cut hq hω hfeas

/-- Validity of the $z$-scaled cut $y(W) \le b_{\mathrm{cert}} z$ for any certified integer upper
bound $b_{\mathrm{cert}} \ge \alpha_1(\overline{H}[W])$. -/
theorem certifiedRankCut_validScaledCut {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {W : Finset U}
    {b_cert : ℕ} (hcert : (Hᶜ.induce (W : Set U)).indepNum ≤ b_cert) :
    ValidScaledCut H q (fun i ↦ if i ∈ W then 1 else 0) b_cert := by
  intro y z hfeas
  have hω : ((H.induce (W : Set U)).cliqueNum : ℝ) ≤ (b_cert : ℝ) := by
    rw [cliqueNum_induce_eq_indepNum_compl]
    exact_mod_cast hcert
  have hsum : ∑ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = ∑ i ∈ W, y i := by
    have hite : ∀ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = if i ∈ W then y i else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp [hite]
  rw [hsum]
  exact rank_certificate_scaled_cut hq hω hfeas

/-- Validity of the unscaled spectral rank cut `\eqref{sb-cut}` ($y(W) \le \beta(H, W)$). -/
theorem spectralRankCut_validUnscaledCut {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) (W : Finset U) :
    ValidUnscaledCut H q (fun i ↦ if i ∈ W then 1 else 0) (spectralRankBound H W) :=
  certifiedRankCut_validUnscaledCut hq (Hᶜ.induce (W : Set U)).indepNum_le_adjInertiaBound

/-- Validity of the $z$-scaled spectral rank cut `\eqref{sb-cut-scaled}`
($y(W) \le \beta(H, W) z$). -/
theorem spectralRankCut_validScaledCut {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) (W : Finset U) :
    ValidScaledCut H q (fun i ↦ if i ∈ W then 1 else 0) (spectralRankBound H W) :=
  certifiedRankCut_validScaledCut hq (Hᶜ.induce (W : Set U)).indepNum_le_adjInertiaBound

/-- Any upper bound `b_cert ≥ spectralRankBound H W` gives valid unscaled and scaled cuts. -/
theorem spectralRankCut_of_le {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {W : Finset U}
    {b_cert : ℕ} (hb : spectralRankBound H W ≤ b_cert) :
    ValidUnscaledCut H q (fun i ↦ if i ∈ W then 1 else 0) b_cert ∧
      ValidScaledCut H q (fun i ↦ if i ∈ W then 1 else 0) b_cert :=
  have hcert : (Hᶜ.induce (W : Set U)).indepNum ≤ b_cert :=
    (Hᶜ.induce (W : Set U)).indepNum_le_adjInertiaBound.trans hb
  ⟨certifiedRankCut_validUnscaledCut hq hcert, certifiedRankCut_validScaledCut hq hcert⟩

/-- LP dominance of the $z$-scaled rank cut `\eqref{sb-cut-scaled}` over `\eqref{sb-cut}`
(`main.tex:581`): throughout the LP relaxation domain ($0 \le z \le 1$), $y(W) \le b z$ implies
$y(W) \le b$. -/
theorem spectralRankCut_lp_dominance {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} {W : Finset U} {b_cert : ℕ} {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeLPFeasible H q y z) (hcut : ∑ i ∈ W, y i ≤ (b_cert : ℝ) * z) :
    ∑ i ∈ W, y i ≤ (b_cert : ℝ) := by
  classical
  have hsum : ∑ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = ∑ i ∈ W, y i := by
    have hite : ∀ i : U, (if i ∈ W then (1 : ℝ) else 0) * y i = if i ∈ W then y i else 0 :=
      fun i ↦ by split_ifs <;> ring
    simp [hite]
  rw [← hsum] at hcut ⊢
  exact scaled_cut_dominates_unscaled_lp (Nat.cast_nonneg b_cert) hfeas hcut

end SpectralRankCuts

/-! ### 2. $C_5$ Inertia vs. Coloring Separation and `C_5 + apex` Witness (`main.tex:583, 588`) -/

section C5AndApex

/-- Graph isomorphisms preserve `SimpleGraph.adjInertiaBound`. -/
theorem adjInertiaBound_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.adjInertiaBound = G₂.adjInertiaBound := by
  have h1 : G₁ = G₂.comap (e : V ↪ W) :=
    SimpleGraph.ext (funext fun _ ↦ funext fun _ ↦ propext e.map_rel_iff.symm)
  have h2 : G₂ = G₁.comap (e.symm : W ↪ V) :=
    SimpleGraph.ext (funext fun _ ↦ funext fun _ ↦ propext e.symm.map_rel_iff.symm)
  exact le_antisymm
    (h1 ▸ G₂.adjInertiaBound_comap_le (e : V ↪ W))
    (h2 ▸ G₁.adjInertiaBound_comap_le (e.symm : W ↪ V))

private lemma c5_quad_form (x : Fin 5 → ℝ) :
    x ⬝ᵥ ((SimpleGraph.cycleGraph 5).adjMatrix ℝ *ᵥ x) =
      2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0) := by
  have hA : (SimpleGraph.cycleGraph 5).adjMatrix ℝ =
      Matrix.of ![![(0 : ℝ), 1, 0, 0, 1],
                 ![1, 0, 1, 0, 0],
                 ![0, 1, 0, 1, 0],
                 ![0, 0, 1, 0, 1],
                 ![1, 0, 0, 1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [SimpleGraph.adjMatrix_apply]
        split_ifs with h
        · first | (norm_num; done) | exact absurd h (by rw [SimpleGraph.cycleGraph_adj]; decide)
        · first | (norm_num; done) | exact absurd (by rw [SimpleGraph.cycleGraph_adj]; decide) h
  rw [hA]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five]
  ring

private lemma c5_toEuclideanLin_inner (x : EuclideanSpace ℝ (Fin 5)) :
    ⟪x, ((SimpleGraph.cycleGraph 5).adjMatrix ℝ).toEuclideanLin x⟫_ℝ =
      x.ofLp ⬝ᵥ ((SimpleGraph.cycleGraph 5).adjMatrix ℝ *ᵥ x.ofLp) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- Exact inertia bound on $C_5$ (`main.tex:583`): `(SimpleGraph.cycleGraph 5).adjInertiaBound = 2`.
We construct a 3-dimensional positive-definite subspace for $A(C_5)$ spanned by
`![1,1,1,1,1]`, `![2,1,-1,-2,0]`, and `![0,2,1,-1,-2]`, disjoint from the nonpositive eigenspan. -/
theorem adjInertiaBound_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).adjInertiaBound = 2 := by
  classical
  have hge : 2 ≤ (SimpleGraph.cycleGraph 5).adjInertiaBound := by
    have hind :
        (SimpleGraph.cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu v hv hne hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (rw [SimpleGraph.cycleGraph_adj] at hadj; revert hadj; decide)
    have h2 : 2 ≤ (SimpleGraph.cycleGraph 5).indepNum := by
      simpa using hind.card_le_indepNum
    exact h2.trans (SimpleGraph.cycleGraph 5).indepNum_le_adjInertiaBound
  have hle : (SimpleGraph.cycleGraph 5).adjInertiaBound ≤ 2 := by
    let A : Matrix (Fin 5) (Fin 5) ℝ := (SimpleGraph.cycleGraph 5).adjMatrix ℝ
    have hA : A.IsHermitian := ((SimpleGraph.cycleGraph 5).isSymm_adjMatrix (α := ℝ)).isHermitian
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let v : Fin 3 → EuclideanSpace ℝ (Fin 5) :=
      ![WithLp.toLp 2 (![1, 1, 1, 1, 1] : Fin 5 → ℝ),
        WithLp.toLp 2 (![2, 1, -1, -2, 0] : Fin 5 → ℝ),
        WithLp.toLp 2 (![0, 2, 1, -1, -2] : Fin 5 → ℝ)]
    have hv_indep : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : (∑ i : Fin 3, c i • v i).ofLp 0 = 0 := by rw [hc]; rfl
      have h2 : (∑ i : Fin 3, c i • v i).ofLp 2 = 0 := by rw [hc]; rfl
      have h4 : (∑ i : Fin 3, c i • v i).ofLp 4 = 0 := by rw [hc]; rfl
      simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0 h2 h4
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 5)) := Submodule.span ℝ (Set.range v)
    have hU_dim : Module.finrank ℝ U = 3 := by
      rw [finrank_span_eq_card hv_indep, Fintype.card_fin]
    have hU_pos : ∀ x ∈ U, x ≠ 0 → 0 < ⟪x, A.toEuclideanLin x⟫_ℝ := by
      intro x hx hx0
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, rfl⟩
      have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_contra! h
        apply hx0
        rw [Fin.sum_univ_three, h.1, h.2.1, h.2.2]
        simp
      have hquad :
          ⟪∑ i : Fin 3, c i • v i, A.toEuclideanLin (∑ i : Fin 3, c i • v i)⟫_ℝ =
            10 * c 0 ^ 2 + 6 * c 1 ^ 2 + 4 * c 1 * c 2 + 6 * c 2 ^ 2 := by
        rw [c5_toEuclideanLin_inner, c5_quad_form]
        simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue]
        ring
      rw [hquad]
      have hsq : 10 * c 0 ^ 2 + 6 * c 1 ^ 2 + 4 * c 1 * c 2 + 6 * c 2 ^ 2 =
          10 * c 0 ^ 2 + 4 * c 1 ^ 2 + 4 * c 2 ^ 2 + 2 * (c 1 + c 2) ^ 2 := by ring
      rw [hsq]
      rcases hne with h0 | h1 | h2
      · have : 0 < c 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 1 + c 2)]
      · have : 0 < c 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 2), sq_nonneg (c 1 + c 2)]
      · have : 0 < c 2 ^ 2 := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 1 + c 2)]
    let s : Finset (Fin (Fintype.card (Fin 5))) :=
      Finset.univ.filter fun i ↦ hA.eigenvalues₀ i ≤ 0
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 5)) := b.spanIndices (s : Set _)
    have hW_nonpos : ∀ x ∈ W, ⟪x, A.toEuclideanLin x⟫_ℝ ≤ 0 := by
      intro x hx
      have hinner_eq : ⟪x, A.toEuclideanLin x⟫_ℝ =
          ∑ i : Fin (Fintype.card (Fin 5)), hA.eigenvalues₀ i * (b.repr x i) ^ 2 := by
        rw [← b.repr.inner_map_map x (A.toEuclideanLin x), PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbi : A.toEuclideanLin (b i) = hA.eigenvalues₀ i • b i :=
          hT.apply_eigenvectorBasis finrank_euclideanSpace i
        have hcoord : b.repr (A.toEuclideanLin x) i = hA.eigenvalues₀ i * b.repr x i := by
          rw [b.repr_apply_apply, (hT (b i) x).symm, hbi, inner_smul_left, RCLike.conj_to_real,
            ← b.repr_apply_apply]
        rw [RCLike.inner_apply', RCLike.conj_to_real, hcoord]
        ring
      rw [hinner_eq]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · have hle0 : hA.eigenvalues₀ i ≤ 0 := by simpa [s] using hi
        exact mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _)
      · rw [b.repr_eq_zero_of_mem_spanIndices hx hi, sq, mul_zero, mul_zero]
    have hdisj : Disjoint U W := by
      rw [Submodule.disjoint_def]
      intro x hxU hxW
      by_contra hx0
      linarith [hU_pos x hxU hx0, hW_nonpos x hxW]
    have hW_dim : Module.finrank ℝ W = s.card := b.finrank_spanIndices s
    have hsum_le : Module.finrank ℝ U + Module.finrank ℝ W ≤ 5 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h
      have hle' :
          Module.finrank ℝ ↥(U ⊔ W) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) :=
        Submodule.finrank_le (U ⊔ W)
      rw [finrank_euclideanSpace, Fintype.card_fin] at hle'
      omega
    have hcard_le : #{i : Fin 5 | hA.eigenvalues i ≤ 0} ≤ 2 := by
      rw [hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ x ≤ 0)]
      change s.card ≤ 2
      omega
    rw [(SimpleGraph.cycleGraph 5).adjInertiaBound_def]
    exact (min_le_right _ _).trans hcard_le
  exact le_antisymm hle hge

/-- Complement coloring number of $C_5$ (`main.tex:583`):
$\chi(\overline{C_5}) = 3$, whereas $\beta(C_5) = 2$. -/
theorem compl_cycleGraph_five_chromaticNumber :
    ((SimpleGraph.cycleGraph 5)ᶜ).chromaticNumber = 3 ∧
      ¬ ((SimpleGraph.cycleGraph 5)ᶜ).Colorable 2 ∧
      ((SimpleGraph.cycleGraph 5)ᶜ).Colorable 3 := by
  have hnot2 : ¬ ((SimpleGraph.cycleGraph 5)ᶜ).Colorable 2 := by
    rintro ⟨c⟩
    have h02 : ((SimpleGraph.cycleGraph 5)ᶜ).Adj 0 2 := by
      rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
      decide
    have h24 : ((SimpleGraph.cycleGraph 5)ᶜ).Adj 2 4 := by
      rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
      decide
    have h41 : ((SimpleGraph.cycleGraph 5)ᶜ).Adj 4 1 := by
      rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
      decide
    have h13 : ((SimpleGraph.cycleGraph 5)ᶜ).Adj 1 3 := by
      rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
      decide
    have h30 : ((SimpleGraph.cycleGraph 5)ᶜ).Adj 3 0 := by
      rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
      decide
    have c02 := c.valid h02
    have c24 := c.valid h24
    have c41 := c.valid h41
    have c13 := c.valid h13
    have c30 := c.valid h30
    omega
  have hcol3 : ((SimpleGraph.cycleGraph 5)ᶜ).Colorable 3 := by
    let col : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj ↦ ?_⟩
    rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;>
      first
      | exact False.elim (by revert hadj; decide)
      | decide
  have hchr : ((SimpleGraph.cycleGraph 5)ᶜ).chromaticNumber = 3 :=
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcol3, hnot2⟩
  exact ⟨hchr, hnot2, hcol3⟩

/-- Adjacency predicate for the $6$-vertex `C_5 + apex` counterexample (`main.tex:588`):
vertices `0..4` form a $5$-cycle and vertex `5` is adjacent to all five cycle vertices. -/
def c5ApexAdjBool (u v : Fin 6) : Bool :=
  (u != v) &&
    ((u == 5) || (v == 5) ||
      ((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val))

/-- Definitional unfolding of `Arxiv261120957.c5ApexAdjBool`. -/
theorem c5ApexAdjBool_def (u v : Fin 6) :
    c5ApexAdjBool u v =
      ((u != v) &&
        ((u == 5) || (v == 5) ||
          ((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val))) := rfl

/-- The $6$-vertex graph consisting of $C_5$ on `{0, 1, 2, 3, 4}` and an apex vertex `5` adjacent
to all cycle vertices (`main.tex:588`). -/
def c5ApexGraph : SimpleGraph (Fin 6) where
  Adj u v := c5ApexAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `Arxiv261120957.c5ApexGraph`. -/
theorem c5ApexGraph_def :
    c5ApexGraph.Adj = fun u v ↦ c5ApexAdjBool u v = true := rfl

instance instDecidableRelC5ApexGraphAdj : DecidableRel c5ApexGraph.Adj :=
  fun u v ↦ Bool.decEq (c5ApexAdjBool u v) true

/-- Fractional LP vector for the `C_5 + apex` heuristic-skip counterexample (`main.tex:588`):
`1/2` on `0..4` and `0` on `5`. -/
noncomputable def c5ApexY : Fin 6 → ℝ :=
  fun i ↦ if i.val < 5 then 1 / 2 else 0

/-- Definitional unfolding of `Arxiv261120957.c5ApexY`. -/
theorem c5ApexY_def (i : Fin 6) :
    c5ApexY i = if i.val < 5 then 1 / 2 else 0 := rfl

/-- `c5ApexGraph` survives `Alg:GR` reduction at $q = 3$: `(⊤ : c5ApexGraph.Subgraph)` is
peeling-terminal and equals `qTruss c5ApexGraph 3`. -/
theorem c5ApexGraph_isPeelingTerminal :
    IsPeelingTerminal c5ApexGraph 3 ⊤ ∧ qTruss c5ApexGraph 3 = ⊤ := by
  have htruss : IsQTrussSubgraph c5ApexGraph 3 (⊤ : c5ApexGraph.Subgraph) := by
    rw [isQTrussSubgraph_iff]
    refine ⟨fun i _ ↦ ?_, fun i j hij ↦ ?_⟩
    · have hpair : ∀ (a b : Fin 6), a ≠ b →
          ({a, b} : Set (Fin 6)) ⊆ (⊤ : c5ApexGraph.Subgraph).neighborSet i →
          2 ≤ ((⊤ : c5ApexGraph.Subgraph).neighborSet i).ncard := fun a b hab hsub ↦ by
        have h2 : ({a, b} : Set (Fin 6)).ncard = 2 := Set.ncard_pair hab
        exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      fin_cases i
      · exact hpair 1 4 (by decide) fun x hx ↦ by
          rcases hx with rfl | rfl <;>
            · rw [SimpleGraph.Subgraph.neighborSet_top, SimpleGraph.mem_neighborSet,
                c5ApexGraph_def]
              decide
      · exact hpair 0 2 (by decide) fun x hx ↦ by
          rcases hx with rfl | rfl <;>
            · rw [SimpleGraph.Subgraph.neighborSet_top, SimpleGraph.mem_neighborSet,
                c5ApexGraph_def]
              decide
      · exact hpair 1 3 (by decide) fun x hx ↦ by
          rcases hx with rfl | rfl <;>
            · rw [SimpleGraph.Subgraph.neighborSet_top, SimpleGraph.mem_neighborSet,
                c5ApexGraph_def]
              decide
      · exact hpair 2 4 (by decide) fun x hx ↦ by
          rcases hx with rfl | rfl <;>
            · rw [SimpleGraph.Subgraph.neighborSet_top, SimpleGraph.mem_neighborSet,
                c5ApexGraph_def]
              decide
      · exact hpair 0 3 (by decide) fun x hx ↦ by
          rcases hx with rfl | rfl <;>
            · rw [SimpleGraph.Subgraph.neighborSet_top, SimpleGraph.mem_neighborSet,
                c5ApexGraph_def]
              decide
      · exact hpair 0 1 (by decide) fun x hx ↦ by
          rcases hx with rfl | rfl <;>
            · rw [SimpleGraph.Subgraph.neighborSet_top, SimpleGraph.mem_neighborSet,
                c5ApexGraph_def]
              decide
    · simp only [SimpleGraph.Subgraph.top_adj] at hij
      have hex : ∃ k : Fin 6, k ∈ (⊤ : c5ApexGraph.Subgraph).neighborSet i ∩
          (⊤ : c5ApexGraph.Subgraph).neighborSet j := by
        have hmem_nb : ∀ a b : Fin 6,
            b ∈ (⊤ : c5ApexGraph.Subgraph).neighborSet a ↔ c5ApexGraph.Adj a b :=
          fun a b ↦ by simp
        simp only [Set.mem_inter_iff, hmem_nb, c5ApexGraph_def]
        fin_cases i <;> fin_cases j <;>
          first
          | exact False.elim (by revert hij; decide)
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩
          | exact ⟨5, by decide⟩
      exact (Set.ncard_pos (Set.toFinite _)).mpr hex
  have hterm : IsPeelingTerminal c5ApexGraph 3 ⊤ :=
    isPeelingTerminal_iff_isQTrussSubgraph.mpr htruss
  have hq : qTruss c5ApexGraph 3 = ⊤ :=
    (eq_qTruss_of_reflTransGen_of_terminal Relation.ReflTransGen.refl hterm).symm
  exact ⟨hterm, hq⟩

/-- On the cycle prefix `W = {0, 1, 2, 3, 4}` of `c5ApexGraph`, the complement induced subgraph is
isomorphic to `SimpleGraph.cycleGraph 5`, so `spectralRankBound c5ApexGraph {0, 1, 2, 3, 4} = 2`. -/
theorem spectralRankBound_c5ApexGraph_cycle :
    let W : Finset (Fin 6) := {0, 1, 2, 3, 4}
    Nonempty ((c5ApexGraphᶜ.induce (W : Set (Fin 6))) ≃g SimpleGraph.cycleGraph 5) ∧
      spectralRankBound c5ApexGraph W = 2 := by
  intro W
  have hmem : ∀ i : Fin 5, (⟨i.val, by omega⟩ : Fin 6) ∈ (W : Set (Fin 6)) := fun i ↦ by
    fin_cases i <;> simp [W]
  let f : ↥(W : Set (Fin 6)) → Fin 5 := fun x ↦
    3 * ⟨x.1.val % 5, Nat.mod_lt _ (by decide)⟩
  let g : Fin 5 → ↥(W : Set (Fin 6)) := fun i ↦
    ⟨⟨(2 * i).val, by omega⟩, hmem (2 * i)⟩
  let e0 : SimpleGraph.cycleGraph 5 ≃g (c5ApexGraphᶜ.induce (W : Set (Fin 6))) :=
    { toFun := g
      invFun := f
      left_inv := fun i ↦ by
        fin_cases i <;> (apply Fin.ext; dsimp [f, g])
      right_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩
        fin_cases x
        · apply Subtype.ext; apply Fin.ext; dsimp [f, g]
        · apply Subtype.ext; apply Fin.ext; dsimp [f, g]
        · apply Subtype.ext; apply Fin.ext; dsimp [f, g]
        · apply Subtype.ext; apply Fin.ext; dsimp [f, g]
        · apply Subtype.ext; apply Fin.ext; dsimp [f, g]
        · exact False.elim (by revert hx; decide)
      map_rel_iff' := by
        intro i j
        simp only [SimpleGraph.induce_adj, SimpleGraph.compl_adj, Equiv.coe_fn_mk, g,
          c5ApexGraph_def]
        fin_cases i <;> fin_cases j <;> decide }
  let e := e0.symm
  refine ⟨⟨e⟩, ?_⟩
  rw [spectralRankBound_def, adjInertiaBound_congr e, adjInertiaBound_cycleGraph_five]

/-- Heuristic-skip counterexample (`main.tex:588`): `(c5ApexY, 5/6)` is feasible in the base LP
of `c5ApexGraph` at $q = 3$, satisfies the pairwise skip filter `c5ApexY 3 + c5ApexY 4 ≤ 1`, and
strictly violates both the unscaled cut `\eqref{sb-cut}` and the scaled cut `\eqref{sb-cut-scaled}`
on `{0, 1, 2, 3, 4}` (since $5/2 > 2$ and $5/2 > 2 \cdot (5/6)$). -/
theorem c5Apex_heuristic_skip_witness :
    let W : Finset (Fin 6) := {0, 1, 2, 3, 4}
    FixedSizeLPFeasible c5ApexGraph 3 c5ApexY (5 / 6) ∧
      c5ApexY 3 + c5ApexY 4 ≤ 1 ∧
      spectralRankBound c5ApexGraph W = 2 ∧
      (spectralRankBound c5ApexGraph W : ℝ) < ∑ i ∈ W, c5ApexY i ∧
      (spectralRankBound c5ApexGraph W : ℝ) * (5 / 6) < ∑ i ∈ W, c5ApexY i := by
  intro W
  have hlp : FixedSizeLPFeasible c5ApexGraph 3 c5ApexY (5 / 6) := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, by norm_num⟩
    · have hnb : (c5ApexGraph.neighborFinset i).sum c5ApexY =
          ∑ j : Fin 6, if c5ApexGraph.Adj i j then c5ApexY j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
      rw [hnb]
      fin_cases i <;> simp [c5ApexY, Fin.sum_univ_six, c5ApexGraph, c5ApexAdjBool] <;> norm_num
    · simp [c5ApexY, Fin.sum_univ_six]
      norm_num
    · fin_cases i <;> simp [c5ApexY] <;> norm_num
  have hskip : c5ApexY 3 + c5ApexY 4 ≤ 1 := by
    simp [c5ApexY]
    norm_num
  have hβ : spectralRankBound c5ApexGraph W = 2 := spectralRankBound_c5ApexGraph_cycle.2
  have hsum : ∑ i ∈ W, c5ApexY i = 5 / 2 := by
    have hW : W = Finset.univ.filter fun i : Fin 6 ↦ i.val < 5 := by
      ext i; fin_cases i <;> simp [W]
    rw [hW, Finset.sum_filter, Fin.sum_univ_six]
    simp [c5ApexY]
    norm_num
  refine ⟨hlp, hskip, hβ, ?_, ?_⟩
  · rw [hβ, hsum]; norm_num
  · rw [hβ, hsum]; norm_num

end C5AndApex

/-! ### 3. Cauchy Interlacing Monotonicity, Safe Pruning, and Lifting (`main.tex:590-612`) -/

section MonotonicityPruningAndLifting

/-- **Cauchy interlacing monotonicity (`main.tex:592`)**: if $W_1 \subseteq W_2$, then
$\beta(H, W_1) \le \beta(H, W_2)$. -/
theorem spectralRankBound_mono {U : Type*} (H : SimpleGraph U) {W₁ W₂ : Finset U}
    (hW : W₁ ⊆ W₂) : spectralRankBound H W₁ ≤ spectralRankBound H W₂ := by
  rw [spectralRankBound_def, spectralRankBound_def]
  let f : (W₁ : Set U) ↪ (W₂ : Set U) :=
    ⟨fun x ↦ ⟨x.1, hW x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcomap : Hᶜ.induce (W₁ : Set U) = (Hᶜ.induce (W₂ : Set U)).comap f := by
    ext x y
    simp [f]
  rw [hcomap]
  exact (Hᶜ.induce (W₂ : Set U)).adjInertiaBound_comap_le f

/-- Monotonicity of $\beta_\ell = \beta(H, W_\ell)$ along prefix sets (`main.tex:592`):
$\ell_1 \le \ell_2 \implies \beta_{\ell_1} \le \beta_{\ell_2}$. -/
theorem spectralRankBound_prefixSet_mono {U : Type*} [Fintype U] (H : SimpleGraph U)
    (π : Fin (Fintype.card U) ≃ U) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    spectralRankBound H (prefixSet π ℓ₁) ≤ spectralRankBound H (prefixSet π ℓ₂) :=
  spectralRankBound_mono H (prefixSet_subset_of_le π hℓ)

/-- Safe unscaled pruning (`main.tex:594`): if $\ell \le j$ and $s_j \le \beta_\ell$, then
$s_j \le \beta_j$. -/
theorem safe_unscaled_pruning {U : Type*} [Fintype U] (H : SimpleGraph U)
    (π : Fin (Fintype.card U) ≃ U) (yBar : U → ℝ) {ℓ j : ℕ} (hℓj : ℓ ≤ j)
    (hs : ∑ i ∈ prefixSet π j, yBar i ≤ (spectralRankBound H (prefixSet π ℓ) : ℝ)) :
    ∑ i ∈ prefixSet π j, yBar i ≤ (spectralRankBound H (prefixSet π j) : ℝ) :=
  hs.trans (Nat.cast_le.mpr (spectralRankBound_prefixSet_mono H π hℓj))

/-- Safe scaled pruning (`main.tex:602`): if $\ell \le j$, $0 \le \bar z$, and
$s_j \le \beta_\ell \bar z$, then $s_j \le \beta_j \bar z$. -/
theorem safe_scaled_pruning {U : Type*} [Fintype U] (H : SimpleGraph U)
    (π : Fin (Fintype.card U) ≃ U) (yBar : U → ℝ) {zBar : ℝ} (hz : 0 ≤ zBar)
    {ℓ j : ℕ} (hℓj : ℓ ≤ j)
    (hs :
      ∑ i ∈ prefixSet π j, yBar i ≤ (spectralRankBound H (prefixSet π ℓ) : ℝ) * zBar) :
    ∑ i ∈ prefixSet π j, yBar i ≤ (spectralRankBound H (prefixSet π j) : ℝ) * zBar :=
  hs.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (spectralRankBound_prefixSet_mono H π hℓj)) hz)

/-- Dominance when $\beta_\ell = \beta_j$ for $\ell \le j$ (`main.tex:596`): for nonnegative $y$,
the later cut implies the earlier cut (both unscaled and $z$-scaled). -/
theorem cut_dominance_of_spectralRankBound_eq {U : Type*} [Fintype U] (H : SimpleGraph U)
    (π : Fin (Fintype.card U) ≃ U) {ℓ j : ℕ} (hℓj : ℓ ≤ j)
    (hβ : spectralRankBound H (prefixSet π ℓ) = spectralRankBound H (prefixSet π j))
    {y : U → ℝ} (hy : ∀ i : U, 0 ≤ y i) (z : ℝ) :
    ((∑ i ∈ prefixSet π j, y i ≤ (spectralRankBound H (prefixSet π j) : ℝ)) →
      ∑ i ∈ prefixSet π ℓ, y i ≤ (spectralRankBound H (prefixSet π ℓ) : ℝ)) ∧
    ((∑ i ∈ prefixSet π j, y i ≤ (spectralRankBound H (prefixSet π j) : ℝ) * z) →
      ∑ i ∈ prefixSet π ℓ, y i ≤ (spectralRankBound H (prefixSet π ℓ) : ℝ) * z) := by
  have hsum : ∑ i ∈ prefixSet π ℓ, y i ≤ ∑ i ∈ prefixSet π j, y i :=
    Finset.sum_le_sum_of_subset_of_nonneg (prefixSet_subset_of_le π hℓj) fun i _ _ ↦ hy i
  exact ⟨fun hj ↦ hsum.trans (hβ ▸ hj), fun hj ↦ hsum.trans (hβ ▸ hj)⟩

/-- Unscaled violation comparison (`main.tex:597-600`): if
$s_\ell - s_{\ell_1} \le \beta_\ell - \beta_{\ell_1}$, then
$s_\ell - \beta_\ell \le s_{\ell_1} - \beta_{\ell_1}$. -/
theorem unscaled_violation_comparison {s₁ s₂ : ℝ} {β₁ β₂ : ℕ}
    (h : s₂ - s₁ ≤ (β₂ : ℝ) - (β₁ : ℝ)) :
    s₂ - (β₂ : ℝ) ≤ s₁ - (β₁ : ℝ) := by
  linarith

/-- Scaled violation comparison (`main.tex:603-606`): if
$s_\ell - s_{\ell_1} \le (\beta_\ell - \beta_{\ell_1}) \bar z$, then
$s_\ell - \beta_\ell \bar z \le s_{\ell_1} - \beta_{\ell_1} \bar z$. -/
theorem scaled_violation_comparison {s₁ s₂ zBar : ℝ} {β₁ β₂ : ℕ}
    (h : s₂ - s₁ ≤ ((β₂ : ℝ) - (β₁ : ℝ)) * zBar) :
    s₂ - (β₂ : ℝ) * zBar ≤ s₁ - (β₁ : ℝ) * zBar := by
  linarith

/-- Counterexample (`main.tex:594`): independently certified upper bounds
$\hat b_\ell \ge \beta_\ell$ need not be monotone, and an uncertified upper bound $\hat b_\ell$
need not give a safe pruning threshold for later prefixes. -/
theorem nonmonotone_upper_bound_witness :
    let H : SimpleGraph (Fin 2) := ⊥
    let π := finCongr (Fintype.card_fin 2)
    let bHat : ℕ → ℕ := fun ℓ ↦ if ℓ ≤ 1 then 3 else 2
    spectralRankBound H (prefixSet π 1) ≤ bHat 1 ∧
      spectralRankBound H (prefixSet π 2) ≤ bHat 2 ∧
      bHat 2 < bHat 1 := by
  intro H π bHat
  have h1 : spectralRankBound H (prefixSet π 1) ≤ 1 :=
    (spectralRankBound_le_card H _).trans (by
      have hsub : prefixSet π 1 ⊆ {0} := by
        intro x hx
        rw [mem_prefixSet_iff] at hx
        fin_cases x
        · simp
        · exfalso
          simp [π] at hx
      simpa using Finset.card_le_card hsub)
  have h2 : spectralRankBound H (prefixSet π 2) ≤ 2 :=
    (spectralRankBound_le_card H _).trans (by
      simpa using (prefixSet π 2).card_le_univ)
  refine ⟨h1.trans (by simp [bHat]), h2.trans (by simp [bHat]), by simp [bHat]⟩

/-- Counterexample (`main.tex:607`): when $\bar z < 1$, the unscaled pruning threshold
$s_j \le \beta_\ell$ does not certify nonviolation of the $z$-scaled cut $s_j \le \beta_j \bar z$.
On `C_5` at $q = 3$ with $\bar y \equiv 2/5$ and $\bar z = 2/3$, we have
$s_5 = 2 \le \beta_2 = 2$, yet $s_5 > \beta_5 \bar z = 4/3$. -/
theorem unscaled_pruning_invalid_for_scaled_witness :
    let H := SimpleGraph.cycleGraph 5
    let π := finCongr (Fintype.card_fin 5)
    let yBar : Fin 5 → ℝ := fun _ ↦ 2 / 5
    let zBar : ℝ := 2 / 3
    FixedSizeLPFeasible H 3 yBar zBar ∧
      zBar < 1 ∧
      ∑ i ∈ prefixSet π 5, yBar i ≤ (spectralRankBound H (prefixSet π 2) : ℝ) ∧
      (spectralRankBound H (prefixSet π 5) : ℝ) * zBar < ∑ i ∈ prefixSet π 5, yBar i := by
  intro H π yBar zBar
  have hlp : FixedSizeLPFeasible H 3 yBar zBar := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ by norm_num [yBar], by norm_num [zBar]⟩
    · have hcard2 : (H.neighborFinset i).card = 2 := by
        fin_cases i <;> decide
      simp [yBar, Finset.sum_const, hcard2]
      norm_num
    · simp [yBar, zBar]
      norm_num
  have hW5 : prefixSet π 5 = Finset.univ := by
    ext i; fin_cases i <;> simp [prefixSet, π]
  have hsum5 : ∑ i ∈ prefixSet π 5, yBar i = 2 := by
    rw [hW5]
    simp [yBar]
    norm_num
  have hW2 : prefixSet π 2 = {0, 1} := by
    ext i; fin_cases i <;> simp [prefixSet, π]
  have hβ2 : spectralRankBound H (prefixSet π 2) = 2 := by
    apply le_antisymm
    · rw [hW2]
      exact (spectralRankBound_le_card H _).trans (by decide)
    · rw [hW2, spectralRankBound_def]
      have h0 : (0 : Fin 5) ∈ (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by simp
      have h1 : (1 : Fin 5) ∈ (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by simp
      let pair01 : Finset (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := {⟨0, h0⟩, ⟨1, h1⟩}
      have hind : (Hᶜ.induce (({0, 1} : Finset (Fin 5)) : Set (Fin 5))).IsIndepSet
          (pair01 : Set (({0, 1} : Finset (Fin 5)) : Set (Fin 5))) := by
        intro u hu v hv hne hadj
        simp only [pair01, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · simp only [SimpleGraph.induce_adj, SimpleGraph.compl_adj, H,
            SimpleGraph.cycleGraph_adj] at hadj
          exact hadj.2 (by decide)
        · simp only [SimpleGraph.induce_adj, SimpleGraph.compl_adj, H,
            SimpleGraph.cycleGraph_adj] at hadj
          exact hadj.2 (by decide)
        · exact absurd rfl hne
      have hcard : pair01.card = 2 := by
        rw [Finset.card_pair]
        intro heq
        exact (by decide : (0 : Fin 5) ≠ 1) (congrArg Subtype.val heq)
      have h2 : 2 ≤ (Hᶜ.induce (({0, 1} : Finset (Fin 5)) : Set (Fin 5))).indepNum := by
        simpa [hcard] using hind.card_le_indepNum
      exact h2.trans (Hᶜ.induce _).indepNum_le_adjInertiaBound
  have hβ5 : spectralRankBound H (prefixSet π 5) = 2 := by
    rw [hW5, spectralRankBound_def]
    let e1 : (Hᶜ.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))) ≃g Hᶜ :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by simp }
    let e2 : Hᶜ ≃g H :=
      { toFun := fun x ↦ 2 * x
        invFun := fun x ↦ 3 * x
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun x ↦ by fin_cases x <;> rfl
        map_rel_iff' := by
          intro x y
          fin_cases x <;> fin_cases y <;>
            · simp only [H, SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
              decide }
    rw [adjInertiaBound_congr (e1.trans e2)]
    exact adjInertiaBound_cycleGraph_five
  refine ⟨hlp, by norm_num [zBar], ?_, ?_⟩
  · rw [hsum5, hβ2]
    norm_num
  · rw [hsum5, hβ5]
    norm_num [zBar]

/-- Bounded-degree vertex insertion (`main.tex:610`): if $\omega(H[W]) \le r$ ($r \ge 1$) and
$|N_H(v) \cap W| \le r - 1$, then $\omega(H[W \cup \{v\}]) \le r$. -/
theorem cliqueNum_induce_insert_le {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {W : Finset U} {v : U} {r : ℕ}
    (hr1 : 1 ≤ r) (hW : (H.induce (W : Set U)).cliqueNum ≤ r)
    (hdeg : (H.neighborFinset v ∩ W).card ≤ r - 1) :
    (H.induce ((insert v W : Finset U) : Set U)).cliqueNum ≤ r := by
  have hr_cast : ((H.induce ((insert v W : Finset U) : Set U)).cliqueNum : ℝ) ≤ (r : ℝ) := by
    rw [rank_certificate_iff]
    intro C hC
    by_cases hvC : v ∈ C
    · have hsub : (C ∩ insert v W).erase v ⊆ H.neighborFinset v ∩ W := by
        intro w hw
        rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert] at hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        refine ⟨hC (Finset.mem_coe.mpr hvC) (Finset.mem_coe.mpr hw.2.1) hw.1.symm, ?_⟩
        exact hw.2.2.resolve_left hw.1
      have hcard_le : (C ∩ insert v W).card ≤ r := by
        by_cases hv_mem : v ∈ C ∩ insert v W
        · have h1 : (C ∩ insert v W).card = ((C ∩ insert v W).erase v).card + 1 :=
            (Finset.card_erase_add_one hv_mem).symm
          have h2 : ((C ∩ insert v W).erase v).card ≤ r - 1 :=
            (Finset.card_le_card hsub).trans hdeg
          omega
        · exact False.elim (hv_mem (Finset.mem_inter.mpr ⟨hvC, Finset.mem_insert_self v W⟩))
      exact_mod_cast hcard_le
    · have hinter : C ∩ insert v W = C ∩ W := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert]
        refine ⟨fun ⟨hwC, hw⟩ ↦ ⟨hwC, hw.resolve_left fun h ↦ hvC (h ▸ hwC)⟩,
          fun ⟨hwC, hwW⟩ ↦ ⟨hwC, Or.inr hwW⟩⟩
      rw [hinter]
      exact_mod_cast (card_inter_le_cliqueNum_induce (H := H) (W := W) hC).trans hW
  exact Nat.cast_le.mp hr_cast

/-- Lifted rank cuts using any certified bound $r \ge \omega(H[W])$ (`main.tex:612`, in
particular $r = \beta(H, W)$): for an independent set $L \subseteq \{i \in W : d_i < r - 1\}$ with
$d_i = |N_H(i) \cap W|$, both the $z$-scaled and unscaled lifted cuts are valid ($q \ge 1$). -/
theorem certifiedRankLifting_validCuts {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {q r : ℕ} (hq : 1 ≤ q) (hr1 : 1 ≤ r)
    {W L : Finset U} (hW : (H.induce (W : Set U)).cliqueNum ≤ r)
    (hL_sub : L ⊆ W.filter fun i ↦ (H.neighborFinset i ∩ W).card < r - 1)
    (hL_indep : H.IsIndepSet (L : Set U)) :
    (∀ y z, FixedSizeIntFeasible H q y z →
      ∑ i ∈ W,
          (if i ∈ L then ((r - (H.neighborFinset i ∩ W).card : ℕ) : ℝ) else 1) * y i ≤
        (r : ℝ) * z) ∧
    (∀ y z, FixedSizeIntFeasible H q y z →
      ∑ i ∈ W,
          (if i ∈ L then ((r - (H.neighborFinset i ∩ W).card : ℕ) : ℝ) else 1) * y i ≤
        (r : ℝ)) := by
  let a : ℕ := r - 1
  have ha : a + 1 = r := Nat.sub_add_cancel hr1
  have hW' : (H.induce (W : Set U)).cliqueNum ≤ a + 1 := ha ▸ hW
  have hL_sub' : L ⊆ W.filter fun i ↦ (H.neighborFinset i ∩ W).card < a := hL_sub
  refine ⟨fun y z hfeas ↦ ?_, fun y z hfeas ↦ ?_⟩
  · simpa [a, ha] using rankLifting_validScaledCut hq hW' hL_sub' hL_indep hfeas
  · simpa [a, ha] using rankLifting_validUnscaledCut hq hW' hL_sub' hL_indep hfeas

/-- Lifted spectral rank cuts with $r = \beta(H, W)$ (`main.tex:612`) for nonempty $W$ and
$q \ge 1$. -/
theorem spectralRankLifting_validScaledCut {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q)
    {W L : Finset U} (hWne : W.Nonempty)
    (hL_sub : L ⊆ W.filter fun i ↦
      (H.neighborFinset i ∩ W).card < spectralRankBound H W - 1)
    (hL_indep : H.IsIndepSet (L : Set U)) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ i ∈ W,
        (if i ∈ L then ((spectralRankBound H W - (H.neighborFinset i ∩ W).card : ℕ) : ℝ)
          else 1) * y i ≤
      (spectralRankBound H W : ℝ) * z :=
  (certifiedRankLifting_validCuts H hq (one_le_spectralRankBound_of_nonempty H hWne)
    (cliqueNum_induce_le_spectralRankBound H W) hL_sub hL_indep).1 y z hfeas

/-- Unscaled lifted spectral rank cut with $r = \beta(H, W)$ (`main.tex:612`) for nonempty $W$ and
$q \ge 1$. -/
theorem spectralRankLifting_validUnscaledCut {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q)
    {W L : Finset U} (hWne : W.Nonempty)
    (hL_sub : L ⊆ W.filter fun i ↦
      (H.neighborFinset i ∩ W).card < spectralRankBound H W - 1)
    (hL_indep : H.IsIndepSet (L : Set U)) {y : U → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible H q y z) :
    ∑ i ∈ W,
        (if i ∈ L then ((spectralRankBound H W - (H.neighborFinset i ∩ W).card : ℕ) : ℝ)
          else 1) * y i ≤
      (spectralRankBound H W : ℝ) :=
  (certifiedRankLifting_validCuts H hq (one_le_spectralRankBound_of_nonempty H hWne)
    (cliqueNum_induce_le_spectralRankBound H W) hL_sub hL_indep).2 y z hfeas

end MonotonicityPruningAndLifting

/-! ### 4. Non-Selected Vertex Inequalities (`sec:nonSelected`) -/

section NonSelectedVertexCuts

/-- $y_i = 1$ forcing remark (`main.tex:618`): if `(y, z)` is LP feasible at $q \ge 1$ and
$y_i = 1$, then $z = 1$, $\sum_{j \in U} y_j = q$, and every other vertex $j \ne i$ with
$y_j > 0$ is adjacent to $i$ in $H$. -/
theorem fixedSizeLPFeasible_eq_one_forcing {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeLPFeasible H q y z) {i : U} (hyi : y i = 1) :
    z = 1 ∧ (∑ j : U, y j = (q : ℝ)) ∧ ∀ j : U, j ≠ i → 0 < y j → H.Adj i j := by
  classical
  have hy_bounds := fixedSizeLPFeasible_zero_le_and_le_z hfeas hq
  have hz_le : z ≤ 1 := hfeas.2.2.2.2
  have hz_ge : 1 ≤ z := hyi ▸ (hy_bounds i).2
  have hz : z = 1 := le_antisymm hz_le hz_ge
  have hsum : ∑ j : U, y j = (q : ℝ) := by
    rw [hfeas.2.1, hz, mul_one]
  refine ⟨hz, hsum, fun j hji hyj ↦ ?_⟩
  by_contra hnadj
  have hsub : insert j (H.neighborFinset i) ⊆ Finset.univ.erase i := by
    intro k hk
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hk
    rw [Finset.mem_erase]
    rcases hk with rfl | hik
    · exact ⟨hji, Finset.mem_univ k⟩
    · exact ⟨hik.ne.symm, Finset.mem_univ k⟩
  have hj_not : j ∉ H.neighborFinset i := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hnadj
  have hsum_le :
      y j + ∑ k ∈ H.neighborFinset i, y k ≤ ∑ k ∈ Finset.univ.erase i, y k := by
    rw [← Finset.sum_insert hj_not]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hy_bounds k).1
  have herase : ∑ k ∈ Finset.univ.erase i, y k = (q : ℝ) - 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum, hyi]
  have hdeg := hfeas.1 i
  rw [hyi, mul_one] at hdeg
  linarith

/-- Positive-LP-value candidate set
$P = \{i \in U \setminus S : \bar y_i > 0, |N_H(i) \cap S| \ge b\}$ (`main.tex:622`). -/
noncomputable def nsvSetP {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (S : Finset U) (b : ℕ) (yBar : U → ℝ) : Finset U :=
  Finset.univ.filter fun i ↦ i ∉ S ∧ 0 < yBar i ∧ b ≤ (H.neighborFinset i ∩ S).card

/-- Definitional unfolding of `Arxiv261120957.nsvSetP`. -/
theorem nsvSetP_def {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (S : Finset U) (b : ℕ) (yBar : U → ℝ) :
    nsvSetP H S b yBar =
      Finset.univ.filter
        fun i ↦ i ∉ S ∧ 0 < yBar i ∧ b ≤ (H.neighborFinset i ∩ S).card :=
  rfl

/-- Membership characterization for `Arxiv261120957.nsvSetP`. -/
@[simp, grind =]
theorem mem_nsvSetP_iff {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {S : Finset U} {b : ℕ} {yBar : U → ℝ} {i : U} :
    i ∈ nsvSetP H S b yBar ↔
      i ∉ S ∧ 0 < yBar i ∧ b ≤ (H.neighborFinset i ∩ S).card := by
  simp [nsvSetP_def]

/-- Zero-LP-value candidate set
$R = \{i \in U \setminus S : \bar y_i = 0, |N_H(i) \cap S| \ge b\}$ (`main.tex:623`). -/
noncomputable def nsvSetR {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (S : Finset U) (b : ℕ) (yBar : U → ℝ) : Finset U :=
  Finset.univ.filter fun i ↦ i ∉ S ∧ yBar i = 0 ∧ b ≤ (H.neighborFinset i ∩ S).card

/-- Definitional unfolding of `Arxiv261120957.nsvSetR`. -/
theorem nsvSetR_def {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (S : Finset U) (b : ℕ) (yBar : U → ℝ) :
    nsvSetR H S b yBar =
      Finset.univ.filter
        fun i ↦ i ∉ S ∧ yBar i = 0 ∧ b ≤ (H.neighborFinset i ∩ S).card :=
  rfl

/-- Membership characterization for `Arxiv261120957.nsvSetR`. -/
@[simp, grind =]
theorem mem_nsvSetR_iff {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {S : Finset U} {b : ℕ} {yBar : U → ℝ} {i : U} :
    i ∈ nsvSetR H S b yBar ↔
      i ∉ S ∧ yBar i = 0 ∧ b ≤ (H.neighborFinset i ∩ S).card := by
  simp [nsvSetR_def]

/-- `nsvSetP` and `nsvSetR` are disjoint. -/
theorem disjoint_nsvSetP_nsvSetR {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (S : Finset U) (b : ℕ) (yBar : U → ℝ) :
    Disjoint (nsvSetP H S b yBar) (nsvSetR H S b yBar) := by
  rw [Finset.disjoint_left]
  intro i hiP hiR
  rw [mem_nsvSetP_iff] at hiP
  rw [mem_nsvSetR_iff] at hiR
  linarith

/-- **Proposition `prop:nonselected-validity`** (`\eqref{nsv-scaled}`): under $\bar y \ge 0$,
$b \ge \omega(H[S])$, $c \ge \omega(H[P])$, and $q > b + c$, the scaled non-selected vertex
inequality $(y(S) - (b - 1) z)(q - b - c) \le y(R)$ is valid for every mixed-binary feasible
solution $(y, z)$ of the fixed-size formulation. -/
theorem nonselected_validity {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q b c : ℕ} {S : Finset U} {yBar : U → ℝ}
    (hyBar : ∀ i : U, 0 ≤ yBar i) (hb : (H.induce (S : Set U)).cliqueNum ≤ b)
    (hc : (H.induce (nsvSetP H S b yBar : Set U)).cliqueNum ≤ c) (hbcq : b + c < q)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) :
    ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ≤
      ∑ i ∈ nsvSetR H S b yBar, y i := by
  have hq1 : 1 ≤ q := by omega
  have hdiff_pos : (0 : ℝ) ≤ (q : ℝ) - (b : ℝ) - (c : ℝ) := by
    have hq_ge : ((b + c : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hbcq.le
    push_cast at hq_ge
    linarith
  rcases (fixedSizeIntFeasible_iff hq1).mp hfeas with ⟨rfl, rfl⟩ | ⟨C, hC, rfl, rfl⟩
  · simp
  · have hy_nonneg : ∀ i : U, 0 ≤ if i ∈ C then (1 : ℝ) else 0 := fun i ↦ by
      split_ifs <;> norm_num
    have hR_nonneg : 0 ≤ ∑ i ∈ nsvSetR H S b yBar, (if i ∈ C then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ ↦ hy_nonneg i
    have hCS_le : (C ∩ S).card ≤ b :=
      (card_inter_le_cliqueNum_induce (H := H) (W := S) hC.isClique).trans hb
    have hsumS : ∑ i ∈ S, (if i ∈ C then (1 : ℝ) else 0) = ((C ∩ S).card : ℝ) := by
      simp [Finset.inter_comm]
    rcases Nat.lt_or_eq_of_le hCS_le with hlt | heq
    · have hcast : ((C ∩ S).card : ℝ) ≤ (b : ℝ) - 1 := by
        have : ((C ∩ S).card : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        linarith
      rw [hsumS, mul_one]
      have hlhs :
          (((C ∩ S).card : ℝ) - ((b : ℝ) - 1)) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hdiff_pos
      exact hlhs.trans hR_nonneg
    · have hsub_PR : C \ S ⊆ nsvSetP H S b yBar ∪ nsvSetR H S b yBar := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        have hS_sub : C ∩ S ⊆ H.neighborFinset i ∩ S := by
          intro j hj
          rw [Finset.mem_inter] at hj
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          have hij : i ≠ j := fun h ↦ hi.2 (h ▸ hj.2)
          exact ⟨hC.isClique (Finset.mem_coe.mpr hi.1) (Finset.mem_coe.mpr hj.1) hij, hj.2⟩
        have hdeg_ge : b ≤ (H.neighborFinset i ∩ S).card :=
          heq ▸ Finset.card_le_card hS_sub
        rw [Finset.mem_union, mem_nsvSetP_iff, mem_nsvSetR_iff]
        rcases eq_or_lt_of_le (hyBar i) with hy0 | hypos
        · exact Or.inr ⟨hi.2, hy0.symm, hdeg_ge⟩
        · exact Or.inl ⟨hi.2, hypos, hdeg_ge⟩
      have hC_split : (C ∩ S).card + (C \ S).card = C.card := Finset.card_inter_add_card_sdiff C S
      have hCsdiff_card : (C \ S).card = q - b := by
        rw [hC.card_eq, heq] at hC_split
        omega
      have hCP_le : (C ∩ nsvSetP H S b yBar).card ≤ c :=
        (card_inter_le_cliqueNum_induce (H := H) (W := nsvSetP H S b yBar) hC.isClique).trans hc
      have hsub_inter : C \ S ⊆
          (C ∩ nsvSetP H S b yBar) ∪ (C ∩ nsvSetR H S b yBar) := by
        intro i hi
        have hiPR := hsub_PR hi
        rw [Finset.mem_sdiff] at hi
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
        rcases Finset.mem_union.mp hiPR with hiP | hiR
        · exact Or.inl ⟨hi.1, hiP⟩
        · exact Or.inr ⟨hi.1, hiR⟩
      have hcard_union : (C \ S).card ≤
          (C ∩ nsvSetP H S b yBar).card + (C ∩ nsvSetR H S b yBar).card :=
        (Finset.card_le_card hsub_inter).trans (Finset.card_union_le _ _)
      have hCR_ge : q - b - c ≤ (C ∩ nsvSetR H S b yBar).card := by omega
      have hsumR : ∑ i ∈ nsvSetR H S b yBar, (if i ∈ C then (1 : ℝ) else 0) =
          ((C ∩ nsvSetR H S b yBar).card : ℝ) := by
        simp [Finset.inter_comm]
      rw [hsumS, hsumR, mul_one]
      have hcast_S : ((C ∩ S).card : ℝ) = (b : ℝ) := by exact_mod_cast heq
      have hcast_R : ((q - b - c : ℕ) : ℝ) ≤ ((C ∩ nsvSetR H S b yBar).card : ℝ) :=
        Nat.cast_le.mpr hCR_ge
      have hq_ge_bc : b + c ≤ q := hbcq.le
      have hcast_qbc : ((q - b - c : ℕ) : ℝ) = (q : ℝ) - (b : ℝ) - (c : ℝ) := by
        rw [Nat.sub_sub, Nat.cast_sub hq_ge_bc, Nat.cast_add]
        ring
      have hlhs_eq :
          (((C ∩ S).card : ℝ) - ((b : ℝ) - 1)) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) =
            (q : ℝ) - (b : ℝ) - (c : ℝ) := by
        rw [hcast_S]
        ring
      rw [hlhs_eq, ← hcast_qbc]
      exact hcast_R

/-- Unscaled non-selected vertex inequality `\eqref{nsv}` (`main.tex:643`), valid for $b \ge 1$
and mixed-binary feasible solutions. -/
theorem nonselected_unscaled_valid {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {q b c : ℕ} {S : Finset U} {yBar : U → ℝ}
    (hb1 : 1 ≤ b) (hyBar : ∀ i : U, 0 ≤ yBar i)
    (hb : (H.induce (S : Set U)).cliqueNum ≤ b)
    (hc : (H.induce (nsvSetP H S b yBar : Set U)).cliqueNum ≤ c) (hbcq : b + c < q)
    {y : U → ℝ} {z : ℝ} (hfeas : FixedSizeIntFeasible H q y z) :
    ((∑ i ∈ S, y i) - (b : ℝ) + 1) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ≤
      ∑ i ∈ nsvSetR H S b yBar, y i := by
  have hscaled := nonselected_validity hyBar hb hc hbcq hfeas
  have hz1 : z ≤ 1 := hfeas.2.2.2.2
  have hb1' : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
    linarith
  have hdiff_pos : (0 : ℝ) ≤ (q : ℝ) - (b : ℝ) - (c : ℝ) := by
    have : ((b + c : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hbcq.le
    push_cast at this
    linarith
  have hgap : 0 ≤ ((b : ℝ) - 1) * (1 - z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) :=
    mul_nonneg (mul_nonneg hb1' (sub_nonneg.mpr hz1)) hdiff_pos
  have hdiff : ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) -
      ((∑ i ∈ S, y i) - (b : ℝ) + 1) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) =
      ((b : ℝ) - 1) * (1 - z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) := by ring
  linarith

/-- Dominance of `\eqref{nsv-scaled}` over `\eqref{nsv}` (`main.tex:645`): when $b \ge 1$,
$z \le 1$, and $q > b + c$, the difference between their left-hand sides is
$(b - 1)(1 - z)(q - b - c) \ge 0$. -/
theorem nsv_scaled_dominates_unscaled {U : Type*} (S : Finset U) (b c q : ℕ) (y : U → ℝ)
    (z : ℝ) (hb1 : 1 ≤ b) (hz1 : z ≤ 1) (hbcq : b + c < q) :
    ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) -
        ((∑ i ∈ S, y i) - (b : ℝ) + 1) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) =
      ((b : ℝ) - 1) * (1 - z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ∧
    ((∑ i ∈ S, y i) - (b : ℝ) + 1) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ≤
      ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) := by
  have hdiff : ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) -
      ((∑ i ∈ S, y i) - (b : ℝ) + 1) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) =
      ((b : ℝ) - 1) * (1 - z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) := by ring
  have hb1' : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
    linarith
  have hz1' : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hqbc' : (0 : ℝ) ≤ (q : ℝ) - (b : ℝ) - (c : ℝ) := by
    have : ((b + c : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hbcq.le
    push_cast at this
    linarith
  have hnonneg :
      0 ≤ ((b : ℝ) - 1) * (1 - z) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) := by positivity
  exact ⟨hdiff, by linarith⟩

/-- Rank-cut violation under the separation condition $b \le a < \bar y(S)$ (`main.tex:645`): the
ordinary rank cut $y(S) \le b$ is already violated. -/
theorem nsv_separation_implies_rankCut_violated {U : Type*} (S : Finset U) {a b : ℕ}
    {yBar : U → ℝ} (hba : b ≤ a) (ha : (a : ℝ) < ∑ i ∈ S, yBar i) :
    (b : ℝ) < ∑ i ∈ S, yBar i :=
  lt_of_le_of_lt (Nat.cast_le.mpr hba) ha

/-- Restricted-set bound extension (`main.tex:647`): if $P_0 \subseteq P$ and
$\omega(H[P_0]) \le c_0$, then $\omega(H[P]) \le c_0 + |P \setminus P_0|$
(equivalently $c_0 + (|P| - |P_0|)$). -/
theorem cliqueNum_induce_le_of_subset {U : Type*} [DecidableEq U] (H : SimpleGraph U)
    {P₀ P : Finset U} (hsub : P₀ ⊆ P) {c₀ : ℕ}
    (hc₀ : (H.induce (P₀ : Set U)).cliqueNum ≤ c₀) :
    (H.induce (P : Set U)).cliqueNum ≤ c₀ + (P \ P₀).card ∧
      (H.induce (P : Set U)).cliqueNum ≤ c₀ + (P.card - P₀.card) := by
  have hcast :
      ((H.induce (P : Set U)).cliqueNum : ℝ) ≤ ((c₀ + (P \ P₀).card : ℕ) : ℝ) := by
    rw [rank_certificate_iff]
    intro C hC
    have hinter_sub : C ∩ P ⊆ (C ∩ P₀) ∪ (P \ P₀) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases hx0 : x ∈ P₀
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, hx0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.2, hx0⟩)
    have hcard : (C ∩ P).card ≤ c₀ + (P \ P₀).card := by
      calc (C ∩ P).card
          ≤ ((C ∩ P₀) ∪ (P \ P₀)).card := Finset.card_le_card hinter_sub
        _ ≤ (C ∩ P₀).card + (P \ P₀).card := Finset.card_union_le _ _
        _ ≤ (H.induce (P₀ : Set U)).cliqueNum + (P \ P₀).card :=
          Nat.add_le_add_right (card_inter_le_cliqueNum_induce hC) _
        _ ≤ c₀ + (P \ P₀).card := Nat.add_le_add_right hc₀ _
    exact_mod_cast hcard
  have hle : (H.induce (P : Set U)).cliqueNum ≤ c₀ + (P \ P₀).card := Nat.cast_le.mp hcast
  refine ⟨hle, ?_⟩
  rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub] at hle

/-- Counterexample (`main.tex:647`): using a bound $c_0 \ge \omega(H[P_0])$ on a strict subset
$P_0 \subseteq P$ instead of a bound $c \ge \omega(H[P])$ can fail to bound $\omega(H[P])$ and
invalidate `\eqref{nsv-scaled}`. On $K_3$ at $q = 3$ with $S = \{0\}$, $b = 1$, and
$\bar y \equiv 1/2$, we have $P = \{1, 2\}$, $P_0 = \{1\}$ gives $c_0 = 1 < \omega(H[P]) = 2$, and
the $3$-clique $\{0, 1, 2\}$ violates $(y(S) - (b - 1) z)(q - b - c_0) \le y(R)$. -/
theorem restricted_bound_insufficient_witness :
    let H : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := {0}
    let P₀ : Finset (Fin 3) := {1}
    let yBar : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let b : ℕ := 1
    let c₀ : ℕ := 1
    nsvSetP H S b yBar = {1, 2} ∧
      nsvSetR H S b yBar = ∅ ∧
      P₀ ⊆ nsvSetP H S b yBar ∧
      (H.induce (P₀ : Set (Fin 3))).cliqueNum ≤ c₀ ∧
      c₀ < (H.induce (nsvSetP H S b yBar : Set (Fin 3))).cliqueNum ∧
      ∃ y z, FixedSizeIntFeasible H 3 y z ∧
        ∑ i ∈ nsvSetR H S b yBar, y i <
          ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((3 : ℝ) - (b : ℝ) - (c₀ : ℝ)) := by
  intro H S P₀ yBar b c₀
  have hP : nsvSetP H S b yBar = {1, 2} := by
    ext i
    rw [mem_nsvSetP_iff]
    fin_cases i
    · simp [S]
    · refine Iff.intro (fun _ ↦ by simp) fun _ ↦ ?_
      refine ⟨by simp [S], by norm_num [yBar], ?_⟩
      have h0 : (0 : Fin 3) ∈ H.neighborFinset 1 ∩ S := by
        simp [H, S]
      exact Finset.one_le_card.mpr ⟨0, h0⟩
    · refine Iff.intro (fun _ ↦ by simp) fun _ ↦ ?_
      refine ⟨by simp [S], by norm_num [yBar], ?_⟩
      have h0 : (0 : Fin 3) ∈ H.neighborFinset 2 ∩ S := by
        simp [H, S]
      exact Finset.one_le_card.mpr ⟨0, h0⟩
  have hR : nsvSetR H S b yBar = ∅ := by
    ext i
    rw [mem_nsvSetR_iff]
    simp [yBar]
  have hP₀_sub : P₀ ⊆ nsvSetP H S b yBar := by rw [hP]; simp [P₀]
  have hc₀ : (H.induce (P₀ : Set (Fin 3))).cliqueNum ≤ c₀ := by
    calc (H.induce (P₀ : Set (Fin 3))).cliqueNum
        ≤ P₀.card := cliqueNum_induce_le_card H P₀
      _ = 1 := by simp [P₀]
  have hc_lt : c₀ < (H.induce (nsvSetP H S b yBar : Set (Fin 3))).cliqueNum := by
    rw [hP]
    have h1 : (1 : Fin 3) ∈ (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∈ (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
    let pairSet : Finset (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := {⟨1, h1⟩, ⟨2, h2⟩}
    have hcl : (H.induce (({1, 2} : Finset (Fin 3)) : Set (Fin 3))).IsClique
        (pairSet : Set (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
      intro u hu v hv huv
      simp only [SimpleGraph.induce_adj, H, SimpleGraph.top_adj, ne_eq]
      exact fun h ↦ huv (Subtype.ext h)
    have hcard : pairSet.card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val h)
    have hle : 2 ≤ (H.induce (({1, 2} : Finset (Fin 3)) : Set (Fin 3))).cliqueNum := by
      simpa [hcard] using hcl.card_le_cliqueNum
    omega
  have hfeas : FixedSizeIntFeasible H 3 (fun _ ↦ 1) 1 := by
    refine (fixedSizeIntFeasible_iff (by decide : 1 ≤ 3)).mpr
      (Or.inr ⟨Finset.univ, ⟨?_, by simp⟩, by simp, rfl⟩)
    intro u _ v _ huv
    exact huv
  refine ⟨hP, hR, hP₀_sub, hc₀, hc_lt, fun _ ↦ 1, 1, hfeas, ?_⟩
  rw [hR]
  simp [S, b, c₀]
  norm_num

/-- Redundancy of legacy `\eqref{nsv-legacy}` (`main.tex:650-653`): in the presence of the rank
cut $y(S) \le b$ and nonnegativity $y \ge 0$, $(y(S) - b)(q - b - c) \le y(R)$ always holds
whenever $q > b + c$. -/
theorem nsv_legacy_redundant {U : Type*} (S R : Finset U) (b c q : ℕ) {y : U → ℝ}
    (hy : ∀ i : U, 0 ≤ y i) (hbcq : b + c < q) (hrank : ∑ i ∈ S, y i ≤ (b : ℝ)) :
    ((∑ i ∈ S, y i) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ≤
      ∑ i ∈ R, y i := by
  have hqbc : (0 : ℝ) ≤ (q : ℝ) - (b : ℝ) - (c : ℝ) := by
    have : ((b + c : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hbcq.le
    push_cast at this
    linarith
  have hlhs : ((∑ i ∈ S, y i) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) - (c : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrank) hqbc
  have hrhs : 0 ≤ ∑ i ∈ R, y i := Finset.sum_nonneg fun i _ ↦ hy i
  exact hlhs.trans hrhs

/-- LP-violation witness for `\eqref{nsv-scaled}` (`main.tex:627-633`): on `c5ApexGraph` at
$q = 3$, the LP feasible point `(c5ApexY, 5/6)` with $S = \{0, 1, 2, 3, 4\}$,
$b = 2 = \omega(H[S])$, gives $P = \varnothing$ ($c = 0$), $R = \{5\}$, $b + c = 2 < 3$, and
strictly violates `\eqref{nsv-scaled}` since
$(5/2 - (2 - 1)(5/6))(3 - 2 - 0) = 5/3 > 0 = \bar y(R)$. -/
theorem c5Apex_nsv_violation_witness :
    let H := c5ApexGraph
    let S : Finset (Fin 6) := {0, 1, 2, 3, 4}
    let yBar := c5ApexY
    let zBar : ℝ := 5 / 6
    let b : ℕ := 2
    let c : ℕ := 0
    FixedSizeLPFeasible H 3 yBar zBar ∧
      (H.induce (S : Set (Fin 6))).cliqueNum ≤ b ∧
      nsvSetP H S b yBar = ∅ ∧
      (H.induce (nsvSetP H S b yBar : Set (Fin 6))).cliqueNum ≤ c ∧
      nsvSetR H S b yBar = {5} ∧
      b + c < 3 ∧
      ∑ i ∈ nsvSetR H S b yBar, yBar i <
        ((∑ i ∈ S, yBar i) - ((b : ℝ) - 1) * zBar) * ((3 : ℝ) - (b : ℝ) - (c : ℝ)) := by
  intro H S yBar zBar b c
  have hskip := c5Apex_heuristic_skip_witness
  dsimp only at hskip
  have hS_ω : (H.induce (S : Set (Fin 6))).cliqueNum ≤ b := by
    have hsb := cliqueNum_induce_le_spectralRankBound H S
    rw [hskip.2.2.1] at hsb
    exact hsb
  have hP : nsvSetP H S b yBar = ∅ := by
    ext i
    rw [mem_nsvSetP_iff]
    fin_cases i <;> simp [S, yBar, c5ApexY]
  have hc_ω : (H.induce (nsvSetP H S b yBar : Set (Fin 6))).cliqueNum ≤ c := by
    rw [hP]
    exact cliqueNum_induce_le_card H ∅
  have hR : nsvSetR H S b yBar = {5} := by
    ext i
    rw [mem_nsvSetR_iff]
    fin_cases i
    · simp [S]
    · simp [S]
    · simp [S]
    · simp [S]
    · simp [S]
    · refine Iff.intro (fun _ ↦ by simp) fun _ ↦ ?_
      refine ⟨by simp [S], by simp [yBar, c5ApexY], ?_⟩
      have h01 : ({0, 1} : Finset (Fin 6)) ⊆ H.neighborFinset 5 ∩ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact ⟨by simp [H, c5ApexGraph, c5ApexAdjBool], by simp [S]⟩
        · exact ⟨by simp [H, c5ApexGraph, c5ApexAdjBool], by simp [S]⟩
      exact (by decide : b ≤ ({0, 1} : Finset (Fin 6)).card).trans (Finset.card_le_card h01)
  have hsumS : ∑ i ∈ S, yBar i = 5 / 2 := by
    have hS_eq : S = Finset.univ.filter fun i : Fin 6 ↦ i.val < 5 := by
      ext i; fin_cases i <;> simp [S]
    rw [hS_eq, Finset.sum_filter, Fin.sum_univ_six]
    simp [yBar, c5ApexY]
    norm_num
  refine ⟨hskip.1, hS_ω, hP, hc_ω, hR, by decide, ?_⟩
  rw [hR, hsumS]
  simp only [Finset.sum_singleton, yBar, c5ApexY, b, c, zBar]
  norm_num

end NonSelectedVertexCuts

end Arxiv261120957
