module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, Priyank Sinha, "On
   Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth",
   arXiv:2601.11566 (v1), https://arxiv.org/abs/2601.11566. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11566.Defs
public import Papers.arxiv_2601_11566.ModelFormulation
public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Extreme

/-!
# Existence of Stable Network Configurations (`arXiv:2601.11566`, Section 3.1 & Appendix B)

This module formalizes Section 3.1 and Appendix B of
Gurkirat Wadhwa and Priyank Sinha, *"On Analyzing the Conditions for Stability of Opportunistic
Supply Chains Under Network Growth"* (`arXiv:2601.11566v1`):

1. **Definitions and pure-strategy existence**: `agentOutgoingProfit`, `IsPureStableNetwork`,
   `exists_pureStableNetwork_of_potential` (potential-based existence, Remarks at lines 428–430),
   `exists_pureStableNetwork_separable`, and
   `exists_nonempty_pureStableNetwork_expectedDistributorProfit` (non-vacuity on `Fin 4`).
2. **Counterexample to pure existence under A.1–A.4 and S.1–S.2
   (`matchingPennies_no_pureStableNetwork`)**: continuous multilinear link profits
   `mpProfitCont` / `mpProfit` are realized by maximized `expectedDistributorProfit` primitives
   satisfying **A.1–A.4** (`mpProfitCont_realized_by_procurement`, with GBM expected price
   `p_exp = 1` and nonnegative zero rebate) and satisfy **S.1** on `ℝ^{4×4}` and **S.2** strictly
   everywhere (`1 < mpProfit i j G`), yet no pure `IsPureStableNetwork` exists.
3. **Appendix B threshold correspondence analysis**: `paperThresholdCorr` always contains
   `edgeIndicator ∅` when `∅ ∈ 𝒢` (`edgeIndicator_empty_mem_paperThresholdCorr`), and its fixed
   points need not preserve active-link profitability at extreme points
   (`paperThresholdCorr_extremePoint_unprofitable_counterexample`, lines 1166–1170).
4. **Mixed-strategy equilibrium via Kakutani**: `strategySimplex`, `strategyProfileSet`,
   `mixedPayoff`, `mixedBestResponse`, `exists_mixedStableNetwork_kakutani` (via
   `GameTheory.kakutani_fixed_point` and Berge regularity), `one_lt_expected_mpProfit`, and
   `mpProfit_exists_mixed_equilibrium`.

## Main declarations

- `Papers.arxiv_2601_11566.agentOutgoingProfit`,
  `Papers.arxiv_2601_11566.IsPureStableNetwork`,
  `Papers.arxiv_2601_11566.exists_pureStableNetwork_of_potential`,
  `Papers.arxiv_2601_11566.exists_pureStableNetwork_separable`,
  `Papers.arxiv_2601_11566.exists_nonempty_pureStableNetwork_expectedDistributorProfit`.
- `Papers.arxiv_2601_11566.mpCandEdges`, `Papers.arxiv_2601_11566.mpConfigs`,
  `Papers.arxiv_2601_11566.mpProfitCont`, `Papers.arxiv_2601_11566.mpProfit`,
  `Papers.arxiv_2601_11566.mpProfitCont_realized_by_procurement`,
  `Papers.arxiv_2601_11566.matchingPennies_no_pureStableNetwork`,
  `Papers.arxiv_2601_11566.erratum_stableNetwork_matchingPennies_counterexample`.
- `Papers.arxiv_2601_11566.paperThresholdCorr`,
  `Papers.arxiv_2601_11566.edgeIndicator_empty_mem_paperThresholdCorr`,
  `Papers.arxiv_2601_11566.edgeIndicator_empty_fixedPoint_paperThresholdCorr`,
  `Papers.arxiv_2601_11566.paperThresholdCorr_extremePoint_unprofitable_counterexample`.
- `Papers.arxiv_2601_11566.strategySimplex`,
  `Papers.arxiv_2601_11566.strategyProfileSet`,
  `Papers.arxiv_2601_11566.mixedPayoff`,
  `Papers.arxiv_2601_11566.mixedBestResponse`,
  `Papers.arxiv_2601_11566.expectedOutgoingPayoff`,
  `Papers.arxiv_2601_11566.exists_mixedStableNetwork_kakutani`,
  `Papers.arxiv_2601_11566.one_lt_expected_mpProfit`,
  `Papers.arxiv_2601_11566.mpProfit_exists_mixed_equilibrium`.

## Source correspondence

Anchored to `output.tex`:
- Section 3.1 (`\label{thm:stable_network}`, lines 382–431) and Appendix B (lines 1034–1180).

## Formalization Notes

Two statement and proof discrepancies in Section 3.1 and Appendix B are analyzed alongside
positive counterparts: (1) Assumptions **A.1–A.4** and **S.1–S.2** alone do not guarantee pure
stability (`mpProfitCont_realized_by_procurement`, `matchingPennies_no_pureStableNetwork`),
whereas acyclic potentials or separable payoffs yield pure stability and general continuous
payoffs yield mixed Nash equilibria via Kakutani (`exists_mixedStableNetwork_kakutani`,
`mpProfit_exists_mixed_equilibrium`); (2) Appendix B's threshold correspondence
`paperThresholdCorr` admits `edgeIndicator ∅` whenever `∅ ∈ 𝒢` and need not transfer active-link
profitability from fixed points to extreme points.
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2601_11566

/-! ### Pure-Strategy Equilibrium Existence -/

/-- Total expected outgoing profit of agent `i` across its active outgoing links in `G`. -/
def agentOutgoingProfit {V : Type*} [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (i : V) (G : Finset (V × V)) : ℝ :=
  ∑ e ∈ outgoingLinks G i, expProfit e.1 e.2 G

/-- Definitional equation for `agentOutgoingProfit`. -/
theorem agentOutgoingProfit_def {V : Type*} [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (i : V) (G : Finset (V × V)) :
    agentOutgoingProfit expProfit i G = ∑ e ∈ outgoingLinks G i, expProfit e.1 e.2 G := by
  rfl

@[simp, grind =]
theorem agentOutgoingProfit_apply {V : Type*} [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (i : V) (G : Finset (V × V)) :
    agentOutgoingProfit expProfit i G = ∑ e ∈ outgoingLinks G i, expProfit e.1 e.2 G := by
  rfl

/-- Agent `i`'s outgoing profit vanishes on the empty network configuration. -/
theorem agentOutgoingProfit_empty {V : Type*} [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (i : V) :
    agentOutgoingProfit expProfit i (∅ : Finset (V × V)) = 0 := by
  simp [agentOutgoingProfit_apply]

/-- Predicate characterizing a pure locally stable network configuration `G_star ∈ 𝒢` above
profitability threshold `ε`: every active link in `G_star` has expected profit strictly above `ε`,
and no agent `i` has a strictly more profitable unilateral outgoing modification `G' ∈ 𝒢` whose
active links all exceed `ε`. -/
def IsPureStableNetwork {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V)))
    (expProfit : V → V → Finset (V × V) → ℝ) (ε : ℝ) (G_star : Finset (V × V)) : Prop :=
  G_star ∈ 𝒢 ∧
  (∀ e ∈ G_star, ε < expProfit e.1 e.2 G_star) ∧
  (∀ i : V, ∀ G' ∈ 𝒢, IsUnilateralOutgoingMod i G_star G' →
    (∀ e ∈ G', ε < expProfit e.1 e.2 G') →
    agentOutgoingProfit expProfit i G' ≤ agentOutgoingProfit expProfit i G_star)

/-- Definitional equivalence for `IsPureStableNetwork`. -/
theorem isPureStableNetwork_def {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V)))
    (expProfit : V → V → Finset (V × V) → ℝ) (ε : ℝ) (G_star : Finset (V × V)) :
    IsPureStableNetwork 𝒢 expProfit ε G_star ↔
      G_star ∈ 𝒢 ∧
      (∀ e ∈ G_star, ε < expProfit e.1 e.2 G_star) ∧
      (∀ i : V, ∀ G' ∈ 𝒢, IsUnilateralOutgoingMod i G_star G' →
        (∀ e ∈ G', ε < expProfit e.1 e.2 G') →
        agentOutgoingProfit expProfit i G' ≤ agentOutgoingProfit expProfit i G_star) := by
  rfl

@[simp, grind =]
theorem isPureStableNetwork_iff {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V)))
    (expProfit : V → V → Finset (V × V) → ℝ) (ε : ℝ) (G_star : Finset (V × V)) :
    IsPureStableNetwork 𝒢 expProfit ε G_star ↔
      G_star ∈ 𝒢 ∧
      (∀ e ∈ G_star, ε < expProfit e.1 e.2 G_star) ∧
      (∀ i : V, ∀ G' ∈ 𝒢, IsUnilateralOutgoingMod i G_star G' →
        (∀ e ∈ G', ε < expProfit e.1 e.2 G') →
        agentOutgoingProfit expProfit i G' ≤ agentOutgoingProfit expProfit i G_star) := by
  rfl

/-- **Pure-equilibrium existence under an acyclic potential**: if the profitable subset
`{G ∈ 𝒢 | ∀ e ∈ G, ε < expProfit e.1 e.2 G}` is nonempty and every strictly profitable unilateral
outgoing deviation within it strictly increases `Φ : Finset (V × V) → ℝ`, then a pure locally
stable network `G_star` exists. -/
theorem exists_pureStableNetwork_of_potential {V : Type*} [DecidableEq V]
    (𝒢 : Finset (Finset (V × V))) (expProfit : V → V → Finset (V × V) → ℝ)
    {ε : ℝ} (hNe : ∃ G ∈ 𝒢, ∀ e ∈ G, ε < expProfit e.1 e.2 G)
    (Φ : Finset (V × V) → ℝ)
    (hΦ : ∀ (i : V) (G G' : Finset (V × V)), G ∈ 𝒢 → G' ∈ 𝒢 →
      (∀ e ∈ G, ε < expProfit e.1 e.2 G) → (∀ e ∈ G', ε < expProfit e.1 e.2 G') →
      IsUnilateralOutgoingMod i G G' →
      agentOutgoingProfit expProfit i G < agentOutgoingProfit expProfit i G' →
      Φ G < Φ G') :
    ∃ G_star : Finset (V × V), IsPureStableNetwork 𝒢 expProfit ε G_star := by
  classical
  let P : Finset (Finset (V × V)) := 𝒢.filter (fun G ↦ ∀ e ∈ G, ε < expProfit e.1 e.2 G)
  have hP_ne : P.Nonempty := by
    obtain ⟨G, hG𝒢, hGprof⟩ := hNe
    exact ⟨G, Finset.mem_filter.mpr ⟨hG𝒢, hGprof⟩⟩
  obtain ⟨G_star, hG_star_P, hmax⟩ := Finset.exists_max_image P Φ hP_ne
  obtain ⟨hG_star_𝒢, hG_star_prof⟩ := Finset.mem_filter.mp hG_star_P
  refine ⟨G_star, hG_star_𝒢, hG_star_prof, fun i G' hG'𝒢 hmod hG'prof ↦ ?_⟩
  have hΦle : Φ G' ≤ Φ G_star := hmax G' (Finset.mem_filter.mpr ⟨hG'𝒢, hG'prof⟩)
  by_contra hlt
  exact (not_lt_of_ge hΦle)
    (hΦ i G_star G' hG_star_𝒢 hG'𝒢 hG_star_prof hG'prof hmod (not_le.mp hlt))

/-- **Explicit pure-equilibrium construction for separable link profits**: when each link's expected
profit `linkVal e` is independent of `G`, `𝒢 = E_cand.powerset`, and `0 < ε`, filtering `E_cand`
to links with `ε < linkVal e` produces a pure stable network. -/
theorem exists_pureStableNetwork_separable {V : Type*} [DecidableEq V]
    (E_cand : Finset (V × V)) (linkVal : V × V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G_star ⊆ E_cand, (∀ e, e ∈ G_star ↔ e ∈ E_cand ∧ ε < linkVal e) ∧
      IsPureStableNetwork E_cand.powerset (fun i j _ ↦ linkVal (i, j)) ε G_star := by
  classical
  let G_star := E_cand.filter (fun e ↦ ε < linkVal e)
  refine ⟨G_star, Finset.filter_subset _ _, fun e ↦ Finset.mem_filter, ?_⟩
  refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ E_cand), ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro i G' hG' _ hG'prof
    have hG'sub : G' ⊆ E_cand := Finset.mem_powerset.mp hG'
    have hsub : outgoingLinks G' i ⊆ outgoingLinks G_star i := by
      intro e he
      rw [mem_outgoingLinks_iff] at he ⊢
      refine ⟨Finset.mem_filter.mpr ⟨hG'sub he.1, ?_⟩, he.2⟩
      simpa using hG'prof e he.1
    have hnonneg : ∀ e ∈ outgoingLinks G_star i, 0 ≤ linkVal (e.1, e.2) := by
      intro e he
      rw [mem_outgoingLinks_iff] at he
      exact (hε.trans (Finset.mem_filter.mp he.1).2).le
    rw [agentOutgoingProfit_apply, agentOutgoingProfit_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnonneg e he

/-- **Nonempty pure-equilibrium instance on `Fin 4`**: instantiating separable link profits via
`expectedDistributorProfit` yields a nonempty pure locally stable network retaining profitable
links (`(0, 2)`, `(1, 3)`) and excluding an unprofitable link (`(0, 3)`). -/
theorem exists_nonempty_pureStableNetwork_expectedDistributorProfit :
    let E_cand : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 3)}
    let K : Finset (Fin 4) := {2, 3}
    let B : Fin 4 → ℝ := fun k ↦ if k = 2 then (4 / 5 : ℝ) else (1 / 2 : ℝ)
    let E_rev : Fin 4 → ℝ → ℝ := fun _ q ↦ 10 * q
    let q_down : Fin 4 → ℝ := fun k ↦ if k = 2 then 1 else 2
    let priceOf : Fin 4 × Fin 4 → ℝ := fun e ↦ if e = (0, 3) then 17 else 13
    let linkProfit : Fin 4 × Fin 4 → ℝ :=
      fun e ↦ expectedDistributorProfit K B E_rev q_down (priceOf e) (fun q ↦ q / 2) 1
    ∃ G_star : Finset (Fin 4 × Fin 4),
      G_star.Nonempty ∧
      IsPureStableNetwork E_cand.powerset (fun i j _ ↦ linkProfit (i, j)) 1 G_star := by
  intro E_cand K B E_rev q_down priceOf linkProfit
  obtain ⟨G_star, -, hmem, hstable⟩ :=
    exists_pureStableNetwork_separable E_cand linkProfit (ε := 1) one_pos
  refine ⟨G_star, ⟨(0, 2), (hmem (0, 2)).mpr ⟨by simp [E_cand], ?_⟩⟩, hstable⟩
  simp only [linkProfit, expectedDistributorProfit_apply, K, B, E_rev, q_down, priceOf]
  norm_num [Finset.sum_pair]

/-! ### Counterexample to Pure Existence (`matchingPennies`) -/

/-- Candidate bipartite edge set `{(0, 2), (0, 3), (1, 2), (1, 3)}` on `Fin 4`. -/
def mpCandEdges : Finset (Fin 4 × Fin 4) :=
  {(0, 2), (0, 3), (1, 2), (1, 3)}

/-- Definitional equation for `mpCandEdges`. -/
theorem mpCandEdges_def : mpCandEdges = {(0, 2), (0, 3), (1, 2), (1, 3)} := by rfl

@[simp, grind =]
theorem mem_mpCandEdges_iff {e : Fin 4 × Fin 4} :
    e ∈ mpCandEdges ↔ e = (0, 2) ∨ e = (0, 3) ∨ e = (1, 2) ∨ e = (1, 3) := by
  rw [mpCandEdges_def]; simp

/-- Full candidate configuration family `mpConfigs = mpCandEdges.powerset` (16 networks). -/
def mpConfigs : Finset (Finset (Fin 4 × Fin 4)) :=
  mpCandEdges.powerset

/-- Definitional equation for `mpConfigs`. -/
theorem mpConfigs_def : mpConfigs = mpCandEdges.powerset := by rfl

@[simp, grind =]
theorem mem_mpConfigs_iff {G : Finset (Fin 4 × Fin 4)} :
    G ∈ mpConfigs ↔ G ⊆ mpCandEdges := by
  rw [mpConfigs_def, Finset.mem_powerset]

/-- Everywhere-continuous multilinear link profit function on `ℝ^{Fin 4 × Fin 4}` encoding a
Matching Pennies cycle across agents `0` and `1` while keeping every link profit above `1`. -/
def mpProfitCont (i j : Fin 4) (x : Fin 4 × Fin 4 → ℝ) : ℝ :=
  if i = 0 ∧ j = 2 then 2 + (1 - x (0, 3)) * (7 + 2 * x (1, 2) - 2 * x (1, 3))
  else if i = 0 ∧ j = 3 then 2 + (1 - x (0, 2)) * (7 - 2 * x (1, 2) + 2 * x (1, 3))
  else if i = 1 ∧ j = 2 then 2 + (1 - x (1, 3)) * (7 - 2 * x (0, 2) + 2 * x (0, 3))
  else if i = 1 ∧ j = 3 then 2 + (1 - x (1, 2)) * (7 + 2 * x (0, 2) - 2 * x (0, 3))
  else 2

/-- Definitional equation for `mpProfitCont`. -/
theorem mpProfitCont_def (i j : Fin 4) (x : Fin 4 × Fin 4 → ℝ) :
    mpProfitCont i j x =
      if i = 0 ∧ j = 2 then 2 + (1 - x (0, 3)) * (7 + 2 * x (1, 2) - 2 * x (1, 3))
      else if i = 0 ∧ j = 3 then 2 + (1 - x (0, 2)) * (7 - 2 * x (1, 2) + 2 * x (1, 3))
      else if i = 1 ∧ j = 2 then 2 + (1 - x (1, 3)) * (7 - 2 * x (0, 2) + 2 * x (0, 3))
      else if i = 1 ∧ j = 3 then 2 + (1 - x (1, 2)) * (7 + 2 * x (0, 2) - 2 * x (0, 3))
      else 2 := by rfl

@[simp, grind =]
theorem mpProfitCont_apply (i j : Fin 4) (x : Fin 4 × Fin 4 → ℝ) :
    mpProfitCont i j x =
      if i = 0 ∧ j = 2 then 2 + (1 - x (0, 3)) * (7 + 2 * x (1, 2) - 2 * x (1, 3))
      else if i = 0 ∧ j = 3 then 2 + (1 - x (0, 2)) * (7 - 2 * x (1, 2) + 2 * x (1, 3))
      else if i = 1 ∧ j = 2 then 2 + (1 - x (1, 3)) * (7 - 2 * x (0, 2) + 2 * x (0, 3))
      else if i = 1 ∧ j = 3 then 2 + (1 - x (1, 2)) * (7 + 2 * x (0, 2) - 2 * x (0, 3))
      else 2 := by rfl

/-- Evaluation of `mpProfitCont` on directed link `(0, 2)`. -/
theorem mpProfitCont_02 (x : Fin 4 × Fin 4 → ℝ) :
    mpProfitCont 0 2 x = 2 + (1 - x (0, 3)) * (7 + 2 * x (1, 2) - 2 * x (1, 3)) := by
  simp [mpProfitCont_apply]

/-- Evaluation of `mpProfitCont` on directed link `(0, 3)`. -/
theorem mpProfitCont_03 (x : Fin 4 × Fin 4 → ℝ) :
    mpProfitCont 0 3 x = 2 + (1 - x (0, 2)) * (7 - 2 * x (1, 2) + 2 * x (1, 3)) := by
  simp [mpProfitCont_apply]

/-- Evaluation of `mpProfitCont` on directed link `(1, 2)`. -/
theorem mpProfitCont_12 (x : Fin 4 × Fin 4 → ℝ) :
    mpProfitCont 1 2 x = 2 + (1 - x (1, 3)) * (7 - 2 * x (0, 2) + 2 * x (0, 3)) := by
  simp [mpProfitCont_apply]

/-- Evaluation of `mpProfitCont` on directed link `(1, 3)`. -/
theorem mpProfitCont_13 (x : Fin 4 × Fin 4 → ℝ) :
    mpProfitCont 1 3 x = 2 + (1 - x (1, 2)) * (7 + 2 * x (0, 2) - 2 * x (0, 3)) := by
  simp [mpProfitCont_apply]

/-- `mpProfitCont i j` is continuous on all of `ℝ^{Fin 4 × Fin 4}` for every `(i, j)`. -/
theorem continuous_mpProfitCont (i j : Fin 4) : Continuous (mpProfitCont i j) := by
  have hfun : mpProfitCont i j = fun x ↦
      if i = 0 ∧ j = 2 then 2 + (1 - x (0, 3)) * (7 + 2 * x (1, 2) - 2 * x (1, 3))
      else if i = 0 ∧ j = 3 then 2 + (1 - x (0, 2)) * (7 - 2 * x (1, 2) + 2 * x (1, 3))
      else if i = 1 ∧ j = 2 then 2 + (1 - x (1, 3)) * (7 - 2 * x (0, 2) + 2 * x (0, 3))
      else if i = 1 ∧ j = 3 then 2 + (1 - x (1, 2)) * (7 + 2 * x (0, 2) - 2 * x (0, 3))
      else 2 := funext fun x ↦ mpProfitCont_def i j x
  rw [hfun]
  fin_cases i <;> fin_cases j <;> dsimp only <;> split_ifs <;> fun_prop

/-- Discrete link profit function obtained by restricting `mpProfitCont` along `edgeIndicator`. -/
def mpProfit (i j : Fin 4) (G : Finset (Fin 4 × Fin 4)) : ℝ :=
  mpProfitCont i j (edgeIndicator G)

/-- Definitional equation for `mpProfit`. -/
theorem mpProfit_def (i j : Fin 4) (G : Finset (Fin 4 × Fin 4)) :
    mpProfit i j G = mpProfitCont i j (edgeIndicator G) := by rfl

@[simp, grind =]
theorem mpProfit_apply (i j : Fin 4) (G : Finset (Fin 4 × Fin 4)) :
    mpProfit i j G = mpProfitCont i j (edgeIndicator G) := by rfl

/-- Every link profit in `mpProfitCont` is at least `2` throughout `[0, 1]^{4×4}`. -/
theorem two_le_mpProfitCont_of_mem_Icc {x : Fin 4 × Fin 4 → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 4) :
    2 ≤ mpProfitCont i j x := by
  rcases hx (0, 2) with ⟨h02a, h02b⟩
  rcases hx (0, 3) with ⟨h03a, h03b⟩
  rcases hx (1, 2) with ⟨h12a, h12b⟩
  rcases hx (1, 3) with ⟨h13a, h13b⟩
  rw [mpProfitCont_apply]
  split_ifs
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
  · exact le_rfl

/-- Every discrete link profit `mpProfit i j G` strictly exceeds the profitability threshold `1`. -/
theorem one_lt_mpProfit (G : Finset (Fin 4 × Fin 4)) (i j : Fin 4) :
    1 < mpProfit i j G := by
  rw [mpProfit_apply]
  exact lt_of_lt_of_le one_lt_two
    (two_le_mpProfitCont_of_mem_Icc (fun e ↦ edgeIndicator_mem_Icc G e) i j)

/-- For every link `(i, j) : Fin 4 × Fin 4` and edge-density vector `x : Fin 4 × Fin 4 → ℝ` with
entries in `[0, 1]`, `mpProfitCont i j x` equals the maximized `expectedDistributorProfit` on
downstream customer set `{2}` with belief `1 / 2 ∈ (0, 1)`, genuine GBM expected supplier price
`p_exp = 1` (driven by `gluedWienerProcess` with `0 < p₀ i` and volatility `σ = 1 > 0` solving the
GBM Itô SDE), nonnegative zero rebate `β_i ≡ 0` giving smooth nondecreasing convex procurement cost
`effectiveUnitCost p_exp β_i ≡ 1`, smooth positive strictly decreasing concave linear inverse demand
`linearDemandPrice (8 * mpProfitCont i j x + 2) (8 * mpProfitCont i j x)`, and unique interior
optimal procurement quantity `1 / 2 ∈ (0, 1)` satisfying first-order optimality on `[0, 1]`. -/
theorem mpProfitCont_realized_by_procurement (i j : Fin 4) {x : Fin 4 × Fin 4 → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) :
    let M : ℝ := mpProfitCont i j x
    let K_j : Finset (Fin 4) := {2}
    let B : Fin 4 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let p₀ : Fin 4 → ℝ := fun _ ↦ 1
    let W_gbm : Fin 4 → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun _ ↦ ProbabilityTheory.gluedWienerProcess
    let p_exp : ℝ :=
      ∫ ω, supplierPrice p₀ 0 1 W_gbm i 1 ω ∂ProbabilityTheory.stdWienerInfinitePi
    let β_i : ℝ → ℝ := fun _ ↦ 0
    let P_dem : ℝ → ℝ := linearDemandPrice (8 * M + 2) (8 * M)
    let c : ℝ → ℝ := effectiveUnitCost p_exp β_i
    let obj : ℝ → ℝ :=
      fun q ↦ expectedDistributorProfit K_j B (fun _ r ↦ P_dem r * r) (fun _ ↦ q) p_exp β_i q
    (∀ k ∈ K_j, B k ∈ Set.Ioo (0 : ℝ) 1) ∧
    (0 < p₀ i ∧ p_exp = 1 ∧
      ProbabilityTheory.IsItoProcess
        (MeasureTheory.Filtration.natural ProbabilityTheory.gluedWienerProcess
          (fun t ↦ (ProbabilityTheory.measurable_gluedWienerProcess t).stronglyMeasurable))
        (W_gbm i) ProbabilityTheory.stdWienerInfinitePi (supplierPrice p₀ 0 1 W_gbm i)
        (fun t ω ↦ 0 * supplierPrice p₀ 0 1 W_gbm i t ω)
        (fun t ω ↦ 1 * supplierPrice p₀ 0 1 W_gbm i t ω)) ∧
    (Differentiable ℝ P_dem ∧ Continuous (deriv P_dem) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1, 0 < P_dem q) ∧
      (∀ q : ℝ, deriv P_dem q < 0) ∧ StrictAnti P_dem ∧
      (∀ q : ℝ, deriv (deriv P_dem) q ≤ 0) ∧ ConcaveOn ℝ Set.univ P_dem) ∧
    ((∀ q : ℝ, 0 ≤ β_i q) ∧ Differentiable ℝ c ∧ Continuous (deriv c) ∧
      (∀ q : ℝ, 0 ≤ deriv c q) ∧ (∀ q : ℝ, 0 ≤ deriv (deriv c) q) ∧
      ConvexOn ℝ Set.univ c) ∧
    (∀ q : ℝ, obj q = 4 * M * q * (1 - q)) ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ deriv obj (1 / 2) = 0 ∧ obj (1 / 2) = M ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, obj q ≤ obj (1 / 2) ∧ (obj q = obj (1 / 2) ↔ q = 1 / 2)) := by
  intro M K_j B p₀ W_gbm p_exp β_i P_dem c obj
  have hM : 2 ≤ M := two_le_mpProfitCont_of_mem_Icc hx i j
  have hp_exp : p_exp = 1 := by
    dsimp only [p_exp]
    rw [integral_supplierPrice (i := i) ProbabilityTheory.isPreBrownianReal_gluedWienerProcess
      p₀ 0 1 1]
    simp [p₀]
  have hIto := isItoProcess_supplierPrice_gluedWiener p₀ 0 1 i
  have hP_eq : P_dem = fun q ↦ (8 * M + 2) + -(8 * M) * q := by
    ext q
    simp only [P_dem, linearDemandPrice_apply]
    ring
  have hP_hd : ∀ q : ℝ, HasDerivAt P_dem (-(8 * M)) q := fun q ↦ by
    rw [hP_eq]
    simpa using ((hasDerivAt_id q).const_mul (-(8 * M))).const_add (8 * M + 2)
  have hP_deriv : deriv P_dem = fun _ ↦ -(8 * M) := funext fun q ↦ (hP_hd q).deriv
  have hc_eq : c = fun _ ↦ 1 := by
    ext q
    simp [c, effectiveUnitCost_apply, hp_exp, β_i]
  have hc_hd : ∀ q : ℝ, HasDerivAt c 0 q := fun q ↦ by
    rw [hc_eq]
    exact hasDerivAt_const q 1
  have hc_deriv : deriv c = fun _ ↦ 0 := funext fun q ↦ (hc_hd q).deriv
  have hobj_eq : ∀ q : ℝ, obj q = 4 * M * q * (1 - q) := fun q ↦ by
    simp only [obj, expectedDistributorProfit_apply, K_j, B, P_dem, linearDemandPrice_apply,
      hp_exp, β_i, Finset.sum_singleton]
    ring
  have hobj_quad : obj = fun q ↦ M + -4 * M * ((q - 1 / 2) * (q - 1 / 2)) := funext fun q ↦ by
    rw [hobj_eq q]
    ring
  have hobj_hd : HasDerivAt obj 0 (1 / 2) := by
    rw [hobj_quad]
    have hd : HasDerivAt (fun q : ℝ ↦ q - 1 / 2) 1 (1 / 2) :=
      (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)
    simpa using ((hd.mul hd).const_mul (-4 * M)).const_add M
  refine ⟨fun k _ ↦ by simp [B]; norm_num, ⟨by norm_num [p₀], hp_exp, hIto⟩, ?_, ?_, hobj_eq, ?_⟩
  · refine ⟨fun q ↦ (hP_hd q).differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hP_deriv]; exact continuous_const
    · intro q hq
      simp only [P_dem, linearDemandPrice_apply]
      nlinarith [hq.1, hq.2, hM]
    · intro q; rw [hP_deriv]; linarith
    · intro a b hab
      simp only [P_dem, linearDemandPrice_apply]
      nlinarith [hM]
    · intro q; rw [hP_deriv, deriv_const]
    · refine ⟨convex_univ, fun a _ b _ u v _ _ huv ↦ ?_⟩
      simp only [P_dem, linearDemandPrice_apply, smul_eq_mul]
      exact le_of_eq (by linear_combination (8 * M + 2) * huv)
  · refine ⟨fun _ ↦ le_rfl, fun q ↦ (hc_hd q).differentiableAt, ?_, ?_, ?_, ?_⟩
    · rw [hc_deriv]; exact continuous_const
    · intro q; rw [hc_deriv]
    · intro q; rw [hc_deriv, deriv_const]
    · rw [hc_eq]
      exact convexOn_const 1 convex_univ
  · have hval : obj (1 / 2) = M := by rw [hobj_eq]; ring
    refine ⟨by norm_num, hobj_hd.deriv, hval, fun q _ ↦ ?_⟩
    rw [hval, hobj_quad]
    have hnn : 0 ≤ (q - 1 / 2) * (q - 1 / 2) := mul_self_nonneg (q - 1 / 2)
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq]; ring⟩⟩
    have h0 : (q - 1 / 2) * (q - 1 / 2) = 0 := by nlinarith
    linarith [mul_self_eq_zero.mp h0]

private lemma mpDeviation_valid_zero {G S : Finset (Fin 4 × Fin 4)}
    (hG : G ∈ mpConfigs) (hS : S ⊆ {(0, 2), (0, 3)}) :
    let G' := (G.filter fun e ↦ e.1 ≠ 0) ∪ S
    G' ∈ mpConfigs ∧ IsUnilateralOutgoingMod 0 G G' ∧
      (∀ e ∈ G', 1 < mpProfit e.1 e.2 G') := by
  intro G'
  have hGsub : G ⊆ mpCandEdges := mem_mpConfigs_iff.mp hG
  refine ⟨mem_mpConfigs_iff.mpr ?_, ?_, fun e _ ↦ one_lt_mpProfit G' e.1 e.2⟩
  · intro e he
    rcases Finset.mem_union.mp he with heG | heS
    · exact hGsub (Finset.mem_filter.mp heG).1
    · rcases Finset.mem_insert.mp (hS heS) with rfl | he'
      · simp
      · simp [Finset.mem_singleton.mp he']
  · rw [isUnilateralOutgoingMod_iff]
    intro e he
    have heS : e ∉ S := fun hmem ↦ by
      rcases Finset.mem_insert.mp (hS hmem) with rfl | he'
      · exact he rfl
      · rw [Finset.mem_singleton.mp he'] at he; exact he rfl
    simp [G', he, heS]

private lemma mpDeviation_valid_one {G S : Finset (Fin 4 × Fin 4)}
    (hG : G ∈ mpConfigs) (hS : S ⊆ {(1, 2), (1, 3)}) :
    let G' := (G.filter fun e ↦ e.1 ≠ 1) ∪ S
    G' ∈ mpConfigs ∧ IsUnilateralOutgoingMod 1 G G' ∧
      (∀ e ∈ G', 1 < mpProfit e.1 e.2 G') := by
  intro G'
  have hGsub : G ⊆ mpCandEdges := mem_mpConfigs_iff.mp hG
  refine ⟨mem_mpConfigs_iff.mpr ?_, ?_, fun e _ ↦ one_lt_mpProfit G' e.1 e.2⟩
  · intro e he
    rcases Finset.mem_union.mp he with heG | heS
    · exact hGsub (Finset.mem_filter.mp heG).1
    · rcases Finset.mem_insert.mp (hS heS) with rfl | he'
      · simp
      · simp [Finset.mem_singleton.mp he']
  · rw [isUnilateralOutgoingMod_iff]
    intro e he
    have heS : e ∉ S := fun hmem ↦ by
      rcases Finset.mem_insert.mp (hS hmem) with rfl | he'
      · exact he rfl
      · rw [Finset.mem_singleton.mp he'] at he; exact he rfl
    simp [G', he, heS]

private lemma mp_outgoing0_eq {G : Finset (Fin 4 × Fin 4)} (hG : G ∈ mpConfigs) :
    agentOutgoingProfit mpProfit 0 G =
      edgeIndicator G (0, 2) * mpProfit 0 2 G + edgeIndicator G (0, 3) * mpProfit 0 3 G := by
  have hGsub : G ⊆ mpCandEdges := mem_mpConfigs_iff.mp hG
  have hsub : outgoingLinks G 0 ⊆ ({(0, 2), (0, 3)} : Finset (Fin 4 × Fin 4)) := by
    intro e he
    rw [mem_outgoingLinks_iff] at he
    rcases mem_mpCandEdges_iff.mp (hGsub he.1) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd he.2 (by decide)
    · exact absurd he.2 (by decide)
  rw [agentOutgoingProfit_apply]
  have hsplit : ∑ e ∈ outgoingLinks G 0, mpProfit e.1 e.2 G =
      ∑ e ∈ ({(0, 2), (0, 3)} : Finset (Fin 4 × Fin 4)),
        if e ∈ outgoingLinks G 0 then mpProfit e.1 e.2 G else 0 := by
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨hsub he, he⟩⟩
  rw [hsplit, Finset.sum_pair (by decide)]
  simp [mem_outgoingLinks_iff, edgeIndicator_apply]

private lemma mp_outgoing1_eq {G : Finset (Fin 4 × Fin 4)} (hG : G ∈ mpConfigs) :
    agentOutgoingProfit mpProfit 1 G =
      edgeIndicator G (1, 2) * mpProfit 1 2 G + edgeIndicator G (1, 3) * mpProfit 1 3 G := by
  have hGsub : G ⊆ mpCandEdges := mem_mpConfigs_iff.mp hG
  have hsub : outgoingLinks G 1 ⊆ ({(1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) := by
    intro e he
    rw [mem_outgoingLinks_iff] at he
    rcases mem_mpCandEdges_iff.mp (hGsub he.1) with rfl | rfl | rfl | rfl
    · exact absurd he.2 (by decide)
    · exact absurd he.2 (by decide)
    · simp
    · simp
  rw [agentOutgoingProfit_apply]
  have hsplit : ∑ e ∈ outgoingLinks G 1, mpProfit e.1 e.2 G =
      ∑ e ∈ ({(1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
        if e ∈ outgoingLinks G 1 then mpProfit e.1 e.2 G else 0 := by
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨hsub he, he⟩⟩
  rw [hsplit, Finset.sum_pair (by decide)]
  simp [mem_outgoingLinks_iff, edgeIndicator_apply]

/-- Even though `mpProfit` extends continuously via `mpProfitCont` to `ℝ^{Fin 4 × Fin 4}` and
satisfies `1 < mpProfit i j G` for every network `G` and link `(i, j)`, no pure locally stable
network configuration `G_star ∈ mpConfigs` exists. -/
theorem matchingPennies_no_pureStableNetwork :
    ¬ ∃ G_star : Finset (Fin 4 × Fin 4), IsPureStableNetwork mpConfigs mpProfit 1 G_star := by
  rintro ⟨G_star, hst⟩
  rw [isPureStableNetwork_iff] at hst
  rcases hst with ⟨hG, -, hloc⟩
  have hdev0 (S : Finset (Fin 4 × Fin 4)) (hS : S ⊆ {(0, 2), (0, 3)}) :
      agentOutgoingProfit mpProfit 0 ((G_star.filter fun e ↦ e.1 ≠ 0) ∪ S) ≤
        agentOutgoingProfit mpProfit 0 G_star := by
    obtain ⟨hG', hmod, hprof⟩ := mpDeviation_valid_zero hG hS
    exact hloc 0 _ hG' hmod hprof
  have hdev1 (S : Finset (Fin 4 × Fin 4)) (hS : S ⊆ {(1, 2), (1, 3)}) :
      agentOutgoingProfit mpProfit 1 ((G_star.filter fun e ↦ e.1 ≠ 1) ∪ S) ≤
        agentOutgoingProfit mpProfit 1 G_star := by
    obtain ⟨hG', hmod, hprof⟩ := mpDeviation_valid_one hG hS
    exact hloc 1 _ hG' hmod hprof
  have h0_02 := hdev0 {(0, 2)} (Finset.singleton_subset_iff.mpr (by simp))
  have h0_03 := hdev0 {(0, 3)} (Finset.singleton_subset_iff.mpr (by simp))
  have h1_12 := hdev1 {(1, 2)} (Finset.singleton_subset_iff.mpr (by simp))
  have h1_13 := hdev1 {(1, 3)} (Finset.singleton_subset_iff.mpr (by simp))
  have hG02 := (mpDeviation_valid_zero (S := {(0, 2)}) hG
    (Finset.singleton_subset_iff.mpr (by simp))).1
  have hG03 := (mpDeviation_valid_zero (S := {(0, 3)}) hG
    (Finset.singleton_subset_iff.mpr (by simp))).1
  have hG12 := (mpDeviation_valid_one (S := {(1, 2)}) hG
    (Finset.singleton_subset_iff.mpr (by simp))).1
  have hG13 := (mpDeviation_valid_one (S := {(1, 3)}) hG
    (Finset.singleton_subset_iff.mpr (by simp))).1
  rw [mp_outgoing0_eq hG02, mp_outgoing0_eq hG] at h0_02
  rw [mp_outgoing0_eq hG03, mp_outgoing0_eq hG] at h0_03
  rw [mp_outgoing1_eq hG12, mp_outgoing1_eq hG] at h1_12
  rw [mp_outgoing1_eq hG13, mp_outgoing1_eq hG] at h1_13
  simp only [mpProfit_apply, mpProfitCont_02, mpProfitCont_03, mpProfitCont_12, mpProfitCont_13,
    edgeIndicator_apply, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, ne_eq] at h0_02 h0_03 h1_12 h1_13
  have hcomb := And.intro h0_02 (And.intro h0_03 (And.intro h1_12 h1_13))
  by_cases h02 : (0, 2) ∈ G_star <;> by_cases h03 : (0, 3) ∈ G_star <;>
    by_cases h12 : (1, 2) ∈ G_star <;> by_cases h13 : (1, 3) ∈ G_star <;>
    norm_num [h02, h03, h12, h13] at hcomb

/-- Combined counterexample packaging continuity of `mpProfitCont`, strict link profitability
above `1` across `mpConfigs`, realization via maximized `expectedDistributorProfit` under a genuine
GBM supplier price (`p_exp = 1`), nonnegative zero rebate, and strictly decreasing concave demand at
the unique interior optimum `1 / 2 ∈ (0, 1)`, together with non-existence of a pure locally stable
network in `mpConfigs`. -/
theorem erratum_stableNetwork_matchingPennies_counterexample :
    (∀ i j : Fin 4, Continuous (mpProfitCont i j)) ∧
    (∀ G ∈ mpConfigs, ∀ e ∈ mpCandEdges, 1 < mpProfit e.1 e.2 G) ∧
    (∀ i j : Fin 4, ∀ G ∈ mpConfigs,
      let M := mpProfit i j G
      let p₀ : Fin 4 → ℝ := fun _ ↦ 1
      let W_gbm : Fin 4 → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
        fun _ ↦ ProbabilityTheory.gluedWienerProcess
      let p_exp : ℝ :=
        ∫ ω, supplierPrice p₀ 0 1 W_gbm i 1 ω ∂ProbabilityTheory.stdWienerInfinitePi
      let β_i : ℝ → ℝ := fun _ ↦ 0
      let P_dem := linearDemandPrice (8 * M + 2) (8 * M)
      let c := effectiveUnitCost p_exp β_i
      let obj := fun q ↦
        expectedDistributorProfit ({2} : Finset (Fin 4)) (fun _ ↦ (1 / 2 : ℝ))
          (fun _ r ↦ P_dem r * r) (fun _ ↦ q) p_exp β_i q
      p_exp = 1 ∧ (∀ q, 0 ≤ β_i q) ∧ ConvexOn ℝ Set.univ c ∧
        StrictAnti P_dem ∧ ConcaveOn ℝ Set.univ P_dem ∧
        deriv obj (1 / 2) = 0 ∧ obj (1 / 2) = M ∧
        ∀ q ∈ Set.Icc (0 : ℝ) 1, obj q ≤ obj (1 / 2) ∧ (obj q = obj (1 / 2) ↔ q = 1 / 2)) ∧
    (¬ ∃ G_star : Finset (Fin 4 × Fin 4), IsPureStableNetwork mpConfigs mpProfit 1 G_star) := by
  refine ⟨continuous_mpProfitCont, fun G _ e _ ↦ one_lt_mpProfit G e.1 e.2,
    fun i j G _ ↦ ?_, matchingPennies_no_pureStableNetwork⟩
  have hreal := mpProfitCont_realized_by_procurement i j (fun e ↦ edgeIndicator_mem_Icc G e)
  rcases hreal with ⟨-, ⟨-, hp_exp, -⟩, ⟨-, -, -, -, hAnti, -, hConc⟩,
    ⟨hβ, -, -, -, -, hConv⟩, -, ⟨-, hfoc, hval, hmax⟩⟩
  simpa only [mpProfit_apply] using ⟨hp_exp, hβ, hConv, hAnti, hConc, hfoc, hval, hmax⟩

/-! ### Threshold Correspondence Analysis -/

/-- Threshold correspondence on `convexHull ℝ (edgeIndicator '' 𝒢) ⊆ (V × V → ℝ)` retaining convex
combinations whose positive-weight coordinates satisfy `ε ≤ expProfit e.1 e.2 g`. -/
def paperThresholdCorr {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V)))
    (expProfit : V → V → (V × V → ℝ) → ℝ) (ε : ℝ) (g : V × V → ℝ) : Set (V × V → ℝ) :=
  {g' ∈ convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (V × V)))) |
    ∀ e : V × V, 0 < g' e → ε ≤ expProfit e.1 e.2 g}

/-- Definitional equation for `paperThresholdCorr`. -/
theorem paperThresholdCorr_def {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V)))
    (expProfit : V → V → (V × V → ℝ) → ℝ) (ε : ℝ) (g : V × V → ℝ) :
    paperThresholdCorr 𝒢 expProfit ε g =
      {g' ∈ convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (V × V)))) |
        ∀ e : V × V, 0 < g' e → ε ≤ expProfit e.1 e.2 g} := by
  rfl

@[simp, grind =]
theorem mem_paperThresholdCorr_iff {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} {expProfit : V → V → (V × V → ℝ) → ℝ}
    {ε : ℝ} {g g' : V × V → ℝ} :
    g' ∈ paperThresholdCorr 𝒢 expProfit ε g ↔
      g' ∈ convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (V × V)))) ∧
      ∀ e : V × V, 0 < g' e → ε ≤ expProfit e.1 e.2 g :=
  Iff.rfl

/-- Whenever `∅ ∈ 𝒢`, `edgeIndicator ∅` belongs to `paperThresholdCorr 𝒢 expProfit ε g`
unconditionally because `edgeIndicator ∅` has no positive coordinates. -/
theorem edgeIndicator_empty_mem_paperThresholdCorr {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} (hEmpty : (∅ : Finset (V × V)) ∈ 𝒢)
    (expProfit : V → V → (V × V → ℝ) → ℝ) (ε : ℝ) (g : V × V → ℝ) :
    edgeIndicator (∅ : Finset (V × V)) ∈ paperThresholdCorr 𝒢 expProfit ε g := by
  rw [mem_paperThresholdCorr_iff]
  refine ⟨subset_convexHull ℝ _ ⟨∅, Finset.mem_coe.mpr hEmpty, rfl⟩, fun e he ↦ ?_⟩
  rw [edgeIndicator_empty] at he
  exact absurd he (lt_irrefl 0)

/-- Whenever `∅ ∈ 𝒢`, `edgeIndicator ∅` is always a fixed point of `paperThresholdCorr`. -/
theorem edgeIndicator_empty_fixedPoint_paperThresholdCorr {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} (hEmpty : (∅ : Finset (V × V)) ∈ 𝒢)
    (expProfit : V → V → (V × V → ℝ) → ℝ) (ε : ℝ) :
    edgeIndicator (∅ : Finset (V × V)) ∈
      paperThresholdCorr 𝒢 expProfit ε (edgeIndicator (∅ : Finset (V × V))) :=
  edgeIndicator_empty_mem_paperThresholdCorr hEmpty expProfit ε (edgeIndicator ∅)

/-- Trivial empty fixed points of `paperThresholdCorr` fail to exclude profitable deviations. -/
theorem paperThresholdCorr_empty_fixedPoint_not_pureStable :
    let 𝒢 : Finset (Finset (Fin 2 × Fin 2)) := ({(0, 1)} : Finset (Fin 2 × Fin 2)).powerset
    let expProfit : Fin 2 → Fin 2 → (Fin 2 × Fin 2 → ℝ) → ℝ := fun _ _ _ ↦ 10
    edgeIndicator (∅ : Finset (Fin 2 × Fin 2)) ∈
      paperThresholdCorr 𝒢 expProfit 1 (edgeIndicator (∅ : Finset (Fin 2 × Fin 2))) ∧
    ¬ IsPureStableNetwork 𝒢 (fun i j G ↦ expProfit i j (edgeIndicator G)) 1 ∅ := by
  intro 𝒢 expProfit
  refine ⟨edgeIndicator_empty_fixedPoint_paperThresholdCorr (Finset.empty_mem_powerset _) _ _, ?_⟩
  intro hst
  rw [isPureStableNetwork_iff] at hst
  have hdev := hst.2.2 0 {(0, 1)} (Finset.mem_powerset.mpr Finset.Subset.rfl)
    (by simp [isUnilateralOutgoingMod_iff]) (fun e _ ↦ by norm_num [expProfit])
  have h0 : agentOutgoingProfit (fun i j G ↦ expProfit i j (edgeIndicator G)) 0 ∅ = 0 :=
    agentOutgoingProfit_empty _ 0
  have hout : outgoingLinks ({(0, 1)} : Finset (Fin 2 × Fin 2)) 0 = {(0, 1)} := by
    rw [outgoingLinks_def]
    decide
  have h1 : agentOutgoingProfit (fun i j G ↦ expProfit i j (edgeIndicator G)) 0 {(0, 1)} = 10 := by
    rw [agentOutgoingProfit_apply, hout, Finset.sum_singleton]
  linarith

/-- On `Fin 2` with `G₀ = {(0, 1)}`, `G₁ = {(1, 0)}`, threshold `1`, and continuous profit function
`expProfit _ _ g = 2 - 2 * g (1, 0)`, `G₀` is nonempty with active link profit strictly above `1`,
the midpoint `g_star = (1 / 2) • edgeIndicator G₀ + (1 / 2) • edgeIndicator G₁` is a fixed point of
`paperThresholdCorr`, and `edgeIndicator G₁` is an extreme point of
`paperThresholdCorr 𝒢 expProfit 1 g_star` whose self-evaluated active link profit is strictly
below `1`. -/
theorem paperThresholdCorr_extremePoint_unprofitable_counterexample :
    let G₀ : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let G₁ : Finset (Fin 2 × Fin 2) := {(1, 0)}
    let 𝒢 : Finset (Finset (Fin 2 × Fin 2)) := {G₀, G₁}
    let expProfit : Fin 2 → Fin 2 → (Fin 2 × Fin 2 → ℝ) → ℝ := fun _ _ g ↦ 2 - 2 * g (1, 0)
    let g_star : Fin 2 × Fin 2 → ℝ :=
      (1 / 2 : ℝ) • edgeIndicator G₀ + (1 / 2 : ℝ) • edgeIndicator G₁
    (∀ i j, Continuous (expProfit i j)) ∧
    (G₀ ∈ 𝒢 ∧ G₀.Nonempty ∧ ∀ e ∈ G₀, 1 < expProfit e.1 e.2 (edgeIndicator G₀)) ∧
    (g_star ∈ paperThresholdCorr 𝒢 expProfit 1 g_star) ∧
    (edgeIndicator G₁ ∈ (paperThresholdCorr 𝒢 expProfit 1 g_star).extremePoints ℝ) ∧
    ((1, 0) ∈ G₁ ∧ expProfit 1 0 (edgeIndicator G₁) < 1) := by
  intro G₀ G₁ 𝒢 expProfit g_star
  have hg0_hull :
      edgeIndicator G₀ ∈ convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (Fin 2 × Fin 2)))) :=
    subset_convexHull ℝ _ ⟨G₀, by simp [𝒢], rfl⟩
  have hg1_hull :
      edgeIndicator G₁ ∈ convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (Fin 2 × Fin 2)))) :=
    subset_convexHull ℝ _ ⟨G₁, by simp [𝒢], rfl⟩
  have hstar_hull :
      g_star ∈ convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (Fin 2 × Fin 2)))) :=
    convex_convexHull ℝ _ hg0_hull hg1_hull (by norm_num) (by norm_num) (by norm_num)
  have hg_star_eval : g_star (1, 0) = 1 / 2 := by
    simp [g_star, edgeIndicator_apply, G₀, G₁]
  have hexp_star (i j : Fin 2) : expProfit i j g_star = 1 := by
    simp [expProfit, hg_star_eval]
    norm_num
  have hstar_fp : g_star ∈ paperThresholdCorr 𝒢 expProfit 1 g_star := by
    rw [mem_paperThresholdCorr_iff]
    exact ⟨hstar_hull, fun e _ ↦ by rw [hexp_star e.1 e.2]⟩
  let S_inv : Set (Fin 2 × Fin 2 → ℝ) :=
    {y | y (0, 0) = 0 ∧ y (1, 1) = 0 ∧ 0 ≤ y (1, 0) ∧ y (1, 0) ≤ 1 ∧
      y (0, 1) + y (1, 0) = 1}
  have hS_conv : Convex ℝ S_inv := by
    rintro x hx y hy a b ha hb hab
    rcases hx with ⟨hx00, hx11, hx10_0, hx10_1, hxsum⟩
    rcases hy with ⟨hy00, hy11, hy10_0, hy10_1, hysum⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rw [hx00, hy00]; ring
    · rw [hx11, hy11]; ring
    · nlinarith
    · nlinarith
    · have : a * (x (0, 1) + x (1, 0)) + b * (y (0, 1) + y (1, 0)) = a * 1 + b * 1 := by
        rw [hxsum, hysum]
      linarith
  have h_sub_inv : convexHull ℝ (edgeIndicator '' (𝒢 : Set (Finset (Fin 2 × Fin 2)))) ⊆ S_inv := by
    refine convexHull_min ?_ hS_conv
    rintro y ⟨G, hG, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, 𝒢] at hG
    rcases hG with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [edgeIndicator_apply, G₀, G₁]
  have hg1_ext : edgeIndicator G₁ ∈ (paperThresholdCorr 𝒢 expProfit 1 g_star).extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨?_, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    · rw [mem_paperThresholdCorr_iff]
      exact ⟨hg1_hull, fun e _ ↦ by rw [hexp_star e.1 e.2]⟩
    · rw [mem_paperThresholdCorr_iff] at hx₁ hx₂
      have hx₁_inv := h_sub_inv hx₁.1
      have hx₂_inv := h_sub_inv hx₂.1
      rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      have h10 : a * x₁ (1, 0) + b * x₂ (1, 0) = 1 := by
        have hval := congr_fun hcomb (1, 0)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply, G₁,
          Finset.mem_singleton] at hval
        simpa using hval
      have hx₁_10 : x₁ (1, 0) = 1 := by nlinarith [hx₁_inv.2.2.1, hx₁_inv.2.2.2.1,
        hx₂_inv.2.2.1, hx₂_inv.2.2.2.1]
      have hx₂_10 : x₂ (1, 0) = 1 := by nlinarith [hx₁_inv.2.2.1, hx₁_inv.2.2.2.1,
        hx₂_inv.2.2.1, hx₂_inv.2.2.2.1]
      have hExt (y : Fin 2 × Fin 2 → ℝ) (hy : y ∈ S_inv) (hy10 : y (1, 0) = 1) :
          y = edgeIndicator G₁ := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · simpa [edgeIndicator_apply, G₁] using hy.1
        · have hy01 : y (0, 1) = 0 := by linarith [hy.2.2.2.2, hy10]
          simpa [edgeIndicator_apply, G₁] using hy01
        · simpa [edgeIndicator_apply, G₁] using hy10
        · simpa [edgeIndicator_apply, G₁] using hy.2.1
      exact ⟨hExt x₁ hx₁_inv hx₁_10, hExt x₂ hx₂_inv hx₂_10⟩
  refine ⟨fun i j ↦ by fun_prop, ⟨by simp [𝒢], ⟨(0, 1), by simp [G₀]⟩, fun e he ↦ ?_⟩,
    hstar_fp, hg1_ext, by simp [G₁], ?_⟩
  · have he01 : e = (0, 1) := by simpa [G₀] using he
    subst he01
    simp [expProfit, edgeIndicator_apply, G₀]
  · simp [expProfit, edgeIndicator_apply, G₁]

/-! ### Mixed-Strategy Equilibrium via Kakutani's Fixed-Point Theorem -/

/-- Standard probability simplex `{p : ι → ℝ | ProbabilityTheory.IsProbDist p}` over a finite
pure action space `ι` (the vector-space image of `Convexity.StdSimplex ℝ ι`). -/
def strategySimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p : ι → ℝ | ProbabilityTheory.IsProbDist p}

/-- Definitional equation for `strategySimplex`. -/
theorem strategySimplex_def (ι : Type*) [Fintype ι] :
    strategySimplex ι = {p : ι → ℝ | ProbabilityTheory.IsProbDist p} := by
  rfl

@[simp, grind =]
theorem mem_strategySimplex_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ strategySimplex ι ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 :=
  ProbabilityTheory.isProbDist_iff

/-- `strategySimplex ι` coincides with the weight-vector image of `Convexity.StdSimplex ℝ ι`. -/
theorem strategySimplex_eq_range_stdSimplex (ι : Type*) [Fintype ι] :
    strategySimplex ι = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
  ext p
  exact ProbabilityTheory.isProbDist_iff_mem_stdSimplex

/-- `strategySimplex ι` is nonempty whenever `ι` is nonempty (uniform distribution). -/
theorem nonempty_strategySimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    (strategySimplex ι).Nonempty := by
  refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, ?_⟩
  rw [mem_strategySimplex_iff]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `strategySimplex ι` is convex in `ι → ℝ`. -/
theorem convex_strategySimplex (ι : Type*) [Fintype ι] :
    Convex ℝ (strategySimplex ι) := by
  intro p hp q hq a b ha hb hab
  rw [mem_strategySimplex_iff] at hp hq ⊢
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2]
  linarith

/-- `strategySimplex ι` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_strategySimplex (ι : Type*) [Fintype ι] :
    IsCompact (strategySimplex ι) := by
  have hclosed : IsClosed (strategySimplex ι) := by
    have heq : strategySimplex ι =
        (⋂ a : ι, {p : ι → ℝ | 0 ≤ p a}) ∩ {p : ι → ℝ | ∑ a, p a = 1} := by
      ext p; simp [mem_strategySimplex_iff]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ ↦ continuous_apply a) continuous_const)
  have hsub : strategySimplex ι ⊆ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp a _
    rw [mem_strategySimplex_iff] at hp
    exact ⟨hp.1 a, (Finset.single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)).trans_eq hp.2⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

/-- Product space of mixed strategy profiles `∏ i : V, strategySimplex ↥(A i)`. -/
def strategyProfileSet {V : Type*} (A : V → Finset (Finset (V × V))) :
    Set (∀ i : V, ↥(A i) → ℝ) :=
  Set.pi Set.univ fun i ↦ strategySimplex ↥(A i)

/-- Definitional equation for `strategyProfileSet`. -/
theorem strategyProfileSet_def {V : Type*} (A : V → Finset (Finset (V × V))) :
    strategyProfileSet A = Set.pi Set.univ fun i ↦ strategySimplex ↥(A i) := by
  rfl

@[simp, grind =]
theorem mem_strategyProfileSet_iff {V : Type*} {A : V → Finset (Finset (V × V))}
    {σ : ∀ i : V, ↥(A i) → ℝ} :
    σ ∈ strategyProfileSet A ↔ ∀ i : V, σ i ∈ strategySimplex ↥(A i) := by
  simp [strategyProfileSet_def]

/-- `strategyProfileSet A` is nonempty when every agent's action set `A i` is nonempty. -/
theorem nonempty_strategyProfileSet {V : Type*} {A : V → Finset (Finset (V × V))}
    (hA : ∀ i : V, (A i).Nonempty) :
    (strategyProfileSet A).Nonempty := by
  have hne : ∀ i : V, Nonempty ↥(A i) := fun i ↦ ⟨⟨(hA i).choose, (hA i).choose_spec⟩⟩
  choose σ hσ using fun i : V ↦ nonempty_strategySimplex ↥(A i)
  exact ⟨σ, mem_strategyProfileSet_iff.mpr hσ⟩

/-- `strategyProfileSet A` is convex. -/
theorem convex_strategyProfileSet {V : Type*} (A : V → Finset (Finset (V × V))) :
    Convex ℝ (strategyProfileSet A) := by
  rw [strategyProfileSet_def]
  exact convex_pi fun i _ ↦ convex_strategySimplex ↥(A i)

/-- `strategyProfileSet A` is compact. -/
theorem isCompact_strategyProfileSet {V : Type*} (A : V → Finset (Finset (V × V))) :
    IsCompact (strategyProfileSet A) := by
  rw [strategyProfileSet_def]
  exact isCompact_univ_pi fun i ↦ isCompact_strategySimplex ↥(A i)

/-- Expected mixed payoff of agent `i` playing mixed strategy `τ` against profile `σ`. -/
def mixedPayoff {V : Type*} {A : V → Finset (Finset (V × V))}
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) (τ : ↥(A i) → ℝ) : ℝ :=
  ∑ a : ↥(A i), τ a * u i σ a

/-- Definitional equation for `mixedPayoff`. -/
theorem mixedPayoff_def {V : Type*} {A : V → Finset (Finset (V × V))}
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) (τ : ↥(A i) → ℝ) :
    mixedPayoff u i σ τ = ∑ a : ↥(A i), τ a * u i σ a := by
  rfl

@[simp, grind =]
theorem mixedPayoff_apply {V : Type*} {A : V → Finset (Finset (V × V))}
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) (τ : ↥(A i) → ℝ) :
    mixedPayoff u i σ τ = ∑ a : ↥(A i), τ a * u i σ a := by
  rfl

/-- For fixed `σ`, `τ ↦ mixedPayoff u i σ τ` is affine and hence quasiconcave on
`strategySimplex ↥(A i)`. -/
theorem quasiconcaveOn_mixedPayoff {V : Type*} {A : V → Finset (Finset (V × V))}
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) :
    QuasiconcaveOn ℝ (strategySimplex ↥(A i)) (mixedPayoff u i σ) := by
  intro r τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
  refine ⟨convex_strategySimplex ↥(A i) hτ₁.1 hτ₂.1 ha hb hab, ?_⟩
  simp only [mixedPayoff_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    r = a * r + b * r := by linear_combination -r * hab
    _ ≤ a * (∑ x : ↥(A i), τ₁ x * u i σ x) + b * (∑ x : ↥(A i), τ₂ x * u i σ x) :=
        add_le_add (mul_le_mul_of_nonneg_left hτ₁.2 ha) (mul_le_mul_of_nonneg_left hτ₂.2 hb)
    _ = ∑ x : ↥(A i), (a * τ₁ x + b * τ₂ x) * u i σ x := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Product best-response correspondence on mixed strategy profiles. -/
def mixedBestResponse {V : Type*} (A : V → Finset (Finset (V × V)))
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (σ : ∀ j : V, ↥(A j) → ℝ) : Set (∀ i : V, ↥(A i) → ℝ) :=
  Set.pi Set.univ fun i ↦ GameTheory.argmaxOn (strategySimplex ↥(A i)) (mixedPayoff u i) σ

/-- Definitional equation for `mixedBestResponse`. -/
theorem mixedBestResponse_def {V : Type*} (A : V → Finset (Finset (V × V)))
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (σ : ∀ j : V, ↥(A j) → ℝ) :
    mixedBestResponse A u σ =
      Set.pi Set.univ fun i ↦ GameTheory.argmaxOn (strategySimplex ↥(A i)) (mixedPayoff u i) σ := by
  rfl

@[simp, grind =]
theorem mem_mixedBestResponse_iff {V : Type*} {A : V → Finset (Finset (V × V))}
    {u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ)}
    {σ τ : ∀ i : V, ↥(A i) → ℝ} :
    τ ∈ mixedBestResponse A u σ ↔
      ∀ i : V, τ i ∈ GameTheory.argmaxOn (strategySimplex ↥(A i)) (mixedPayoff u i) σ := by
  simp [mixedBestResponse_def]

/-- **Mixed-strategy equilibrium existence via Kakutani's fixed-point theorem**:
for any finite agent type `V`, nonempty finite pure outgoing action sets `A i`, and payoffs
`u i σ a` continuous on `strategyProfileSet A`, there exists a mixed Nash equilibrium
`σ_star ∈ strategyProfileSet A`. -/
theorem exists_mixedStableNetwork_kakutani {V : Type*} [Finite V]
    (A : V → Finset (Finset (V × V))) (hA : ∀ i : V, (A i).Nonempty)
    (u : ∀ i : V, ((∀ j : V, ↥(A j) → ℝ) → ↥(A i) → ℝ))
    (hu : ∀ i : V, ∀ a : ↥(A i), ContinuousOn (fun σ ↦ u i σ a) (strategyProfileSet A)) :
    ∃ σ_star ∈ strategyProfileSet A,
      ∀ i : V, ∀ τ ∈ strategySimplex ↥(A i),
        mixedPayoff u i σ_star τ ≤ mixedPayoff u i σ_star (σ_star i) := by
  let _ := Fintype.ofFinite V
  let K : Set (∀ i : V, ↥(A i) → ℝ) := strategyProfileSet A
  have hK_ne : K.Nonempty := nonempty_strategyProfileSet hA
  have hK_comp : IsCompact K := isCompact_strategyProfileSet A
  have hK_conv : Convex ℝ K := convex_strategyProfileSet A
  have hBR_sub : ∀ σ ∈ K, mixedBestResponse A u σ ⊆ K := by
    intro σ _ τ hτ
    rw [mem_mixedBestResponse_iff] at hτ
    exact mem_strategyProfileSet_iff.mpr fun i ↦ GameTheory.argmaxOn_subset (hτ i)
  have hBR_ne : ∀ σ ∈ K, (mixedBestResponse A u σ).Nonempty := by
    intro σ _
    have hcomp_i : ∀ i : V,
        (GameTheory.argmaxOn (strategySimplex ↥(A i)) (mixedPayoff u i) σ).Nonempty :=
      fun i ↦ by
        have _ : Nonempty ↥(A i) := ⟨⟨(hA i).choose, (hA i).choose_spec⟩⟩
        refine GameTheory.nonempty_argmaxOn (nonempty_strategySimplex ↥(A i))
          (isCompact_strategySimplex ↥(A i)) ?_
        have hfun : mixedPayoff u i σ = fun τ ↦ ∑ a : ↥(A i), τ a * u i σ a :=
          funext (mixedPayoff_def u i σ)
        rw [hfun]
        exact (continuous_finsetSum _ fun a _ ↦
          (continuous_apply a).mul continuous_const).continuousOn
    choose τ hτ using hcomp_i
    exact ⟨τ, mem_mixedBestResponse_iff.mpr hτ⟩
  have hBR_conv : ∀ σ ∈ K, Convex ℝ (mixedBestResponse A u σ) := by
    intro σ _
    rw [mixedBestResponse_def]
    exact convex_pi fun i _ ↦ GameTheory.convex_argmaxOn (quasiconcaveOn_mixedPayoff u i σ)
  have hBR_closed : GameTheory.HasClosedGraphOn K K (mixedBestResponse A u) := by
    have hBR_eq : mixedBestResponse A u = fun σ ↦ Set.pi Set.univ fun i ↦
        GameTheory.argmaxOn (strategySimplex ↥(A i)) (mixedPayoff u i) σ :=
      funext (mixedBestResponse_def A u)
    dsimp only [K]
    rw [hBR_eq, strategyProfileSet_def]
    refine GameTheory.HasClosedGraphOn.pi fun i ↦ GameTheory.hasClosedGraphOn_argmaxOn ?_
    have hfun : Function.uncurry (mixedPayoff u i) =
        fun p : (∀ j : V, ↥(A j) → ℝ) × (↥(A i) → ℝ) ↦ ∑ a : ↥(A i), p.2 a * u i p.1 a := by
      ext ⟨σ, τ⟩
      exact mixedPayoff_def u i σ τ
    rw [hfun]
    refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
    exact ContinuousOn.mul ((continuous_apply a).comp continuous_snd).continuousOn
      ((hu i a).comp continuousOn_fst Set.mapsTo_fst_prod)
  obtain ⟨σ_star, hσ_star_K, hσ_star_BR⟩ :=
    GameTheory.kakutani_fixed_point hK_ne hK_comp hK_conv hBR_sub hBR_ne hBR_conv hBR_closed
  rw [mem_mixedBestResponse_iff] at hσ_star_BR
  exact ⟨σ_star, hσ_star_K, fun i τ hτ ↦ (GameTheory.mem_argmaxOn_iff.mp (hσ_star_BR i)).2 τ hτ⟩

/-- Expected outgoing payoff of agent `i` playing pure outgoing link set `a : ↥(A i)` against
an independent mixed strategy profile `σ` of all agents. -/
def expectedOutgoingPayoff {V : Type*} [Fintype V] [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (A : V → Finset (Finset (V × V)))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) (a : ↥(A i)) : ℝ :=
  ∑ p : (∀ j : V, ↥(A j)),
    (∏ j ∈ Finset.univ.erase i, σ j (p j)) *
      (if p i = a then
        agentOutgoingProfit expProfit i (Finset.univ.biUnion fun j ↦ (p j).1)
      else 0)

/-- Definitional equation for `expectedOutgoingPayoff`. -/
theorem expectedOutgoingPayoff_def {V : Type*} [Fintype V] [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (A : V → Finset (Finset (V × V)))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) (a : ↥(A i)) :
    expectedOutgoingPayoff expProfit A i σ a =
      ∑ p : (∀ j : V, ↥(A j)),
        (∏ j ∈ Finset.univ.erase i, σ j (p j)) *
          (if p i = a then
            agentOutgoingProfit expProfit i (Finset.univ.biUnion fun j ↦ (p j).1)
          else 0) := by rfl

@[simp, grind =]
theorem expectedOutgoingPayoff_apply {V : Type*} [Fintype V] [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (A : V → Finset (Finset (V × V)))
    (i : V) (σ : ∀ j : V, ↥(A j) → ℝ) (a : ↥(A i)) :
    expectedOutgoingPayoff expProfit A i σ a =
      ∑ p : (∀ j : V, ↥(A j)),
        (∏ j ∈ Finset.univ.erase i, σ j (p j)) *
          (if p i = a then
            agentOutgoingProfit expProfit i (Finset.univ.biUnion fun j ↦ (p j).1)
          else 0) := by rfl

/-- `expectedOutgoingPayoff` is continuous in the mixed strategy profile `σ`. -/
theorem continuous_expectedOutgoingPayoff {V : Type*} [Fintype V] [DecidableEq V]
    (expProfit : V → V → Finset (V × V) → ℝ) (A : V → Finset (Finset (V × V)))
    (i : V) (a : ↥(A i)) :
    Continuous (fun σ ↦ expectedOutgoingPayoff expProfit A i σ a) := by
  have hfun : (fun σ ↦ expectedOutgoingPayoff expProfit A i σ a) =
      fun σ ↦ ∑ p : (∀ j : V, ↥(A j)),
        (∏ j ∈ Finset.univ.erase i, σ j (p j)) *
          (if p i = a then
            agentOutgoingProfit expProfit i (Finset.univ.biUnion fun j ↦ (p j).1)
          else 0) :=
    funext fun σ ↦ expectedOutgoingPayoff_def expProfit A i σ a
  rw [hfun]
  exact continuous_finsetSum _ fun p _ ↦
    (continuous_finsetProd _ fun j _ ↦
      (continuous_apply (p j)).comp (continuous_apply j)).mul continuous_const

/-- Pure outgoing link action sets for the 4-agent Matching Pennies game. -/
def mpActions (i : Fin 4) : Finset (Finset (Fin 4 × Fin 4)) :=
  if i = 0 then ({(0, 2), (0, 3)} : Finset (Fin 4 × Fin 4)).powerset
  else if i = 1 then ({(1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)).powerset
  else {∅}

/-- Definitional equation for `mpActions`. -/
theorem mpActions_def (i : Fin 4) :
    mpActions i =
      if i = 0 then ({(0, 2), (0, 3)} : Finset (Fin 4 × Fin 4)).powerset
      else if i = 1 then ({(1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)).powerset
      else {∅} := by rfl

/-- Every agent's pure outgoing action set `mpActions i` is nonempty. -/
theorem mpActions_nonempty (i : Fin 4) : (mpActions i).Nonempty := by
  fin_cases i <;> exact ⟨∅, by simp [mpActions_def]⟩

/-- Every pure action profile in `mpActions` induces a valid network configuration in
`mpConfigs`. -/
theorem mpActions_biUnion_mem_mpConfigs (p : ∀ j : Fin 4, ↥(mpActions j)) :
    (Finset.univ.biUnion fun j ↦ (p j).1) ∈ mpConfigs := by
  rw [mem_mpConfigs_iff, Finset.biUnion_subset]
  intro j _
  suffices ∀ S ∈ mpActions j, S ⊆ mpCandEdges from this (p j).1 (p j).2
  intro S hj
  rw [mpActions_def] at hj
  split_ifs at hj
  · intro e he
    rcases Finset.mem_insert.mp (Finset.mem_powerset.mp hj he) with rfl | he'
    · simp
    · simp [Finset.mem_singleton.mp he']
  · intro e he
    rcases Finset.mem_insert.mp (Finset.mem_powerset.mp hj he) with rfl | he'
    · simp
    · simp [Finset.mem_singleton.mp he']
  · rw [Finset.mem_singleton.mp hj]
    exact Finset.empty_subset _

/-- Under any mixed strategy profile `σ ∈ strategyProfileSet mpActions`, every link `(i, j)` has
expected profit strictly exceeding the profitability threshold `1`. -/
theorem one_lt_expected_mpProfit {σ : ∀ k : Fin 4, ↥(mpActions k) → ℝ}
    (hσ : σ ∈ strategyProfileSet mpActions) (i j : Fin 4) :
    1 < ∑ p : (∀ k : Fin 4, ↥(mpActions k)),
      (∏ k : Fin 4, σ k (p k)) * mpProfit i j (Finset.univ.biUnion fun k ↦ (p k).1) := by
  rw [mem_strategyProfileSet_iff] at hσ
  have hw_nonneg : ∀ p : (∀ k : Fin 4, ↥(mpActions k)), 0 ≤ ∏ k : Fin 4, σ k (p k) :=
    fun p ↦ Finset.prod_nonneg fun k _ ↦ (mem_strategySimplex_iff.mp (hσ k)).1 (p k)
  have hw_sum : (∑ p : (∀ k : Fin 4, ↥(mpActions k)), ∏ k : Fin 4, σ k (p k)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ ↦ (mem_strategySimplex_iff.mp (hσ k)).2
  have h2le : ∀ p : (∀ k : Fin 4, ↥(mpActions k)),
      (∏ k : Fin 4, σ k (p k)) * 2 ≤
        (∏ k : Fin 4, σ k (p k)) * mpProfit i j (Finset.univ.biUnion fun k ↦ (p k).1) := by
    intro p
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg p)
    rw [mpProfit_apply]
    exact two_le_mpProfitCont_of_mem_Icc (fun e ↦ edgeIndicator_mem_Icc _ e) i j
  have hsum_ge : 2 ≤ ∑ p : (∀ k : Fin 4, ↥(mpActions k)),
      (∏ k : Fin 4, σ k (p k)) * mpProfit i j (Finset.univ.biUnion fun k ↦ (p k).1) := by
    calc
      (2 : ℝ) = (∑ p : (∀ k : Fin 4, ↥(mpActions k)), ∏ k : Fin 4, σ k (p k)) * 2 := by
        rw [hw_sum, one_mul]
      _ = ∑ p : (∀ k : Fin 4, ↥(mpActions k)), (∏ k : Fin 4, σ k (p k)) * 2 :=
        Finset.sum_mul _ _ 2
      _ ≤ ∑ p : (∀ k : Fin 4, ↥(mpActions k)),
            (∏ k : Fin 4, σ k (p k)) * mpProfit i j (Finset.univ.biUnion fun k ↦ (p k).1) :=
        Finset.sum_le_sum fun p _ ↦ h2le p
  exact lt_of_lt_of_le one_lt_two hsum_ge

/-- **Mixed-equilibrium existence and profitability for `mpProfit`**: although `mpProfit` admits no
pure locally stable network in `mpConfigs`, there exists a mixed Nash equilibrium
`σ_star ∈ strategyProfileSet mpActions` under which every link `(i, j)` has expected profit
strictly above `1`. -/
theorem mpProfit_exists_mixed_equilibrium :
    ∃ σ_star ∈ strategyProfileSet mpActions,
      (∀ i : Fin 4, ∀ τ ∈ strategySimplex ↥(mpActions i),
        mixedPayoff (expectedOutgoingPayoff mpProfit mpActions) i σ_star τ ≤
          mixedPayoff (expectedOutgoingPayoff mpProfit mpActions) i σ_star (σ_star i)) ∧
      (∀ i j : Fin 4,
        1 < ∑ p : (∀ k : Fin 4, ↥(mpActions k)),
          (∏ k : Fin 4, σ_star k (p k)) *
            mpProfit i j (Finset.univ.biUnion fun k ↦ (p k).1)) := by
  obtain ⟨σ_star, hσ_mem, hσ_eq⟩ :=
    exists_mixedStableNetwork_kakutani mpActions mpActions_nonempty
      (expectedOutgoingPayoff mpProfit mpActions)
      fun i a ↦ (continuous_expectedOutgoingPayoff mpProfit mpActions i a).continuousOn
  exact ⟨σ_star, hσ_mem, hσ_eq, one_lt_expected_mpProfit hσ_mem⟩

end Papers.arxiv_2601_11566

end
