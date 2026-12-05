module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge,
   Qihui Wu, "Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation
   for Coordinating Heterogeneous Aircraft Swarms", arXiv:2609.39776 (v1),
   https://arxiv.org/abs/2609.39776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Waterfilling
public import Papers.arxiv_2609_39776.Model

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Solutions to Subproblems (P3) and (P4)

Closed-form optimal power-allocation and auxiliary-variable solutions for the decoupled convex
subproblems (P3) and (P4) in Section III of Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge, and
Qihui Wu, *"Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation for
Coordinating Heterogeneous Aircraft Swarms"* (`arXiv:2609.39776v1`), proved under standard Lean
axioms.

## Main declarations

- **Upper transmit-power caps and box characterization of (P3)**:
  `Papers.arxiv_2609_39776.powerUpperCap`,
  `Papers.arxiv_2609_39776.powerUpperCap_nonneg_iff`,
  `Papers.arxiv_2609_39776.subchannelRate_le_oce_iff_le_powerUpperCap`,
  `Papers.arxiv_2609_39776.subchannelRate_powerUpperCap`,
  `Papers.arxiv_2609_39776.feasibleSetP3`,
  `Papers.arxiv_2609_39776.mem_feasibleSetP3_iff_box`.
- **Subproblem (P3) water-filling and best-response operator**:
  `Papers.arxiv_2609_39776.paperWaterfillingFormula`,
  `Papers.arxiv_2609_39776.subproblemP3Waterfilling`,
  `Papers.arxiv_2609_39776.subproblemP3Waterfilling_zero_aux`,
  `Papers.arxiv_2609_39776.proposition2_optimal_p3_cap`,
  `Papers.arxiv_2609_39776.proposition2_unique_p3_cap`,
  `Papers.arxiv_2609_39776.proposition2_zero_budget`,
  `Papers.arxiv_2609_39776.proposition2_exists_waterLevel`,
  `Papers.arxiv_2609_39776.proposition2_optimal_p3_waterfilling`,
  `Papers.arxiv_2609_39776.proposition2_unique_p3_waterfilling`,
  `Papers.arxiv_2609_39776.proposition2_primal_unique_p3`,
  `Papers.arxiv_2609_39776.proposition2_waterLevel_unique_of_strict`,
  `Papers.arxiv_2609_39776.optimalPowerP3`,
  `Papers.arxiv_2609_39776.optimalValueP3`,
  `Papers.arxiv_2609_39776.errata_prop2_missing_exp_counterexample`,
  `Papers.arxiv_2609_39776.errata_prop2_nonunique_lambda_counterexample`.
- **Subproblem (P4) closed-form minimizer and exact variational capacity**:
  `Papers.arxiv_2609_39776.optimalAuxP4`,
  `Papers.arxiv_2609_39776.optimalValueP4`,
  `Papers.arxiv_2609_39776.optimalAuxP4_nonneg`,
  `Papers.arxiv_2609_39776.isMinOn_subchannelRate_optimalAuxP4`,
  `Papers.arxiv_2609_39776.eq_optimalAuxP4_of_isMinOn`,
  `Papers.arxiv_2609_39776.proposition3_optimal_p4`,
  `Papers.arxiv_2609_39776.proposition3_unique_p4`,
  `Papers.arxiv_2609_39776.approxErgodicCapacity_eq_optimalAuxP4`,
  `Papers.arxiv_2609_39776.subchannelRate_optimalAuxP4_eq_mul_approxErgodicCapacity`,
  `Papers.arxiv_2609_39776.isFeasibleP2_optimalAuxP4_of_isFeasibleP2`,
  `Papers.arxiv_2609_39776.proposition3_optimal_p4_with_oce`,
  `Papers.arxiv_2609_39776.not_oce_of_oce_lt_optimalAuxP4`,
  `Papers.arxiv_2609_39776.not_isFeasibleP2_of_oce_lt_optimalAuxP4`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2609.39776v1`), Section III,
Proposition 2, Proposition 3, and
the subproblem value/solution operators `F(w)`, `f(w)`, `G(p)`, `g(p)` preceding Algorithm 1.

## Formalization Notes

In Proposition 2, the displayed water-filling branch writes the
noise-to-gain subtraction term as `σ^2 / l_k^2` rather than `σ^2 e^{w_k} / l_k^2` (compare
`\label{pupper}`, which retains `e^{w_k}`), and states unqualified uniqueness of the dual water
level `λ` whenever `∑_k p_k^{\mathrm{upper}} > P_{\max}`. Both the verbatim display
`paperWaterfillingFormula` (which agrees with the exact KKT formula at `w = 0`) and the sharp
repaired water-filling allocation `subproblemP3Waterfilling` are formalized below together with
concrete `Fin 2` counterexamples (`errata_prop2_missing_exp_counterexample` and
`errata_prop2_nonunique_lambda_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_39776

open Real Set
open scoped BigOperators Topology

section SubproblemP3

/-- Zero-power evaluation `R_k(w, 0) = (B_k T / ln 2) * (w + e^{-w} - 1)`. -/
theorem subchannelRate_zero_power {K : Type*} (C : SwarmDownlink K) (k : K) (w : ℝ) :
    subchannelRate C k w 0 = (C.B k * C.T / Real.log 2) * (w + Real.exp (-w) - 1) := by
  simp [subchannelRate_def]

/-- Monotonicity at zero transmit power: for `0 ≤ p`, `R_k(w, 0) ≤ R_k(w, p)`. -/
theorem subchannelRate_zero_le_of_nonneg {K : Type*} (C : SwarmDownlink K) (k : K) (w : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    subchannelRate C k w 0 ≤ subchannelRate C k w p := by
  rw [subchannelRate_zero_power, subchannelRate_def]
  have hBT : 0 ≤ C.B k * C.T / Real.log 2 :=
    div_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (Real.log_pos one_lt_two).le
  have hfrac : 0 ≤ p * (C.l k) ^ 2 / (Real.exp w * C.σSq) :=
    div_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_pos (Real.exp_pos w) C.hσSq_pos).le
  have hlog : 0 ≤ Real.log (1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq)) :=
    Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hBT

/-- Coordinatewise upper transmit-power cap `p_k^{\mathrm{upper}}` induced by
the operational-capability entropy bound `E_k` at fixed auxiliary vector `w`:
`(σ^2 e^{w_k} / l_k^2) * (exp(E_k ln 2 / (B_k T) - w_k - e^{-w_k} + 1) - 1)`. -/
noncomputable def powerUpperCap {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (k : K) : ℝ :=
  (C.σSq * Real.exp (w k) / (C.l k) ^ 2) *
    (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - w k - Real.exp (-w k) + 1) - 1)

/-- Definitional unfolding of `powerUpperCap`. -/
lemma powerUpperCap_def {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) :
    powerUpperCap C w = fun k ↦
      (C.σSq * Real.exp (w k) / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - w k - Real.exp (-w k) + 1) - 1) := by
  rfl

/-- Coordinate evaluation of `powerUpperCap`. -/
@[simp, grind =]
lemma powerUpperCap_apply {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (k : K) :
    powerUpperCap C w k =
      (C.σSq * Real.exp (w k) / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - w k - Real.exp (-w k) + 1) - 1) := by
  rfl

/-- Nonnegativity of the upper power cap `powerUpperCap C w k` is equivalent to zero-power
feasibility `R_k(w_k, 0) ≤ E_k` of the auxiliary coordinate `w_k`. -/
theorem powerUpperCap_nonneg_iff {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (k : K) :
    0 ≤ powerUpperCap C w k ↔ subchannelRate C k (w k) 0 ≤ C.E k := by
  rw [powerUpperCap_apply, subchannelRate_zero_power]
  have hB : 0 < C.B k := C.hB_pos k
  have hT : 0 < C.T := C.hT_pos
  have hl : 0 < C.l k := C.hl_pos k
  have hσ : 0 < C.σSq := C.hσSq_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpref : 0 < C.σSq * Real.exp (w k) / (C.l k) ^ 2 := by positivity
  have hexp_iff : ∀ z : ℝ, 1 ≤ Real.exp z ↔ 0 ≤ z :=
    fun z ↦ by rw [← Real.exp_zero, Real.exp_le_exp]
  rw [mul_nonneg_iff_of_pos_left hpref, sub_nonneg, hexp_iff]
  constructor
  · intro h
    have hle : w k + Real.exp (-w k) - 1 ≤ C.E k * Real.log 2 / (C.B k * C.T) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C.B k * C.T / Real.log 2)
    have hrhs : (C.B k * C.T / Real.log 2) * (C.E k * Real.log 2 / (C.B k * C.T)) = C.E k := by
      field_simp
    linarith
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.log 2 / (C.B k * C.T))
    have hlhs :
        (Real.log 2 / (C.B k * C.T)) *
          ((C.B k * C.T / Real.log 2) * (w k + Real.exp (-w k) - 1)) =
        w k + Real.exp (-w k) - 1 := by
      field_simp
    have hrhs : (Real.log 2 / (C.B k * C.T)) * C.E k = C.E k * Real.log 2 / (C.B k * C.T) := by
      ring
    linarith

/-- Operational-capability entropy transformation (`\label{P2b}` ↔ `p_k ≤ p_k^{\mathrm{upper}}`):
for any nonnegative transmit power `0 ≤ p`, `R_k(w_k, p) ≤ E_k` holds if and only if
`p ≤ powerUpperCap C w k`. -/
theorem subchannelRate_le_oce_iff_le_powerUpperCap {K : Type*} (C : SwarmDownlink K)
    (w : K → ℝ) (k : K) {p : ℝ} (hp : 0 ≤ p) :
    subchannelRate C k (w k) p ≤ C.E k ↔ p ≤ powerUpperCap C w k := by
  rw [subchannelRate_def, powerUpperCap_apply]
  have hB : 0 < C.B k := C.hB_pos k
  have hT : 0 < C.T := C.hT_pos
  have hl : 0 < C.l k := C.hl_pos k
  have hσ : 0 < C.σSq := C.hσSq_pos
  have hexp : 0 < Real.exp (w k) := Real.exp_pos (w k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let X : ℝ := 1 + p * (C.l k) ^ 2 / (Real.exp (w k) * C.σSq)
  have hX : 0 < X := by
    dsimp only [X]
    positivity
  let α : ℝ := C.E k * Real.log 2 / (C.B k * C.T) - w k - Real.exp (-w k) + 1
  change (C.B k * C.T / Real.log 2) * (Real.log X + (w k + Real.exp (-w k) - 1)) ≤ C.E k ↔
    p ≤ (C.σSq * Real.exp (w k) / (C.l k) ^ 2) * (Real.exp α - 1)
  have hscale :
      (C.B k * C.T / Real.log 2) * (Real.log X + (w k + Real.exp (-w k) - 1)) ≤ C.E k ↔
        Real.log X ≤ α := by
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.log 2 / (C.B k * C.T))
      have hlhs :
          (Real.log 2 / (C.B k * C.T)) *
            ((C.B k * C.T / Real.log 2) * (Real.log X + (w k + Real.exp (-w k) - 1))) =
          Real.log X + (w k + Real.exp (-w k) - 1) := by
        field_simp
      have hrhs : (Real.log 2 / (C.B k * C.T)) * C.E k = C.E k * Real.log 2 / (C.B k * C.T) := by
        ring
      dsimp only [α]
      linarith
    · intro h
      have hsum : Real.log X + (w k + Real.exp (-w k) - 1) ≤
          C.E k * Real.log 2 / (C.B k * C.T) := by
        dsimp only [α] at h
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ C.B k * C.T / Real.log 2)
      have hrhs : (C.B k * C.T / Real.log 2) * (C.E k * Real.log 2 / (C.B k * C.T)) = C.E k := by
        field_simp
      linarith
  rw [hscale, Real.log_le_iff_le_exp hX]
  dsimp only [X]
  constructor
  · intro h
    have hdiv : p * (C.l k) ^ 2 / (Real.exp (w k) * C.σSq) ≤ Real.exp α - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (by positivity : 0 ≤ C.σSq * Real.exp (w k) / (C.l k) ^ 2)
    have hlhs :
        (C.σSq * Real.exp (w k) / (C.l k) ^ 2) *
          (p * (C.l k) ^ 2 / (Real.exp (w k) * C.σSq)) = p := by
      field_simp
    linarith
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (C.l k) ^ 2 / (Real.exp (w k) * C.σSq))
    have hlhs :
        ((C.l k) ^ 2 / (Real.exp (w k) * C.σSq)) * p =
          p * (C.l k) ^ 2 / (Real.exp (w k) * C.σSq) := by
      ring
    have hrhs :
        ((C.l k) ^ 2 / (Real.exp (w k) * C.σSq)) *
          ((C.σSq * Real.exp (w k) / (C.l k) ^ 2) * (Real.exp α - 1)) =
        Real.exp α - 1 := by
      field_simp
    linarith

/-- Evaluating `subchannelRate` at the upper cap `powerUpperCap C w k` attains the operational
capability entropy bound `E_k` exactly. -/
theorem subchannelRate_powerUpperCap {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (k : K) :
    subchannelRate C k (w k) (powerUpperCap C w k) = C.E k := by
  rw [subchannelRate_def, powerUpperCap_apply]
  have hB : 0 < C.B k := C.hB_pos k
  have hT : 0 < C.T := C.hT_pos
  have hl : 0 < C.l k := C.hl_pos k
  have hσ : 0 < C.σSq := C.hσSq_pos
  have hexp : 0 < Real.exp (w k) := Real.exp_pos (w k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α : ℝ := C.E k * Real.log 2 / (C.B k * C.T) - w k - Real.exp (-w k) + 1
  have hinside :
      1 + ((C.σSq * Real.exp (w k) / (C.l k) ^ 2) * (Real.exp α - 1)) * (C.l k) ^ 2 /
          (Real.exp (w k) * C.σSq) = Real.exp α := by
    field_simp
    ring
  change (C.B k * C.T / Real.log 2) *
      (Real.log (1 + ((C.σSq * Real.exp (w k) / (C.l k) ^ 2) * (Real.exp α - 1)) * (C.l k) ^ 2 /
        (Real.exp (w k) * C.σSq)) + (w k + Real.exp (-w k) - 1)) = C.E k
  rw [hinside, Real.log_exp]
  dsimp only [α]
  field_simp
  ring

/-- Feasible power-allocation set of subproblem (P3) for a fixed auxiliary vector
`w`: total power budget `∑_k p_k ≤ P_{\max}`, nonnegativity `0 ≤ p_k`, and subchannel rate caps
`R_k(w_k, p_k) ≤ E_k`. -/
def feasibleSetP3 {K : Type*} [Fintype K] (C : SwarmDownlink K) (w : K → ℝ) : Set (K → ℝ) :=
  {p : K → ℝ |
    (∑ k, p k ≤ C.Pmax) ∧ (∀ k, 0 ≤ p k) ∧ (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k)}

/-- Definitional unfolding of `feasibleSetP3`. -/
lemma feasibleSetP3_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (w : K → ℝ) :
    feasibleSetP3 C w =
      {p : K → ℝ |
        (∑ k, p k ≤ C.Pmax) ∧ (∀ k, 0 ≤ p k) ∧ (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k)} := by
  rfl

/-- Membership characterization for `feasibleSetP3`. -/
@[simp, grind =]
lemma mem_feasibleSetP3_iff {K : Type*} [Fintype K] {C : SwarmDownlink K} {w p : K → ℝ} :
    p ∈ feasibleSetP3 C w ↔
      (∑ k, p k ≤ C.Pmax) ∧ (∀ k, 0 ≤ p k) ∧ (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k) := by
  rfl

/-- Box-constrained budget-capped orthant reformulation of `feasibleSetP3`:
`p ∈ feasibleSetP3 C w` if and only if `0 ≤ p_k ≤ powerUpperCap C w k` for every `k` and
`∑_k p_k ≤ P_{\max}`. -/
theorem mem_feasibleSetP3_iff_box {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w p : K → ℝ) :
    p ∈ feasibleSetP3 C w ↔
      (∀ k, 0 ≤ p k ∧ p k ≤ powerUpperCap C w k) ∧ ∑ k, p k ≤ C.Pmax := by
  rw [mem_feasibleSetP3_iff]
  constructor
  · rintro ⟨hsum, hp0, hoce⟩
    exact ⟨fun k ↦ ⟨hp0 k, (subchannelRate_le_oce_iff_le_powerUpperCap C w k (hp0 k)).mp (hoce k)⟩,
      hsum⟩
  · rintro ⟨hbox, hsum⟩
    exact ⟨hsum, fun k ↦ (hbox k).1,
      fun k ↦ (subchannelRate_le_oce_iff_le_powerUpperCap C w k (hbox k).1).mpr (hbox k).2⟩

/-- Nonemptiness of `feasibleSetP3 C w` is equivalent to zero-power feasibility
`∀ k, R_k(w_k, 0) ≤ E_k`. -/
theorem nonempty_feasibleSetP3_iff {K : Type*} [Fintype K] (C : SwarmDownlink K) (w : K → ℝ) :
    (feasibleSetP3 C w).Nonempty ↔ ∀ k, subchannelRate C k (w k) 0 ≤ C.E k := by
  constructor
  · rintro ⟨p, hp⟩ k
    rw [mem_feasibleSetP3_iff_box] at hp
    exact (powerUpperCap_nonneg_iff C w k).mp ((hp.1 k).1.trans (hp.1 k).2)
  · intro hoce
    refine ⟨0, ?_⟩
    rw [mem_feasibleSetP3_iff]
    exact ⟨by simp [C.hPmax_nonneg], fun _ ↦ le_rfl, hoce⟩

/-- Verbatim water-filling branch written in `\label{zuiyoujie1}` without the `e^{w_k}` factor in
the noise-to-gain offset: `min(p_k^{\mathrm{upper}}, max(0, B_k T / λ - σ^2 / l_k^2))`. -/
noncomputable def paperWaterfillingFormula {K : Type*} (C : SwarmDownlink K) (w : K → ℝ)
    (lam : ℝ) (k : K) : ℝ :=
  min (powerUpperCap C w k) (max 0 (C.B k * C.T / lam - C.σSq / (C.l k) ^ 2))

/-- Definitional unfolding of `paperWaterfillingFormula`. -/
lemma paperWaterfillingFormula_def {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (lam : ℝ) :
    paperWaterfillingFormula C w lam = fun k ↦
      min (powerUpperCap C w k) (max 0 (C.B k * C.T / lam - C.σSq / (C.l k) ^ 2)) := by
  rfl

/-- Coordinate evaluation of `paperWaterfillingFormula`. -/
@[simp, grind =]
lemma paperWaterfillingFormula_apply {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (lam : ℝ)
    (k : K) :
    paperWaterfillingFormula C w lam k =
      min (powerUpperCap C w k) (max 0 (C.B k * C.T / lam - C.σSq / (C.l k) ^ 2)) := by
  rfl

/-- Repaired box-constrained KKT water-filling formula for subproblem (P3):
`min(p_k^{\mathrm{upper}}, max(0, B_k T / λ - σ^2 e^{w_k} / l_k^2))`. -/
noncomputable def subproblemP3Waterfilling {K : Type*} (C : SwarmDownlink K) (w : K → ℝ)
    (lam : ℝ) (k : K) : ℝ :=
  min (powerUpperCap C w k)
    (max 0 (C.B k * C.T / lam - C.σSq * Real.exp (w k) / (C.l k) ^ 2))

/-- Definitional unfolding of `subproblemP3Waterfilling`. -/
lemma subproblemP3Waterfilling_def {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (lam : ℝ) :
    subproblemP3Waterfilling C w lam = fun k ↦
      min (powerUpperCap C w k)
        (max 0 (C.B k * C.T / lam - C.σSq * Real.exp (w k) / (C.l k) ^ 2)) := by
  rfl

/-- Coordinate evaluation of `subproblemP3Waterfilling`. -/
@[simp, grind =]
lemma subproblemP3Waterfilling_apply {K : Type*} (C : SwarmDownlink K) (w : K → ℝ) (lam : ℝ)
    (k : K) :
    subproblemP3Waterfilling C w lam k =
      min (powerUpperCap C w k)
        (max 0 (C.B k * C.T / lam - C.σSq * Real.exp (w k) / (C.l k) ^ 2)) := by
  rfl

/-- At `w = 0`, the repaired KKT formula `subproblemP3Waterfilling` coincides identically with the
displayed formula `paperWaterfillingFormula`. -/
theorem subproblemP3Waterfilling_zero_aux {K : Type*} (C : SwarmDownlink K) (lam : ℝ) :
    subproblemP3Waterfilling C 0 lam = paperWaterfillingFormula C 0 lam := by
  ext k
  simp [subproblemP3Waterfilling_apply, paperWaterfillingFormula_apply]

/-- Exact bridge from `subproblemP3Waterfilling` to `Optimization.boxWaterfillingAlloc` with
channel weights `B_k T`, effective gains `l_k^2 / (σ^2 e^{w_k})`, and upper caps
`powerUpperCap C w`. -/
theorem subproblemP3Waterfilling_eq_boxWaterfillingAlloc {K : Type*} (C : SwarmDownlink K)
    (w : K → ℝ) (lam : ℝ) :
    subproblemP3Waterfilling C w lam =
      Optimization.boxWaterfillingAlloc (fun k ↦ C.B k * C.T)
        (fun k ↦ (C.l k) ^ 2 / (C.σSq * Real.exp (w k))) (powerUpperCap C w) lam := by
  ext k
  rw [subproblemP3Waterfilling_apply, Optimization.boxWaterfillingAlloc_apply, one_div_div]

private lemma feasibleSetP3_eq_waterfilling_box {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w : K → ℝ) :
    feasibleSetP3 C w =
      {p : K → ℝ |
        (∀ k ∈ (Finset.univ : Finset K), 0 ≤ p k ∧ p k ≤ powerUpperCap C w k) ∧
          ∑ k ∈ (Finset.univ : Finset K), p k ≤ C.Pmax} := by
  ext p
  rw [mem_feasibleSetP3_iff_box]
  simp

private lemma totalSubchannelRate_eq_weighted_log {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w p : K → ℝ) :
    totalSubchannelRate C w p =
      (∑ k : K, (C.B k * C.T) *
          Real.log (1 + ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * p k)) / Real.log 2 +
        totalSubchannelRate C w 0 := by
  rw [totalSubchannelRate_def, totalSubchannelRate_def, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.zero_apply]
  rw [subchannelRate_def, subchannelRate_zero_power]
  have harg :
      p k * (C.l k) ^ 2 / (Real.exp (w k) * C.σSq) =
        ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * p k := by
    ring
  rw [harg]
  ring

private lemma isMaxOn_totalSubchannelRate_iff_weighted_log {K : Type*} [Fintype K]
    (C : SwarmDownlink K) (w : K → ℝ) (S : Set (K → ℝ)) (pStar : K → ℝ) :
    IsMaxOn (totalSubchannelRate C w) S pStar ↔
      IsMaxOn (fun p : K → ℝ ↦ ∑ k ∈ (Finset.univ : Finset K),
        (C.B k * C.T) * Real.log (1 + ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * p k)) S pStar := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro hmax p hp
    have hp' : totalSubchannelRate C w p ≤ totalSubchannelRate C w pStar := hmax hp
    rw [totalSubchannelRate_eq_weighted_log C w p,
      totalSubchannelRate_eq_weighted_log C w pStar] at hp'
    have hdiv :
        (∑ k : K, (C.B k * C.T) *
            Real.log (1 + ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * p k)) / Real.log 2 ≤
          (∑ k : K, (C.B k * C.T) *
            Real.log (1 + ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * pStar k)) / Real.log 2 := by
      linarith
    exact (div_le_div_iff_of_pos_right hlog2).mp hdiv
  · intro hmax p hp
    have hp' :
        ∑ k : K, (C.B k * C.T) *
            Real.log (1 + ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * p k) ≤
          ∑ k : K, (C.B k * C.T) *
            Real.log (1 + ((C.l k) ^ 2 / (C.σSq * Real.exp (w k))) * pStar k) := hmax hp
    change totalSubchannelRate C w p ≤ totalSubchannelRate C w pStar
    rw [totalSubchannelRate_eq_weighted_log C w p, totalSubchannelRate_eq_weighted_log C w pStar]
    have hdiv := div_le_div_of_nonneg_right hp' hlog2.le
    linarith

private lemma weight_pos_of_swarmDownlink {K : Type*} (C : SwarmDownlink K) (k : K) :
    0 < C.B k * C.T :=
  mul_pos (C.hB_pos k) C.hT_pos

private lemma effGain_pos_of_swarmDownlink {K : Type*} (C : SwarmDownlink K) (w : K → ℝ)
    (k : K) :
    0 < (C.l k) ^ 2 / (C.σSq * Real.exp (w k)) :=
  div_pos (sq_pos_of_pos (C.hl_pos k)) (mul_pos C.hσSq_pos (Real.exp_pos (w k)))

/-- Saturated-cap regime of subproblem (P3): when `∀ k, R_k(w_k, 0) ≤ E_k`
and `∑_k p_k^{\mathrm{upper}} ≤ P_{\max}`, the upper-cap allocation `powerUpperCap C w` is feasible,
globally maximizes `totalSubchannelRate C w` over `feasibleSetP3 C w`, and saturates `∑_k E_k`. -/
theorem proposition2_optimal_p3_cap {K : Type*} [Fintype K] (C : SwarmDownlink K) {w : K → ℝ}
    (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k)
    (hcap : ∑ k, powerUpperCap C w k ≤ C.Pmax) :
    powerUpperCap C w ∈ feasibleSetP3 C w ∧
      IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) (powerUpperCap C w) ∧
      totalSubchannelRate C w (powerUpperCap C w) = ∑ k, C.E k := by
  have hu : ∀ k, 0 ≤ powerUpperCap C w k :=
    fun k ↦ (powerUpperCap_nonneg_iff C w k).mpr (hoce k)
  have hmem : powerUpperCap C w ∈ feasibleSetP3 C w :=
    (mem_feasibleSetP3_iff_box C w _).mpr ⟨fun k ↦ ⟨hu k, le_rfl⟩, hcap⟩
  have hmax : IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) (powerUpperCap C w) := by
    rw [isMaxOn_totalSubchannelRate_iff_weighted_log, feasibleSetP3_eq_waterfilling_box]
    exact Optimization.isMaxOn_boxWaterfilling_cap_log
      (fun k _ ↦ weight_pos_of_swarmDownlink C k)
      (fun k _ ↦ effGain_pos_of_swarmDownlink C w k)
  have hval : totalSubchannelRate C w (powerUpperCap C w) = ∑ k, C.E k := by
    simp only [totalSubchannelRate_def, subchannelRate_powerUpperCap]
  exact ⟨hmem, hmax, hval⟩

/-- Uniqueness of the optimal power vector `powerUpperCap C w` in the saturated-cap regime
`∑_k p_k^{\mathrm{upper}} ≤ P_{\max}` of subproblem (P3). -/
theorem proposition2_unique_p3_cap {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w p : K → ℝ} (hcap : ∑ k, powerUpperCap C w k ≤ C.Pmax)
    (hp : p ∈ feasibleSetP3 C w)
    (hmax : IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) p) :
    p = powerUpperCap C w := by
  have hp_box := (mem_feasibleSetP3_iff_box C w p).mp hp
  have hu : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ powerUpperCap C w k :=
    fun k _ ↦ (hp_box.1 k).1.trans (hp_box.1 k).2
  rw [isMaxOn_totalSubchannelRate_iff_weighted_log, feasibleSetP3_eq_waterfilling_box] at hmax
  rw [feasibleSetP3_eq_waterfilling_box] at hp
  ext k
  exact Optimization.eq_on_of_isMaxOn_boxWaterfilling_cap
    (fun j _ ↦ weight_pos_of_swarmDownlink C j)
    (fun j _ ↦ effGain_pos_of_swarmDownlink C w j)
    hu hcap hp hmax (Finset.mem_univ k)

/-- Zero-budget regime `P_{\max} = 0` of subproblem (P3): when `∀ k, R_k(w_k, 0) ≤ E_k` and
`C.Pmax = 0`, the zero vector `0` is the unique feasible and globally optimal power allocation. -/
theorem proposition2_zero_budget {K : Type*} [Fintype K] (C : SwarmDownlink K) {w : K → ℝ}
    (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k) (hP0 : C.Pmax = 0) :
    (0 : K → ℝ) ∈ feasibleSetP3 C w ∧
      IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) 0 ∧
      ∀ p ∈ feasibleSetP3 C w, p = 0 := by
  have hmem0 : (0 : K → ℝ) ∈ feasibleSetP3 C w := by
    rw [mem_feasibleSetP3_iff]
    exact ⟨by simp [hP0], fun _ ↦ le_rfl, hoce⟩
  have huniq : ∀ p ∈ feasibleSetP3 C w, p = 0 := by
    intro p hp
    rw [mem_feasibleSetP3_iff, hP0] at hp
    have hsum0 : ∑ k : K, p k = 0 :=
      le_antisymm hp.1 (Finset.sum_nonneg fun k _ ↦ hp.2.1 k)
    ext k
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp.2.1 j).mp hsum0 k (Finset.mem_univ k)
  refine ⟨hmem0, fun p hp ↦ ?_, huniq⟩
  change totalSubchannelRate C w p ≤ totalSubchannelRate C w 0
  rw [huniq p hp]

/-- Existence of a strictly positive water level `λ > 0` satisfying
`∑_k subproblemP3Waterfilling C w λ k = P_{\max}` in the interior budget regime
`0 < P_{\max} < ∑_k p_k^{\mathrm{upper}}` under zero-power feasibility `∀ k, R_k(w_k, 0) ≤ E_k`. -/
theorem proposition2_exists_waterLevel {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k)
    (hP : 0 < C.Pmax) (hcap : C.Pmax < ∑ k, powerUpperCap C w k) :
    ∃ lam : ℝ, 0 < lam ∧ ∑ k, subproblemP3Waterfilling C w lam k = C.Pmax := by
  have hu : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ powerUpperCap C w k :=
    fun k _ ↦ (powerUpperCap_nonneg_iff C w k).mpr (hoce k)
  obtain ⟨lam, hlam, htot⟩ := Optimization.exists_boxWaterLevel
    (fun k _ ↦ weight_pos_of_swarmDownlink C k)
    (fun k _ ↦ effGain_pos_of_swarmDownlink C w k)
    hu hP hcap
  refine ⟨lam, hlam, ?_⟩
  rw [subproblemP3Waterfilling_eq_boxWaterfillingAlloc, Optimization.sum_boxWaterfillingAlloc]
  exact htot

private lemma boxWaterLevelTotal_eq_of_sum {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} {lam P : ℝ} (htot : ∑ k, subproblemP3Waterfilling C w lam k = P) :
    Optimization.boxWaterLevelTotal (fun k ↦ C.B k * C.T)
      (fun k ↦ (C.l k) ^ 2 / (C.σSq * Real.exp (w k))) (powerUpperCap C w)
      Finset.univ lam = P := by
  rw [← Optimization.sum_boxWaterfillingAlloc, ← subproblemP3Waterfilling_eq_boxWaterfillingAlloc]
  exact htot

/-- Global optimality and feasibility of `subproblemP3Waterfilling C w λ` for subproblem (P3) at
any positive water level `λ > 0` exhausting the power budget `P_{\max}`. -/
theorem proposition2_optimal_p3_waterfilling {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} {lam : ℝ} (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k)
    (hlam : 0 < lam) (htot : ∑ k, subproblemP3Waterfilling C w lam k = C.Pmax) :
    subproblemP3Waterfilling C w lam ∈ feasibleSetP3 C w ∧
      IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) (subproblemP3Waterfilling C w lam) := by
  have hu : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ powerUpperCap C w k :=
    fun k _ ↦ (powerUpperCap_nonneg_iff C w k).mpr (hoce k)
  have htot_box := boxWaterLevelTotal_eq_of_sum C htot
  refine ⟨?_, ?_⟩
  · rw [feasibleSetP3_eq_waterfilling_box, subproblemP3Waterfilling_eq_boxWaterfillingAlloc]
    exact Optimization.boxWaterfillingAlloc_mem_feasible _ _ hu htot_box
  · rw [isMaxOn_totalSubchannelRate_iff_weighted_log, feasibleSetP3_eq_waterfilling_box,
      subproblemP3Waterfilling_eq_boxWaterfillingAlloc]
    exact Optimization.isMaxOn_boxWaterfilling_log
      (fun k _ ↦ weight_pos_of_swarmDownlink C k)
      (fun k _ ↦ effGain_pos_of_swarmDownlink C w k)
      hu hlam htot_box

/-- Primal uniqueness of the optimal power vector `subproblemP3Waterfilling C w λ` in the
water-filling regime of subproblem (P3). -/
theorem proposition2_unique_p3_waterfilling {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w p : K → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (htot : ∑ k, subproblemP3Waterfilling C w lam k = C.Pmax)
    (hp : p ∈ feasibleSetP3 C w)
    (hmax : IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) p) :
    p = subproblemP3Waterfilling C w lam := by
  have hp_box := (mem_feasibleSetP3_iff_box C w p).mp hp
  have hu : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ powerUpperCap C w k :=
    fun k _ ↦ (hp_box.1 k).1.trans (hp_box.1 k).2
  rw [isMaxOn_totalSubchannelRate_iff_weighted_log, feasibleSetP3_eq_waterfilling_box] at hmax
  rw [feasibleSetP3_eq_waterfilling_box] at hp
  have heq := Optimization.eq_on_of_isMaxOn_boxWaterfilling
    (fun k _ ↦ weight_pos_of_swarmDownlink C k)
    (fun k _ ↦ effGain_pos_of_swarmDownlink C w k)
    hu hlam (boxWaterLevelTotal_eq_of_sum C htot) hp hmax
  ext k
  rw [subproblemP3Waterfilling_eq_boxWaterfillingAlloc]
  exact heq (Finset.mem_univ k)

/-- Primal invariance across water levels: any two positive multipliers `λ₁, λ₂ > 0` satisfying
`∑_k subproblemP3Waterfilling C w λᵢ k = P_{\max}` produce identical power allocations. -/
theorem proposition2_primal_unique_p3 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (htot₁ : ∑ k, subproblemP3Waterfilling C w lam₁ k = C.Pmax)
    (htot₂ : ∑ k, subproblemP3Waterfilling C w lam₂ k = C.Pmax) :
    subproblemP3Waterfilling C w lam₁ = subproblemP3Waterfilling C w lam₂ := by
  have heq := Optimization.boxWaterfillingAlloc_eq_on_of_sum_eq
    (fun k _ ↦ weight_pos_of_swarmDownlink C k) hlam₁ hlam₂
    (boxWaterLevelTotal_eq_of_sum C htot₁) (boxWaterLevelTotal_eq_of_sum C htot₂)
  ext k
  rw [subproblemP3Waterfilling_eq_boxWaterfillingAlloc,
    subproblemP3Waterfilling_eq_boxWaterfillingAlloc]
  exact heq (Finset.mem_univ k)

/-- Conditional uniqueness of the dual water level `λ > 0`: if at least one subchannel `k₀` lies
strictly inside `(0, powerUpperCap C w k₀)`, then `λ > 0` is uniquely determined by
`∑_k subproblemP3Waterfilling C w λ k = P_{\max}`. -/
theorem proposition2_waterLevel_unique_of_strict {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (htot₁ : ∑ k, subproblemP3Waterfilling C w lam₁ k = C.Pmax)
    (htot₂ : ∑ k, subproblemP3Waterfilling C w lam₂ k = C.Pmax)
    {k₀ : K} (hpos : 0 < subproblemP3Waterfilling C w lam₁ k₀)
    (hlt : subproblemP3Waterfilling C w lam₁ k₀ < powerUpperCap C w k₀) :
    lam₁ = lam₂ := by
  rw [subproblemP3Waterfilling_eq_boxWaterfillingAlloc] at hpos hlt
  exact Optimization.unique_boxWaterLevel_of_exists_strict
    (fun k _ ↦ weight_pos_of_swarmDownlink C k) hlam₁ hlam₂
    (boxWaterLevelTotal_eq_of_sum C htot₁) (boxWaterLevelTotal_eq_of_sum C htot₂)
    (Finset.mem_univ k₀) hpos hlt

/-- Canonical optimal power-allocation operator `F(w)` of subproblem (P3) for a fixed auxiliary
vector `w`, combining the saturated-cap, interior water-filling, and zero-budget regimes. -/
noncomputable def optimalPowerP3 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w : K → ℝ) : K → ℝ := by
  classical
  exact
    if hcap : ∑ k, powerUpperCap C w k ≤ C.Pmax then
      powerUpperCap C w
    else if h : (∀ k, subchannelRate C k (w k) 0 ≤ C.E k) ∧ 0 < C.Pmax then
      subproblemP3Waterfilling C w
        (Classical.choose (proposition2_exists_waterLevel C h.1 h.2 (lt_of_not_ge hcap)))
    else
      0

/-- In the saturated-cap regime `∑_k p_k^{\mathrm{upper}} ≤ P_{\max}`, `optimalPowerP3 C w` equals
`powerUpperCap C w`. -/
theorem optimalPowerP3_of_sum_le {K : Type*} [Fintype K] (C : SwarmDownlink K) {w : K → ℝ}
    (hcap : ∑ k, powerUpperCap C w k ≤ C.Pmax) :
    optimalPowerP3 C w = powerUpperCap C w := by
  classical
  dsimp only [optimalPowerP3]
  split_ifs
  rfl

/-- In the interior budget regime `0 < P_{\max} < ∑_k p_k^{\mathrm{upper}}` under zero-power
feasibility `∀ k, R_k(w_k, 0) ≤ E_k`, `optimalPowerP3 C w` agrees with
`subproblemP3Waterfilling C w λ` for every `λ > 0` exhausting `P_{\max}` (independent of the
choice of water level). -/
theorem optimalPowerP3_eq_waterfilling {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} {lam : ℝ} (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k)
    (hP : 0 < C.Pmax) (hcap : C.Pmax < ∑ k, powerUpperCap C w k)
    (hlam : 0 < lam) (htot : ∑ k, subproblemP3Waterfilling C w lam k = C.Pmax) :
    optimalPowerP3 C w = subproblemP3Waterfilling C w lam := by
  classical
  have hnot_le : ¬ ∑ k, powerUpperCap C w k ≤ C.Pmax := not_le_of_gt hcap
  have hcond : (∀ k, subchannelRate C k (w k) 0 ≤ C.E k) ∧ 0 < C.Pmax := ⟨hoce, hP⟩
  dsimp only [optimalPowerP3]
  split_ifs
  have hspec := Classical.choose_spec
    (proposition2_exists_waterLevel C hcond.1 hcond.2 (lt_of_not_ge hnot_le))
  exact proposition2_primal_unique_p3 C hspec.1 hlam hspec.2 htot

/-- Optimal value function `f(w) = R(w, F(w))` of subproblem (P3) at fixed auxiliary vector `w`. -/
noncomputable def optimalValueP3 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w : K → ℝ) : ℝ :=
  totalSubchannelRate C w (optimalPowerP3 C w)

/-- Definitional unfolding of `optimalValueP3`. -/
lemma optimalValueP3_def {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    optimalValueP3 C = fun w ↦ totalSubchannelRate C w (optimalPowerP3 C w) := by
  rfl

/-- Evaluation of `optimalValueP3`. -/
@[simp, grind =]
lemma optimalValueP3_apply {K : Type*} [Fintype K] (C : SwarmDownlink K) (w : K → ℝ) :
    optimalValueP3 C w = totalSubchannelRate C w (optimalPowerP3 C w) := by
  rfl

/-- Master feasibility and global optimality specification for `optimalPowerP3 C w` (`F(w)`):
whenever `∀ k, R_k(w_k, 0) ≤ E_k`, `optimalPowerP3 C w` belongs to `feasibleSetP3 C w` and
globally maximizes `totalSubchannelRate C w` over `feasibleSetP3 C w`. -/
theorem optimalPowerP3_mem_and_isMaxOn {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w : K → ℝ} (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k) :
    optimalPowerP3 C w ∈ feasibleSetP3 C w ∧
      IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) (optimalPowerP3 C w) := by
  classical
  dsimp only [optimalPowerP3]
  split_ifs with hcap h
  · have hopt := proposition2_optimal_p3_cap C hoce hcap
    exact ⟨hopt.1, hopt.2.1⟩
  · have hspec := Classical.choose_spec
      (proposition2_exists_waterLevel C h.1 h.2 (lt_of_not_ge hcap))
    exact proposition2_optimal_p3_waterfilling C hoce hspec.1 hspec.2
  · have hP0 : C.Pmax = 0 := by
      have hnotP : ¬ 0 < C.Pmax := fun hP ↦ h ⟨hoce, hP⟩
      linarith [C.hPmax_nonneg]
    have hzero := proposition2_zero_budget C hoce hP0
    exact ⟨hzero.1, hzero.2.1⟩

/-- Every global maximizer of `totalSubchannelRate C w` on `feasibleSetP3 C w` equals
`optimalPowerP3 C w`. -/
theorem eq_optimalPowerP3_of_isMaxOn {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w p : K → ℝ} (hp : p ∈ feasibleSetP3 C w)
    (hmax : IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) p) :
    p = optimalPowerP3 C w := by
  classical
  have hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k :=
    (nonempty_feasibleSetP3_iff C w).mp ⟨p, hp⟩
  dsimp only [optimalPowerP3]
  split_ifs with hcap h
  · exact proposition2_unique_p3_cap C hcap hp hmax
  · have hspec := Classical.choose_spec
      (proposition2_exists_waterLevel C h.1 h.2 (lt_of_not_ge hcap))
    exact proposition2_unique_p3_waterfilling C hspec.1 hspec.2 hp hmax
  · have hP0 : C.Pmax = 0 := by
      have hnotP : ¬ 0 < C.Pmax := fun hP ↦ h ⟨hoce, hP⟩
      linarith [C.hPmax_nonneg]
    exact (proposition2_zero_budget C hoce hP0).2.2 p hp

/-- In the zero-budget regime `C.Pmax = 0` under zero-power feasibility,
`optimalPowerP3 C w = 0`. -/
theorem optimalPowerP3_of_pmax_zero {K : Type*} [Fintype K] (C : SwarmDownlink K) {w : K → ℝ}
    (hoce : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k) (hP0 : C.Pmax = 0) :
    optimalPowerP3 C w = 0 :=
  (proposition2_zero_budget C hoce hP0).2.2 _ (optimalPowerP3_mem_and_isMaxOn C hoce).1

/-- For every `p ∈ feasibleSetP3 C w`, `totalSubchannelRate C w p ≤ optimalValueP3 C w`. -/
theorem totalSubchannelRate_le_optimalValueP3 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {w p : K → ℝ} (hp : p ∈ feasibleSetP3 C w) :
    totalSubchannelRate C w p ≤ optimalValueP3 C w :=
  (optimalPowerP3_mem_and_isMaxOn C ((nonempty_feasibleSetP3_iff C w).mp ⟨p, hp⟩)).2 hp

/-- Joint (P2)-feasibility preservation under the (P3) best-response update `F(w)`: if `(w, p)` is
feasible for (P2), then `(w, optimalPowerP3 C w)` is also feasible for (P2). -/
theorem isFeasibleP2_optimalPowerP3_of_isFeasibleP2 {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    IsFeasibleP2 C w (optimalPowerP3 C w) := by
  rw [isFeasibleP2_iff] at hfeas ⊢
  rcases hfeas with ⟨hoce_p, _, hp0, hw0⟩
  have hoce0 : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k :=
    fun k ↦ (subchannelRate_zero_le_of_nonneg C k (w k) (hp0 k)).trans (hoce_p k)
  have hmem := mem_feasibleSetP3_iff.mp (optimalPowerP3_mem_and_isMaxOn C hoce0).1
  exact ⟨hmem.2.2, hmem.1, hmem.2.1, hw0⟩

end SubproblemP3

section ErrataCounterexamples

/-- Genuine `SwarmDownlink (Fin 2)` counterexample with strictly positive `E_k > 0` and
`P_{\max} > 0` showing that the verbatim formula `paperWaterfillingFormula` (`\label{zuiyoujie1}`
without `e^{w_k}`) is strictly suboptimal on `feasibleSetP3 C w` when `w ≠ 0`: at `w = (ln 4, 0)`,
the unique positive multiplier `λ > 0` satisfying `∑_k paperWaterfillingFormula C w λ k = P_{\max}`
yields `(1, 1) ∈ feasibleSetP3 C w`, which achieves strictly smaller total rate than `(0, 2)`. -/
theorem errata_prop2_missing_exp_counterexample :
    ∃ (C : SwarmDownlink (Fin 2)) (w pAlt : Fin 2 → ℝ) (lam : ℝ),
      (∀ k : Fin 2, 0 < C.E k) ∧
      0 < C.Pmax ∧
      (∀ k : Fin 2, 0 ≤ w k) ∧
      (∀ k : Fin 2, subchannelRate C k (w k) 0 ≤ C.E k) ∧
      C.Pmax < ∑ k : Fin 2, powerUpperCap C w k ∧
      0 < lam ∧
      ∑ k : Fin 2, paperWaterfillingFormula C w lam k = C.Pmax ∧
      (∀ lam' : ℝ, 0 < lam' →
        ∑ k : Fin 2, paperWaterfillingFormula C w lam' k = C.Pmax → lam' = lam) ∧
      paperWaterfillingFormula C w lam ∈ feasibleSetP3 C w ∧
      pAlt ∈ feasibleSetP3 C w ∧
      totalSubchannelRate C w (paperWaterfillingFormula C w lam) <
        totalSubchannelRate C w pAlt ∧
      ¬ IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w)
          (paperWaterfillingFormula C w lam) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : SwarmDownlink (Fin 2) :=
    { B := fun _ ↦ 1, T := Real.log 2, l := fun _ ↦ 1, σSq := 1, E := fun _ ↦ 5, Pmax := 2,
      hB_pos := fun _ ↦ one_pos, hT_pos := hlog2_pos, hl_pos := fun _ ↦ one_pos,
      hσSq_pos := one_pos, hE_nonneg := fun _ ↦ by norm_num, hPmax_nonneg := by norm_num }
  let w : Fin 2 → ℝ := ![Real.log 4, 0]
  let pAlt : Fin 2 → ℝ := ![0, 2]
  let lam : ℝ := Real.log 2 / 2
  have hexp_w0 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  have hexp_neg_w0 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, hexp_w0]; norm_num
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4_le : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hw_nonneg : ∀ k : Fin 2, 0 ≤ w k :=
    Fin.forall_fin_two.mpr ⟨by simpa [w] using hlog4_nonneg, by simp [w]⟩
  have hoce : ∀ k : Fin 2, subchannelRate C k (w k) 0 ≤ C.E k := by
    refine Fin.forall_fin_two.mpr ⟨?_, by simp [subchannelRate_zero_power, C, w]⟩
    rw [subchannelRate_zero_power]
    change (1 * Real.log 2 / Real.log 2) * (Real.log 4 + Real.exp (-Real.log 4) - 1) ≤ 5
    rw [one_mul, div_self hlog2_pos.ne', one_mul, hexp_neg_w0]
    linarith
  have hcap0 : (11 / 4 : ℝ) ≤ powerUpperCap C w 0 := by
    change (11 / 4 : ℝ) ≤ (1 * Real.exp (Real.log 4) / 1 ^ 2) *
      (Real.exp (5 * Real.log 2 / (1 * Real.log 2) - Real.log 4 - Real.exp (-Real.log 4) + 1) - 1)
    rw [hexp_w0, hexp_neg_w0]
    have harg : 5 * Real.log 2 / (1 * Real.log 2) - Real.log 4 - 1 / 4 + 1 =
        23 / 4 - Real.log 4 := by
      field_simp; ring
    rw [harg, Real.exp_sub, hexp_w0]
    linarith [Real.add_one_le_exp (23 / 4 : ℝ)]
  have hcap1 : (5 : ℝ) ≤ powerUpperCap C w 1 := by
    change (5 : ℝ) ≤ (1 * Real.exp 0 / 1 ^ 2) *
      (Real.exp (5 * Real.log 2 / (1 * Real.log 2) - 0 - Real.exp (-0) + 1) - 1)
    have harg : 5 * Real.log 2 / (1 * Real.log 2) - 0 - Real.exp (-0) + 1 = 5 := by
      rw [neg_zero, Real.exp_zero]; field_simp; ring
    rw [harg, Real.exp_zero]
    linarith [Real.add_one_le_exp (5 : ℝ)]
  have hsum_cap : C.Pmax < ∑ k : Fin 2, powerUpperCap C w k := by
    rw [Fin.sum_univ_two]
    change (2 : ℝ) < powerUpperCap C w 0 + powerUpperCap C w 1
    linarith
  have hlam_pos : 0 < lam := div_pos hlog2_pos two_pos
  have hpaper_eq_box : ∀ lam' : ℝ,
      paperWaterfillingFormula C w lam' =
        Optimization.boxWaterfillingAlloc (fun _ ↦ Real.log 2) (fun _ ↦ 1)
          (powerUpperCap C w) lam' := by
    intro lam'
    ext k
    simp [paperWaterfillingFormula_apply, Optimization.boxWaterfillingAlloc_apply, C]
  have hcap_ge_one : ∀ k : Fin 2, 1 ≤ powerUpperCap C w k :=
    Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩
  have hpaper_val : ∀ k : Fin 2, paperWaterfillingFormula C w lam k = 1 := by
    intro k
    rw [paperWaterfillingFormula_apply]
    change min (powerUpperCap C w k) (max 0 (1 * Real.log 2 / (Real.log 2 / 2) - 1 / 1 ^ 2)) = 1
    have hquo : 1 * Real.log 2 / (Real.log 2 / 2) - 1 / 1 ^ 2 = 1 := by
      field_simp; ring
    rw [hquo, max_eq_right zero_le_one, min_eq_right (hcap_ge_one k)]
  have hpaper_sum : ∑ k : Fin 2, paperWaterfillingFormula C w lam k = C.Pmax := by
    rw [Fin.sum_univ_two, hpaper_val 0, hpaper_val 1]; norm_num [C]
  have hlam_uniq : ∀ lam' : ℝ, 0 < lam' →
      ∑ k : Fin 2, paperWaterfillingFormula C w lam' k = C.Pmax → lam' = lam := by
    intro lam' hlam' hsum'
    have htot₁ :
        Optimization.boxWaterLevelTotal (fun _ ↦ Real.log 2) (fun _ ↦ 1)
          (powerUpperCap C w) Finset.univ lam = C.Pmax := by
      rw [← Optimization.sum_boxWaterfillingAlloc, ← hpaper_eq_box]; exact hpaper_sum
    have htot₂ :
        Optimization.boxWaterLevelTotal (fun _ ↦ Real.log 2) (fun _ ↦ 1)
          (powerUpperCap C w) Finset.univ lam' = C.Pmax := by
      rw [← Optimization.sum_boxWaterfillingAlloc, ← hpaper_eq_box]; exact hsum'
    refine (Optimization.unique_boxWaterLevel_of_exists_strict
      (fun _ _ ↦ hlog2_pos) hlam_pos hlam' htot₁ htot₂ (Finset.mem_univ 0) ?_ ?_).symm
    · rw [← hpaper_eq_box, hpaper_val 0]; exact one_pos
    · rw [← hpaper_eq_box, hpaper_val 0]; linarith
  have hpaper_mem : paperWaterfillingFormula C w lam ∈ feasibleSetP3 C w := by
    rw [mem_feasibleSetP3_iff_box]
    exact ⟨fun k ↦ by rw [hpaper_val k]; exact ⟨zero_le_one, hcap_ge_one k⟩, hpaper_sum.le⟩
  have hpAlt_mem : pAlt ∈ feasibleSetP3 C w := by
    rw [mem_feasibleSetP3_iff_box]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, by simp [Fin.sum_univ_two, pAlt, C]⟩
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ powerUpperCap C w 0
      exact ⟨le_rfl, by linarith⟩
    · change 0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ powerUpperCap C w 1
      exact ⟨by norm_num, by linarith⟩
  have hrate_paper :
      totalSubchannelRate C w (paperWaterfillingFormula C w lam) =
        Real.log (5 / 2) + (Real.log 4 - 3 / 4) := by
    rw [totalSubchannelRate_def, Fin.sum_univ_two, hpaper_val 0, hpaper_val 1,
      subchannelRate_def, subchannelRate_def]
    change (1 * Real.log 2 / Real.log 2) *
        (Real.log (1 + 1 * 1 ^ 2 / (Real.exp (Real.log 4) * 1)) +
          (Real.log 4 + Real.exp (-Real.log 4) - 1)) +
      (1 * Real.log 2 / Real.log 2) *
        (Real.log (1 + 1 * 1 ^ 2 / (Real.exp 0 * 1)) + (0 + Real.exp (-0) - 1)) =
      Real.log (5 / 2) + (Real.log 4 - 3 / 4)
    rw [one_mul, div_self hlog2_pos.ne', hexp_w0, hexp_neg_w0, neg_zero, Real.exp_zero]
    have h1 : (1 + 1 * 1 ^ 2 / (4 * 1) : ℝ) = 5 / 4 := by norm_num
    have h2 : (1 + 1 * 1 ^ 2 / (1 * 1) : ℝ) = 2 := by norm_num
    have hlog_mul : Real.log (5 / 4) + Real.log 2 = Real.log (5 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2]
    linarith
  have hrate_alt :
      totalSubchannelRate C w pAlt = Real.log 3 + (Real.log 4 - 3 / 4) := by
    rw [totalSubchannelRate_def, Fin.sum_univ_two, subchannelRate_def, subchannelRate_def]
    change (1 * Real.log 2 / Real.log 2) *
        (Real.log (1 + 0 * 1 ^ 2 / (Real.exp (Real.log 4) * 1)) +
          (Real.log 4 + Real.exp (-Real.log 4) - 1)) +
      (1 * Real.log 2 / Real.log 2) *
        (Real.log (1 + 2 * 1 ^ 2 / (Real.exp 0 * 1)) + (0 + Real.exp (-0) - 1)) =
      Real.log 3 + (Real.log 4 - 3 / 4)
    rw [one_mul, div_self hlog2_pos.ne', hexp_w0, hexp_neg_w0, neg_zero, Real.exp_zero]
    have h0 : (1 + 0 * 1 ^ 2 / (4 * 1) : ℝ) = 1 := by norm_num
    have h2 : (1 + 2 * 1 ^ 2 / (1 * 1) : ℝ) = 3 := by norm_num
    rw [h0, Real.log_one, h2]
    ring
  have hlt_rate :
      totalSubchannelRate C w (paperWaterfillingFormula C w lam) <
        totalSubchannelRate C w pAlt := by
    rw [hrate_paper, hrate_alt]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3)]
  have hnot_max :
      ¬ IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w)
          (paperWaterfillingFormula C w lam) := fun hmax ↦ by
    linarith [show totalSubchannelRate C w pAlt ≤
      totalSubchannelRate C w (paperWaterfillingFormula C w lam) from hmax hpAlt_mem]
  exact ⟨C, w, pAlt, lam, fun _ ↦ by norm_num [C], by norm_num [C], hw_nonneg, hoce, hsum_cap,
    hlam_pos, hpaper_sum, hlam_uniq, hpaper_mem, hpAlt_mem, hlt_rate, hnot_max⟩

/-- Genuine `SwarmDownlink (Fin 2)` counterexample at `w = 0` with strictly positive `E_k > 0`
and `0 < P_{\max} < ∑_k p_k^{\mathrm{upper}}` showing that the dual water level `λ > 0` in
`\label{zuiyoujie1}` need not be unique when every subchannel sits at a box boundary (`0` or
`p_k^{\mathrm{upper}}`): every `λ ∈ [1, 2]` (in particular `λ₁ = 1 ≠ 2 = λ₂`) satisfies
`∑_k p_k^*(λ) = P_{\max}` with the same unique optimal primal allocation `(1, 0)`. -/
theorem errata_prop2_nonunique_lambda_counterexample :
    ∃ (C : SwarmDownlink (Fin 2)) (lam₁ lam₂ : ℝ),
      (∀ k : Fin 2, 0 < C.E k) ∧
      0 < C.Pmax ∧
      C.Pmax < ∑ k : Fin 2, powerUpperCap C 0 k ∧
      0 < lam₁ ∧ 0 < lam₂ ∧ lam₁ ≠ lam₂ ∧
      (∀ lam ∈ Icc (1 : ℝ) 2,
        ∑ k : Fin 2, subproblemP3Waterfilling C 0 lam k = C.Pmax ∧
          ∑ k : Fin 2, paperWaterfillingFormula C 0 lam k = C.Pmax) ∧
      subproblemP3Waterfilling C 0 lam₁ = subproblemP3Waterfilling C 0 lam₂ ∧
      paperWaterfillingFormula C 0 lam₁ = paperWaterfillingFormula C 0 lam₂ := by
  let C : SwarmDownlink (Fin 2) :=
    { B := ![4, 1], T := 1, l := ![1, 1], σSq := 1, E := ![4, 1], Pmax := 1,
      hB_pos := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      hT_pos := one_pos,
      hl_pos := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      hσSq_pos := one_pos,
      hE_nonneg := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      hPmax_nonneg := zero_le_one }
  have hcap_val : ∀ k : Fin 2, powerUpperCap C 0 k = 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change (1 * Real.exp 0 / 1 ^ 2) *
          (Real.exp (4 * Real.log 2 / (4 * 1) - 0 - Real.exp (-0) + 1) - 1) = 1
      rw [neg_zero, Real.exp_zero]
      have harg : 4 * Real.log 2 / (4 * 1) - 0 - 1 + 1 = Real.log 2 := by ring
      rw [harg, Real.exp_log two_pos]; norm_num
    · change (1 * Real.exp 0 / 1 ^ 2) *
          (Real.exp (1 * Real.log 2 / (1 * 1) - 0 - Real.exp (-0) + 1) - 1) = 1
      rw [neg_zero, Real.exp_zero]
      have harg : 1 * Real.log 2 / (1 * 1) - 0 - 1 + 1 = Real.log 2 := by ring
      rw [harg, Real.exp_log two_pos]; norm_num
  have hcap_gt : C.Pmax < ∑ k : Fin 2, powerUpperCap C 0 k := by
    rw [Fin.sum_univ_two, hcap_val 0, hcap_val 1]; norm_num [C]
  have hplateau : ∀ lam ∈ Icc (1 : ℝ) 2,
      ∑ k : Fin 2, subproblemP3Waterfilling C 0 lam k = C.Pmax ∧
        ∑ k : Fin 2, paperWaterfillingFormula C 0 lam k = C.Pmax := by
    intro lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam.1
    have hk0 : subproblemP3Waterfilling C 0 lam 0 = 1 := by
      rw [subproblemP3Waterfilling_apply, hcap_val 0]
      change min 1 (max 0 (4 * 1 / lam - 1 * Real.exp 0 / 1 ^ 2)) = 1
      rw [Real.exp_zero]
      have hdiv : 2 ≤ 4 * 1 / lam := (le_div_iff₀ hlam_pos).mpr (by linarith [hlam.2])
      have hsub : 1 ≤ 4 * 1 / lam - 1 * 1 / 1 ^ 2 := by linarith
      rw [max_eq_right (zero_le_one.trans hsub), min_eq_left hsub]
    have hk1 : subproblemP3Waterfilling C 0 lam 1 = 0 := by
      rw [subproblemP3Waterfilling_apply, hcap_val 1]
      change min 1 (max 0 (1 * 1 / lam - 1 * Real.exp 0 / 1 ^ 2)) = 0
      rw [Real.exp_zero]
      have hdiv : 1 * 1 / lam ≤ 1 := (div_le_iff₀ hlam_pos).mpr (by linarith [hlam.1])
      have hsub : 1 * 1 / lam - 1 * 1 / 1 ^ 2 ≤ 0 := by linarith
      rw [max_eq_left hsub, min_eq_right zero_le_one]
    have hsum_wf : ∑ k : Fin 2, subproblemP3Waterfilling C 0 lam k = C.Pmax := by
      rw [Fin.sum_univ_two, hk0, hk1]; norm_num [C]
    exact ⟨hsum_wf, by rwa [← subproblemP3Waterfilling_zero_aux]⟩
  have hE_pos : ∀ k : Fin 2, 0 < C.E k :=
    Fin.forall_fin_two.mpr ⟨by norm_num [C], by norm_num [C]⟩
  have h1_mem : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2_mem : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have heq_wf : subproblemP3Waterfilling C 0 1 = subproblemP3Waterfilling C 0 2 :=
    proposition2_primal_unique_p3 C one_pos two_pos (hplateau 1 h1_mem).1 (hplateau 2 h2_mem).1
  have heq_paper : paperWaterfillingFormula C 0 1 = paperWaterfillingFormula C 0 2 := by
    rw [← subproblemP3Waterfilling_zero_aux, ← subproblemP3Waterfilling_zero_aux, heq_wf]
  exact ⟨C, 1, 2, hE_pos, one_pos, hcap_gt, one_pos, two_pos, by norm_num,
    hplateau, heq_wf, heq_paper⟩

end ErrataCounterexamples

section SubproblemP4

/-- Optimal auxiliary vector `G(p)` (`w^*`) of subproblem (P4) for a fixed
power vector `p`: `ln((1 + √(1 + 4 p_k l_k^2 / σ^2)) / 2)`. -/
noncomputable def optimalAuxP4 {K : Type*} (C : SwarmDownlink K) (p : K → ℝ) (k : K) : ℝ :=
  Real.log ((1 + Real.sqrt (1 + 4 * p k * (C.l k) ^ 2 / C.σSq)) / 2)

/-- Definitional unfolding of `optimalAuxP4`. -/
lemma optimalAuxP4_def {K : Type*} (C : SwarmDownlink K) (p : K → ℝ) :
    optimalAuxP4 C p = fun k ↦
      Real.log ((1 + Real.sqrt (1 + 4 * p k * (C.l k) ^ 2 / C.σSq)) / 2) := by
  rfl

/-- Coordinate evaluation of `optimalAuxP4`. -/
@[simp, grind =]
lemma optimalAuxP4_apply {K : Type*} (C : SwarmDownlink K) (p : K → ℝ) (k : K) :
    optimalAuxP4 C p k =
      Real.log ((1 + Real.sqrt (1 + 4 * p k * (C.l k) ^ 2 / C.σSq)) / 2) := by
  rfl

/-- At zero power `p = 0`, the optimal auxiliary vector `optimalAuxP4 C 0` vanishes identically. -/
lemma optimalAuxP4_zero {K : Type*} (C : SwarmDownlink K) (k : K) :
    optimalAuxP4 C 0 k = 0 := by
  simp [optimalAuxP4_apply]

/-- Optimal objective value `g(p) = R(G(p), p)` of subproblem (P4) at fixed power vector `p`. -/
noncomputable def optimalValueP4 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (p : K → ℝ) : ℝ :=
  totalSubchannelRate C (optimalAuxP4 C p) p

/-- Definitional unfolding of `optimalValueP4`. -/
lemma optimalValueP4_def {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    optimalValueP4 C = fun p ↦ totalSubchannelRate C (optimalAuxP4 C p) p := by
  rfl

/-- Evaluation of `optimalValueP4`. -/
@[simp, grind =]
lemma optimalValueP4_apply {K : Type*} [Fintype K] (C : SwarmDownlink K) (p : K → ℝ) :
    optimalValueP4 C p = totalSubchannelRate C (optimalAuxP4 C p) p := by
  rfl

/-- Nonnegativity `0 ≤ optimalAuxP4 C p k` for nonnegative power `0 ≤ p k`. -/
theorem optimalAuxP4_nonneg {K : Type*} (C : SwarmDownlink K) {p : K → ℝ} {k : K}
    (hp : 0 ≤ p k) :
    0 ≤ optimalAuxP4 C p k := by
  rw [optimalAuxP4_apply]
  have hsnr : 0 ≤ 4 * p k * (C.l k) ^ 2 / C.σSq :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _)) C.hσSq_pos.le
  have hsqrt : 1 ≤ Real.sqrt (1 + 4 * p k * (C.l k) ^ 2 / C.σSq) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 * p k * (C.l k) ^ 2 / C.σSq)
  exact Real.log_nonneg (by linarith)

/-- Exponential quadratic root identity for `optimalAuxP4`: with `r = exp(optimalAuxP4 C p k)` and
`0 ≤ p k`, `1 ≤ r` and `r ^ 2 - r = p k * (C.l k) ^ 2 / C.σSq`. -/
theorem exp_optimalAuxP4_sq_sub {K : Type*} (C : SwarmDownlink K) {p : K → ℝ} {k : K}
    (hp : 0 ≤ p k) :
    1 ≤ Real.exp (optimalAuxP4 C p k) ∧
      Real.exp (optimalAuxP4 C p k) ^ 2 - Real.exp (optimalAuxP4 C p k) =
        p k * (C.l k) ^ 2 / C.σSq := by
  let a : ℝ := p k * (C.l k) ^ 2 / C.σSq
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hp (sq_nonneg _)) C.hσSq_pos.le
  have h4a : 4 * p k * (C.l k) ^ 2 / C.σSq = 4 * a := by dsimp only [a]; ring
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + 4 * a) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 * a)
  let r : ℝ := (1 + Real.sqrt (1 + 4 * a)) / 2
  have hr_ge : 1 ≤ r := by dsimp only [r]; linarith
  have hexp : Real.exp (optimalAuxP4 C p k) = r := by
    rw [optimalAuxP4_apply, h4a]
    exact Real.exp_log (lt_of_lt_of_le one_pos hr_ge)
  rw [hexp]
  refine ⟨hr_ge, ?_⟩
  have hsq : Real.sqrt (1 + 4 * a) ^ 2 = 1 + 4 * a := Real.sq_sqrt (by linarith)
  dsimp only [r]
  calc
    ((1 + Real.sqrt (1 + 4 * a)) / 2) ^ 2 - (1 + Real.sqrt (1 + 4 * a)) / 2 =
        (Real.sqrt (1 + 4 * a) ^ 2 - 1) / 4 := by ring
    _ = a := by rw [hsq]; ring

private lemma approxCapacityTerm_pointwise_min {K : Type*} (C : SwarmDownlink K)
    {p : K → ℝ} {k : K} (hp : 0 ≤ p k) (w : ℝ) :
    approxCapacityTerm (C.l k) C.σSq (p k) (optimalAuxP4 C p k) ≤
      approxCapacityTerm (C.l k) C.σSq (p k) w ∧
      (w ≠ optimalAuxP4 C p k →
        approxCapacityTerm (C.l k) C.σSq (p k) (optimalAuxP4 C p k) <
          approxCapacityTerm (C.l k) C.σSq (p k) w) := by
  let a : ℝ := p k * (C.l k) ^ 2 / C.σSq
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hp (sq_nonneg _)) C.hσSq_pos.le
  let wStar : ℝ := optimalAuxP4 C p k
  let r : ℝ := Real.exp wStar
  obtain ⟨hr_ge, hr_sq⟩ := exp_optimalAuxP4_sq_sub C hp
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr_ge
  have ha_eq : a = r ^ 2 - r := by
    change p k * (C.l k) ^ 2 / C.σSq = r ^ 2 - r
    linarith [hr_sq]
  have hr_add : r + a = r ^ 2 := by linarith [ha_eq]
  let x : ℝ := Real.exp w
  have hx_pos : 0 < x := Real.exp_pos w
  have hxa_pos : 0 < x + a := add_pos_of_pos_of_nonneg hx_pos ha
  have hlog_rewrite : ∀ u : ℝ,
      Real.log (1 + p k * (C.l k) ^ 2 / (Real.exp u * C.σSq)) +
          (u + Real.exp (-u) - 1) =
        Real.log (Real.exp u + a) + 1 / Real.exp u - 1 := by
    intro u
    have hu_pos : 0 < Real.exp u := Real.exp_pos u
    have hfrac : p k * (C.l k) ^ 2 / (Real.exp u * C.σSq) = a / Real.exp u := by
      dsimp only [a]; ring
    have h1_pos : 0 < 1 + a / Real.exp u :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg ha hu_pos.le)
    have hmul : (1 + a / Real.exp u) * Real.exp u = Real.exp u + a := by field_simp
    have hlog_sum : Real.log (1 + a / Real.exp u) + u = Real.log (Real.exp u + a) := by
      calc
        Real.log (1 + a / Real.exp u) + u =
            Real.log (1 + a / Real.exp u) + Real.log (Real.exp u) := by rw [Real.log_exp]
        _ = Real.log ((1 + a / Real.exp u) * Real.exp u) := by
          rw [← Real.log_mul h1_pos.ne' hu_pos.ne']
        _ = Real.log (Real.exp u + a) := by rw [hmul]
    rw [hfrac, Real.exp_neg, ← one_div]
    linarith
  have hterm_star :
      approxCapacityTerm (C.l k) C.σSq (p k) wStar =
        (Real.log (r ^ 2) + 1 / r - 1) / Real.log 2 := by
    rw [approxCapacityTerm_eq_div_log_two, hlog_rewrite wStar]
    change (Real.log (r + a) + 1 / r - 1) / Real.log 2 = _
    rw [hr_add]
  have hterm_w :
      approxCapacityTerm (C.l k) C.σSq (p k) w =
        (Real.log (x + a) + 1 / x - 1) / Real.log 2 := by
    rw [approxCapacityTerm_eq_div_log_two, hlog_rewrite w]
  have hq_pos : 0 < r ^ 2 / (x + a) := div_pos (sq_pos_of_pos hr_pos) hxa_pos
  have hlog_diff : Real.log (r ^ 2) - Real.log (x + a) = Real.log (r ^ 2 / (x + a)) := by
    rw [Real.log_div (sq_pos_of_pos hr_pos).ne' hxa_pos.ne']
  have hrat :
      (r ^ 2 / (x + a) - 1) + (1 / r - 1 / x) =
        -((r - 1) * (x - r) ^ 2) / (r * x * (x + a)) := by
    field_simp
    rw [ha_eq]
    ring
  have hrhs_nonpos : -((r - 1) * (x - r) ^ 2) / (r * x * (x + a)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (by linarith) (sq_nonneg _)))
      (mul_pos (mul_pos hr_pos hx_pos) hxa_pos).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hterm_star, hterm_w]
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hlog_le := Real.log_le_sub_one_of_pos hq_pos
    exact div_le_div_of_nonneg_right (by linarith [hlog_diff, hrat, hrhs_nonpos]) hlog2_pos.le
  · have hxr_ne : x ≠ r := fun hxeq ↦ hne (Real.exp_injective hxeq)
    have hq_ne_one : r ^ 2 / (x + a) ≠ 1 := fun hq1 ↦
      hxr_ne (by linarith [(div_eq_one_iff_eq hxa_pos.ne').mp hq1, hr_add])
    have hlog_lt := Real.log_lt_sub_one_of_pos hq_pos hq_ne_one
    exact div_lt_div_of_pos_right (by linarith [hlog_diff, hrat, hrhs_nonpos]) hlog2_pos

/-- Coordinatewise global minimization of `w ↦ subchannelRate C k w (p k)` on `[0, ∞)` at
`optimalAuxP4 C p k`. -/
theorem isMinOn_subchannelRate_optimalAuxP4 {K : Type*} (C : SwarmDownlink K)
    {p : K → ℝ} {k : K} (hp : 0 ≤ p k) :
    IsMinOn (fun w ↦ subchannelRate C k w (p k)) (Ici 0) (optimalAuxP4 C p k) := by
  intro w _
  change subchannelRate C k (optimalAuxP4 C p k) (p k) ≤ subchannelRate C k w (p k)
  rw [subchannelRate_eq_mul_approx, subchannelRate_eq_mul_approx]
  exact mul_le_mul_of_nonneg_left (approxCapacityTerm_pointwise_min C hp w).1
    (weight_pos_of_swarmDownlink C k).le

/-- Coordinatewise uniqueness of the minimizer `optimalAuxP4 C p k` of
`w ↦ subchannelRate C k w (p k)` over `[0, ∞)`. -/
theorem eq_optimalAuxP4_of_isMinOn {K : Type*} (C : SwarmDownlink K)
    {p : K → ℝ} {k : K} {w : ℝ} (hp : 0 ≤ p k)
    (hmin : IsMinOn (fun u ↦ subchannelRate C k u (p k)) (Ici 0) w) :
    w = optimalAuxP4 C p k := by
  by_contra hne
  have hle : subchannelRate C k w (p k) ≤ subchannelRate C k (optimalAuxP4 C p k) (p k) :=
    hmin (optimalAuxP4_nonneg C hp)
  have hlt : subchannelRate C k (optimalAuxP4 C p k) (p k) < subchannelRate C k w (p k) := by
    rw [subchannelRate_eq_mul_approx, subchannelRate_eq_mul_approx]
    exact mul_lt_mul_of_pos_left ((approxCapacityTerm_pointwise_min C hp w).2 hne)
      (weight_pos_of_swarmDownlink C k)
  linarith

/-- Global optimality and nonnegativity of `optimalAuxP4 C p` (`G(p)`) for the `K`-channel
subproblem (P4). -/
theorem proposition3_optimal_p4 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    optimalAuxP4 C p ∈ {w : K → ℝ | ∀ k, 0 ≤ w k} ∧
      IsMinOn (fun w ↦ totalSubchannelRate C w p) {w : K → ℝ | ∀ k, 0 ≤ w k}
        (optimalAuxP4 C p) := by
  refine ⟨fun k ↦ optimalAuxP4_nonneg C (hp k), fun w hw ↦ ?_⟩
  change totalSubchannelRate C (optimalAuxP4 C p) p ≤ totalSubchannelRate C w p
  rw [totalSubchannelRate_def, totalSubchannelRate_def]
  exact Finset.sum_le_sum fun k _ ↦ isMinOn_subchannelRate_optimalAuxP4 C (hp k) (hw k)

/-- Global uniqueness of the optimal auxiliary vector `optimalAuxP4 C p` (`G(p)`) for subproblem
(P4) over `{w : K → ℝ | ∀ k, 0 ≤ w k}`. -/
theorem proposition3_unique_p4 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p w : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hmin : IsMinOn (fun u ↦ totalSubchannelRate C u p) {u : K → ℝ | ∀ k, 0 ≤ u k} w) :
    w = optimalAuxP4 C p := by
  ext k₀
  by_contra hne
  have hle : totalSubchannelRate C w p ≤ totalSubchannelRate C (optimalAuxP4 C p) p :=
    hmin (fun k ↦ optimalAuxP4_nonneg C (hp k))
  have hlt : totalSubchannelRate C (optimalAuxP4 C p) p < totalSubchannelRate C w p := by
    rw [totalSubchannelRate_def, totalSubchannelRate_def]
    refine Finset.sum_lt_sum
      (fun k _ ↦ by
        rw [subchannelRate_eq_mul_approx, subchannelRate_eq_mul_approx]
        exact mul_le_mul_of_nonneg_left (approxCapacityTerm_pointwise_min C (hp k) (w k)).1
          (weight_pos_of_swarmDownlink C k).le)
      ⟨k₀, Finset.mem_univ k₀, by
        rw [subchannelRate_eq_mul_approx, subchannelRate_eq_mul_approx]
        exact mul_lt_mul_of_pos_left
          ((approxCapacityTerm_pointwise_min C (hp k₀) (w k₀)).2 hne)
          (weight_pos_of_swarmDownlink C k₀)⟩
  linarith

/-- Exact variational attainment of `approxErgodicCapacity` at
`optimalAuxP4 C p k`: for `0 ≤ p k`, `C_{k,\mathrm{ap}}(p_k)` equals
`approxCapacityTerm (C.l k) C.σSq (p k) (optimalAuxP4 C p k)`. -/
theorem approxErgodicCapacity_eq_optimalAuxP4 {K : Type*} (C : SwarmDownlink K)
    {p : K → ℝ} {k : K} (hp : 0 ≤ p k) :
    approxErgodicCapacity (C.l k) C.σSq (p k) =
      approxCapacityTerm (C.l k) C.σSq (p k) (optimalAuxP4 C p k) := by
  apply le_antisymm
  · exact approxErgodicCapacity_le C.hσSq_pos hp (optimalAuxP4_nonneg C hp)
  · rw [approxErgodicCapacity_def]
    refine le_csInf ⟨_, ⟨optimalAuxP4 C p k, optimalAuxP4_nonneg C hp, rfl⟩⟩ ?_
    rintro _ ⟨w, _, rfl⟩
    exact (approxCapacityTerm_pointwise_min C hp w).1

/-- Evaluating `subchannelRate` at the optimal auxiliary coordinate `optimalAuxP4 C p k` recovers
the exact approximate ergodic data volume `B_k T C_{k,\mathrm{ap}}(p_k)`. -/
theorem subchannelRate_optimalAuxP4_eq_mul_approxErgodicCapacity {K : Type*}
    (C : SwarmDownlink K) {p : K → ℝ} {k : K} (hp : 0 ≤ p k) :
    subchannelRate C k (optimalAuxP4 C p k) (p k) =
      C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k) := by
  rw [subchannelRate_eq_mul_approx, approxErgodicCapacity_eq_optimalAuxP4 C hp]

/-- Total rate value `g(p) = optimalValueP4 C p` equals the sum of approximate ergodic data
volumes `∑_k B_k T C_{k,\mathrm{ap}}(p_k)` whenever `∀ k, 0 ≤ p k`. -/
theorem optimalValueP4_eq_sum_approxErgodicCapacity {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    optimalValueP4 C p = ∑ k, C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k) := by
  rw [optimalValueP4_apply, totalSubchannelRate_def]
  exact Finset.sum_congr rfl fun k _ ↦
    subchannelRate_optimalAuxP4_eq_mul_approxErgodicCapacity C (hp k)

/-- Operational-capability entropy feasibility retention for subproblem (P4): if `(w, p)` is
jointly feasible for (P2), then `(optimalAuxP4 C p, p)` is also jointly feasible for (P2). -/
theorem isFeasibleP2_optimalAuxP4_of_isFeasibleP2 {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    IsFeasibleP2 C (optimalAuxP4 C p) p := by
  rw [isFeasibleP2_iff] at hfeas ⊢
  rcases hfeas with ⟨hoce, hsum, hp0, hw0⟩
  refine ⟨fun k ↦ ?_, hsum, hp0, fun k ↦ optimalAuxP4_nonneg C (hp0 k)⟩
  exact (isMinOn_subchannelRate_optimalAuxP4 C (hp0 k) (hw0 k)).trans (hoce k)

/-- For every `w` with `∀ k, 0 ≤ w k` and `p` with `∀ k, 0 ≤ p k`,
`optimalValueP4 C p ≤ totalSubchannelRate C w p`. -/
theorem optimalValueP4_le_totalSubchannelRate {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hw : ∀ k, 0 ≤ w k) (hp : ∀ k, 0 ≤ p k) :
    optimalValueP4 C p ≤ totalSubchannelRate C w p :=
  (proposition3_optimal_p4 C hp).2 hw

/-- Feasibility-preserving version of Proposition 3: if `∀ k, 0 ≤ p k` and
`optimalAuxP4 C p` satisfies all OCE constraints `R_k(G(p)_k, p_k) ≤ E_k`, then
`optimalAuxP4 C p` belongs to and globally minimizes `totalSubchannelRate C · p` over the
OCE-constrained feasible set
`{w | (∀ k, 0 ≤ w k) ∧ ∀ k, subchannelRate C k (w k) (p k) ≤ C.E k}`. -/
theorem proposition3_optimal_p4_with_oce {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hoce : ∀ k, subchannelRate C k (optimalAuxP4 C p k) (p k) ≤ C.E k) :
    optimalAuxP4 C p ∈
        {w : K → ℝ | (∀ k, 0 ≤ w k) ∧ ∀ k, subchannelRate C k (w k) (p k) ≤ C.E k} ∧
      IsMinOn (fun w ↦ totalSubchannelRate C w p)
        {w : K → ℝ | (∀ k, 0 ≤ w k) ∧ ∀ k, subchannelRate C k (w k) (p k) ≤ C.E k}
        (optimalAuxP4 C p) := by
  have hopt := proposition3_optimal_p4 C hp
  exact ⟨⟨hopt.1, hoce⟩, fun _ hw ↦ hopt.2 hw.1⟩

/-- Infeasibility branch in the proof of Proposition 3:
if `0 ≤ p k₀` and the closed-form minimizer `optimalAuxP4 C p k₀` violates the OCE constraint
`C.E k₀ < R_{k₀}(G(p)_{k₀}, p_{k₀})`, then no nonnegative `w` can satisfy the OCE constraint
at `k₀`. -/
theorem not_oce_of_oce_lt_optimalAuxP4 {K : Type*} (C : SwarmDownlink K) {p : K → ℝ}
    {k₀ : K} (hp₀ : 0 ≤ p k₀)
    (hfail : C.E k₀ < subchannelRate C k₀ (optimalAuxP4 C p k₀) (p k₀)) :
    ¬ ∃ w : K → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ k, subchannelRate C k (w k) (p k) ≤ C.E k := by
  rintro ⟨w, hw, hoce⟩
  have hle : subchannelRate C k₀ (optimalAuxP4 C p k₀) (p k₀) ≤ C.E k₀ :=
    (isMinOn_subchannelRate_optimalAuxP4 C hp₀ (hw k₀)).trans (hoce k₀)
  linarith

/-- Joint (P2)-infeasibility of `p` whenever `optimalAuxP4 C p` violates any OCE bound
`C.E k₀`: there exists no `w` with `IsFeasibleP2 C w p`. -/
theorem not_isFeasibleP2_of_oce_lt_optimalAuxP4 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p : K → ℝ} (hfail : ∃ k₀, C.E k₀ < subchannelRate C k₀ (optimalAuxP4 C p k₀) (p k₀)) :
    ¬ ∃ w, IsFeasibleP2 C w p := by
  rcases hfail with ⟨k₀, hk₀⟩
  rintro ⟨w, hfeas⟩
  rcases isFeasibleP2_iff.mp hfeas with ⟨hoce, _, hp, hw⟩
  exact not_oce_of_oce_lt_optimalAuxP4 C (hp k₀) hk₀ ⟨w, hw, hoce⟩

end SubproblemP4

end Papers.arxiv_2609_39776
