module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Core Definitions for Stochastic Dual-Anchor Acceleration

This module defines the algorithmic objects, stochastic oracle assumptions, random-map
conditions, batch schedules, and approximate resolvent subroutine from Yoon and Loizou,
*Dual-Anchor Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding*
(`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.aCoeff`, `Papers.arxiv_2609_36033.sNormSum`: dual-anchoring noise
  weights $a_{N,k} = \frac{1}{(N - k)(N - k - 1)}$ and $S_N = \sum_{k=0}^{N-2} \sqrt{a_{N,k}}$.
- `Papers.arxiv_2609_36033.dualOHM`, `Papers.arxiv_2609_36033.sDualOHM`: deterministic and
  stochastic dual-anchor iterations (`S-Dual-OHM`).
- `Papers.arxiv_2609_36033.IsStochasticOracle`: unbiased, jointly measurable, bounded-variance
  stochastic root-finding oracle.
- `Papers.arxiv_2609_36033.IsStochasticFixedPointOracle`: unbiased, bounded-variance,
  square-nonexpansive-in-expectation stochastic fixed-point oracle.
- `Papers.arxiv_2609_36033.IsRandomOperatorCond`,
  `Papers.arxiv_2609_36033.IsGenRandomOperatorCond`: independent jointly measurable random-map
  conditions for cocoercive and monotone convergence theorems.
- `Papers.arxiv_2609_36033.cocoerciveBatchSchedule`,
  `Papers.arxiv_2609_36033.monotoneBatchSchedule`: optimized batch-size schedules.
- `Papers.arxiv_2609_36033.innerLoopCount`, `Papers.arxiv_2609_36033.approxResolventStep`,
  `Papers.arxiv_2609_36033.approxResolvent`,
  `Papers.arxiv_2609_36033.approxResolventOracleCalls`: inner-loop approximate resolvent
  subroutine and oracle call count.

## Source correspondence

- `Assumption~\ref{ass:oracle}` (`sections/preliminaries.tex`): `IsStochasticOracle`.
- `Condition~\ref{ass:fixed-point}` (`sections/cocoercive.tex`): `IsRandomOperatorCond`.
- `eq:dual` (`sections/cocoercive.tex`): `dualOHM`, `sDualOHM`.
- `eq:optimal-cocoercive` (`sections/cocoercive.tex`): `cocoerciveBatchSchedule`, `sNormSum`.
- `Condition~\ref{ass:monotone-Tk}` (`sections/monotone.tex`): `IsGenRandomOperatorCond`.
- `Algorithm~\ref{alg:resolvent}` (`sections/monotone.tex`): `innerLoopCount`,
  `approxResolventStep`, `approxResolvent`, `approxResolventOracleCalls`.
- `eq:weighted-monotone` (`sections/monotone.tex`): `monotoneBatchSchedule`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_36033

/-! ### Dual-Anchor Weights `aCoeff` and `sNormSum` -/

section Weights

/-- The noise-accumulation weight $a_{N, k} = \frac{1}{(N - k)(N - k - 1)}$. -/
noncomputable def aCoeff (N k : ℕ) : ℝ :=
  1 / (((N : ℝ) - k) * ((N : ℝ) - k - 1))

/-- Definitional unfolding of `aCoeff`. -/
theorem aCoeff_def (N k : ℕ) :
    aCoeff N k = 1 / (((N : ℝ) - k) * ((N : ℝ) - k - 1)) :=
  rfl

/-- Positivity of `aCoeff N k` for `k + 1 < N`. -/
theorem aCoeff_pos {N k : ℕ} (hk : k + 1 < N) : 0 < aCoeff N k := by
  have hk1 : (k : ℝ) + 1 < N := by exact_mod_cast hk
  have h1 : 0 < (N : ℝ) - k - 1 := by linarith
  have h2 : 0 < (N : ℝ) - k := by linarith
  rw [aCoeff_def]
  positivity

/-- Partial-fraction decomposition $a_{N,k} = \frac{1}{N - k - 1} - \frac{1}{N - k}$ for
`k + 1 < N`. -/
theorem aCoeff_eq_sub {N k : ℕ} (hk : k + 1 < N) :
    aCoeff N k = 1 / ((N : ℝ) - k - 1) - 1 / ((N : ℝ) - k) := by
  have hk1 : (k : ℝ) + 1 < N := by exact_mod_cast hk
  have h1 : (N : ℝ) - k - 1 ≠ 0 := by linarith
  have h2 : (N : ℝ) - k ≠ 0 := by linarith
  rw [aCoeff_def]
  field_simp [h1, h2]
  ring

/-- Telescoping sum $\sum_{k=0}^{N-2} a_{N,k} = 1 - \frac{1}{N}$ for `2 ≤ N`. -/
theorem sum_aCoeff {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (N - 1), aCoeff N k = 1 - 1 / (N : ℝ) := by
  have hcongr :
      ∑ k ∈ Finset.range (N - 1), aCoeff N k =
        ∑ k ∈ Finset.range (N - 1), (1 / ((N : ℝ) - (k + 1 : ℕ)) - 1 / ((N : ℝ) - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 1 < N := by
      have := Finset.mem_range.mp hk
      omega
    rw [aCoeff_eq_sub hk', Nat.cast_add, Nat.cast_one]
    ring
  rw [hcongr, Finset.sum_range_sub (fun k ↦ 1 / ((N : ℝ) - k)) (N - 1)]
  have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    have : 1 ≤ N := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hN_cast]
  simp only [Nat.cast_zero, sub_zero]
  ring

/-- Upper bound `aCoeff N k ≤ 1` for `k + 1 < N`. -/
theorem aCoeff_le_one {N k : ℕ} (hk : k + 1 < N) : aCoeff N k ≤ 1 := by
  have hk2 : (k : ℝ) + 2 ≤ N := by exact_mod_cast (show k + 2 ≤ N by omega)
  have h1 : (1 : ℝ) ≤ (N : ℝ) - k - 1 := by linarith
  have h2 : (2 : ℝ) ≤ (N : ℝ) - k := by linarith
  rw [aCoeff_def, div_le_one (by positivity)]
  nlinarith

/-- Upper bound $a_{N,k} \le \frac{2}{(N - k)^2}$ for `k + 1 < N`. -/
theorem aCoeff_le_two_div_sq {N k : ℕ} (hk : k + 1 < N) :
    aCoeff N k ≤ 2 / ((N : ℝ) - k) ^ 2 := by
  have hk2 : (k : ℝ) + 2 ≤ N := by exact_mod_cast (show k + 2 ≤ N by omega)
  have hpos1 : 0 < (N : ℝ) - k - 1 := by linarith
  have hpos2 : 0 < (N : ℝ) - k := by linarith
  have hle : (N : ℝ) - k ≤ 2 * ((N : ℝ) - k - 1) := by linarith
  rw [aCoeff_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Pointwise bound $\sqrt{a_{N,k}} \le \frac{1}{N - k - 1}$ for `k + 1 < N`. -/
theorem sqrt_aCoeff_le {N k : ℕ} (hk : k + 1 < N) :
    Real.sqrt (aCoeff N k) ≤ 1 / ((N : ℝ) - k - 1) := by
  have hk2 : (k : ℝ) + 2 ≤ N := by exact_mod_cast (show k + 2 ≤ N by omega)
  have hpos : 0 < (N : ℝ) - k - 1 := by linarith
  have hpos2 : 0 < (N : ℝ) - k := by linarith
  have hle : aCoeff N k ≤ (1 / ((N : ℝ) - k - 1)) ^ 2 := by
    rw [aCoeff_def, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (div_nonneg zero_le_one hpos.le))

/-- The dual-anchoring weight sum $S_N = \sum_{k=0}^{N-2} \sqrt{a_{N, k}}$. -/
noncomputable def sNormSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N - 1), Real.sqrt (aCoeff N k)

/-- Definitional unfolding of `sNormSum`. -/
theorem sNormSum_def (N : ℕ) :
    sNormSum N = ∑ k ∈ Finset.range (N - 1), Real.sqrt (aCoeff N k) :=
  rfl

/-- Positivity of `sNormSum N` for `2 ≤ N`. -/
theorem sNormSum_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sNormSum N := by
  rw [sNormSum_def]
  have hmem : 0 ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
  have hpos : 0 < aCoeff N 0 := aCoeff_pos (by omega)
  refine Finset.sum_pos' (fun k _ ↦ Real.sqrt_nonneg _) ⟨0, hmem, ?_⟩
  exact Real.sqrt_pos.mpr hpos

/-- Harmonic upper bound $S_N \le 1 + \log N$ for `2 ≤ N`. -/
theorem sNormSum_le_one_add_log {N : ℕ} (hN : 2 ≤ N) :
    sNormSum N ≤ 1 + Real.log N := by
  rw [sNormSum_def]
  have h1 :
      ∑ k ∈ Finset.range (N - 1), Real.sqrt (aCoeff N k) ≤
        ∑ k ∈ Finset.range (N - 1), 1 / ((N : ℝ) - k - 1) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact sqrt_aCoeff_le (by have := Finset.mem_range.mp hk; omega)
  have hrev :
      ∑ k ∈ Finset.range (N - 1), 1 / ((N : ℝ) - k - 1) =
        ∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun j ↦ ((j : ℝ) + 1)⁻¹) (N - 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N - 1 := Finset.mem_range.mp hk
    have hsub : N - 1 - 1 - k = N - (k + 2) := by omega
    have hle2 : k + 2 ≤ N := by omega
    have hcast : ((N - 1 - 1 - k : ℕ) : ℝ) + 1 = (N : ℝ) - k - 1 := by
      rw [hsub, Nat.cast_sub hle2, Nat.cast_add]
      norm_num
      ring
    rw [one_div, hcast]
  have hlog_step :
      ∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((N - 1 : ℕ) : ℝ) :=
    ProbabilityTheory.sum_inv_succ_le_one_add_log (by omega)
  have hlog_mono : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1)) ?_
    exact_mod_cast (by omega : N - 1 ≤ N)
  linarith

end Weights

/-! ### Deterministic and Stochastic Dual-OHM Recursions -/

section DualOHM

/-- The deterministic dual-anchor iteration (`Dual-OHM` / `S-Dual-OHM` pathwise) for fixed
horizon `N`, map sequence `T : ℕ → H → H`, and initial point `x₀ : H`. -/
noncomputable def dualOHM {H : Type*} [AddCommGroup H] [Module ℝ H] (N : ℕ)
    (T : ℕ → H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀)
  | j + 2 =>
      let k := j + 1
      dualOHM N T x₀ k +
        (((N : ℝ) - k - 1) / ((N : ℝ) - k)) •
          (T k (dualOHM N T x₀ k) - T j (dualOHM N T x₀ j))

/-- Initial value of `dualOHM` at `0`. -/
@[simp, grind =]
theorem dualOHM_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → H → H) (x₀ : H) :
    dualOHM N T x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `dualOHM` at `k + 1`. -/
@[simp, grind =]
theorem dualOHM_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → H → H) (x₀ : H) (k : ℕ) :
    dualOHM N T x₀ (k + 1) =
      dualOHM N T x₀ k +
        (((N : ℝ) - k - 1) / ((N : ℝ) - k)) •
          (T k (dualOHM N T x₀ k) -
            if k = 0 then x₀ else T (k - 1) (dualOHM N T x₀ (k - 1))) := by
  cases k with
  | zero => simp [dualOHM]
  | succ j => rfl

/-- `dualOHM N T x₀ k` depends only on `T j` for `j < k`. -/
theorem dualOHM_congr {H : Type*} [AddCommGroup H] [Module ℝ H]
    {N : ℕ} {T₁ T₂ : ℕ → H → H} {x₀ : H} :
    ∀ {k : ℕ}, (∀ j < k, T₁ j = T₂ j) → dualOHM N T₁ x₀ k = dualOHM N T₂ x₀ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hT
      cases k with
      | zero => rfl
      | succ m =>
          have hm : dualOHM N T₁ x₀ m = dualOHM N T₂ x₀ m :=
            ih m (Nat.lt_succ_self m) fun j hj ↦ hT j (Nat.lt_succ_of_lt hj)
          rw [dualOHM_succ, dualOHM_succ, hm, hT m (Nat.lt_succ_self m)]
          cases m with
          | zero => rfl
          | succ p =>
              have hp : dualOHM N T₁ x₀ p = dualOHM N T₂ x₀ p :=
                ih p (by omega) fun j hj ↦ hT j (by omega)
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [hT p (by omega), hp]

/-- Stochastic dual-anchor iteration (`S-Dual-OHM`) run on random maps
`T : ℕ → Ω → H → H`. -/
noncomputable def sDualOHM {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → Ω → H → H) (x₀ : H) (k : ℕ) (ω : Ω) : H :=
  dualOHM N (fun j ↦ T j ω) x₀ k

/-- Definitional unfolding of `sDualOHM`. -/
theorem sDualOHM_def {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → Ω → H → H) (x₀ : H) (k : ℕ) (ω : Ω) :
    sDualOHM N T x₀ k ω = dualOHM N (fun j ↦ T j ω) x₀ k :=
  rfl

/-- Initial value of `sDualOHM` at `0`. -/
@[simp, grind =]
theorem sDualOHM_zero {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → Ω → H → H) (x₀ : H) (ω : Ω) :
    sDualOHM N T x₀ 0 ω = x₀ :=
  rfl

/-- Recursive step of `sDualOHM` at `k + 1`. -/
@[simp, grind =]
theorem sDualOHM_succ {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    (N : ℕ) (T : ℕ → Ω → H → H) (x₀ : H) (k : ℕ) (ω : Ω) :
    sDualOHM N T x₀ (k + 1) ω =
      sDualOHM N T x₀ k ω +
        (((N : ℝ) - k - 1) / ((N : ℝ) - k)) •
          (T k ω (sDualOHM N T x₀ k ω) -
            if k = 0 then x₀ else T (k - 1) ω (sDualOHM N T x₀ (k - 1) ω)) := by
  exact dualOHM_succ N (fun j ↦ T j ω) x₀ k

/-- Pathwise congruence for `sDualOHM` on indices `j < k`. -/
theorem sDualOHM_congr {Ω H : Type*} [AddCommGroup H] [Module ℝ H]
    {N : ℕ} {T₁ T₂ : ℕ → Ω → H → H} {x₀ : H} {k : ℕ} {ω : Ω}
    (h : ∀ j < k, T₁ j ω = T₂ j ω) :
    sDualOHM N T₁ x₀ k ω = sDualOHM N T₂ x₀ k ω :=
  dualOHM_congr h

/-- Measurability of `sDualOHM N T x₀ k` with respect to the prefix σ-algebra `⨆ j < k, m j`. -/
theorem measurable_sDualOHM {Ω H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {m : ℕ → MeasurableSpace Ω} {N : ℕ} {T : ℕ → Ω → H → H} {x₀ : H} :
    ∀ {k : ℕ}, (∀ j < k, Measurable[(m j).prod inferInstance] (Function.uncurry (T j))) →
      Measurable[⨆ j < k, m j] (sDualOHM N T x₀ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hT
      cases k with
      | zero =>
          change Measurable[⨆ j < 0, m j] (fun _ ↦ x₀)
          exact measurable_const
      | succ p =>
          have h_le_succ : (⨆ j < p, m j) ≤ ⨆ j < p + 1, m j :=
            iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl
          have hxp : Measurable[⨆ j < p + 1, m j] (sDualOHM N T x₀ p) :=
            (ih p (Nat.lt_succ_self p) fun j hj ↦
              hT j (Nat.lt_succ_of_lt hj)).mono h_le_succ le_rfl
          have hmp_le : m p ≤ ⨆ j < p + 1, m j :=
            le_iSup₂_of_le p (Nat.lt_succ_self p) le_rfl
          have hTp_meas : Measurable[(⨆ j < p + 1, m j).prod inferInstance]
              (Function.uncurry (T p)) :=
            (hT p (Nat.lt_succ_self p)).mono (MeasurableSpace.prod_mono hmp_le le_rfl) le_rfl
          have hTp_comp : Measurable[⨆ j < p + 1, m j] (fun ω ↦ T p ω (sDualOHM N T x₀ p ω)) :=
            hTp_meas.comp (measurable_id.prodMk hxp)
          have hprev : Measurable[⨆ j < p + 1, m j]
              (fun ω ↦ if p = 0 then x₀ else T (p - 1) ω (sDualOHM N T x₀ (p - 1) ω)) := by
            cases p with
            | zero =>
                simp only [↓reduceIte]
                exact measurable_const
            | succ q =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
                have hq_le : (⨆ j < q, m j) ≤ ⨆ j < q + 1 + 1, m j :=
                  iSup₂_le fun j hj ↦ le_iSup₂_of_le j (by omega) le_rfl
                have hxq : Measurable[⨆ j < q + 1 + 1, m j] (sDualOHM N T x₀ q) :=
                  (ih q (by omega) fun j hj ↦ hT j (by omega)).mono hq_le le_rfl
                have hmq_le : m q ≤ ⨆ j < q + 1 + 1, m j :=
                  le_iSup₂_of_le q (by omega) le_rfl
                have hTq_meas : Measurable[(⨆ j < q + 1 + 1, m j).prod inferInstance]
                    (Function.uncurry (T q)) :=
                  (hT q (by omega)).mono (MeasurableSpace.prod_mono hmq_le le_rfl) le_rfl
                exact hTq_meas.comp (measurable_id.prodMk hxq)
          have hsub : Measurable[⨆ j < p + 1, m j]
              (fun ω ↦ T p ω (sDualOHM N T x₀ p ω) -
                if p = 0 then x₀ else T (p - 1) ω (sDualOHM N T x₀ (p - 1) ω)) :=
            hTp_comp.sub hprev
          have hsmul : Measurable[⨆ j < p + 1, m j]
              (fun ω ↦ (((N : ℝ) - p - 1) / ((N : ℝ) - p)) •
                (T p ω (sDualOHM N T x₀ p ω) -
                  if p = 0 then x₀ else T (p - 1) ω (sDualOHM N T x₀ (p - 1) ω))) :=
            hsub.const_smul (((N : ℝ) - p - 1) / ((N : ℝ) - p))
          rw [show sDualOHM N T x₀ (p + 1) =
            fun ω ↦ sDualOHM N T x₀ p ω +
              (((N : ℝ) - p - 1) / ((N : ℝ) - p)) •
                (T p ω (sDualOHM N T x₀ p ω) -
                  if p = 0 then x₀ else T (p - 1) ω (sDualOHM N T x₀ (p - 1) ω)) from
            funext fun ω ↦ sDualOHM_succ N T x₀ p ω]
          exact hxp.add hsmul

end DualOHM

/-! ### Stochastic Oracles and Random-Map Conditions -/

section Conditions

/-- Jointly measurable, unbiased stochastic root-finding oracle $F(\cdot; \xi)$ with variance
bounded by $\sigma^2$. -/
structure IsStochasticOracle {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (P : Measure Ω) (ξ : Ω → Ξ) (F_oracle : Ξ → H → H) (F : H → H) (σ : ℝ) : Prop where
  /-- Nonnegativity of the standard-deviation bound `σ`. -/
  sigma_nonneg : 0 ≤ σ
  /-- Measurability of the sample random variable `ξ`. -/
  meas_ξ : Measurable ξ
  /-- Joint measurability of `(ξ, x) ↦ F(x; ξ)`. -/
  jointly_meas : Measurable (Function.uncurry F_oracle)
  /-- Square-integrability of `ω ↦ F(x; ξ(ω))` for every `x`. -/
  memLp_oracle : ∀ x : H, MemLp (fun ω ↦ F_oracle (ξ ω) x) 2 P
  /-- Unbiasedness: `E[F(x; ξ)] = F(x)` for every `x`. -/
  unbiased : ∀ x : H, ∫ ω, F_oracle (ξ ω) x ∂P = F x
  /-- Variance bound: `E[‖F(x; ξ) - F(x)‖^2] ≤ σ^2` for every `x`. -/
  var_le : ∀ x : H, ∫ ω, ‖F_oracle (ξ ω) x - F x‖ ^ 2 ∂P ≤ σ ^ 2

/-- Unbiased, bounded-variance, square-nonexpansive-in-expectation stochastic fixed-point
oracle. -/
structure IsStochasticFixedPointOracle {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (P : Measure Ω) (ξ : Ω → Ξ) (T_oracle : Ξ → H → H) (T : H → H) (τ : ℝ) : Prop where
  /-- Nonnegativity of `τ`. -/
  tau_nonneg : 0 ≤ τ
  /-- Measurability of the sample random variable `ξ`. -/
  meas_ξ : Measurable ξ
  /-- Joint measurability of `(ξ, x) ↦ T(x; ξ)`. -/
  jointly_meas : Measurable (Function.uncurry T_oracle)
  /-- Square-integrability of `ω ↦ T(x; ξ(ω))` for every `x`. -/
  memLp_oracle : ∀ x : H, MemLp (fun ω ↦ T_oracle (ξ ω) x) 2 P
  /-- Unbiasedness: `E[T(x; ξ)] = T(x)` for every `x`. -/
  unbiased : ∀ x : H, ∫ ω, T_oracle (ξ ω) x ∂P = T x
  /-- Variance bound: `E[‖T(x; ξ) - T(x)‖^2] ≤ τ^2` for every `x`. -/
  var_le : ∀ x : H, ∫ ω, ‖T_oracle (ξ ω) x - T x‖ ^ 2 ∂P ≤ τ ^ 2
  /-- Square-nonexpansiveness in expectation: `E[‖T(x; ξ) - T(y; ξ)‖^2] ≤ ‖x - y‖^2`. -/
  sq_nonexpansive : ∀ x y : H, ∫ ω, ‖T_oracle (ξ ω) x - T_oracle (ξ ω) y‖ ^ 2 ∂P ≤ ‖x - y‖ ^ 2

/-- Independent jointly measurable random maps `T_k` for `k < M` satisfying bias/variance bound
`σSq k` and square-nonexpansiveness in expectation. -/
structure IsRandomOperatorCond {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (P : Measure Ω) (m : ℕ → MeasurableSpace Ω) (M : ℕ)
    (T : ℕ → Ω → H → H) (T_det : H → H) (σSq : ℕ → ℝ) : Prop where
  /-- Each iteration σ-algebra `m k` is a sub-σ-algebra of the ambient σ-algebra. -/
  hm_le : ∀ k < M, m k ≤ mΩ
  /-- Independence across iterations `k < M`. -/
  indep : ProbabilityTheory.iIndep (fun k : Fin M ↦ m k) P
  /-- Joint measurability of `(ω, u) ↦ T k ω u` with respect to `m k × Borel(H)`. -/
  jointly_meas : ∀ k < M, Measurable[(m k).prod inferInstance] (Function.uncurry (T k))
  /-- Square-integrability of `ω ↦ T k ω u` for every `k < M` and `u : H`. -/
  memLp_map : ∀ k < M, ∀ u : H, MemLp (fun ω ↦ T k ω u) 2 P
  /-- Nonnegativity of `σSq k`. -/
  sigmaSq_nonneg : ∀ k < M, 0 ≤ σSq k
  /-- Bias and variance bound `E[‖T_k(u) - T(v)‖^2] ≤ ‖u - v‖^2 + σ_k^2`. -/
  bias_le : ∀ k < M, ∀ u v : H, ∫ ω, ‖T k ω u - T_det v‖ ^ 2 ∂P ≤ ‖u - v‖ ^ 2 + σSq k
  /-- Square-nonexpansiveness in expectation: `E[‖T_k(u) - T_k(v)‖^2] ≤ ‖u - v‖^2`. -/
  stab_le : ∀ k < M, ∀ u v : H, ∫ ω, ‖T k ω u - T k ω v‖ ^ 2 ∂P ≤ ‖u - v‖ ^ 2

/-- Generalized independent jointly measurable random maps `T_k` for `k < M` with tolerance `ρ k`
and variance `σSq k`. -/
structure IsGenRandomOperatorCond {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (P : Measure Ω) (m : ℕ → MeasurableSpace Ω) (M : ℕ)
    (T : ℕ → Ω → H → H) (T_det : H → H) (xstar : H) (ρ σSq : ℕ → ℝ) : Prop where
  /-- Each iteration σ-algebra `m k` is a sub-σ-algebra of the ambient σ-algebra. -/
  hm_le : ∀ k < M, m k ≤ mΩ
  /-- Independence across iterations `k < M`. -/
  indep : ProbabilityTheory.iIndep (fun k : Fin M ↦ m k) P
  /-- Joint measurability of `(ω, u) ↦ T k ω u` with respect to `m k × Borel(H)`. -/
  jointly_meas : ∀ k < M, Measurable[(m k).prod inferInstance] (Function.uncurry (T k))
  /-- Square-integrability of `ω ↦ T k ω u` for every `k < M` and `u : H`. -/
  memLp_map : ∀ k < M, ∀ u : H, MemLp (fun ω ↦ T k ω u) 2 P
  /-- Nonnegativity of `ρ k`. -/
  rho_nonneg : ∀ k < M, 0 ≤ ρ k
  /-- Nonnegativity of `σSq k`. -/
  sigmaSq_nonneg : ∀ k < M, 0 ≤ σSq k
  /-- Generalized bias/variance bound on `E[‖T k ω u - T_det v‖^2]`. -/
  bias_le : ∀ k < M, ∀ u v : H,
    ∫ ω, ‖T k ω u - T_det v‖ ^ 2 ∂P ≤
      ‖u - v‖ ^ 2 + ρ k * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) + σSq k
  /-- Generalized stability bound on `E[‖T k ω u - T k ω v‖^2]`. -/
  stab_le : ∀ k < M, ∀ u v : H,
    ∫ ω, ‖T k ω u - T k ω v‖ ^ 2 ∂P ≤
      ‖u - v‖ ^ 2 + ρ k * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2 + σSq k)

/-- Every `IsRandomOperatorCond` yields an `IsGenRandomOperatorCond` with `ρ ≡ 0`. -/
theorem IsRandomOperatorCond.toIsGenRandomOperatorCond {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    {P : Measure Ω} {m : ℕ → MeasurableSpace Ω} {M : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {σSq : ℕ → ℝ}
    (h : IsRandomOperatorCond P m M T T_det σSq) (xstar : H) :
    IsGenRandomOperatorCond P m M T T_det xstar (fun _ ↦ 0) σSq where
  hm_le := h.hm_le
  indep := h.indep
  jointly_meas := h.jointly_meas
  memLp_map := h.memLp_map
  rho_nonneg _ _ := le_rfl
  sigmaSq_nonneg := h.sigmaSq_nonneg
  bias_le k hk u v := by simpa only [zero_mul, add_zero] using h.bias_le k hk u v
  stab_le k hk u v := by simpa only [zero_mul, add_zero] using h.stab_le k hk u v

end Conditions

/-! ### Batch Schedules and Approximate Resolvent Subroutine -/

section SchedulesAndResolvent

/-- Mini-batch operator $\frac{1}{B} \sum_{j=0}^{B-1} T(x; \xi_j)$ for `B ≥ 1`. -/
noncomputable def miniBatchOp {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (T_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (B : ℕ) (x : H) : H :=
  ((B : ℝ)⁻¹) • ∑ j ∈ Finset.range B, T_oracle (ξ j) x

/-- Definitional unfolding of `miniBatchOp`. -/
theorem miniBatchOp_def {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (T_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (B : ℕ) (x : H) :
    miniBatchOp T_oracle ξ B x = ((B : ℝ)⁻¹) • ∑ j ∈ Finset.range B, T_oracle (ξ j) x :=
  rfl

/-- Optimized batch schedule $\lceil Q \sqrt{a_{N,k}} / S_N \rceil$ for cocoercive and
fixed-point problems. -/
noncomputable def cocoerciveBatchSchedule (N : ℕ) (Q : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (Q * Real.sqrt (aCoeff N k) / sNormSum N)

/-- Definitional unfolding of `cocoerciveBatchSchedule`. -/
theorem cocoerciveBatchSchedule_def (N : ℕ) (Q : ℝ) (k : ℕ) :
    cocoerciveBatchSchedule N Q k = Nat.ceil (Q * Real.sqrt (aCoeff N k) / sNormSum N) :=
  rfl

/-- Positivity of `cocoerciveBatchSchedule N Q k` when `2 ≤ N`, `k + 1 < N`, and `0 < Q`. -/
theorem cocoerciveBatchSchedule_pos {N k : ℕ} {Q : ℝ}
    (hN : 2 ≤ N) (hk : k + 1 < N) (hQ : 0 < Q) :
    1 ≤ cocoerciveBatchSchedule N Q k := by
  rw [cocoerciveBatchSchedule_def, Nat.one_le_ceil_iff]
  have ha := Real.sqrt_pos.mpr (aCoeff_pos hk)
  have hS := sNormSum_pos hN
  positivity

/-- Optimized batch-size schedule for stochastic monotone Lipschitz root-finding. -/
noncomputable def monotoneBatchSchedule (N : ℕ) (σ ε : ℝ) (k : ℕ) : ℕ :=
  max 1 (Nat.ceil ((1024 * σ ^ 2 / (ε ^ 2 * ((N : ℝ) - k))) *
    Real.sqrt (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * N / ((N : ℝ) - k)))))

/-- Definitional unfolding of `monotoneBatchSchedule`. -/
theorem monotoneBatchSchedule_def (N : ℕ) (σ ε : ℝ) (k : ℕ) :
    monotoneBatchSchedule N σ ε k =
      max 1 (Nat.ceil ((1024 * σ ^ 2 / (ε ^ 2 * ((N : ℝ) - k))) *
        Real.sqrt (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * N / ((N : ℝ) - k))))) :=
  rfl

/-- Every entry of `monotoneBatchSchedule` is at least `1`. -/
theorem one_le_monotoneBatchSchedule (N : ℕ) (σ ε : ℝ) (k : ℕ) :
    1 ≤ monotoneBatchSchedule N σ ε k :=
  le_max_left _ _

/-- Inner Picard iteration parameter $\lceil \log(16 / \rho) / \log(j + 2) \rceil$ for
the approximate resolvent subroutine. -/
noncomputable def innerLoopCount (ρ : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (Real.log (16 / ρ) / Real.log ((j : ℝ) + 2))

/-- Definitional unfolding of `innerLoopCount`. -/
theorem innerLoopCount_def (ρ : ℝ) (j : ℕ) :
    innerLoopCount ρ j = Nat.ceil (Real.log (16 / ρ) / Real.log ((j : ℝ) + 2)) :=
  rfl

/-- Inner Picard descent loop executing `m + 1` steps of `q ↦ p - (α * γ) • G q` from `p`. -/
def approxResolventStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α γ : ℝ) (p : H) (m : ℕ) : H :=
  Nat.iterate (fun q ↦ p - (α * γ) • G q) (m + 1) p

/-- Definitional unfolding of `approxResolventStep`. -/
theorem approxResolventStep_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → H) (α γ : ℝ) (p : H) (m : ℕ) :
    approxResolventStep G α γ p m = Nat.iterate (fun q ↦ p - (α * γ) • G q) (m + 1) p :=
  rfl

/-- Outer-step recurrence for the approximate resolvent subroutine computing $w_j$ for
`j = 0, ..., B`. -/
noncomputable def approxResolventIterate {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (ρ α : ℝ) (u : H) : ℕ → H
  | 0 => u
  | j + 1 =>
      let γ : ℝ := 2 / ((j : ℝ) + 2)
      let p : H := (1 - γ) • approxResolventIterate F_oracle ξ ρ α u j + γ • u
      approxResolventStep (F_oracle (ξ j)) α γ p (innerLoopCount ρ j)

/-- Base case `j = 0` of `approxResolventIterate`. -/
@[simp, grind =]
theorem approxResolventIterate_zero {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (ρ α : ℝ) (u : H) :
    approxResolventIterate F_oracle ξ ρ α u 0 = u :=
  rfl

/-- Inductive step of `approxResolventIterate`. -/
@[simp, grind =]
theorem approxResolventIterate_succ {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (ρ α : ℝ) (u : H) (j : ℕ) :
    approxResolventIterate F_oracle ξ ρ α u (j + 1) =
      approxResolventStep (F_oracle (ξ j)) α (2 / ((j : ℝ) + 2))
        ((1 - 2 / ((j : ℝ) + 2)) • approxResolventIterate F_oracle ξ ρ α u j +
          (2 / ((j : ℝ) + 2)) • u)
        (innerLoopCount ρ j) :=
  rfl

/-- Approximate resolvent operator defined by `B` inner streaming steps with sample budget `B`,
tolerance `ρ`, and stepsize `α`. -/
noncomputable def approxResolvent {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (B : ℕ) (ρ α : ℝ) (u : H) : H :=
  approxResolventIterate F_oracle ξ ρ α u B

/-- Definitional unfolding of `approxResolvent`. -/
theorem approxResolvent_def {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (B : ℕ) (ρ α : ℝ) (u : H) :
    approxResolvent F_oracle ξ B ρ α u = approxResolventIterate F_oracle ξ ρ α u B :=
  rfl

/-- Total number of stochastic oracle evaluations `∑_{j=0}^{B-1} (innerLoopCount ρ j + 1)`
used by one call to `approxResolvent`. -/
noncomputable def approxResolventOracleCalls (B : ℕ) (ρ : ℝ) : ℕ :=
  ∑ j ∈ Finset.range B, (innerLoopCount ρ j + 1)

/-- Definitional unfolding of `approxResolventOracleCalls`. -/
theorem approxResolventOracleCalls_def (B : ℕ) (ρ : ℝ) :
    approxResolventOracleCalls B ρ = ∑ j ∈ Finset.range B, (innerLoopCount ρ j + 1) :=
  rfl

/-- Joint measurability of `miniBatchOp` with respect to the mini-batch σ-algebra. -/
theorem measurable_miniBatchOp {Ω Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {T_oracle : Ξ → H → H} {ξ : ℕ → Ω → Ξ} {B : ℕ} {m_sub : MeasurableSpace Ω}
    (hT : Measurable (Function.uncurry T_oracle))
    (hξ : ∀ j < B, Measurable[m_sub] (ξ j)) :
    Measurable[m_sub.prod inferInstance]
      (Function.uncurry fun ω x ↦ miniBatchOp T_oracle (fun j ↦ ξ j ω) B x) := by
  have hsum : Measurable[m_sub.prod inferInstance]
      (fun p : Ω × H ↦ ∑ j ∈ Finset.range B, T_oracle (ξ j p.1) p.2) := by
    refine Finset.measurable_sum (Finset.range B) fun j hj ↦ ?_
    have hjB : j < B := Finset.mem_range.mp hj
    exact hT.comp (((hξ j hjB).comp measurable_fst).prodMk measurable_snd)
  change Measurable[m_sub.prod inferInstance]
    (fun p : Ω × H ↦ ((B : ℝ)⁻¹) • ∑ j ∈ Finset.range B, T_oracle (ξ j p.1) p.2)
  exact hsum.const_smul ((B : ℝ)⁻¹)

/-- Joint measurability of `approxResolventStep` when `(ω, q) ↦ G ω q` and `(ω, u) ↦ p ω u`
are jointly measurable. -/
private lemma measurable_approxResolventStep {Ω H : Type*} {m_sub : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {G : Ω → H → H} {p : Ω → H → H} {α γ : ℝ} (m_iter : ℕ)
    (hG : Measurable[m_sub.prod inferInstance] (Function.uncurry G))
    (hp : Measurable[m_sub.prod inferInstance] (Function.uncurry p)) :
    Measurable[m_sub.prod inferInstance]
      (fun z : Ω × H ↦ approxResolventStep (G z.1) α γ (p z.1 z.2) m_iter) := by
  have hp' : Measurable[m_sub.prod inferInstance] (fun z : Ω × H ↦ p z.1 z.2) := hp
  have hiter : ∀ n : ℕ, Measurable[m_sub.prod inferInstance]
      (fun z : Ω × H ↦ Nat.iterate (fun q ↦ p z.1 z.2 - (α * γ) • G z.1 q) n (p z.1 z.2)) := by
    intro n
    induction n with
    | zero => simpa using hp'
    | succ r ih =>
        simp only [Function.iterate_succ', Function.comp_def]
        have hGi : Measurable[m_sub.prod inferInstance] (fun z : Ω × H ↦
            G z.1 (Nat.iterate (fun q ↦ p z.1 z.2 - (α * γ) • G z.1 q) r (p z.1 z.2))) :=
          hG.comp (measurable_fst.prodMk ih)
        exact hp'.sub (hGi.const_smul (α * γ))
  simpa only [approxResolventStep_def] using hiter (m_iter + 1)

/-- Joint measurability of `approxResolvent` with respect to the block σ-algebra of its
`B` inner samples. -/
theorem measurable_approxResolvent {Ω Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {F_oracle : Ξ → H → H} {ξ : ℕ → Ω → Ξ} {B : ℕ} {ρ α : ℝ} {m_sub : MeasurableSpace Ω}
    (hF : Measurable (Function.uncurry F_oracle))
    (hξ : ∀ j < B, Measurable[m_sub] (ξ j)) :
    Measurable[m_sub.prod inferInstance]
      (Function.uncurry fun ω u ↦ approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u) := by
  have hiter : ∀ j ≤ B, Measurable[m_sub.prod inferInstance]
      (fun z : Ω × H ↦ approxResolventIterate F_oracle (fun i ↦ ξ i z.1) ρ α z.2 j) := by
    intro j hj
    induction j with
    | zero =>
        simpa only [approxResolventIterate_zero] using measurable_snd
    | succ r ih =>
        have hrB : r < B := Nat.lt_of_succ_le hj
        have hr_meas := ih hrB.le
        let γ : ℝ := 2 / ((r : ℝ) + 2)
        have hp : Measurable[m_sub.prod inferInstance]
            (Function.uncurry fun ω u ↦
              (1 - γ) • approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u r + γ • u) :=
          (hr_meas.const_smul (1 - γ)).add (measurable_snd.const_smul γ)
        have hG : Measurable[m_sub.prod inferInstance]
            (Function.uncurry fun ω q ↦ F_oracle (ξ r ω) q) :=
          hF.comp (((hξ r hrB).comp measurable_fst).prodMk measurable_snd)
        simpa only [approxResolventIterate_succ, Function.uncurry_def, γ] using
          measurable_approxResolventStep (innerLoopCount ρ r) hG hp
  simpa only [Function.uncurry_def, approxResolvent_def] using hiter B le_rfl

end SchedulesAndResolvent

end Papers.arxiv_2609_36033
