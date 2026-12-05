module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Bansal, Jiahui Liu, "Online learning
   of quantum states under structure", arXiv:2608.05740, https://arxiv.org/abs/2608.05740.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.FTRL
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_05740.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Outcome Measurements and Logarithmic Regret under Squared `L_2` Loss

Formalizes the Informal Proposition (Section 2, lines 188–207) and Appendix A
(`apd:structuredLoss`, lines 501–647, including Lemma `lemma:lossesWithAdpativeDecision` and the
final unnumbered Proposition) of Bansal and Liu, *Online learning of quantum states under
structure* (`arXiv:2608.05740`).

## Main definitions

* `Papers.arxiv_2608_05740.outcomeProbVec`: true outcome probability vector
  `b_t = (Re(tr(E_{t,k} ρ)))_{k ∈ K}` in `EuclideanSpace ℝ K`.
* `Papers.arxiv_2608_05740.btlAvg`: Be-the-Leader running average
  `y_t = (1 / (t + 1)) ∑_{i ≤ t} b_i`.
* `Papers.arxiv_2608_05740.ftlAvg`: Follow-the-Leader averaging prediction
  (`x_0` at round `0`, `y_{t-1}` at round `t ≥ 1`).

## Main results

* `Papers.arxiv_2608_05740.lemma_lossesWithAdaptiveDecision_literal_false`: counterexample to
  the literal off-by-one upper limit `t - 1` in Lemma `lemma:lossesWithAdpativeDecision`.
* `Papers.arxiv_2608_05740.be_the_leader_le`: repaired Lemma `lemma:lossesWithAdpativeDecision`
  (Orabona Lemma 1.2), proved via `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL.add_sum_le`.
* `Papers.arxiv_2608_05740.norm_outcomeProbVec_le_one`: every `K`-outcome sub-POVM probability
  vector satisfies `‖b_t‖_2 ≤ 1`, independent of both qubit count and outcome count `K`.
* `Papers.arxiv_2608_05740.ftl_sq_l2_regret_le`: for `‖b_t‖_2 ≤ B` and `‖x_0‖_2 ≤ B`,
  `R_T ≤ 8 B^2 (1 + log T)`.
* `Papers.arxiv_2608_05740.multiOutcome_ftl_regret_le` and
  `Papers.arxiv_2608_05740.multiOutcome_ftl_regret_isBigO_log`: in the `K`-outcome quantum
  measurement setting with `‖x_0‖_2 ≤ 1` (e.g. `x_0 = 0`), FTL averaging achieves regret
  `≤ 8 (1 + log T) = O(log T)`, independent of both `n` and `K`.
* `Papers.arxiv_2608_05740.counterexample_arbitrary_init_depends_on_K`: sharpness witness
  showing that an arbitrary initial vector `x_0 ∈ [0, 1]^K` incurs round-1 regret `K`, so
  `‖x_0‖_2 ≤ 1` (such as `x_0 = 0`) is needed for `K`-independence.
-/

public section

namespace Papers.arxiv_2608_05740

open Matrix Finset Cslib Cslib.Quantum Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder RealInnerProductSpace

section BeTheLeader

/-- **Disproof of the literal off-by-one statement of Lemma `lemma:lossesWithAdpativeDecision`**:
When `y_t = argmin_x ∑_{i < t} ℓ_i(x)` (excluding round `t`), the inequality
`∑_{t < T} ℓ_t(y_t) ≤ ∑_{t < T} ℓ_t(x_T)` fails for `T = 3`, `ℓ_0(x) = x^2`, `ℓ_1(x) = (x - 1)^2`,
`ℓ_2(x) = x^2`, `y_0 = 0`, `y_1 = 0`, `y_2 = 1/2`, both when `x_T = y_2 = 1/2` (giving
`5/4 > 3/4`) and when `x_T = argmin_x ∑_{t < 3} ℓ_t(x) = 1/3` (giving `5/4 > 2/3`). -/
theorem lemma_lossesWithAdaptiveDecision_literal_false :
    let b : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 0
    let ℓ : ℕ → ℝ → ℝ := fun t x ↦ (x - b t) ^ 2
    let y : ℕ → ℝ := fun t ↦ if t = 2 then 1 / 2 else 0
    (∀ t < 3, IsMinOn (fun x ↦ ∑ i ∈ Finset.range t, ℓ i x) Set.univ (y t)) ∧
      IsMinOn (fun x ↦ ∑ i ∈ Finset.range 3, ℓ i x) Set.univ (1 / 3) ∧
      (∑ t ∈ Finset.range 3, ℓ t (y 2) < ∑ t ∈ Finset.range 3, ℓ t (y t)) ∧
      (∑ t ∈ Finset.range 3, ℓ t (1 / 3) < ∑ t ∈ Finset.range 3, ℓ t (y t)) := by
  intro b ℓ y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x _
    interval_cases t
    · simp
    · simp only [Finset.range_one, Finset.sum_singleton, ℓ, b, y]
      norm_num
      nlinarith
    · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, ℓ, b, y]
      norm_num
      nlinarith [sq_nonneg (x - 1 / 2)]
  · intro x _
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ℓ, b]
    norm_num
    nlinarith [sq_nonneg (x - 1 / 3)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ℓ, b, y]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ℓ, b, y]
    norm_num

/-- **Repaired Lemma `lemma:lossesWithAdpativeDecision` (Be-the-Leader, Orabona Lemma 1.2)**:
If `y t ∈ K` minimizes `∑_{i ≤ t} ℓ_i(x)` (including round `t`) over `K` for every `t`, then
for every `u ∈ K` and every horizon `T : ℕ`, `∑_{t < T} ℓ_t(y_t) ≤ ∑_{t < T} ℓ_t(u)`.
Proved directly from `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL.add_sum_le`. -/
theorem be_the_leader_le {E : Type*} {K : Set E} {ℓ : ℕ → E → ℝ} {y : ℕ → E}
    (hy_mem : ∀ t, y t ∈ K)
    (hy_min : ∀ t, IsMinOn (fun x ↦ ∑ i ∈ Finset.range (t + 1), ℓ i x) K (y t))
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, ℓ t (y t) ≤ ∑ t ∈ Finset.range T, ℓ t u := by
  let x : ℕ → E := fun t ↦ match t with | 0 => u | t + 1 => y t
  have hFTRL : IsFTRL K (fun _ ↦ (0 : ℝ)) ℓ x := by
    refine ⟨?_, ?_⟩
    · intro t
      cases t with
      | zero => exact hu
      | succ t => exact hy_mem t
    · intro t
      cases t with
      | zero =>
        intro z _
        simp [ftrlObjective_zero]
      | succ t =>
        intro z hz
        simpa [ftrlObjective_def, x] using hy_min t hz
  simpa [x] using hFTRL.add_sum_le hu T

end BeTheLeader

section SquaredL2FTL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Be-the-Leader running average `y_t = (1 / (t + 1)) ∑_{i ≤ t} b_i` (0-indexed). -/
noncomputable def btlAvg (b : ℕ → E) (t : ℕ) : E :=
  (((t + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (t + 1), b i

/-- Follow-the-Leader averaging prediction: plays `x₀` at round `0` and `btlAvg b t` at
round `t + 1`. -/
noncomputable def ftlAvg (x₀ : E) (b : ℕ → E) : ℕ → E
  | 0 => x₀
  | t + 1 => btlAvg b t

@[simp] theorem ftlAvg_zero (x₀ : E) (b : ℕ → E) : ftlAvg x₀ b 0 = x₀ := by
  rfl

@[simp] theorem ftlAvg_succ (x₀ : E) (b : ℕ → E) (t : ℕ) :
    ftlAvg x₀ b (t + 1) = btlAvg b t := by
  rfl

@[simp] theorem btlAvg_zero (b : ℕ → E) : btlAvg b 0 = b 0 := by
  simp [btlAvg]

/-- The Be-the-Leader average `btlAvg b t` minimizes `x ↦ ∑_{i ≤ t} ‖x - b_i‖^2` over `E`. -/
theorem isMinOn_sum_sq_dist_btlAvg (b : ℕ → E) (t : ℕ) :
    IsMinOn (fun x : E ↦ ∑ i ∈ Finset.range (t + 1), ‖x - b i‖ ^ 2) Set.univ (btlAvg b t) := by
  intro x _
  set y := btlAvg b t
  have hzero_sum : ∑ i ∈ Finset.range (t + 1), (y - b i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    have hpos : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    dsimp only [y, btlAvg]
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul, sub_self]
  have hexp : ∑ i ∈ Finset.range (t + 1), ‖x - b i‖ ^ 2 =
      ∑ i ∈ Finset.range (t + 1), (‖x - y‖ ^ 2 + ‖y - b i‖ ^ 2 + 2 * ⟪x - y, y - b i⟫) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : x - b i = (x - y) + (y - b i) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  change ∑ i ∈ Finset.range (t + 1), ‖y - b i‖ ^ 2 ≤ ∑ i ∈ Finset.range (t + 1), ‖x - b i‖ ^ 2
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
    hzero_sum, inner_zero_right, mul_zero, add_zero]
  have hnn : 0 ≤ ∑ _i ∈ Finset.range (t + 1), ‖x - y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Exact averaging recurrence (line 612): `y_{t+1} - y_t = (1 / (t + 2)) • (b_{t+1} - y_t)`. -/
theorem btlAvg_succ_sub (b : ℕ → E) (t : ℕ) :
    btlAvg b (t + 1) - btlAvg b t = (((t + 2 : ℕ) : ℝ)⁻¹) • (b (t + 1) - btlAvg b t) := by
  have h1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  have h2 : ((t + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (t + 1))
  set y := btlAvg b t
  have hsum : ∑ i ∈ Finset.range (t + 1), b i = ((t + 1 : ℕ) : ℝ) • y := by
    dsimp only [y, btlAvg]
    rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
  have hy1 : btlAvg b (t + 1) =
      (((t + 2 : ℕ) : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ)) • y + (((t + 2 : ℕ) : ℝ)⁻¹) • b (t + 1) := by
    dsimp only [btlAvg]
    rw [Finset.sum_range_succ, hsum, smul_add, smul_smul]
  rw [hy1, smul_sub]
  have hcoeff : (((t + 2 : ℕ) : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ)) - 1 = -((t + 2 : ℕ) : ℝ)⁻¹ := by
    have hcast : ((t + 2 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    field_simp [h2]
    linarith
  have hrewrite :
      (((t + 2 : ℕ) : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ)) • y - y = (-((t + 2 : ℕ) : ℝ)⁻¹) • y := by
    rw [← hcoeff, sub_smul, one_smul]
  calc (((t + 2 : ℕ) : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ)) • y + ((t + 2 : ℕ) : ℝ)⁻¹ • b (t + 1) - y
      = (((t + 2 : ℕ) : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ)) • y - y +
          ((t + 2 : ℕ) : ℝ)⁻¹ • b (t + 1) := by abel
    _ = (-((t + 2 : ℕ) : ℝ)⁻¹) • y + ((t + 2 : ℕ) : ℝ)⁻¹ • b (t + 1) := by rw [hrewrite]
    _ = ((t + 2 : ℕ) : ℝ)⁻¹ • b (t + 1) - ((t + 2 : ℕ) : ℝ)⁻¹ • y := by
        rw [neg_smul, add_comm, sub_eq_add_neg]

/-- Uniform norm bound on running averages: if `‖b_i‖ ≤ B` for all `i`, then `‖y_t‖ ≤ B`. -/
theorem norm_btlAvg_le {b : ℕ → E} {B : ℝ} (hB : ∀ i, ‖b i‖ ≤ B) (t : ℕ) :
    ‖btlAvg b t‖ ≤ B := by
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  dsimp only [btlAvg]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc ((t + 1 : ℕ) : ℝ)⁻¹ * ‖∑ i ∈ Finset.range (t + 1), b i‖
      ≤ ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (t + 1), ‖b i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ Finset.range (t + 1), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB i) (inv_nonneg.mpr hpos.le)
    _ = B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Per-step stability bound for FTL on squared `L_2` loss (lines 588–624): for `t ≥ 1`,
`‖y_{t-1} - b_t‖^2 - ‖y_t - b_t‖^2 ≤ 8 B^2 / (t + 1)`. -/
theorem ftl_sq_l2_step_le {b : ℕ → E} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i, ‖b i‖ ≤ B) (t : ℕ) :
    ‖btlAvg b t - b (t + 1)‖ ^ 2 - ‖btlAvg b (t + 1) - b (t + 1)‖ ^ 2 ≤
      8 * B ^ 2 / ((t + 2 : ℕ) : ℝ) := by
  set x := btlAvg b t
  set y := btlAvg b (t + 1)
  have hx : ‖x‖ ≤ B := norm_btlAvg_le hB t
  have hy : ‖y‖ ≤ B := norm_btlAvg_le hB (t + 1)
  have hb : ‖b (t + 1)‖ ≤ B := hB (t + 1)
  have hdiff : ‖x - b (t + 1)‖ ^ 2 - ‖y - b (t + 1)‖ ^ 2 =
      (‖x‖ ^ 2 - ‖y‖ ^ 2) + 2 * ⟪b (t + 1), y - x⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm (b (t + 1)) x,
      real_inner_comm (b (t + 1)) y, inner_sub_right]
    ring
  have hstep1 : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * B * ‖y - x‖ := by
    have htri : ‖x‖ - ‖y‖ ≤ ‖y - x‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le x y
    have hsum : ‖x‖ + ‖y‖ ≤ 2 * B := by linarith
    calc ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
      _ ≤ (2 * B) * ‖y - x‖ := by
        by_cases hsign : 0 ≤ ‖x‖ - ‖y‖
        · exact mul_le_mul hsum htri hsign (by positivity)
        · push Not at hsign
          have h1 : (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsign.le
          exact h1.trans (by positivity)
  have hstep2 : 2 * ⟪b (t + 1), y - x⟫ ≤ 2 * B * ‖y - x‖ := by
    have hcs := real_inner_le_norm (b (t + 1)) (y - x)
    have hmul : ‖b (t + 1)‖ * ‖y - x‖ ≤ B * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    linarith
  have hnorm_yx : ‖y - x‖ ≤ 2 * B / ((t + 2 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (t + 1))
    rw [show y - x = (((t + 2 : ℕ) : ℝ)⁻¹) • (b (t + 1) - x) from btlAvg_succ_sub b t,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    calc ‖b (t + 1) - x‖ ≤ ‖b (t + 1)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hb hx
      _ = 2 * B := by ring
  calc ‖x - b (t + 1)‖ ^ 2 - ‖y - b (t + 1)‖ ^ 2
      ≤ 4 * B * ‖y - x‖ := by linarith
    _ ≤ 4 * B * (2 * B / ((t + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hnorm_yx (by positivity)
    _ = 8 * B ^ 2 / ((t + 2 : ℕ) : ℝ) := by ring

/-- Regret of FTL averaging on squared `L_2` loss with an arbitrary initial prediction `x₀`:
for `T ≥ 1`, `R_T(u) ≤ ‖x₀ - b_0‖^2 + 8 B^2 log T`. -/
theorem ftl_sq_l2_regret_le_arbitrary_init (x₀ : E) {b : ℕ → E} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i, ‖b i‖ ≤ B) {T : ℕ} (hT : 0 < T) (u : E) :
    ∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2) ≤
      ‖x₀ - b 0‖ ^ 2 + 8 * B ^ 2 * Real.log (T : ℝ) := by
  have hbtl : ∑ t ∈ Finset.range T, ‖btlAvg b t - b t‖ ^ 2 ≤
      ∑ t ∈ Finset.range T, ‖u - b t‖ ^ 2 :=
    be_the_leader_le (K := Set.univ) (ℓ := fun t x ↦ ‖x - b t‖ ^ 2) (y := btlAvg b)
      (fun _ ↦ Set.mem_univ _) (isMinOn_sum_sq_dist_btlAvg b) (Set.mem_univ u) T
  have hred : ∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2) ≤
      ∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖btlAvg b t - b t‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  have hsplit : ∑ t ∈ Finset.range (m + 1),
      (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖btlAvg b t - b t‖ ^ 2) =
      ‖x₀ - b 0‖ ^ 2 + ∑ t ∈ Finset.range m,
        (‖btlAvg b t - b (t + 1)‖ ^ 2 - ‖btlAvg b (t + 1) - b (t + 1)‖ ^ 2) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have htail : ∑ t ∈ Finset.range m,
      (‖btlAvg b t - b (t + 1)‖ ^ 2 - ‖btlAvg b (t + 1) - b (t + 1)‖ ^ 2) ≤
      8 * B ^ 2 * ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simpa [div_eq_mul_inv] using ftl_sq_l2_step_le hB0 hB t
  have hharm : ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    have hH := harmonic_le_one_add_log (m + 1)
    have hH_eq : (harmonic (m + 1) : ℝ) = 1 + ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      norm_num
    rw [hH_eq] at hH
    linarith
  have htail_log : 8 * B ^ 2 * ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ ≤
      8 * B ^ 2 * Real.log ((m + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hharm (by positivity)
  linarith

/-- **Appendix A Squared `L_2` FTL Regret Bound (line 633)**:
If `‖b_t‖ ≤ B` for all `t` and the initial prediction satisfies `‖x₀‖ ≤ B` (for example
`x₀ = 0`), then for every horizon `T : ℕ` and every fixed comparator `u ∈ E`,
`∑_{t < T} (‖x_t - b_t‖^2 - ‖u - b_t‖^2) ≤ 8 B^2 (1 + log T)`. -/
theorem ftl_sq_l2_regret_le {x₀ : E} {b : ℕ → E} {B : ℝ}
    (hB0 : 0 ≤ B) (hx₀ : ‖x₀‖ ≤ B) (hB : ∀ i, ‖b i‖ ≤ B) (T : ℕ) (u : E) :
    ∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2) ≤
      8 * B ^ 2 * (1 + Real.log (T : ℝ)) := by
  by_cases hT0 : T = 0
  · subst hT0
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, add_zero, mul_one]
    positivity
  have hT : 0 < T := Nat.pos_of_ne_zero hT0
  have hbase := ftl_sq_l2_regret_le_arbitrary_init x₀ hB0 hB hT u
  have hinit : ‖x₀ - b 0‖ ^ 2 ≤ 4 * B ^ 2 := by
    have htri : ‖x₀ - b 0‖ ≤ 2 * B := by
      calc ‖x₀ - b 0‖ ≤ ‖x₀‖ + ‖b 0‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add hx₀ (hB 0)
        _ = 2 * B := by ring
    nlinarith [norm_nonneg (x₀ - b 0)]
  nlinarith [sq_nonneg B]

end SquaredL2FTL

section MultiOutcomeQuantum

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

/-- The vector `b = (Re(tr(E_k ρ)))_{k ∈ K} ∈ EuclideanSpace ℝ K` of true measurement outcome
probabilities for a `K`-outcome measurement `E` on a quantum state `ρ`. -/
noncomputable def outcomeProbVec (E : K → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    EuclideanSpace ℝ K :=
  WithLp.toLp 2 fun k ↦ (E k * ρ).trace.re

/-- Every coordinate of `outcomeProbVec E ρ` is nonnegative and their sum is at most `1`. -/
theorem outcomeProbVec_nonneg_and_sum_le_one {E : K → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hE : IsSubPOVM E) (hρ : IsDensityMatrix ρ) :
    (∀ k : K, 0 ≤ (outcomeProbVec E ρ).ofLp k) ∧
      ∑ k : K, (outcomeProbVec E ρ).ofLp k ≤ 1 := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · exact (Complex.nonneg_iff.mp ((hE.posSemidef k).trace_mul_nonneg hρ.posSemidef)).1
  · have hsum_nn : 0 ≤ ((1 - ∑ k : K, E k) * ρ).trace.re :=
      (Complex.nonneg_iff.mp (hE.one_sub_sum_posSemidef.trace_mul_nonneg hρ.posSemidef)).1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.trace_sub, Matrix.trace_sum,
      Complex.sub_re, hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at hsum_nn
    simpa [outcomeProbVec] using (show ∑ k : K, (E k * ρ).trace.re ≤ 1 by linarith)

/-- Every `K`-outcome quantum measurement probability vector satisfies `‖b‖_2 ≤ 1`,
independently of both the Hilbert space dimension `|ι|` and the number of outcomes `|K|`. -/
theorem norm_outcomeProbVec_le_one {E : K → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hE : IsSubPOVM E) (hρ : IsDensityMatrix ρ) :
    ‖outcomeProbVec E ρ‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := outcomeProbVec_nonneg_and_sum_le_one hE hρ
  have hle1 : ∀ k : K, (outcomeProbVec E ρ).ofLp k ≤ 1 := fun k ↦
    (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)).trans hsum
  have hsq : ‖outcomeProbVec E ρ‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : K, ‖(outcomeProbVec E ρ).ofLp k‖ ^ 2
        = ∑ k : K, (outcomeProbVec E ρ).ofLp k ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.norm_of_nonneg (hnn k)]
      _ ≤ ∑ k : K, (outcomeProbVec E ρ).ofLp k := Finset.sum_le_sum fun k _ ↦ by
          nlinarith [hnn k, hle1 k]
      _ ≤ 1 := hsum
  nlinarith [norm_nonneg (outcomeProbVec E ρ)]

/-- **Informal Proposition (Section 2, lines 188–207) and Formal Proposition (Appendix A,
lines 641–647)**: Under squared `L_2` loss in the `K`-outcome quantum measurement setting,
for any hidden state `ρ ∈ D(X)` and any sequence of `K`-outcome measurements `(E_{t,1}, …, E_{t,K})`
with `E_{t,k} ≽ 0` and `∑_k E_{t,k} ≼ 1`, the Follow-the-Leader averaging algorithm initialized at
any `x₀` with `‖x₀‖_2 ≤ 1` (e.g. `x₀ = 0`) achieves regret
`R_T(u) ≤ 8 (1 + log T)`
against every fixed comparator `u ∈ ℝ^K`, independent of both the number of qubits and `K`. -/
theorem multiOutcome_ftl_regret_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {E : ℕ → K → Matrix ι ι ℂ} (hE : ∀ t, IsSubPOVM (E t))
    {x₀ : EuclideanSpace ℝ K} (hx₀ : ‖x₀‖ ≤ 1) (T : ℕ) (u : EuclideanSpace ℝ K) :
    let b : ℕ → EuclideanSpace ℝ K := fun t ↦ outcomeProbVec (E t) ρ
    ∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2) ≤
      8 * (1 + Real.log (T : ℝ)) := by
  intro b
  have h := ftl_sq_l2_regret_le (B := 1) zero_le_one hx₀
    (fun t ↦ norm_outcomeProbVec_le_one (hE t) hρ) T u
  simpa using h

/-- Exact `sInf` regret form (matching Appendix A, line 533) of the multi-outcome squared `L_2`
Proposition: `∑_{t < T} ‖x_t - b_t‖_2^2 - inf_{u ∈ ℝ^K} ∑_{t < T} ‖u - b_t‖_2^2 ≤ 8 (1 + log T)`. -/
theorem multiOutcome_ftl_regret_sInf_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {E : ℕ → K → Matrix ι ι ℂ} (hE : ∀ t, IsSubPOVM (E t))
    {x₀ : EuclideanSpace ℝ K} (hx₀ : ‖x₀‖ ≤ 1) (T : ℕ) :
    let b : ℕ → EuclideanSpace ℝ K := fun t ↦ outcomeProbVec (E t) ρ
    (∑ t ∈ Finset.range T, ‖ftlAvg x₀ b t - b t‖ ^ 2) -
        sInf (Set.range fun u : EuclideanSpace ℝ K ↦ ∑ t ∈ Finset.range T, ‖u - b t‖ ^ 2) ≤
      8 * (1 + Real.log (T : ℝ)) := by
  intro b
  have hne : (Set.range fun u : EuclideanSpace ℝ K ↦
      ∑ t ∈ Finset.range T, ‖u - b t‖ ^ 2).Nonempty :=
    ⟨_, 0, rfl⟩
  have hle : (∑ t ∈ Finset.range T, ‖ftlAvg x₀ b t - b t‖ ^ 2) - 8 * (1 + Real.log (T : ℝ)) ≤
      sInf (Set.range fun u : EuclideanSpace ℝ K ↦ ∑ t ∈ Finset.range T, ‖u - b t‖ ^ 2) := by
    refine le_csInf hne ?_
    rintro _ ⟨u, rfl⟩
    have hpt : ∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2) ≤
        8 * (1 + Real.log (T : ℝ)) :=
      multiOutcome_ftl_regret_le hρ hE hx₀ T u
    rw [Finset.sum_sub_distrib] at hpt
    linarith
  linarith

/-- Asymptotic `O(log T)` statement of the Appendix A Proposition (`multiOutcome_ftl_regret_le`):
with `x₀ = 0` (or any `‖x₀‖_2 ≤ 1`), the worst-case comparator regret is `O(log T)`. -/
theorem multiOutcome_ftl_regret_isBigO_log {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {E : ℕ → K → Matrix ι ι ℂ} (hE : ∀ t, IsSubPOVM (E t))
    {x₀ : EuclideanSpace ℝ K} (hx₀ : ‖x₀‖ ≤ 1) (u : EuclideanSpace ℝ K) :
    let b : ℕ → EuclideanSpace ℝ K := fun t ↦ outcomeProbVec (E t) ρ
    Asymptotics.IsBigO Filter.atTop
      (fun T : ℕ ↦ max 0 (∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2)))
      (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  intro b
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, Filter.eventually_atTop.mpr ⟨3, fun T hT ↦ ?_⟩⟩
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
    have hTge : Real.exp 1 ≤ (T : ℝ) := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hTge
    rwa [Real.log_exp] at this
  have hreg := multiOutcome_ftl_regret_le hρ hE hx₀ T u
  have hnonneg : 0 ≤ max (0 : ℝ)
      (∑ t ∈ Finset.range T, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖u - b t‖ ^ 2)) :=
    le_max_left _ _
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by linarith)]
  exact max_le (by linarith) (by linarith)

end MultiOutcomeQuantum

/-- **Sharpness witness for the `x_1` initialization condition (line 550)**:
If the round-1 prediction `x₀ ∈ [0, 1]^K` is chosen arbitrarily as `x₀ = (1, …, 1)` (so
`‖x₀‖_2 = √K`) and the adversary chooses the zero sub-POVM `E_{0,k} = 0` on the single-qubit
maximally mixed state, then at `T = 1` the regret against `u = 0` equals `|K|` (growing linearly
in `K`). Thus a norm-bounded initialization such as `x₀ = 0` (`‖x₀‖_2 ≤ 1`) is essential for the
`K`-independent bound `8 (1 + log T)`. -/
theorem counterexample_arbitrary_init_depends_on_K (K : Type*) [Fintype K] :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := maximallyMixed (Fin 2)
    let E : ℕ → K → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ K := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let b : ℕ → EuclideanSpace ℝ K := fun t ↦ outcomeProbVec (E t) ρ
    IsDensityMatrix ρ ∧
      (∀ t, IsSubPOVM (E t)) ∧
      (∀ k, x₀.ofLp k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ t ∈ Finset.range 1, (‖ftlAvg x₀ b t - b t‖ ^ 2 - ‖(0 : EuclideanSpace ℝ K) - b t‖ ^ 2) =
        (Fintype.card K : ℝ) := by
  intro ρ E x₀ b
  refine ⟨isDensityMatrix_maximallyMixed,
    fun _ ↦ ⟨fun _ ↦ PosSemidef.zero, by simpa [E] using PosSemidef.one⟩,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hb0 : b 0 = 0 := by
    ext k
    simp [b, outcomeProbVec, E]
  rw [Finset.range_one, Finset.sum_singleton, ftlAvg_zero, hb0, sub_zero, sub_zero, norm_zero,
    zero_pow two_ne_zero, sub_zero, EuclideanSpace.norm_sq_eq]
  simp [x₀]

end Papers.arxiv_2608_05740
