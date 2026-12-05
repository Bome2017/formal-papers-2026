module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.Feasibility
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra Branch-Exit Counterexample for Theorem 1 (Nonnegativity)

Constructs an explicit positive-rate counterexample demonstrating the sharpness of the contractive
loop-gain and nonnegative initial-branch hypotheses in `FeasibilityVolterra.lean`:

- At $\alpha = 1/2$, $B = 1/2$ (loop-gain factor $(1-\alpha)/B = 1$), strictly positive rates
  `volterraExitCounterexampleRates` and strictly positive interior initial data
  $x_0 \in \mathrm{positiveInteriorRegion}$ admit a continuous `IsControlledABVolterraSolution`
  on $[0, 2^{-40}]$ with $x(0) \notin \mathrm{nonnegRegion}$ ($E_r(x(0)) < 0$ and $I_r(x(0)) < 0$,
  while $S_r(x(0)) > 0$, $N_h(x(0)) > 0$, and $N_r(x(0)) > 0$).

(The boundary compatibility and Theorem 2 errata counterexamples live in `FeasibilityBounds.lean`.)

## Main declarations

- `Papers.«arxiv-2602.13208».volterraExitCounterexampleRates`: explicit positive rate parameters.
- `Papers.«arxiv-2602.13208».volterra_nonnegRegion_exit_counterexample`: Volterra branch exit out
  of `nonnegRegion` starting from `positiveInteriorRegion`.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 4.1
  (Theorem 1 `\label{Theorem1}`, lines 391–430).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ### Part 1: Positive-Rate Volterra Exit Counterexample (Theorem 1 Obstruction) -/

/-- Explicit strictly positive rate constants whose square roots are exact rationals tailored so
that at $\alpha = 1/2$ and $B = 1/2$ (`(1 - α) / B = 1`), `x₀ ∈ positiveInteriorRegion` admits a
continuous `IsControlledABVolterraSolution` whose initial branch satisfies $E_r(x(0)) < 0$ and
$I_r(x(0)) < 0$ with $N_r(x(0)) > 0$. -/
noncomputable def volterraExitCounterexampleRates : MonkeypoxRates :=
  { θh := (1 / 100) ^ 2, θr := (1 / 2) ^ 2,
    β1 := (1 / 100) ^ 2, β2 := (1 / 100) ^ 2, β3 := 12 ^ 2,
    α1 := (1 / 100) ^ 2, α2 := (1 / 100) ^ 2, α3 := 4 ^ 2,
    φ := (1 / 100) ^ 2, τ := (1 / 100) ^ 2, γ := (1 / 100) ^ 2,
    μh := (1 / 100) ^ 2, μr := 1 ^ 2, δh := (1 / 100) ^ 2, δr := 1 ^ 2 }

/-- Definitional unfolding of `volterraExitCounterexampleRates`. -/
theorem volterraExitCounterexampleRates_def :
    volterraExitCounterexampleRates =
      { θh := (1 / 100) ^ 2, θr := (1 / 2) ^ 2,
        β1 := (1 / 100) ^ 2, β2 := (1 / 100) ^ 2, β3 := 12 ^ 2,
        α1 := (1 / 100) ^ 2, α2 := (1 / 100) ^ 2, α3 := 4 ^ 2,
        φ := (1 / 100) ^ 2, τ := (1 / 100) ^ 2, γ := (1 / 100) ^ 2,
        μh := (1 / 100) ^ 2, μr := 1 ^ 2, δh := (1 / 100) ^ 2, δr := 1 ^ 2 } := by rfl

/-- All 15 rate constants of `volterraExitCounterexampleRates` are strictly positive. -/
theorem volterraExitCounterexampleRates_isPositive :
    volterraExitCounterexampleRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; norm_num [volterraExitCounterexampleRates_def]

private lemma sq_rpow_half_pos {r : ℝ} (hr : 0 ≤ r) : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_num

private lemma vecRates_rpow_half :
    volterraExitCounterexampleRates.θh ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.θr ^ (1 / 2 : ℝ) = 1 / 2 ∧
    volterraExitCounterexampleRates.β1 ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.β2 ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.β3 ^ (1 / 2 : ℝ) = 12 ∧
    volterraExitCounterexampleRates.α1 ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.α2 ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.α3 ^ (1 / 2 : ℝ) = 4 ∧
    volterraExitCounterexampleRates.φ ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.τ ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.γ ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.μh ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.μr ^ (1 / 2 : ℝ) = 1 ∧
    volterraExitCounterexampleRates.δh ^ (1 / 2 : ℝ) = 1 / 100 ∧
    volterraExitCounterexampleRates.δr ^ (1 / 2 : ℝ) = 1 := by
  rw [volterraExitCounterexampleRates_def]
  refine ⟨sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num), sq_rpow_half_pos (by norm_num),
    sq_rpow_half_pos (by norm_num)⟩

private lemma fin3_forall' {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by fin_cases i; exacts [h0, h1, h2]

private lemma fin5_forall' {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i := fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3, h4]

private lemma fin8_forall' {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma fin3_pi_norm_le' {x : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : |x 2| ≤ r) : ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr (fin3_forall' ?_ ?_ ?_) <;>
    simpa only [Real.norm_eq_abs]

private lemma fin5_pi_norm_le' {x : Fin 5 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : |x 2| ≤ r) (h3 : |x 3| ≤ r) (h4 : |x 4| ≤ r) :
    ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr (fin5_forall' ?_ ?_ ?_ ?_ ?_) <;>
    simpa only [Real.norm_eq_abs]

private lemma fin3_sub_abs_le' {u v : Fin 3 → ℝ} {r : ℝ} (h : ‖u - v‖ ≤ r) (i : Fin 3) :
    |u i - v i| ≤ r := (norm_le_pi_norm (u - v) i).trans h

private lemma fin5_sub_abs_le' {u v : Fin 5 → ℝ} {r : ℝ} (h : ‖u - v‖ ≤ r) (i : Fin 5) :
    |u i - v i| ≤ r := (norm_le_pi_norm (u - v) i).trans h

private noncomputable def veT : ℝ := 1 / (2 : ℝ) ^ 40

private lemma veT_pos : 0 < veT := by dsimp only [veT]; positivity

private lemma veT_rpow_half : veT ^ (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ 20 := by
  dsimp only [veT]
  rw [one_div, one_div, Real.inv_rpow (by positivity),
    show ((2 : ℝ) ^ 40) = ((2 : ℝ) ^ 20) ^ 2 by ring, ← Real.rpow_natCast ((2 : ℝ) ^ 20) 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

private lemma one_le_gamma_half' : (1 : ℝ) ≤ Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt (by positivity : 0 ≤ Real.pi)]

private lemma two_rl_norm_le {M : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ veT)
    (hM : 0 ≤ M) (hf : ∀ s ∈ Ioo 0 t, |f s| ≤ M) :
    |MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 f t| ≤ (2 * veT ^ (1 / 2 : ℝ)) * M := by
  have h1 := MeasureTheory.norm_riemannLiouvilleIntegral_le (E := ℝ) (α := 1 / 2) (a := 0)
    (f := f) (M := M) (by norm_num) ht0 fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hf s hs
  rw [Real.norm_eq_abs, sub_zero] at h1
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hpow : t ^ (1 / 2 : ℝ) ≤ veT ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow ht0 htT (by norm_num)
  have hG32 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hfrac : M * t ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1) ≤
      (2 * veT ^ (1 / 2 : ℝ)) * M := by
    rw [hG32]
    have hdiv : t ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.Gamma (1 / 2)) ≤ 2 * veT ^ (1 / 2 : ℝ) := by
      calc t ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.Gamma (1 / 2))
          = (2 * t ^ (1 / 2 : ℝ)) / Real.Gamma (1 / 2) := by ring
        _ ≤ 2 * t ^ (1 / 2 : ℝ) := div_le_self (by positivity) one_le_gamma_half'
        _ ≤ 2 * veT ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    calc M * t ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.Gamma (1 / 2))
        = (t ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.Gamma (1 / 2))) * M := by ring
      _ ≤ (2 * veT ^ (1 / 2 : ℝ)) * M := mul_le_mul_of_nonneg_right hdiv hM
  exact h1.trans hfrac

private noncomputable def veX0 : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments (991 / 1000) (1029 / 1000) (51 / 50) (103 / 100) (99 / 100) (9 / 4) (9 / 4) (5 / 2)

private lemma veX0_mem_positiveInteriorRegion : veX0 ∈ positiveInteriorRegion := by
  rw [mem_positiveInteriorRegion_iff]; dsimp only [veX0]
  simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
    rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments]
  norm_num

private noncomputable def veHumX0 : Fin 5 → ℝ :=
  ![991 / 1000, 1029 / 1000, 51 / 50, 103 / 100, 99 / 100]

private noncomputable def veHumY0 : Fin 5 → ℝ := ![1, 1, 1, 1, 1]

private noncomputable def veRodX0 : Fin 3 → ℝ := ![9 / 4, 9 / 4, 5 / 2]

private noncomputable def veRodY0 : Fin 3 → ℝ := ![11 / 2, -1, -1 / 2]

private lemma veX0_castAdd_eq (i : Fin 5) : veX0 (Fin.castAdd 3 i) = veHumX0 i := by
  fin_cases i <;> (dsimp only [veX0, veHumX0]; simp [mkCompartments_def])

private noncomputable def veHumDrift (irVal : ℝ) (h : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let nh := h 0 + h 1 + h 2 + h 3 + h 4
  let inf := ((1 / 100 : ℝ) * irVal + (1 / 100 : ℝ) * h 2) * h 0 / nh
  fun
  | 0 => (1 / 100 : ℝ) - inf - (1 / 100 : ℝ) * h 0 + (1 / 100 : ℝ) * h 3
  | 1 => inf - (3 / 100 : ℝ) * h 1
  | 2 => (1 / 100 : ℝ) * h 1 - (3 / 100 : ℝ) * h 2
  | 3 => (1 / 100 : ℝ) * h 1 - (4 / 100 : ℝ) * h 3
  | 4 => (1 / 100 : ℝ) * h 2 + (1 / 100 : ℝ) * h 3 - (1 / 100 : ℝ) * h 4

private noncomputable def veRodDrift (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let nr := z 0 + z 1 + z 2
  let inf := (12 : ℝ) * z 0 * z 2 / nr
  fun
  | 0 => (1 / 2 : ℝ) - inf - z 0
  | 1 => inf - 5 * z 1
  | 2 => 4 * z 1 - 2 * z 2

private noncomputable def veRodLin (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let df := (9 / 16 : ℝ) * z 0 + (33 / 16 : ℝ) * z 1 + (297 / 16 : ℝ) * z 2
  fun
  | 0 => -df - z 0
  | 1 => df - 5 * z 1
  | 2 => 4 * z 1 - 2 * z 2

private noncomputable def veRodInv (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun
  | 0 => (37 / 68 : ℝ) * w 0 + (143 / 204 : ℝ) * w 1 + (33 / 34 : ℝ) * w 2
  | 1 => (-1 / 68 : ℝ) * w 0 + (-41 / 612 : ℝ) * w 1 + (-11 / 34 : ℝ) * w 2
  | 2 => (-1 / 51 : ℝ) * w 0 + (-41 / 459 : ℝ) * w 1 + (-5 / 51 : ℝ) * w 2

private lemma veRodInv_sub_veRodLin (z : Fin 3 → ℝ) :
    veRodInv (fun i ↦ z i - veRodLin z i) = z := by
  ext i; revert i; refine fin3_forall' ?_ ?_ ?_ <;> (dsimp only [veRodInv, veRodLin]; ring)

private lemma veRodInv_lip (w w' : Fin 3 → ℝ) :
    ‖veRodInv w - veRodInv w'‖ ≤ (5 / 2 : ℝ) * ‖w - w'‖ := by
  have hd0 := abs_le.mp (fin3_sub_abs_le' (le_refl ‖w - w'‖) 0)
  have hd1 := abs_le.mp (fin3_sub_abs_le' (le_refl ‖w - w'‖) 1)
  have hd2 := abs_le.mp (fin3_sub_abs_le' (le_refl ‖w - w'‖) 2)
  refine fin3_pi_norm_le' (mul_nonneg (by norm_num) (norm_nonneg _)) ?_ ?_ ?_ <;>
    (change |veRodInv w _ - veRodInv w' _| ≤ _; dsimp only [veRodInv]; rw [abs_le]; constructor <;>
      linarith)

private lemma veRodY0_eq_add_drift (i : Fin 3) :
    veRodY0 i = veRodX0 i + veRodDrift veRodY0 i := by
  fin_cases i <;> (dsimp only [veRodY0, veRodX0, veRodDrift]; norm_num)

private lemma veHumY0_eq_add_drift (i : Fin 5) :
    veHumY0 i = veHumX0 i + veHumDrift (-1 / 2) veHumY0 i := by
  fin_cases i <;> (dsimp only [veHumY0, veHumX0, veHumDrift]; norm_num)

private lemma veCombine_matches_controlledDrift (h : Fin 5 → ℝ) (z : Fin 3 → ℝ) :
    let x := mkCompartments (h 0) (h 1) (h 2) (h 3) (h 4) (z 0) (z 1) (z 2)
    (∀ i : Fin 5, controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x (Fin.castAdd 3 i) =
        veHumDrift (z 2) h i) ∧
    (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 5 = veRodDrift z 0) ∧
    (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 6 = veRodDrift z 1) ∧
    (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 7 = veRodDrift z 2) := by
  rcases vecRates_rpow_half with
    ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  intro x
  have hNh : totalHuman x = h 0 + h 1 + h 2 + h 3 + h 4 := by
    dsimp only [x]; rw [totalHuman_mkCompartments]
  have hNr : totalRodent x = z 0 + z 1 + z 2 := by
    dsimp only [x]; rw [totalRodent_mkCompartments]
  refine ⟨fin5_forall' ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · change controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 0 = veHumDrift (z 2) h 0
    rw [← sh_apply, sh_controlledDrift, hθh, hβ1, hβ2, hμh, hφ, hNh]
    dsimp only [x, veHumDrift]; simp
  · change controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 1 = veHumDrift (z 2) h 1
    rw [← eh_apply, eh_controlledDrift, hβ1, hβ2, hα1, hα2, hμh, hNh]
    dsimp only [x, veHumDrift]; simp; norm_num
  · change controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 2 = veHumDrift (z 2) h 2
    rw [← ih_apply, ih_controlledDrift, hα1, hμh, hδh, hγ]
    dsimp only [x, veHumDrift]; simp; norm_num
  · change controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 3 = veHumDrift (z 2) h 3
    rw [← qh_apply, qh_controlledDrift, hα2, hφ, hτ, hμh, hδh]
    dsimp only [x, veHumDrift]; simp; norm_num
  · change controlledDrift volterraExitCounterexampleRates (1 / 2) 0 x 4 = veHumDrift (z 2) h 4
    rw [← rh_apply, rh_controlledDrift, hγ, hτ, hμh]
    dsimp only [x, veHumDrift]; simp
  · rw [← sr_apply, sr_controlledDrift, hθr, hβ3, hμr, hNr]; dsimp only [x, veRodDrift]; simp
  · rw [← er_apply, er_controlledDrift, hβ3, hμr, hα3, hNr]
    dsimp only [x, veRodDrift]; simp; norm_num
  · rw [← ir_apply, ir_controlledDrift, hα3, hμr, hδr]
    dsimp only [x, veRodDrift]; simp; norm_num

private noncomputable def veRodBall : Set C(Icc (0 : ℝ) veT, Fin 3 → ℝ) :=
  Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0) (1 / 1000)

private lemma veRodBall_pt {Z : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)} (hZ : Z ∈ veRodBall)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) veT) : ‖Z ⟨s, hs⟩ - veRodY0‖ ≤ 1 / 1000 := by
  have hd : dist Z (ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0) ≤ 1 / 1000 := hZ
  rw [dist_eq_norm] at hd
  exact (ContinuousMap.norm_coe_le_norm (Z - ContinuousMap.const _ veRodY0) ⟨s, hs⟩).trans hd

private lemma veRodBall_bounds {z : Fin 3 → ℝ} (hz : ‖z - veRodY0‖ ≤ 1 / 1000) :
    |z 0 - 11 / 2| ≤ 1 / 1000 ∧ |z 1 + 1| ≤ 1 / 1000 ∧ |z 2 + 1 / 2| ≤ 1 / 1000 ∧
    7 / 2 ≤ z 0 + z 1 + z 2 ∧ z 0 + z 1 + z 2 ≤ 9 / 2 ∧
    ∀ i : Fin 3, |veRodDrift z i| ≤ 20 := by
  have d0 := abs_le.mp (fin3_sub_abs_le' hz 0)
  have d1 := abs_le.mp (fin3_sub_abs_le' hz 1)
  have d2 := abs_le.mp (fin3_sub_abs_le' hz 2)
  have e0 : veRodY0 0 = 11 / 2 := rfl
  have e1 : veRodY0 1 = -1 := rfl
  have e2 : veRodY0 2 = -1 / 2 := rfl
  rw [e0] at d0; rw [e1] at d1; rw [e2] at d2
  have hz0 : (5 : ℝ) ≤ z 0 ∧ z 0 ≤ 6 := ⟨by linarith, by linarith⟩
  have hz2 : (-1 : ℝ) ≤ z 2 ∧ z 2 ≤ 0 := ⟨by linarith, by linarith⟩
  have hnr_lo : 7 / 2 ≤ z 0 + z 1 + z 2 := by linarith
  have hnr_hi : z 0 + z 1 + z 2 ≤ 9 / 2 := by linarith
  have hinf_abs : |12 * z 0 * z 2 / (z 0 + z 1 + z 2)| ≤ 13 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < z 0 + z 1 + z 2), abs_mul, abs_mul]
    have ha0 : |z 0| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha2 : |z 2| ≤ 3 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha12 : |(12 : ℝ)| = 12 := by norm_num
    rw [ha12]
    refine (div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num)) ha2 (abs_nonneg _) (by norm_num))
      (by norm_num) hnr_lo).trans (by norm_num)
  have hinf_bd := abs_le.mp hinf_abs
  have hz1 : -2 ≤ z 1 ∧ z 1 ≤ 0 := ⟨by linarith, by linarith⟩
  have hcomp : ∀ i : Fin 3, |veRodDrift z i| ≤ 20 :=
    fin3_forall'
      (by dsimp only [veRodDrift]; rw [abs_le]; constructor <;> linarith)
      (by dsimp only [veRodDrift]; rw [abs_le]; constructor <;> linarith)
      (by dsimp only [veRodDrift]; rw [abs_le]; constructor <;> linarith)
  exact ⟨abs_le.mpr d0, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, hnr_lo, hnr_hi, hcomp⟩

private lemma ratio_coeff_bound {a a0 N N' dA dN ε : ℝ}
    (ha : |a - a0| ≤ dA) (hnn : |N * N' - 16| ≤ dN) (h12 : 12 ≤ N * N')
    (ha0 : 0 ≤ a0) (hb : 16 * dA + a0 * dN ≤ 192 * ε) :
    |a / (N * N') - a0 / 16| ≤ ε := by
  have hNN' : N * N' ≠ 0 := by linarith
  have hdA : 0 ≤ dA := (abs_nonneg _).trans ha
  have hdN : 0 ≤ dN := (abs_nonneg _).trans hnn
  have hε : 0 ≤ ε := by nlinarith
  have hheq : a / (N * N') - a0 / 16 =
      (16 * (a - a0) - a0 * (N * N' - 16)) / (16 * (N * N')) := by
    have hN : N ≠ 0 := left_ne_zero_of_mul hNN'
    have hN' : N' ≠ 0 := right_ne_zero_of_mul hNN'
    field_simp [hN, hN']
    ring
  rw [hheq, abs_div, abs_of_pos (by linarith : 0 < 16 * (N * N'))]
  have hnum : |16 * (a - a0) - a0 * (N * N' - 16)| ≤ 16 * dA + a0 * dN := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg ha0]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
      (mul_le_mul_of_nonneg_left hnn ha0)
  calc |16 * (a - a0) - a0 * (N * N' - 16)| / (16 * (N * N'))
      ≤ (192 * ε) / (16 * 12) :=
        div_le_div₀ (by positivity) (hnum.trans hb) (by positivity) (by linarith)
    _ = ε := by ring

private lemma veRod_nonlin_lip {z z' : Fin 3 → ℝ}
    (hz : ‖z - veRodY0‖ ≤ 1 / 1000) (hz' : ‖z' - veRodY0‖ ≤ 1 / 1000) :
    ∀ i : Fin 3,
      |(veRodDrift z i - veRodLin z i) - (veRodDrift z' i - veRodLin z' i)| ≤
        (1 / 10 : ℝ) * ‖z - z'‖ := by
  obtain ⟨b0, b1, b2, hnlo, hnhi, _⟩ := veRodBall_bounds hz
  obtain ⟨b0', b1', b2', hnlo', hnhi', _⟩ := veRodBall_bounds hz'
  let d := ‖z - z'‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hd0 := abs_le.mp (fin3_sub_abs_le' (le_refl d) 0)
  have hd1 := abs_le.mp (fin3_sub_abs_le' (le_refl d) 1)
  have hd2 := abs_le.mp (fin3_sub_abs_le' (le_refl d) 2)
  have ds_abs : |z 0 - z' 0| ≤ d := abs_le.mpr hd0
  have de_abs : |z 1 - z' 1| ≤ d := abs_le.mpr hd1
  have di_abs : |z 2 - z' 2| ≤ d := abs_le.mpr hd2
  let s := z 0; let e := z 1; let i := z 2; let N := s + e + i
  let s' := z' 0; let e' := z' 1; let i' := z' 2; let N' := s' + e' + i'
  have hs_eq : |s - 11 / 2| ≤ 1 / 1000 := b0
  have he_eq : |e + 1| ≤ 1 / 1000 := b1
  have hi_eq : |i + 1 / 2| ≤ 1 / 1000 := b2
  have hs'_eq : |s' - 11 / 2| ≤ 1 / 1000 := b0'
  have he'_eq : |e' + 1| ≤ 1 / 1000 := b1'
  have hi'_eq : |i' + 1 / 2| ≤ 1 / 1000 := b2'
  have hNN' : 12 ≤ N * N' := by nlinarith
  have hN_pos : 0 < N := by linarith
  have hN'_pos : 0 < N' := by linarith
  have hnn : |N * N' - 16| ≤ 26 / 1000 := by
    have hN4 : |N - 4| ≤ 3 / 1000 := by
      rw [show N - 4 = (s - 11 / 2) + (e + 1) + (i + 1 / 2) by dsimp [N]; ring]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hi_eq)).trans (by linarith)
    have hN'4 : |N' - 4| ≤ 3 / 1000 := by
      rw [show N' - 4 = (s' - 11 / 2) + (e' + 1) + (i' + 1 / 2) by dsimp [N']; ring]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hi'_eq)).trans (by linarith)
    rw [show N * N' - 16 = (N - 4) * N' + 4 * (N' - 4) by ring]
    have hNa' : |N'| ≤ 9 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(N - 4) * N' + 4 * (N' - 4)|
        ≤ |N - 4| * |N'| + 4 * |N' - 4| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ (3 / 1000) * (9 / 2) + 4 * (3 / 1000) := add_le_add
          (mul_le_mul hN4 hNa' (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hN'4 (by norm_num))
      _ ≤ 26 / 1000 := by norm_num
  have hc0 : |i' * (e' + i') / (N * N') - 3 / 64| ≤ 1 / 2000 := by
    have ha : |i' * (e' + i') - 3 / 4| ≤ 3 / 1000 := by
      rw [show i' * (e' + i') - 3 / 4 =
          (i' + 1 / 2) * (e' + i') - (1 / 2) * ((e' + 1) + (i' + 1 / 2)) by ring]
      have he1 : |e' + i'| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp he'_eq).1,
        (abs_le.mp hi'_eq).1], by linarith [(abs_le.mp he'_eq).2, (abs_le.mp hi'_eq).2]⟩
      have hei : |(e' + 1) + (i' + 1 / 2)| ≤ 2 / 1000 :=
        (abs_add_le _ _).trans ((add_le_add he'_eq hi'_eq).trans (by norm_num))
      calc |(i' + 1 / 2) * (e' + i') - 1 / 2 * ((e' + 1) + (i' + 1 / 2))|
          ≤ |i' + 1 / 2| * |e' + i'| + (1 / 2) * |(e' + 1) + (i' + 1 / 2)| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ (1 / 1000) * 2 + (1 / 2) * (2 / 1000) := add_le_add
            (mul_le_mul hi'_eq he1 (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left hei (by norm_num))
        _ = 3 / 1000 := by norm_num
    simpa only [show (3 / 4 : ℝ) / 16 = 3 / 64 by norm_num] using
      ratio_coeff_bound (ε := 1 / 2000) ha hnn hNN' (by norm_num) (by norm_num)
  have hc1 : |-(s' * i') / (N * N') - 11 / 64| ≤ 1 / 1000 := by
    have ha : |-(s' * i') - 11 / 4| ≤ 7 / 1000 := by
      rw [show -(s' * i') - 11 / 4 =
          -(s' - 11 / 2) * i' - (11 / 2) * (i' + 1 / 2) by ring]
      have hi'a : |i'| ≤ 1 := abs_le.mpr ⟨by linarith [(abs_le.mp hi'_eq).1],
        by linarith [(abs_le.mp hi'_eq).2]⟩
      calc |-(s' - 11 / 2) * i' - (11 / 2) * (i' + 1 / 2)|
          ≤ |s' - 11 / 2| * |i'| + (11 / 2) * |i' + 1 / 2| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 2)]
        _ ≤ (1 / 1000) * 1 + (11 / 2) * (1 / 1000) := add_le_add
            (mul_le_mul hs'_eq hi'a (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left hi'_eq (by norm_num))
        _ ≤ 7 / 1000 := by norm_num
    simpa only [show (11 / 4 : ℝ) / 16 = 11 / 64 by norm_num] using
      ratio_coeff_bound (ε := 1 / 1000) ha hnn hNN' (by norm_num) (by norm_num)
  have hc2 : |s' * (s' + e') / (N * N') - 99 / 64| ≤ 1 / 200 := by
    have ha : |s' * (s' + e') - 99 / 4| ≤ 16 / 1000 := by
      rw [show s' * (s' + e') - 99 / 4 =
          (s' - 11 / 2) * (s' + e') + (11 / 2) * ((s' - 11 / 2) + (e' + 1)) by ring]
      have hse' : |s' + e'| ≤ 5 := abs_le.mpr ⟨by linarith [(abs_le.mp hs'_eq).1,
        (abs_le.mp he'_eq).1], by linarith [(abs_le.mp hs'_eq).2, (abs_le.mp he'_eq).2]⟩
      have hsei : |(s' - 11 / 2) + (e' + 1)| ≤ 2 / 1000 :=
        (abs_add_le _ _).trans ((add_le_add hs'_eq he'_eq).trans (by norm_num))
      calc |(s' - 11 / 2) * (s' + e') + (11 / 2) * ((s' - 11 / 2) + (e' + 1))|
          ≤ |(s' - 11 / 2) * (s' + e')| + |(11 / 2) * ((s' - 11 / 2) + (e' + 1))| :=
            abs_add_le _ _
        _ = |s' - 11 / 2| * |s' + e'| + (11 / 2) * |(s' - 11 / 2) + (e' + 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 2)]
        _ ≤ (1 / 1000) * 5 + (11 / 2) * (2 / 1000) := add_le_add
            (mul_le_mul hs'_eq hse' (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left hsei (by norm_num))
        _ = 16 / 1000 := by norm_num
    simpa only [show (99 / 4 : ℝ) / 16 = 99 / 64 by norm_num] using
      ratio_coeff_bound (ε := 1 / 200) ha hnn hNN' (by norm_num) (by norm_num)
  have hbil : |(1 / N) * (s - s') * (i - i')| ≤ (1 / 1000) * d := by
    have hii : |i - i'| ≤ 2 / 1000 := by
      rw [show i - i' = (i + 1 / 2) - (i' + 1 / 2) by ring]
      exact (abs_sub _ _).trans ((add_le_add hi_eq hi'_eq).trans (by norm_num))
    have hNi : |1 / N| ≤ 2 / 7 := by
      rw [one_div, abs_inv, abs_of_pos hN_pos, inv_le_comm₀ hN_pos (by norm_num)]
      linarith
    calc |(1 / N) * (s - s') * (i - i')|
        = |1 / N| * |s - s'| * |i - i'| := by rw [abs_mul, abs_mul]
      _ ≤ (2 / 7) * d * (2 / 1000) := mul_le_mul
          (mul_le_mul hNi ds_abs (abs_nonneg _) (by norm_num)) hii (abs_nonneg _) (by positivity)
      _ ≤ (1 / 1000) * d := by nlinarith
  have hscalar :
      |(12 * s * i / N - (9 / 16 * s + 33 / 16 * e + 297 / 16 * i)) -
        (12 * s' * i' / N' - (9 / 16 * s' + 33 / 16 * e' + 297 / 16 * i'))| ≤
        (1 / 10 : ℝ) * d := by
    have hsplit : (12 * s * i / N - (9 / 16 * s + 33 / 16 * e + 297 / 16 * i)) -
          (12 * s' * i' / N' - (9 / 16 * s' + 33 / 16 * e' + 297 / 16 * i')) =
        12 * ((i' * (e' + i') / (N * N') - 3 / 64) * (s - s') +
          (-(s' * i') / (N * N') - 11 / 64) * (e - e') +
          (s' * (s' + e') / (N * N') - 99 / 64) * (i - i') +
          (1 / N) * (s - s') * (i - i')) := by
      have hid1 : s * i * N' - s' * i' * N =
          i' * (e' + i') * (s - s') - s' * i' * (e - e') + s' * (s' + e') * (i - i') +
            N' * (s - s') * (i - i') := by
        dsimp only [N, N']; ring
      have hdiv : s * i / N - s' * i' / N' = (s * i * N' - s' * i' * N) / (N * N') := by
        field_simp [hN_pos.ne', hN'_pos.ne']
      rw [show (12 * s * i / N - (9 / 16 * s + 33 / 16 * e + 297 / 16 * i)) -
          (12 * s' * i' / N' - (9 / 16 * s' + 33 / 16 * e' + 297 / 16 * i')) =
          12 * ((s * i / N - s' * i' / N') -
            (3 / 64 * (s - s') + 11 / 64 * (e - e') + 99 / 64 * (i - i'))) by ring,
        hdiv, hid1]
      field_simp [hN_pos.ne', hN'_pos.ne']; ring
    rw [hsplit, abs_mul, abs_of_pos (by norm_num)]
    have ht0 : |(i' * (e' + i') / (N * N') - 3 / 64) * (s - s')| ≤ (1 / 2000) * d := by
      rw [abs_mul]; exact mul_le_mul hc0 ds_abs (abs_nonneg _) (by norm_num)
    have ht1 : |(-(s' * i') / (N * N') - 11 / 64) * (e - e')| ≤ (1 / 1000) * d := by
      rw [abs_mul]; exact mul_le_mul hc1 de_abs (abs_nonneg _) (by norm_num)
    have ht2 : |(s' * (s' + e') / (N * N') - 99 / 64) * (i - i')| ≤ (1 / 200) * d := by
      rw [abs_mul]; exact mul_le_mul hc2 di_abs (abs_nonneg _) (by norm_num)
    have hsum : |(i' * (e' + i') / (N * N') - 3 / 64) * (s - s') +
          (-(s' * i') / (N * N') - 11 / 64) * (e - e') +
          (s' * (s' + e') / (N * N') - 99 / 64) * (i - i') +
          (1 / N) * (s - s') * (i - i')| ≤
        (1 / 2000 + 1 / 1000 + 1 / 200 + 1 / 1000) * d := by
      have h1 := abs_add_le ((i' * (e' + i') / (N * N') - 3 / 64) * (s - s') +
        (-(s' * i') / (N * N') - 11 / 64) * (e - e') +
        (s' * (s' + e') / (N * N') - 99 / 64) * (i - i')) ((1 / N) * (s - s') * (i - i'))
      have h2 := abs_add_le ((i' * (e' + i') / (N * N') - 3 / 64) * (s - s') +
        (-(s' * i') / (N * N') - 11 / 64) * (e - e'))
        ((s' * (s' + e') / (N * N') - 99 / 64) * (i - i'))
      have h3 := abs_add_le ((i' * (e' + i') / (N * N') - 3 / 64) * (s - s'))
        ((-(s' * i') / (N * N') - 11 / 64) * (e - e'))
      linarith
    linarith
  refine fin3_forall' ?_ ?_ ?_
  · change |(veRodDrift z 0 - veRodLin z 0) - (veRodDrift z' 0 - veRodLin z' 0)| ≤ (1 / 10 : ℝ) * d
    have hw : (veRodDrift z 0 - veRodLin z 0) - (veRodDrift z' 0 - veRodLin z' 0) =
        -((12 * s * i / N - (9 / 16 * s + 33 / 16 * e + 297 / 16 * i)) -
          (12 * s' * i' / N' - (9 / 16 * s' + 33 / 16 * e' + 297 / 16 * i'))) := by
      dsimp only [veRodDrift, veRodLin]; ring
    rw [hw, abs_neg]; exact hscalar
  · change |(veRodDrift z 1 - veRodLin z 1) - (veRodDrift z' 1 - veRodLin z' 1)| ≤ (1 / 10 : ℝ) * d
    have hw : (veRodDrift z 1 - veRodLin z 1) - (veRodDrift z' 1 - veRodLin z' 1) =
        (12 * s * i / N - (9 / 16 * s + 33 / 16 * e + 297 / 16 * i)) -
          (12 * s' * i' / N' - (9 / 16 * s' + 33 / 16 * e' + 297 / 16 * i')) := by
      dsimp only [veRodDrift, veRodLin]; ring
    rw [hw]; exact hscalar
  · change |(veRodDrift z 2 - veRodLin z 2) - (veRodDrift z' 2 - veRodLin z' 2)| ≤ (1 / 10 : ℝ) * d
    have hw : (veRodDrift z 2 - veRodLin z 2) - (veRodDrift z' 2 - veRodLin z' 2) = 0 := by
      dsimp only [veRodDrift, veRodLin]; ring
    rw [hw, abs_zero]; positivity

private lemma veRodDrift_lip {z z' : Fin 3 → ℝ}
    (hz : ‖z - veRodY0‖ ≤ 1 / 1000) (hz' : ‖z' - veRodY0‖ ≤ 1 / 1000) :
    ∀ i : Fin 3, |veRodDrift z i - veRodDrift z' i| ≤ 25 * ‖z - z'‖ := fun i ↦ by
  have hlin : |veRodLin z i - veRodLin z' i| ≤ 23 * ‖z - z'‖ := by
    have hd0 := abs_le.mp (fin3_sub_abs_le' (le_refl ‖z - z'‖) 0)
    have hd1 := abs_le.mp (fin3_sub_abs_le' (le_refl ‖z - z'‖) 1)
    have hd2 := abs_le.mp (fin3_sub_abs_le' (le_refl ‖z - z'‖) 2)
    fin_cases i <;> (dsimp only [veRodLin]; rw [abs_le]; constructor <;> linarith)
  have hnl := veRod_nonlin_lip hz hz' i
  have heq : veRodDrift z i - veRodDrift z' i =
      ((veRodDrift z i - veRodLin z i) - (veRodDrift z' i - veRodLin z' i)) +
        (veRodLin z i - veRodLin z' i) := by ring
  rw [heq]
  have ha := abs_add_le ((veRodDrift z i - veRodLin z i) - (veRodDrift z' i - veRodLin z' i))
    (veRodLin z i - veRodLin z' i)
  linarith [norm_nonneg (z - z')]

private noncomputable def veRodExtend (Z : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)) (t : ℝ) : Fin 3 → ℝ :=
  if ht : t ∈ Icc (0 : ℝ) veT then Z ⟨t, ht⟩ else veRodY0

private lemma veRodExtend_apply (Z : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) veT) : veRodExtend Z t = Z ⟨t, ht⟩ := by
  dsimp only [veRodExtend]; split_ifs; rfl

private lemma veRodExtend_continuousOn (Z : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)) :
    ContinuousOn (veRodExtend Z) (Icc 0 veT) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc (0 : ℝ) veT).domRestrict (veRodExtend Z) = Z := by
    ext ⟨t, ht⟩ i; dsimp only [Set.domRestrict_apply]; rw [veRodExtend_apply _ ht]
  rw [heq]; exact Z.continuous

private lemma veRodDrift_comp_continuousOn {Z : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)}
    (hZ : Z ∈ veRodBall) :
    ContinuousOn (fun s ↦ veRodDrift (veRodExtend Z s)) (Icc 0 veT) := by
  have hz := veRodExtend_continuousOn Z
  have hc0 := (continuous_apply 0).comp_continuousOn hz
  have hc1 := (continuous_apply 1).comp_continuousOn hz
  have hc2 := (continuous_apply 2).comp_continuousOn hz
  have hnr_ne : ∀ s ∈ Icc (0 : ℝ) veT,
      veRodExtend Z s 0 + veRodExtend Z s 1 + veRodExtend Z s 2 ≠ 0 := fun s hs ↦ by
    have hb := veRodBall_bounds (veRodBall_pt hZ hs)
    rw [veRodExtend_apply _ hs]; linarith [hb.2.2.2.1]
  have hinf : ContinuousOn (fun s ↦
      (12 : ℝ) * veRodExtend Z s 0 * veRodExtend Z s 2 /
        (veRodExtend Z s 0 + veRodExtend Z s 1 + veRodExtend Z s 2)) (Icc 0 veT) :=
    ((continuousOn_const.mul hc0).mul hc2).div ((hc0.add hc1).add hc2) hnr_ne
  rw [continuousOn_pi]; intro i; fin_cases i
  · exact (continuousOn_const.sub hinf).sub hc0
  · exact hinf.sub (continuousOn_const.mul hc1)
  · exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2)

private noncomputable def veRodGVal (Z : veRodBall) : C(Icc (0 : ℝ) veT, Fin 3 → ℝ) :=
  ⟨fun t ↦ veRodInv (fun i ↦ veRodX0 i + (veRodDrift (Z.1 t) i - veRodLin (Z.1 t) i) +
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) t.1), by
    have hcont_arg : Continuous (fun (t : Icc (0 : ℝ) veT) (i : Fin 3) ↦
        veRodX0 i + (veRodDrift (Z.1 t) i - veRodLin (Z.1 t) i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) t.1) := by
      refine continuous_pi fun i ↦ ?_
      have hgi := (continuous_apply i).comp_continuousOn (veRodDrift_comp_continuousOn Z.2)
      have hcomp_t : Continuous (fun t : Icc (0 : ℝ) veT ↦ veRodDrift (Z.1 t) i) := by
        have heq : (fun t : Icc (0 : ℝ) veT ↦ veRodDrift (Z.1 t) i) =
            fun t : Icc (0 : ℝ) veT ↦ veRodDrift (veRodExtend Z.1 t.1) i := by
          ext t; rw [veRodExtend_apply _ t.2]
        rw [heq]; exact continuousOn_iff_continuous_domRestrict.mp hgi
      have hlin_t : Continuous (fun t : Icc (0 : ℝ) veT ↦ veRodLin (Z.1 t) i) := by
        have hz0 := (continuous_apply 0).comp Z.1.continuous
        have hz1 := (continuous_apply 1).comp Z.1.continuous
        have hz2 := (continuous_apply 2).comp Z.1.continuous
        have hdf : Continuous (fun t : Icc (0 : ℝ) veT ↦
            (9 / 16 : ℝ) * Z.1 t 0 + (33 / 16 : ℝ) * Z.1 t 1 + (297 / 16 : ℝ) * Z.1 t 2) :=
          ((continuous_const.mul hz0).add (continuous_const.mul hz1)).add
            (continuous_const.mul hz2)
        fin_cases i
        · exact hdf.neg.sub hz0
        · exact hdf.sub (continuous_const.mul hz1)
        · exact (continuous_const.mul hz1).sub (continuous_const.mul hz2)
      have hrl := continuousOn_iff_continuous_domRestrict.mp
        (MeasureTheory.continuousOn_riemannLiouvilleIntegral (α := 1 / 2) (by norm_num)
          veT_pos.le hgi)
      exact (continuous_const.add (hcomp_t.sub hlin_t)).add hrl
    have hInv : Continuous veRodInv := continuous_pi fun i ↦ by
      fin_cases i <;>
        exact (((continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))).add
          (continuous_const.mul (continuous_apply 2)))
    exact hInv.comp hcont_arg⟩

private lemma veRodGVal_lip (Z W : veRodBall) :
    ‖veRodGVal Z - veRodGVal W‖ ≤ (1 / 2 : ℝ) * ‖Z.1 - W.1‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))]
  intro ⟨t, ht⟩
  have hinner : ∀ i : Fin 3,
      |(veRodX0 i + (veRodDrift (Z.1 ⟨t, ht⟩) i - veRodLin (Z.1 ⟨t, ht⟩) i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) t) -
        (veRodX0 i + (veRodDrift (W.1 ⟨t, ht⟩) i - veRodLin (W.1 ⟨t, ht⟩) i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend W.1 s) i) t)| ≤
        (1 / 5 : ℝ) * ‖Z.1 - W.1‖ := fun i ↦ by
    have hpt := veRod_nonlin_lip (veRodBall_pt Z.2 ht) (veRodBall_pt W.2 ht) i
    have hZW_t : ‖Z.1 ⟨t, ht⟩ - W.1 ⟨t, ht⟩‖ ≤ ‖Z.1 - W.1‖ :=
      ContinuousMap.norm_coe_le_norm (Z.1 - W.1) ⟨t, ht⟩
    have hgi : ContinuousOn (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn
        (veRodDrift_comp_continuousOn Z.2)).mono (Icc_subset_Icc_right ht.2)
    have hhi : ContinuousOn (fun s ↦ veRodDrift (veRodExtend W.1 s) i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn
        (veRodDrift_comp_continuousOn W.2)).mono (Icc_subset_Icc_right ht.2)
    have hrl_sub : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend Z.1 s) i - veRodDrift (veRodExtend W.1 s) i) t =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) t -
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend W.1 s) i) t :=
      MeasureTheory.riemannLiouvilleIntegral_sub
        (hgi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
        (hhi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
    have hrl_b := two_rl_norm_le (M := 25 * ‖Z.1 - W.1‖)
      (fun s ↦ veRodDrift (veRodExtend Z.1 s) i - veRodDrift (veRodExtend W.1 s) i)
      ht.1 ht.2 (mul_nonneg (by norm_num) (norm_nonneg _)) fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) veT := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hl := veRodDrift_lip (veRodBall_pt Z.2 hs_mem) (veRodBall_pt W.2 hs_mem) i
        have hZW_s : ‖Z.1 ⟨s, hs_mem⟩ - W.1 ⟨s, hs_mem⟩‖ ≤ ‖Z.1 - W.1‖ :=
          ContinuousMap.norm_coe_le_norm (Z.1 - W.1) ⟨s, hs_mem⟩
        rw [veRodExtend_apply _ hs_mem, veRodExtend_apply _ hs_mem]
        exact hl.trans (mul_le_mul_of_nonneg_left hZW_s (by norm_num))
    rw [veT_rpow_half] at hrl_b
    have hdiff : (veRodX0 i + (veRodDrift (Z.1 ⟨t, ht⟩) i - veRodLin (Z.1 ⟨t, ht⟩) i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) t) -
        (veRodX0 i + (veRodDrift (W.1 ⟨t, ht⟩) i - veRodLin (W.1 ⟨t, ht⟩) i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend W.1 s) i) t) =
        ((veRodDrift (Z.1 ⟨t, ht⟩) i - veRodLin (Z.1 ⟨t, ht⟩) i) -
          (veRodDrift (W.1 ⟨t, ht⟩) i - veRodLin (W.1 ⟨t, ht⟩) i)) +
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend Z.1 s) i - veRodDrift (veRodExtend W.1 s) i) t := by
      rw [hrl_sub]; ring
    rw [hdiff]
    have hnn := norm_nonneg (Z.1 - W.1)
    have h1 : |(veRodDrift (Z.1 ⟨t, ht⟩) i - veRodLin (Z.1 ⟨t, ht⟩) i) -
        (veRodDrift (W.1 ⟨t, ht⟩) i - veRodLin (W.1 ⟨t, ht⟩) i)| ≤ (1 / 10 : ℝ) * ‖Z.1 - W.1‖ :=
      hpt.trans (mul_le_mul_of_nonneg_left hZW_t (by norm_num))
    have h2 : |MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veRodDrift (veRodExtend Z.1 s) i - veRodDrift (veRodExtend W.1 s) i) t| ≤
        (1 / 10 : ℝ) * ‖Z.1 - W.1‖ := by
      calc _ ≤ 2 * (1 / (2 : ℝ) ^ 20) * (25 * ‖Z.1 - W.1‖) := hrl_b
        _ ≤ (1 / 10 : ℝ) * ‖Z.1 - W.1‖ := by nlinarith
    linarith [abs_add_le
      ((veRodDrift (Z.1 ⟨t, ht⟩) i - veRodLin (Z.1 ⟨t, ht⟩) i) -
        (veRodDrift (W.1 ⟨t, ht⟩) i - veRodLin (W.1 ⟨t, ht⟩) i))
      (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veRodDrift (veRodExtend Z.1 s) i - veRodDrift (veRodExtend W.1 s) i) t)]
  let vZ : Fin 3 → ℝ := fun i ↦
    veRodX0 i + (veRodDrift (Z.1 ⟨t, ht⟩) i - veRodLin (Z.1 ⟨t, ht⟩) i) +
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veRodDrift (veRodExtend Z.1 s) i) t
  let vW : Fin 3 → ℝ := fun i ↦
    veRodX0 i + (veRodDrift (W.1 ⟨t, ht⟩) i - veRodLin (W.1 ⟨t, ht⟩) i) +
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veRodDrift (veRodExtend W.1 s) i) t
  have hpi : ‖vZ - vW‖ ≤ (1 / 5 : ℝ) * ‖Z.1 - W.1‖ :=
    fin3_pi_norm_le' (mul_nonneg (by norm_num) (norm_nonneg (Z.1 - W.1)))
      (hinner 0) (hinner 1) (hinner 2)
  change ‖veRodInv vZ - veRodInv vW‖ ≤ (1 / 2 : ℝ) * ‖Z.1 - W.1‖
  exact (veRodInv_lip vZ vW).trans (by linarith)

private lemma veRodGVal_z0_bound (hZ0 : ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0 ∈ veRodBall) :
    ‖veRodGVal ⟨ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0, hZ0⟩ -
      ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0‖ ≤ (1 / 10000 : ℝ) := by
  let Z₀ : veRodBall := ⟨ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0, hZ0⟩
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro ⟨t, ht⟩
  have hdiff_arg : ∀ i : Fin 3,
      |((veRodX0 i + (veRodDrift veRodY0 i - veRodLin veRodY0 i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Z₀.1 s) i) t) -
        (veRodY0 i - veRodLin veRodY0 i))| ≤ (1 / 25000 : ℝ) := fun i ↦ by
    have heq : (veRodX0 i + (veRodDrift veRodY0 i - veRodLin veRodY0 i) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Z₀.1 s) i) t) -
        (veRodY0 i - veRodLin veRodY0 i) =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend Z₀.1 s) i) t := by
      have h0 := veRodY0_eq_add_drift i
      linarith
    rw [heq]
    have hrl_b := two_rl_norm_le (M := 20)
      (fun s ↦ veRodDrift (veRodExtend Z₀.1 s) i) ht.1 ht.2 (by norm_num) fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) veT := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hb := (veRodBall_bounds (by simp : ‖veRodY0 - veRodY0‖ ≤ 1 / 1000)).2.2.2.2.2 i
        rw [veRodExtend_apply _ hs_mem]; exact hb
    rw [veT_rpow_half] at hrl_b
    linarith
  have hpi : ‖(fun i ↦ veRodX0 i + (veRodDrift veRodY0 i - veRodLin veRodY0 i) +
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend Z₀.1 s) i) t) -
      (fun i ↦ veRodY0 i - veRodLin veRodY0 i)‖ ≤ (1 / 25000 : ℝ) :=
    fin3_pi_norm_le' (by norm_num : (0 : ℝ) ≤ 1 / 25000)
      (hdiff_arg 0) (hdiff_arg 1) (hdiff_arg 2)
  have hinv := veRodInv_lip
    (fun i ↦ veRodX0 i + (veRodDrift veRodY0 i - veRodLin veRodY0 i) +
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veRodDrift (veRodExtend Z₀.1 s) i) t)
    (fun i ↦ veRodY0 i - veRodLin veRodY0 i)
  rw [veRodInv_sub_veRodLin veRodY0] at hinv
  change ‖veRodGVal Z₀ ⟨t, ht⟩ - veRodY0‖ ≤ 1 / 10000
  exact hinv.trans (by linarith)

private lemma exists_veRod_volterra_solution :
    ∃ Zstar : C(Icc (0 : ℝ) veT, Fin 3 → ℝ), Zstar ∈ veRodBall ∧
      ∀ t : Icc (0 : ℝ) veT, ∀ i : Fin 3,
        Zstar t i = veRodX0 i + veRodDrift (Zstar t) i +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Zstar s) i) t.1 := by
  have hZ0_mem : ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0 ∈ veRodBall :=
    Metric.mem_closedBall_self (by norm_num)
  let _ : Nonempty veRodBall := ⟨⟨_, hZ0_mem⟩⟩
  have _ : CompleteSpace veRodBall :=
    (Metric.isClosed_closedBall (x := ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0)
      (ε := (1 / 1000 : ℝ))).completeSpace_coe
  have h0_bound := veRodGVal_z0_bound hZ0_mem
  have hG_mem : ∀ Z : veRodBall, veRodGVal Z ∈ veRodBall := fun Z ↦ by
    let Z₀ : veRodBall := ⟨ContinuousMap.const (Icc (0 : ℝ) veT) veRodY0, hZ0_mem⟩
    have hlip0 := veRodGVal_lip Z Z₀
    have htri := norm_sub_le_norm_sub_add_norm_sub (veRodGVal Z) (veRodGVal Z₀) Z₀.1
    have hZ_dist : ‖Z.1 - Z₀.1‖ ≤ 1 / 1000 := by
      have hd : dist Z.1 Z₀.1 ≤ 1 / 1000 := Z.2
      rwa [dist_eq_norm] at hd
    change dist (veRodGVal Z) Z₀.1 ≤ 1 / 1000
    rw [dist_eq_norm]; linarith
  let G : veRodBall → veRodBall := fun Z ↦ ⟨veRodGVal Z, hG_mem Z⟩
  have hG_contr : ContractingWith (Real.toNNReal (1 / 2)) G :=
    ⟨Real.toNNReal_lt_one.mpr (by norm_num), LipschitzWith.of_dist_le' fun Z W ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact veRodGVal_lip Z W⟩
  let Zstar : veRodBall := hG_contr.fixedPoint G
  refine ⟨Zstar.1, Zstar.2, fun t i ↦ ?_⟩
  have hfix := congrArg (fun Y : veRodBall ↦ Y.1 t) hG_contr.fixedPoint_isFixedPt
  have hinv_left : ∀ w : Fin 3 → ℝ, (fun j ↦ veRodInv w j - veRodLin (veRodInv w) j) = w := by
    intro w; ext j; revert j
    refine fin3_forall' ?_ ?_ ?_ <;> (dsimp only [veRodInv, veRodLin]; ring)
  have hfix_i := congrArg (fun z : Fin 3 → ℝ ↦ z i - veRodLin z i) hfix
  have hfix_eq :
      (veRodInv (fun j ↦ veRodX0 j + (veRodDrift (Zstar.1 t) j - veRodLin (Zstar.1 t) j) +
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veRodDrift (veRodExtend Zstar.1 s) j) t.1)) i -
      veRodLin (veRodInv (fun j ↦
        veRodX0 j + (veRodDrift (Zstar.1 t) j - veRodLin (Zstar.1 t) j) +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veRodDrift (veRodExtend Zstar.1 s) j) t.1)) i =
      Zstar.1 t i - veRodLin (Zstar.1 t) i := hfix_i
  have hinv_pt := congrFun (hinv_left (fun j ↦ veRodX0 j +
    (veRodDrift (Zstar.1 t) j - veRodLin (Zstar.1 t) j) +
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
      (fun s ↦ veRodDrift (veRodExtend Zstar.1 s) j) t.1)) i
  rw [hinv_pt] at hfix_eq
  linarith

private noncomputable def veHumBall : Set C(Icc (0 : ℝ) veT, Fin 5 → ℝ) :=
  Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0) (1 / 10)

private lemma veHumBall_pt {H : C(Icc (0 : ℝ) veT, Fin 5 → ℝ)} (hH : H ∈ veHumBall)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) veT) : ‖H ⟨s, hs⟩ - veHumY0‖ ≤ 1 / 10 := by
  have hd : dist H (ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0) ≤ 1 / 10 := hH
  rw [dist_eq_norm] at hd
  exact (ContinuousMap.norm_coe_le_norm (H - ContinuousMap.const _ veHumY0) ⟨s, hs⟩).trans hd

private lemma veHumBall_bounds {h : Fin 5 → ℝ} (hh : ‖h - veHumY0‖ ≤ 1 / 10)
    {irVal : ℝ} (hir_bd : |irVal + 1 / 2| ≤ 1 / 1000) :
    (9 / 10 ≤ h 0 ∧ h 0 ≤ 11 / 10) ∧ (9 / 10 ≤ h 1 ∧ h 1 ≤ 11 / 10) ∧
    (9 / 10 ≤ h 2 ∧ h 2 ≤ 11 / 10) ∧ (9 / 10 ≤ h 3 ∧ h 3 ≤ 11 / 10) ∧
    (9 / 10 ≤ h 4 ∧ h 4 ≤ 11 / 10) ∧
    (9 / 2 ≤ h 0 + h 1 + h 2 + h 3 + h 4 ∧ h 0 + h 1 + h 2 + h 3 + h 4 ≤ 11 / 2) ∧
    |irVal| ≤ 1 ∧
    ∀ i : Fin 5, |veHumDrift irVal h i| ≤ 1 := by
  have d0 := abs_le.mp (fin5_sub_abs_le' hh 0)
  have d1 := abs_le.mp (fin5_sub_abs_le' hh 1)
  have d2 := abs_le.mp (fin5_sub_abs_le' hh 2)
  have d3 := abs_le.mp (fin5_sub_abs_le' hh 3)
  have d4 := abs_le.mp (fin5_sub_abs_le' hh 4)
  have e0 : veHumY0 0 = 1 := rfl; have e1 : veHumY0 1 = 1 := rfl
  have e2 : veHumY0 2 = 1 := rfl; have e3 : veHumY0 3 = 1 := rfl
  have e4 : veHumY0 4 = 1 := rfl
  rw [e0] at d0; rw [e1] at d1; rw [e2] at d2; rw [e3] at d3; rw [e4] at d4
  have hir_abs : |irVal| ≤ 1 := by
    have h1 := abs_le.mp hir_bd; rw [abs_le]; constructor <;> linarith
  have hnh_lo : 9 / 2 ≤ h 0 + h 1 + h 2 + h 3 + h 4 := by linarith
  have hnh_hi : h 0 + h 1 + h 2 + h 3 + h 4 ≤ 11 / 2 := by linarith
  have hinf_abs : |((1 / 100 : ℝ) * irVal + (1 / 100 : ℝ) * h 2) * h 0 /
      (h 0 + h 1 + h 2 + h 3 + h 4)| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < h 0 + h 1 + h 2 + h 3 + h 4), abs_mul]
    have hb1 : |(1 / 100 : ℝ) * irVal + (1 / 100 : ℝ) * h 2| ≤ 1 / 40 := by
      have hir' := abs_le.mp hir_abs
      rw [abs_le]; constructor <;> linarith
    have hs0 : |h 0| ≤ 11 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(1 / 100 * irVal + 1 / 100 * h 2)| * |h 0| / (h 0 + h 1 + h 2 + h 3 + h 4)
        ≤ (1 / 40 * (11 / 10)) / (9 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul hb1 hs0 (abs_nonneg _) (by norm_num))
            (by norm_num) hnh_lo
      _ ≤ 1 / 10 := by norm_num
  have hinf_bd := abs_le.mp hinf_abs
  have hcomp : ∀ i : Fin 5, |veHumDrift irVal h i| ≤ 1 := by
    refine fin5_forall' ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [veHumDrift]; rw [abs_le]; constructor <;> linarith)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨hnh_lo, hnh_hi⟩, hir_abs, hcomp⟩

private lemma veHumDrift_lip {h h' : Fin 5 → ℝ}
    (hh : ‖h - veHumY0‖ ≤ 1 / 10) (hh' : ‖h' - veHumY0‖ ≤ 1 / 10)
    {irVal : ℝ} (hir_bd : |irVal + 1 / 2| ≤ 1 / 1000) :
    ∀ i : Fin 5, |veHumDrift irVal h i - veHumDrift irVal h' i| ≤ (1 / 10 : ℝ) * ‖h - h'‖ := by
  obtain ⟨⟨hs0_lo, hs0_hi⟩, _, ⟨hi2_lo, hi2_hi⟩, _, _, ⟨hnh_lo, hnh_hi⟩, hir_abs, _⟩ :=
    veHumBall_bounds hh hir_bd
  obtain ⟨⟨hs0'_lo, hs0'_hi⟩, _, ⟨hi2'_lo, hi2'_hi⟩, _, _, ⟨hnh'_lo, hnh'_hi⟩, _, _⟩ :=
    veHumBall_bounds hh' hir_bd
  let d := ‖h - h'‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hd0 := abs_le.mp (fin5_sub_abs_le' (le_refl d) 0)
  have hd1 := abs_le.mp (fin5_sub_abs_le' (le_refl d) 1)
  have hd2 := abs_le.mp (fin5_sub_abs_le' (le_refl d) 2)
  have hd3 := abs_le.mp (fin5_sub_abs_le' (le_refl d) 3)
  have hd4 := abs_le.mp (fin5_sub_abs_le' (le_refl d) 4)
  let N := h 0 + h 1 + h 2 + h 3 + h 4
  let N' := h' 0 + h' 1 + h' 2 + h' 3 + h' 4
  let B := (1 / 100 : ℝ) * irVal + (1 / 100 : ℝ) * h 2
  let B' := (1 / 100 : ℝ) * irVal + (1 / 100 : ℝ) * h' 2
  have hNN' : (81 / 4 : ℝ) ≤ N * N' := by nlinarith
  have hN_pos : 0 < N := by linarith
  have hN'_pos : 0 < N' := by linarith
  have hB'_abs : |B'| ≤ 1 / 40 := by
    have := abs_le.mp hir_abs; rw [abs_le]; dsimp [B']; constructor <;> linarith
  have hBdiff : |B - B'| ≤ (1 / 100) * d := by
    rw [show B - B' = (1 / 100 : ℝ) * (h 2 - h' 2) by dsimp [B, B']; ring,
      abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hd2) (by norm_num)
  have hNdiff : |N - N'| ≤ 5 * d := by
    rw [show N - N' = (h 0 - h' 0) + (h 1 - h' 1) + (h 2 - h' 2) + (h 3 - h' 3) + (h 4 - h' 4) by
      dsimp [N, N']; ring, abs_le]
    constructor <;> linarith
  have hs_diff : |h 0 - h' 0| ≤ d := abs_le.mpr hd0
  have hNa' : |N'| ≤ 11 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsa : |h 0| ≤ 11 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs'a : |h' 0| ≤ 11 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hinc : |B * h 0 / N - B' * h' 0 / N'| ≤ (1 / 20 : ℝ) * d := by
    have heq : B * h 0 / N - B' * h' 0 / N' =
        ((B - B') * h 0 * N' + B' * (h 0 - h' 0) * N' - B' * h' 0 * (N - N')) / (N * N') := by
      field_simp [hN_pos.ne', hN'_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < N * N')]
    have ht1 : |(B - B') * h 0 * N'| ≤ (1 / 100 * d) * (11 / 10) * (11 / 2) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hBdiff hsa (abs_nonneg _) (by positivity)) hNa'
        (abs_nonneg _) (by positivity)
    have ht2 : |B' * (h 0 - h' 0) * N'| ≤ (1 / 40) * d * (11 / 2) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hB'_abs hs_diff (abs_nonneg _) (by norm_num)) hNa'
        (abs_nonneg _) (by positivity)
    have ht3 : |B' * h' 0 * (N - N')| ≤ (1 / 40) * (11 / 10) * (5 * d) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hB'_abs hs'a (abs_nonneg _) (by norm_num)) hNdiff
        (abs_nonneg _) (by positivity)
    have hnum : |(B - B') * h 0 * N' + B' * (h 0 - h' 0) * N' - B' * h' 0 * (N - N')| ≤
        (1 / 2 : ℝ) * d := by
      have ha : |(B - B') * h 0 * N' + B' * (h 0 - h' 0) * N' - B' * h' 0 * (N - N')| ≤
          |(B - B') * h 0 * N'| + |B' * (h 0 - h' 0) * N'| + |B' * h' 0 * (N - N')| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hdiv_le : |(B - B') * h 0 * N' + B' * (h 0 - h' 0) * N' - B' * h' 0 * (N - N')| /
        (N * N') ≤ ((1 / 2 : ℝ) * d) / (81 / 4) :=
      div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 81 / 4) hNN'
    linarith
  have hinc_bd := abs_le.mp hinc
  refine fin5_forall' (P := fun i : Fin 5 ↦ |veHumDrift irVal h i - veHumDrift irVal h' i| ≤
      (1 / 10 : ℝ) * d) ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [veHumDrift]; rw [abs_le]; constructor <;> linarith)

private noncomputable def veHumExtend (H : C(Icc (0 : ℝ) veT, Fin 5 → ℝ)) (t : ℝ) : Fin 5 → ℝ :=
  if ht : t ∈ Icc (0 : ℝ) veT then H ⟨t, ht⟩ else veHumY0

private lemma veHumExtend_apply (H : C(Icc (0 : ℝ) veT, Fin 5 → ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) veT) : veHumExtend H t = H ⟨t, ht⟩ := by
  dsimp only [veHumExtend]; split_ifs; rfl

private lemma veHumDrift_comp_continuousOn {Zstar : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)}
    (hZ_ball : Zstar ∈ veRodBall) {H : C(Icc (0 : ℝ) veT, Fin 5 → ℝ)} (hH : H ∈ veHumBall) :
    ContinuousOn (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H s)) (Icc 0 veT) := by
  have hh : ContinuousOn (veHumExtend H) (Icc 0 veT) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) veT).domRestrict (veHumExtend H) = H := by
      ext ⟨t, ht⟩ i; dsimp only [Set.domRestrict_apply]; rw [veHumExtend_apply _ ht]
    rw [heq]; exact H.continuous
  have hc0 := (continuous_apply 0).comp_continuousOn hh
  have hc1 := (continuous_apply 1).comp_continuousOn hh
  have hc2 := (continuous_apply 2).comp_continuousOn hh
  have hc3 := (continuous_apply 3).comp_continuousOn hh
  have hc4 := (continuous_apply 4).comp_continuousOn hh
  have hir_c := (continuous_apply 2).comp_continuousOn (veRodExtend_continuousOn Zstar)
  have hnh_ne : ∀ s ∈ Icc (0 : ℝ) veT,
      veHumExtend H s 0 + veHumExtend H s 1 + veHumExtend H s 2 +
        veHumExtend H s 3 + veHumExtend H s 4 ≠ 0 := fun s hs ↦ by
    have hZs := (veRodBall_bounds (veRodBall_pt hZ_ball hs)).2.2.1
    have hb := veHumBall_bounds (veHumBall_pt hH hs) hZs
    rw [veHumExtend_apply _ hs]; linarith [hb.2.2.2.2.2.1.1]
  have hinc_c : ContinuousOn (fun s ↦
      ((1 / 100 : ℝ) * veRodExtend Zstar s 2 + (1 / 100 : ℝ) * veHumExtend H s 2) *
        veHumExtend H s 0 / (veHumExtend H s 0 + veHumExtend H s 1 + veHumExtend H s 2 +
          veHumExtend H s 3 + veHumExtend H s 4)) (Icc 0 veT) :=
    (((continuousOn_const.mul hir_c).add (continuousOn_const.mul hc2)).mul hc0).div
      ((((hc0.add hc1).add hc2).add hc3).add hc4) hnh_ne
  rw [continuousOn_pi]; intro i; fin_cases i
  · exact (((continuousOn_const.sub hinc_c).sub (continuousOn_const.mul hc0)).add
      (continuousOn_const.mul hc3))
  · exact hinc_c.sub (continuousOn_const.mul hc1)
  · exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2)
  · exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc3)
  · exact ((continuousOn_const.mul hc2).add (continuousOn_const.mul hc3)).sub
      (continuousOn_const.mul hc4)

private noncomputable def veHumGVal (Zstar : C(Icc (0 : ℝ) veT, Fin 3 → ℝ))
    (hZ_ball : Zstar ∈ veRodBall) (H : veHumBall) : C(Icc (0 : ℝ) veT, Fin 5 → ℝ) :=
  ⟨fun t i ↦ veHumX0 i + veHumDrift (Zstar t 2) (H.1 t) i +
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i) t.1, by
    refine continuous_pi fun i ↦ ?_
    have hgi := (continuous_apply i).comp_continuousOn (veHumDrift_comp_continuousOn hZ_ball H.2)
    have hcomp_t : Continuous (fun t : Icc (0 : ℝ) veT ↦ veHumDrift (Zstar t 2) (H.1 t) i) := by
      have heq : (fun t : Icc (0 : ℝ) veT ↦ veHumDrift (Zstar t 2) (H.1 t) i) =
          fun t : Icc (0 : ℝ) veT ↦
            veHumDrift (veRodExtend Zstar t.1 2) (veHumExtend H.1 t.1) i := by
        ext t; rw [veRodExtend_apply _ t.2, veHumExtend_apply _ t.2]
      rw [heq]; exact continuousOn_iff_continuous_domRestrict.mp hgi
    have hrl := continuousOn_iff_continuous_domRestrict.mp
      (MeasureTheory.continuousOn_riemannLiouvilleIntegral (α := 1 / 2) (by norm_num)
        veT_pos.le hgi)
    exact (continuous_const.add hcomp_t).add hrl⟩

private lemma veHumGVal_lip (Zstar : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)) (hZ_ball : Zstar ∈ veRodBall)
    (H W : veHumBall) :
    ‖veHumGVal Zstar hZ_ball H - veHumGVal Zstar hZ_ball W‖ ≤ (1 / 4 : ℝ) * ‖H.1 - W.1‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))]
  intro ⟨t, ht⟩
  have hcoord : ∀ i : Fin 5,
      |(veHumGVal Zstar hZ_ball H ⟨t, ht⟩ - veHumGVal Zstar hZ_ball W ⟨t, ht⟩) i| ≤
        (1 / 4 : ℝ) * ‖H.1 - W.1‖ := fun i ↦ by
    have hir_t := (veRodBall_bounds (veRodBall_pt hZ_ball ht)).2.2.1
    have hpt1 := veHumDrift_lip (veHumBall_pt H.2 ht) (veHumBall_pt W.2 ht) hir_t i
    have hHW_t : ‖H.1 ⟨t, ht⟩ - W.1 ⟨t, ht⟩‖ ≤ ‖H.1 - W.1‖ :=
      ContinuousMap.norm_coe_le_norm (H.1 - W.1) ⟨t, ht⟩
    have hgi : ContinuousOn
        (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn
        (veHumDrift_comp_continuousOn hZ_ball H.2)).mono (Icc_subset_Icc_right ht.2)
    have hhi : ContinuousOn
        (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn
        (veHumDrift_comp_continuousOn hZ_ball W.2)).mono (Icc_subset_Icc_right ht.2)
    have hrl_sub : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i -
            veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) t =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i) t -
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) t :=
      MeasureTheory.riemannLiouvilleIntegral_sub
        (hgi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
        (hhi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
    have hterm2 := two_rl_norm_le (M := (1 / 10 : ℝ) * ‖H.1 - W.1‖)
      (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i -
        veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i)
      ht.1 ht.2 (mul_nonneg (by norm_num) (norm_nonneg _)) fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) veT := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hir_s := (veRodBall_bounds (veRodBall_pt hZ_ball hs_mem)).2.2.1
        have hl := veHumDrift_lip (veHumBall_pt H.2 hs_mem) (veHumBall_pt W.2 hs_mem) hir_s i
        have hHW_s : ‖H.1 ⟨s, hs_mem⟩ - W.1 ⟨s, hs_mem⟩‖ ≤ ‖H.1 - W.1‖ :=
          ContinuousMap.norm_coe_le_norm (H.1 - W.1) ⟨s, hs_mem⟩
        rw [veRodExtend_apply _ hs_mem, veHumExtend_apply _ hs_mem, veHumExtend_apply _ hs_mem]
        exact hl.trans (mul_le_mul_of_nonneg_left hHW_s (by norm_num))
    rw [veT_rpow_half] at hterm2
    have hdiff : (veHumGVal Zstar hZ_ball H ⟨t, ht⟩ - veHumGVal Zstar hZ_ball W ⟨t, ht⟩) i =
        (veHumDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
          veHumDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i) +
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i -
            veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) t := by
      have hs1 : (veHumGVal Zstar hZ_ball H ⟨t, ht⟩ - veHumGVal Zstar hZ_ball W ⟨t, ht⟩) i =
          (veHumDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
            veHumDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i) +
          (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i) t -
            MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) t) := by
        have hH_val : veHumGVal Zstar hZ_ball H ⟨t, ht⟩ i =
            veHumX0 i + veHumDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i +
              MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
                (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i) t := rfl
        have hW_val : veHumGVal Zstar hZ_ball W ⟨t, ht⟩ i =
            veHumX0 i + veHumDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i +
              MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
                (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) t := rfl
        change veHumGVal Zstar hZ_ball H ⟨t, ht⟩ i - veHumGVal Zstar hZ_ball W ⟨t, ht⟩ i = _
        rw [hH_val, hW_val]; ring
      rw [hs1, hrl_sub]
    rw [hdiff]
    have hnn := norm_nonneg (H.1 - W.1)
    linarith [abs_add_le
      (veHumDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
        veHumDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i)
      (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H.1 s) i -
          veHumDrift (veRodExtend Zstar s 2) (veHumExtend W.1 s) i) t)]
  exact fin5_pi_norm_le' (mul_nonneg (by norm_num) (norm_nonneg _))
    (hcoord 0) (hcoord 1) (hcoord 2) (hcoord 3) (hcoord 4)

private lemma veHumGVal_h0_bound (Zstar : C(Icc (0 : ℝ) veT, Fin 3 → ℝ))
    (hZ_ball : Zstar ∈ veRodBall)
    (hH0 : ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0 ∈ veHumBall) :
    ‖veHumGVal Zstar hZ_ball ⟨ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0, hH0⟩ -
      ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0‖ ≤ (1 / 100 : ℝ) := by
  let H₀ : veHumBall := ⟨ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0, hH0⟩
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro ⟨t, ht⟩
  have hcoord : ∀ i : Fin 5, |(veHumGVal Zstar hZ_ball H₀ ⟨t, ht⟩ - H₀.1 ⟨t, ht⟩) i| ≤
      (1 / 100 : ℝ) := fun i ↦ by
    have hir_diff : |Zstar ⟨t, ht⟩ 2 + 1 / 2| ≤ 1 / 1000 :=
      (veRodBall_bounds (veRodBall_pt hZ_ball ht)).2.2.1
    have hrl_b := two_rl_norm_le
      (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H₀.1 s) i)
      ht.1 ht.2 zero_le_one fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) veT := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hir_s := (veRodBall_bounds (veRodBall_pt hZ_ball hs_mem)).2.2.1
        have hb := (veHumBall_bounds (by simp : ‖veHumY0 - veHumY0‖ ≤ 1 / 10) hir_s).2.2.2.2.2.2.2 i
        rw [veRodExtend_apply _ hs_mem, veHumExtend_apply _ hs_mem]; exact hb
    rw [mul_one, veT_rpow_half] at hrl_b
    have hdrift_diff : |veHumDrift (Zstar ⟨t, ht⟩ 2) veHumY0 i -
        veHumDrift (-1 / 2) veHumY0 i| ≤ (1 / 500 : ℝ) := by
      have hnh_y : veHumY0 0 + veHumY0 1 + veHumY0 2 + veHumY0 3 + veHumY0 4 = 5 := by
        dsimp only [veHumY0]; norm_num
      have hy0 : veHumY0 0 = 1 := rfl
      have hhd := abs_le.mp hir_diff
      fin_cases i
      · dsimp only [veHumDrift]; rw [hnh_y, hy0]
        rw [show (1 / 100 : ℝ) - (1 / 100 * Zstar ⟨t, ht⟩ 2 + 1 / 100 * veHumY0 2) * 1 / 5 -
              1 / 100 * 1 + 1 / 100 * veHumY0 3 -
            (1 / 100 - (1 / 100 * (-1 / 2) + 1 / 100 * veHumY0 2) * 1 / 5 - 1 / 100 * 1 +
              1 / 100 * veHumY0 3) = -(1 / 500) * (Zstar ⟨t, ht⟩ 2 + 1 / 2) by ring,
          abs_mul, abs_neg, abs_of_pos (by norm_num)]
        nlinarith [hhd.1, hhd.2]
      · dsimp only [veHumDrift]; rw [hnh_y, hy0]
        rw [show (1 / 100 * Zstar ⟨t, ht⟩ 2 + 1 / 100 * veHumY0 2) * 1 / 5 - 3 / 100 * veHumY0 1 -
            ((1 / 100 * (-1 / 2) + 1 / 100 * veHumY0 2) * 1 / 5 - 3 / 100 * veHumY0 1) =
            (1 / 500) * (Zstar ⟨t, ht⟩ 2 + 1 / 2) by ring,
          abs_mul, abs_of_pos (by norm_num)]
        nlinarith [hhd.1, hhd.2]
      · dsimp only [veHumDrift]; simp
      · dsimp only [veHumDrift]; simp
      · dsimp only [veHumDrift]; simp
    have heq_y0 := veHumY0_eq_add_drift i
    have hdiff_i : (veHumGVal Zstar hZ_ball H₀ ⟨t, ht⟩ - H₀.1 ⟨t, ht⟩) i =
        (veHumDrift (Zstar ⟨t, ht⟩ 2) veHumY0 i - veHumDrift (-1 / 2) veHumY0 i) +
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H₀.1 s) i) t := by
      change veHumGVal Zstar hZ_ball H₀ ⟨t, ht⟩ i - H₀.1 ⟨t, ht⟩ i = _
      have h0_eq : H₀.1 ⟨t, ht⟩ i = veHumY0 i := rfl
      have hG0 : veHumGVal Zstar hZ_ball H₀ ⟨t, ht⟩ i =
          veHumX0 i + veHumDrift (Zstar ⟨t, ht⟩ 2) veHumY0 i +
            MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H₀.1 s) i) t := rfl
      rw [hG0, h0_eq]; linarith
    rw [hdiff_i]
    linarith [abs_add_le
      (veHumDrift (Zstar ⟨t, ht⟩ 2) veHumY0 i - veHumDrift (-1 / 2) veHumY0 i)
      (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend H₀.1 s) i) t)]
  exact fin5_pi_norm_le' (by norm_num) (hcoord 0) (hcoord 1) (hcoord 2) (hcoord 3) (hcoord 4)

private lemma exists_veHum_volterra_solution (Zstar : C(Icc (0 : ℝ) veT, Fin 3 → ℝ))
    (hZ_ball : Zstar ∈ veRodBall) :
    ∃ Hstar : C(Icc (0 : ℝ) veT, Fin 5 → ℝ),
      Hstar ∈ veHumBall ∧
      ∀ t : Icc (0 : ℝ) veT, ∀ i : Fin 5,
        Hstar t i = veHumX0 i + veHumDrift (Zstar t 2) (Hstar t) i +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ veHumDrift (veRodExtend Zstar s 2) (veHumExtend Hstar s) i) t.1 := by
  have hH0_mem : ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0 ∈ veHumBall :=
    Metric.mem_closedBall_self (by norm_num)
  let _ : Nonempty veHumBall := ⟨⟨_, hH0_mem⟩⟩
  have _ : CompleteSpace veHumBall :=
    (Metric.isClosed_closedBall (x := ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0)
      (ε := (1 / 10 : ℝ))).completeSpace_coe
  have h0_bound := veHumGVal_h0_bound Zstar hZ_ball hH0_mem
  have hG_mem : ∀ H : veHumBall, veHumGVal Zstar hZ_ball H ∈ veHumBall := fun H ↦ by
    let H₀ : veHumBall := ⟨ContinuousMap.const (Icc (0 : ℝ) veT) veHumY0, hH0_mem⟩
    have hlip0 := veHumGVal_lip Zstar hZ_ball H H₀
    have htri := norm_sub_le_norm_sub_add_norm_sub (veHumGVal Zstar hZ_ball H)
      (veHumGVal Zstar hZ_ball H₀) H₀.1
    have hH_dist : ‖H.1 - H₀.1‖ ≤ 1 / 10 := by
      have hd : dist H.1 H₀.1 ≤ 1 / 10 := H.2
      rwa [dist_eq_norm] at hd
    change dist (veHumGVal Zstar hZ_ball H) H₀.1 ≤ 1 / 10
    rw [dist_eq_norm]; linarith
  let G : veHumBall → veHumBall := fun H ↦ ⟨veHumGVal Zstar hZ_ball H, hG_mem H⟩
  have hG_contr : ContractingWith (Real.toNNReal (1 / 4)) G :=
    ⟨Real.toNNReal_lt_one.mpr (by norm_num), LipschitzWith.of_dist_le' fun H W ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact veHumGVal_lip Zstar hZ_ball H W⟩
  let Hstar : veHumBall := hG_contr.fixedPoint G
  refine ⟨Hstar.1, Hstar.2, fun t i ↦ ?_⟩
  exact (congrArg (fun Y : veHumBall ↦ Y.1 t i) hG_contr.fixedPoint_isFixedPt).symm

private noncomputable def veCombineTrajectory (H : C(Icc (0 : ℝ) veT, Fin 5 → ℝ))
    (Z : C(Icc (0 : ℝ) veT, Fin 3 → ℝ)) (t : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  let hv := veHumExtend H t
  let zv := veRodExtend Z t
  mkCompartments (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (zv 0) (zv 1) (zv 2)

/-- **Theorem 1 Volterra branch-exit counterexample**: at fractional order $\alpha = 1/2$ and
normalization $B = 1/2$ (loop-gain ratio $(1 - \alpha)/B = 1$), strictly positive rates
`volterraExitCounterexampleRates` and strictly positive interior initial data
`x₀ ∈ positiveInteriorRegion` admit a continuous `IsControlledABVolterraSolution` on
$[0, 2^{-40}]$ whose initial branch violates nonnegativity (`er (x 0) < 0`, `ir (x 0) < 0`, hence
`x 0 ∉ nonnegRegion`) while keeping $S_r(x(0)) > 0$, $N_h(x(0)) > 0$, and $N_r(x(0)) > 0$. -/
theorem volterra_nonnegRegion_exit_counterexample :
    let p := volterraExitCounterexampleRates
    let α : ℝ := 1 / 2
    let B : ℝ := 1 / 2
    let T : ℝ := 1 / (2 : ℝ) ^ 40
    p.IsPositive ∧ 0 < α ∧ α < 1 ∧ 0 < B ∧ 0 < T ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin 8), ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
        x₀ ∈ positiveInteriorRegion ∧
        IsControlledABVolterraSolution p α B T 0 x₀ x ∧
        x 0 ∉ nonnegRegion ∧
        er (x 0) < 0 ∧ ir (x 0) < 0 ∧
        0 < sr (x 0) ∧ 0 < totalHuman (x 0) ∧ 0 < totalRodent (x 0) := by
  intro p α B T
  have hT_eq : T = veT := rfl
  obtain ⟨Zstar, hZ_ball, hZ_eq⟩ := exists_veRod_volterra_solution
  obtain ⟨Hstar, hH_ball, hH_eq⟩ := exists_veHum_volterra_solution Zstar hZ_ball
  let X := veCombineTrajectory Hstar Zstar
  have hX_cont : ContinuousOn X (Icc 0 veT) := by
    have hh : ContinuousOn (veHumExtend Hstar) (Icc 0 veT) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Icc (0 : ℝ) veT).domRestrict (veHumExtend Hstar) = Hstar := by
        ext ⟨t, ht⟩ i; dsimp only [Set.domRestrict_apply]; rw [veHumExtend_apply _ ht]
      rw [heq]; exact Hstar.continuous
    have hz := veRodExtend_continuousOn Zstar
    have hvec : ContinuousOn (fun (t : ℝ) (i : Fin 8) ↦ match i with
        | 0 => veHumExtend Hstar t 0 | 1 => veHumExtend Hstar t 1
        | 2 => veHumExtend Hstar t 2 | 3 => veHumExtend Hstar t 3
        | 4 => veHumExtend Hstar t 4 | 5 => veRodExtend Zstar t 0
        | 6 => veRodExtend Zstar t 1 | 7 => veRodExtend Zstar t 2) (Icc 0 veT) := by
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact (continuous_apply 0).comp_continuousOn hh
      · exact (continuous_apply 1).comp_continuousOn hh
      · exact (continuous_apply 2).comp_continuousOn hh
      · exact (continuous_apply 3).comp_continuousOn hh
      · exact (continuous_apply 4).comp_continuousOn hh
      · exact (continuous_apply 0).comp_continuousOn hz
      · exact (continuous_apply 1).comp_continuousOn hz
      · exact (continuous_apply 2).comp_continuousOn hz
    have hcomp := (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.comp_continuousOn hvec
    refine hcomp.congr fun t _ ↦ ?_
    apply compartments_ext
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [sh_mkCompartments, sh_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [eh_mkCompartments, eh_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [ih_mkCompartments, ih_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [qh_mkCompartments, qh_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [rh_mkCompartments, rh_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [sr_mkCompartments, sr_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [er_mkCompartments, er_apply]; simp
    · dsimp only [X, veCombineTrajectory, Function.comp_apply]
      rw [ir_mkCompartments, ir_apply]; simp
  have hm_eq : ∀ s ∈ Icc (0 : ℝ) veT,
      (∀ i : Fin 5, controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)
          (Fin.castAdd 3 i) = veHumDrift (veRodExtend Zstar s 2) (veHumExtend Hstar s) i) ∧
      (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s) 5 =
        veRodDrift (veRodExtend Zstar s) 0) ∧
      (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s) 6 =
        veRodDrift (veRodExtend Zstar s) 1) ∧
      (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s) 7 =
        veRodDrift (veRodExtend Zstar s) 2) := fun s _ ↦
    veCombine_matches_controlledDrift (veHumExtend Hstar s) (veRodExtend Zstar s)
  have hg_cont : ContinuousOn
      (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)) (Icc 0 veT) := by
    have hNh : ∀ t ∈ Icc 0 veT, totalHuman (X t) ≠ 0 := fun t ht ↦ by
      have hb := veHumBall_bounds (veHumBall_pt hH_ball ht)
        (veRodBall_bounds (veRodBall_pt hZ_ball ht)).2.2.1
      dsimp only [X, veCombineTrajectory]; rw [totalHuman_mkCompartments, veHumExtend_apply _ ht]
      linarith [hb.2.2.2.2.2.1.1]
    have hNr : ∀ t ∈ Icc 0 veT, totalRodent (X t) ≠ 0 := fun t ht ↦ by
      have hb := veRodBall_bounds (veRodBall_pt hZ_ball ht)
      dsimp only [X, veCombineTrajectory]; rw [totalRodent_mkCompartments, veRodExtend_apply _ ht]
      linarith [hb.2.2.2.1]
    exact continuousOn_controlledDrift_comp continuousOn_const hX_cont hNh hNr
  have hX_sol : IsControlledABVolterraSolution
      volterraExitCounterexampleRates (1 / 2) (1 / 2) veT 0 veX0 X := by
    rw [isControlledABVolterraSolution_iff]
    refine ⟨hX_cont, fun t ht ↦ ?_⟩
    have hc_ab : ∀ i : Fin 8,
        (veX0 + MeasureTheory.abIntegral (1 / 2) (1 / 2) 0
            (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)) t) i =
          veX0 i + controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X t) i +
            MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s) i) t :=
      fun i ↦ by
      have hclm := clm_comp_abIntegral_of_continuousOn (EuclideanSpace.proj i) (α := 1 / 2)
        (B := 1 / 2) (by norm_num) (hg_cont.mono (Icc_subset_Icc_right ht.2))
      have h1 : (veX0 + MeasureTheory.abIntegral (1 / 2) (1 / 2) 0
            (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)) t) i =
          veX0 i + (EuclideanSpace.proj i) (MeasureTheory.abIntegral (1 / 2) (1 / 2) 0
            (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)) t) := rfl
      rw [h1, ← hclm, MeasureTheory.abIntegral_def,
        show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num,
        show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
      change veX0 i + (controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X t) i +
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s) i) t) = _
      ring
    have hhum_case : ∀ j : Fin 5,
        (veX0 + MeasureTheory.abIntegral (1 / 2) (1 / 2) 0
            (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)) t)
          (Fin.castAdd 3 j) = X t (Fin.castAdd 3 j) := fun j ↦ by
      have hrl := MeasureTheory.riemannLiouvilleIntegral_congr (α := 1 / 2) (a := 0) (x := t)
        fun s hs ↦ (hm_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1 j
      have hjd := (hm_eq t ht).1 j
      have hXt : X t (Fin.castAdd 3 j) = Hstar ⟨t, ht⟩ j := by
        dsimp only [X, veCombineTrajectory]; rw [veHumExtend_apply _ ht]
        fin_cases j
        · change mkCompartments (Hstar ⟨t, ht⟩ 0) _ _ _ _ _ _ _ 0 = Hstar ⟨t, ht⟩ 0
          rw [← sh_apply, sh_mkCompartments]
        · change mkCompartments _ (Hstar ⟨t, ht⟩ 1) _ _ _ _ _ _ 1 = Hstar ⟨t, ht⟩ 1
          rw [← eh_apply, eh_mkCompartments]
        · change mkCompartments _ _ (Hstar ⟨t, ht⟩ 2) _ _ _ _ _ 2 = Hstar ⟨t, ht⟩ 2
          rw [← ih_apply, ih_mkCompartments]
        · change mkCompartments _ _ _ (Hstar ⟨t, ht⟩ 3) _ _ _ _ 3 = Hstar ⟨t, ht⟩ 3
          rw [← qh_apply, qh_mkCompartments]
        · change mkCompartments _ _ _ _ (Hstar ⟨t, ht⟩ 4) _ _ _ 4 = Hstar ⟨t, ht⟩ 4
          rw [← rh_apply, rh_mkCompartments]
      rw [hc_ab, hrl, hjd, veX0_castAdd_eq j, hXt, hH_eq ⟨t, ht⟩ j, veHumExtend_apply _ ht,
        veRodExtend_apply _ ht]
    have hrod_case : ∀ (k : Fin 3) (i : Fin 8),
        (∀ s ∈ Icc 0 veT, controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s) i =
          veRodDrift (veRodExtend Zstar s) k) →
        veX0 i = veRodX0 k → X t i = Zstar ⟨t, ht⟩ k →
        (veX0 + MeasureTheory.abIntegral (1 / 2) (1 / 2) 0
            (fun s ↦ controlledDrift volterraExitCounterexampleRates (1 / 2) 0 (X s)) t) i =
          X t i := fun k i hmatch hx0_i hX_i ↦ by
      have hrl := MeasureTheory.riemannLiouvilleIntegral_congr (α := 1 / 2) (a := 0) (x := t)
        fun s hs ↦ hmatch s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hZk := hZ_eq ⟨t, ht⟩ k
      rw [hc_ab, hrl, hmatch t ht, hx0_i, hX_i, hZk, veRodExtend_apply _ ht]
    ext i
    have h0 := hhum_case 0; have h1 := hhum_case 1; have h2 := hhum_case 2
    have h3 := hhum_case 3; have h4 := hhum_case 4
    have h5 := hrod_case 0 5 (fun s hs ↦ (hm_eq s hs).2.1)
      (by rw [← sr_apply]; dsimp only [veX0, veRodX0]; rw [sr_mkCompartments]; rfl)
      (by dsimp only [X, veCombineTrajectory]; rw [veRodExtend_apply _ ht, ← sr_apply,
        sr_mkCompartments])
    have h6 := hrod_case 1 6 (fun s hs ↦ (hm_eq s hs).2.2.1)
      (by rw [← er_apply]; dsimp only [veX0, veRodX0]; rw [er_mkCompartments]; rfl)
      (by dsimp only [X, veCombineTrajectory]; rw [veRodExtend_apply _ ht, ← er_apply,
        er_mkCompartments])
    have h7 := hrod_case 2 7 (fun s hs ↦ (hm_eq s hs).2.2.2)
      (by rw [← ir_apply]; dsimp only [veX0, veRodX0]; rw [ir_mkCompartments]; rfl)
      (by dsimp only [X, veCombineTrajectory]; rw [veRodExtend_apply _ ht, ← ir_apply,
        ir_mkCompartments])
    symm; revert i; exact fin8_forall' h0 h1 h2 h3 h4 h5 h6 h7
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) veT := ⟨le_rfl, veT_pos.le⟩
  have hrb := veRodBall_bounds (veRodBall_pt hZ_ball h0_mem)
  have hhb := veHumBall_bounds (veHumBall_pt hH_ball h0_mem) hrb.2.2.1
  have hsr_pos : 0 < sr (X 0) := by
    dsimp only [X, veCombineTrajectory]; rw [sr_mkCompartments, veRodExtend_apply _ h0_mem]
    linarith [(abs_le.mp hrb.1).1]
  have her_neg : er (X 0) < 0 := by
    dsimp only [X, veCombineTrajectory]; rw [er_mkCompartments, veRodExtend_apply _ h0_mem]
    linarith [(abs_le.mp hrb.2.1).2]
  have hir_neg : ir (X 0) < 0 := by
    dsimp only [X, veCombineTrajectory]; rw [ir_mkCompartments, veRodExtend_apply _ h0_mem]
    linarith [(abs_le.mp hrb.2.2.1).2]
  have hNh_pos : 0 < totalHuman (X 0) := by
    dsimp only [X, veCombineTrajectory]; rw [totalHuman_mkCompartments, veHumExtend_apply _ h0_mem]
    linarith [hhb.2.2.2.2.2.1.1]
  have hNr_pos : 0 < totalRodent (X 0) := by
    dsimp only [X, veCombineTrajectory]; rw [totalRodent_mkCompartments, veRodExtend_apply _ h0_mem]
    linarith [hrb.2.2.2.1]
  have hnot_nn : X 0 ∉ nonnegRegion := fun hnn ↦ by
    have hr := (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp hnn).2).2.1
    linarith
  rw [hT_eq]
  exact ⟨volterraExitCounterexampleRates_isPositive, by norm_num, by norm_num, by norm_num,
    veT_pos, veX0, X, veX0_mem_positiveInteriorRegion, hX_sol, hnot_nn, her_neg, hir_neg,
    hsr_pos, hNh_pos, hNr_pos⟩

end Papers.arxiv_2602_13208
