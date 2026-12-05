module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poushali Sengupta, Mayank Raikwar, Sabita
   Maharjan, Frank Eliassen, Yan Zhang, "Adaptive Quantum-Safe Cryptography for 6G Vehicular
   Networks via Context-Aware Optimization", arXiv:2602.01342, https://arxiv.org/abs/2602.01342,
   DOI: https://doi.org/10.14722/futureg.2026.240099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_01342.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Latency Boundedness Under Vehicular Mobility and Channel Drift

Formalization of Theorem 3 (**Latency Boundedness**,
`main.tex:936-950`, Appendix proof `main.tex:1465-1486`) of `arXiv:2602.01342`.

## Main results

* `Papers.arxiv_2602_01342.abs_latency_sub_le_of_drift`: under Assumptions (A1) and (A2),
  `|T_lat(a, X_{t+1}) - T_lat(a, X_t)| ≤ C * δ` (`main.tex:1471-1472`).
* `Papers.arxiv_2602_01342.latency_bounded_current`: literal eq. (7) bound at `X_t`
  (`main.tex:944-947`).
* `Papers.arxiv_2602_01342.latency_bounded_next_step_drift` and
  `maxLatency_next_step_le`: one-step drifted latency bounds
  `T_lat(a_t, X_{t+1}) ≤ max_{a' ∈ A} T_lat(a', X_t) + C * δ` and
  `T_lat(a_{t+1}, X_{t+1}) ≤ max_{a' ∈ A} T_lat(a', X_t) + C * δ` from Appendix A
  (`main.tex:1473-1480`).
* `Papers.arxiv_2602_01342.latency_bounded_speed_snr`: speed-and-SNR variation bound
  `T_lat(a_t, X_{t+1}) ≤ max_{a ∈ A} T_lat(a, X_t) + C * (Δv + Δγ)` (`main.tex:938-949`).
* `Papers.arxiv_2602_01342.latency_excess_isBigO_drift` and
  `latency_excess_isBigO_speed_snr`: uniform `Asymptotics.IsBigO` formulations matching
  `+ O(δ)` (`main.tex:1480`) and `+ O(Δv + Δγ)` (`main.tex:947`).
* `Papers.arxiv_2602_01342.latency_bounded_multi_step`: `k`-step horizon drift bound.
* `Papers.arxiv_2602_01342.latency_boundedness_nonvacuity`: unconditional non-degenerate
  4-profile witness on `VehicularContext`.
-/

public section

namespace Papers.arxiv_2602_01342

open scoped NNReal

section GeneralDrift

variable {α E : Type*}

/-- Literal inequality of Theorem 3 (`main.tex:944-947`) at time `t`: for any candidate `aT ∈ A`
and any nonnegative drift parameters `C, Δv, Δγ ≥ 0`,
`T_lat(a_t, X_t) ≤ max_{a ∈ A} T_lat(a, X_t) + C * (Δv + Δγ)`. -/
theorem latency_bounded_current {M : CostModel α E} {A : Finset α} (hA : A.Nonempty)
    {aT : α} (haT : aT ∈ A) (xCur : E) {C Δv Δγ : ℝ}
    (hC : 0 ≤ C) (hΔv : 0 ≤ Δv) (hΔγ : 0 ≤ Δγ) :
    M.latency aT xCur ≤ maxLatency M A hA xCur + C * (Δv + Δγ) := by
  have hle : M.latency aT xCur ≤ maxLatency M A hA xCur := latency_le_maxLatency M hA haT xCur
  have hnonneg : 0 ≤ C * (Δv + Δγ) := mul_nonneg hC (add_nonneg hΔv hΔγ)
  linarith

variable [PseudoMetricSpace E]

/-- Under Assumption (A1) (`C`-Lipschitz latency in context) and Assumption (A2)
(`dist xNext xCur ≤ δ`), the one-step latency change is bounded by `C * δ`
(`main.tex:1471-1472`). -/
theorem abs_latency_sub_le_of_drift {M : CostModel α E} {a : α} {C : ℝ≥0}
    (hLip : LipschitzWith C (M.latency a)) {xCur xNext : E} {δ : ℝ}
    (hDrift : dist xNext xCur ≤ δ) :
    |M.latency a xNext - M.latency a xCur| ≤ (C : ℝ) * δ := by
  have h := hLip.dist_le_mul_of_le hDrift
  rwa [Real.dist_eq] at h

/-- Substantive one-step latency drift bound from the Appendix proof of Theorem 3
(`main.tex:1473-1480`): if `T_lat(a_t, ·)` is `C`-Lipschitz and `dist xNext xCur ≤ δ`, then
`T_lat(a_t, X_{t+1}) ≤ T_lat(a_t, X_t) + C * δ ≤ max_{a' ∈ A} T_lat(a', X_t) + C * δ`. -/
theorem latency_bounded_next_step_drift {M : CostModel α E} {A : Finset α} (hA : A.Nonempty)
    {aT : α} (haT : aT ∈ A) {C : ℝ≥0} (hLip : LipschitzWith C (M.latency aT))
    {xCur xNext : E} {δ : ℝ} (hDrift : dist xNext xCur ≤ δ) :
    M.latency aT xNext ≤ M.latency aT xCur + (C : ℝ) * δ ∧
      M.latency aT xNext ≤ maxLatency M A hA xCur + (C : ℝ) * δ := by
  have hstep : M.latency aT xNext ≤ M.latency aT xCur + (C : ℝ) * δ := by
    have habs := abs_latency_sub_le_of_drift hLip hDrift
    linarith [(abs_le.mp habs).2]
  have hmax : M.latency aT xCur ≤ maxLatency M A hA xCur :=
    latency_le_maxLatency M hA haT xCur
  exact ⟨hstep, by linarith⟩

/-- Uniform one-step bound on the maximal candidate latency across `A`: if every candidate
`a ∈ A` has `C`-Lipschitz latency and `dist xNext xCur ≤ δ`, then
`max_{a ∈ A} T_lat(a, X_{t+1}) ≤ max_{a ∈ A} T_lat(a, X_t) + C * δ`, and consequently every
candidate `aNext ∈ A` (including APMOEA's choice `a_{t+1}`) satisfies the same bound. -/
theorem maxLatency_next_step_le {M : CostModel α E} {A : Finset α} (hA : A.Nonempty)
    {C : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith C (M.latency a))
    {xCur xNext : E} {δ : ℝ} (hDrift : dist xNext xCur ≤ δ) :
    maxLatency M A hA xNext ≤ maxLatency M A hA xCur + (C : ℝ) * δ := by
  refine maxLatency_le M hA fun a ha => ?_
  exact (latency_bounded_next_step_drift hA ha (hLip a ha) hDrift).2

/-- Uniform `Asymptotics.IsBigO` formulation of Appendix eq. (11) (`main.tex:1476-1480`):
the excess latency `max (T_lat(a_t, X_{t+1}) - max_{a ∈ A} T_lat(a, X_t)) 0` is globally
`O(dist X_{t+1} X_t)`. -/
theorem latency_excess_isBigO_drift {M : CostModel α E} {A : Finset α} (hA : A.Nonempty)
    {aT : α} (haT : aT ∈ A) {C : ℝ≥0} (hLip : LipschitzWith C (M.latency aT)) :
    (fun p : E × E => max (M.latency aT p.2 - maxLatency M A hA p.1) 0) =O[⊤]
      (fun p : E × E => dist p.2 p.1) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_top.mpr fun p => ?_⟩
  have hbound := (latency_bounded_next_step_drift hA haT hLip (le_refl (dist p.2 p.1))).2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    abs_of_nonneg dist_nonneg]
  exact max_le (by linarith) (mul_nonneg C.coe_nonneg dist_nonneg)

/-- Multi-step latency drift bound over `k` decision intervals: if each consecutive step satisfies
`dist (x (j + 1)) (x j) ≤ δ`, then
`T_lat(a_t, x k) ≤ max_{a ∈ A} T_lat(a, x 0) + k * C * δ`. -/
theorem latency_bounded_multi_step {M : CostModel α E} {A : Finset α} (hA : A.Nonempty)
    {aT : α} (haT : aT ∈ A) {C : ℝ≥0} (hLip : LipschitzWith C (M.latency aT))
    {x : ℕ → E} {δ : ℝ} (hDrift : ∀ j, dist (x (j + 1)) (x j) ≤ δ) (k : ℕ) :
    M.latency aT (x k) ≤ maxLatency M A hA (x 0) + (k : ℝ) * (C : ℝ) * δ := by
  have hdist : dist (x k) (x 0) ≤ (k : ℝ) * δ := by
    induction k with
    | zero => simp
    | succ m ih =>
      have htri := dist_triangle (x (m + 1)) (x m) (x 0)
      have hstep := hDrift m
      push_cast
      linarith
  have h := (latency_bounded_next_step_drift hA haT hLip hdist).2
  linarith

end GeneralDrift

section SpeedSnrBound

variable {α : Type*}

/-- **Theorem 3 (Latency Boundedness under speed and SNR drift, `thm:latency-bounded`,
`main.tex:936-950`)**: suppose the network latency `T_net(a, ·)` on `VehicularContext` satisfies
a Lipschitz sensitivity bound `|T_net(a, xNext) - T_net(a, xCur)| ≤ L_v |vNext - vCur| +
L_γ |γNext - γCur|` in vehicle speed `v` and link SNR `γ`, and over one decision interval
`|vNext - vCur| ≤ Δv` and `|γNext - γCur| ≤ Δγ`. Then with `C = max L_v L_γ`, both the
one-step drifted latency `T_lat(a_t, X_{t+1})` (`main.tex:1473`) and the current-step latency
`T_lat(a_t, X_t)` (`main.tex:944-947`) are bounded by
`max_{a ∈ A} T_lat(a, X_t) + C * (Δv + Δγ)`. -/
theorem latency_bounded_speed_snr {M : CostModel α VehicularContext} {A : Finset α}
    (hA : A.Nonempty) {aT : α} (haT : aT ∈ A) {lSpeed lSnr : ℝ≥0}
    (hNetLip : ∀ x y : VehicularContext,
      |M.tNet aT y - M.tNet aT x| ≤
        (lSpeed : ℝ) * |y.speed - x.speed| + (lSnr : ℝ) * |y.snr - x.snr|)
    {xCur xNext : VehicularContext} {Δv Δγ : ℝ}
    (hSpeed : |xNext.speed - xCur.speed| ≤ Δv)
    (hSnr : |xNext.snr - xCur.snr| ≤ Δγ) :
    M.latency aT xNext ≤
        maxLatency M A hA xCur + (max lSpeed lSnr : ℝ≥0) * (Δv + Δγ) ∧
      M.latency aT xCur ≤
        maxLatency M A hA xCur + (max lSpeed lSnr : ℝ≥0) * (Δv + Δγ) := by
  have hΔv : 0 ≤ Δv := (abs_nonneg _).trans hSpeed
  have hΔγ : 0 ≤ Δγ := (abs_nonneg _).trans hSnr
  have hSub : M.latency aT xNext - M.latency aT xCur = M.tNet aT xNext - M.tNet aT xCur := by
    simp only [CostModel.latency_eq]
    ring
  have hSens := hNetLip xCur xNext
  have hC1 : (lSpeed : ℝ) ≤ (max lSpeed lSnr : ℝ≥0) := by exact_mod_cast le_max_left lSpeed lSnr
  have hC2 : (lSnr : ℝ) ≤ (max lSpeed lSnr : ℝ≥0) := by exact_mod_cast le_max_right lSpeed lSnr
  have hDiff : M.latency aT xNext - M.latency aT xCur ≤
      ((max lSpeed lSnr : ℝ≥0) : ℝ) * (Δv + Δγ) := by
    calc
      M.latency aT xNext - M.latency aT xCur
        ≤ |M.latency aT xNext - M.latency aT xCur| := le_abs_self _
      _ = |M.tNet aT xNext - M.tNet aT xCur| := by rw [hSub]
      _ ≤ (lSpeed : ℝ) * |xNext.speed - xCur.speed| + (lSnr : ℝ) * |xNext.snr - xCur.snr| := hSens
      _ ≤ (lSpeed : ℝ) * Δv + (lSnr : ℝ) * Δγ := by
        have h1 := mul_le_mul_of_nonneg_left hSpeed lSpeed.coe_nonneg
        have h2 := mul_le_mul_of_nonneg_left hSnr lSnr.coe_nonneg
        linarith
      _ ≤ ((max lSpeed lSnr : ℝ≥0) : ℝ) * Δv + ((max lSpeed lSnr : ℝ≥0) : ℝ) * Δγ := by
        have h1 := mul_le_mul_of_nonneg_right hC1 hΔv
        have h2 := mul_le_mul_of_nonneg_right hC2 hΔγ
        linarith
      _ = ((max lSpeed lSnr : ℝ≥0) : ℝ) * (Δv + Δγ) := by ring
  have hMax : M.latency aT xCur ≤ maxLatency M A hA xCur :=
    latency_le_maxLatency M hA haT xCur
  refine ⟨by linarith, ?_⟩
  exact latency_bounded_current hA haT xCur (max lSpeed lSnr).coe_nonneg hΔv hΔγ

/-- Uniform `Asymptotics.IsBigO` formulation of Theorem 3 (`main.tex:947`):
under speed-and-SNR Lipschitz sensitivity of `T_net(a_t, ·)`, the one-step latency excess above
`max_{a ∈ A} T_lat(a, X_t)` is globally `O(|v_{t+1} - v_t| + |γ_{t+1} - γ_t|)`. -/
theorem latency_excess_isBigO_speed_snr {M : CostModel α VehicularContext} {A : Finset α}
    (hA : A.Nonempty) {aT : α} (haT : aT ∈ A) {lSpeed lSnr : ℝ≥0}
    (hNetLip : ∀ x y : VehicularContext,
      |M.tNet aT y - M.tNet aT x| ≤
        (lSpeed : ℝ) * |y.speed - x.speed| + (lSnr : ℝ) * |y.snr - x.snr|) :
    (fun p : VehicularContext × VehicularContext =>
      max (M.latency aT p.2 - maxLatency M A hA p.1) 0) =O[⊤]
      (fun p : VehicularContext × VehicularContext =>
        |p.2.speed - p.1.speed| + |p.2.snr - p.1.snr|) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((max lSpeed lSnr : ℝ≥0) : ℝ), Filter.eventually_top.mpr fun p => ?_⟩
  have hbound := (latency_bounded_speed_snr hA haT hNetLip
    (le_refl |p.2.speed - p.1.speed|) (le_refl |p.2.snr - p.1.snr|)).1
  have hsum : 0 ≤ |p.2.speed - p.1.speed| + |p.2.snr - p.1.snr| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hsum]
  exact max_le (by linarith) (mul_nonneg (max lSpeed lSnr).coe_nonneg hsum)

end SpeedSnrBound

section Nonvacuity

/-- Concrete 4-profile vehicular latency model on `VehicularContext` with nontrivial speed and SNR
sensitivity. -/
private noncomputable def vehLatencyModel : CostModel (Fin 4) VehicularContext where
  tEnc a := match a with
    | 0 => 1 / 4
    | 1 => 2 / 5
    | 2 => 1 / 20
    | 3 => 9 / 10
  tDec a := match a with
    | 0 => 7 / 20
    | 1 => 9 / 20
    | 2 => 3 / 50
    | 3 => 11 / 10
  tNet a x :=
    (match a with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5) +
      (1 / 10) * x.speed - (1 / 5) * x.snr
  cComp _ x := 1 + x.cpuLoad
  sComm a := match a with | 0 => 2 | 1 => 4 | 2 => 240 | 3 => 17
  sigmaSec _ := 128

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 3
(`latency_bounded_speed_snr`) on 4 PQC profiles over `VehicularContext` with genuine speed drift
`Δv = 5` and SNR drop `Δγ = 2`. -/
theorem latency_boundedness_nonvacuity :
    ∃ (M : CostModel (Fin 4) VehicularContext) (A : Finset (Fin 4)) (hA : A.Nonempty)
      (aT : Fin 4) (lSpeed lSnr : ℝ≥0) (xCur xNext : VehicularContext) (Δv Δγ : ℝ),
      A.card = 4 ∧
      aT ∈ A ∧
      xNext ≠ xCur ∧
      0 < Δv ∧
      0 < Δγ ∧
      (∀ x y : VehicularContext,
        |M.tNet aT y - M.tNet aT x| ≤
          (lSpeed : ℝ) * |y.speed - x.speed| + (lSnr : ℝ) * |y.snr - x.snr|) ∧
      |xNext.speed - xCur.speed| ≤ Δv ∧
      |xNext.snr - xCur.snr| ≤ Δγ ∧
      M.latency aT xNext ≤
        maxLatency M A hA xCur + (max lSpeed lSnr : ℝ≥0) * (Δv + Δγ) := by
  let A : Finset (Fin 4) := Finset.univ
  have hA : A.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let xCur : VehicularContext := ⟨20, 1 / 100, 15, 1 / 2, 10, 1, 1 / 4⟩
  let xNext : VehicularContext := ⟨18, 1 / 50, 20, 1, 9, 1, 3 / 10⟩
  have hNetLip : ∀ x y : VehicularContext,
      |vehLatencyModel.tNet 0 y - vehLatencyModel.tNet 0 x| ≤
        ((1 / 10 : ℝ≥0) : ℝ) * |y.speed - x.speed| + ((1 / 5 : ℝ≥0) : ℝ) * |y.snr - x.snr| := by
    intro x y
    have hsub :
        vehLatencyModel.tNet 0 y - vehLatencyModel.tNet 0 x =
          (1 / 10) * (y.speed - x.speed) + (-(1 / 5)) * (y.snr - x.snr) := by
      simp only [vehLatencyModel]
      ring
    rw [hsub]
    calc
      |(1 / 10) * (y.speed - x.speed) + (-(1 / 5)) * (y.snr - x.snr)|
        ≤ |(1 / 10) * (y.speed - x.speed)| + |(-(1 / 5)) * (y.snr - x.snr)| := abs_add_le _ _
      _ = |(1 / 10 : ℝ)| * |y.speed - x.speed| + |(-(1 / 5 : ℝ))| * |y.snr - x.snr| := by
        rw [abs_mul, abs_mul]
      _ = ((1 / 10 : ℝ≥0) : ℝ) * |y.speed - x.speed| +
            ((1 / 5 : ℝ≥0) : ℝ) * |y.snr - x.snr| := by
        norm_num
  have hSpeed : |xNext.speed - xCur.speed| ≤ 5 := by
    simp only [xNext, xCur]; norm_num
  have hSnr : |xNext.snr - xCur.snr| ≤ 2 := by
    simp only [xNext, xCur]; norm_num
  have hNe : xNext ≠ xCur := by
    intro heq
    have hs : xNext.speed = xCur.speed := congrArg VehicularContext.speed heq
    simp only [xNext, xCur] at hs
    norm_num at hs
  refine ⟨vehLatencyModel, A, hA, 0, 1 / 10, 1 / 5, xCur, xNext, 5, 2,
    by simp [A], Finset.mem_univ 0, hNe, by norm_num, by norm_num, hNetLip, hSpeed, hSnr, ?_⟩
  exact (latency_bounded_speed_snr hA (Finset.mem_univ 0) hNetLip hSpeed hSnr).1

end Nonvacuity

end Papers.arxiv_2602_01342
