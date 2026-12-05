module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35613.ClosedLoopStabilization

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness Counterexample for Filippov Closed-Loop Stabilization When $\gamma_6 < \gamma_3$

This module formalizes the sharpness counterexample for the gain condition $\gamma_3 \le \gamma_6$
under Filippov regularization of the UFT-SMC closed-loop Chua circuit from
`paper.tex` (arXiv:2610.35613v1, Section 3.2) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_35613.exists_closed_loop_chua_counterexample_of_gamma6_lt_gamma3`: on
  `nominalChuaCircuit`, when $\gamma_6 < \gamma_3$, there exist valid controller parameters,
  positive plant/disturbance/saturation bounds, a bounded disturbance, and a globally defined
  locally absolutely continuous closed-loop Filippov trajectory that stalls on $x = 0$ and pulses
  repeatedly away at $n + 1/2$ ($n \in \mathbb{N}$) while keeping $s_0(t) > 0$ for all $t \ge 0$.

## Source correspondence

- Section 3.2 (second theorem, `paper.tex` lines 587–654, under Filippov regularization
  `uftSmcFilippovControl`): `exists_closed_loop_chua_counterexample_of_gamma6_lt_gamma3`.

## Formalization Notes

- **Section 3.2, second theorem (`paper.tex` lines 587–654, arXiv:2610.35613v1)**: Under Filippov
  regularization (`uftSmcFilippovControl` with $\mathrm{Sgn}(0) = [-1, 1]$), at $x_i(t) = 0$ with
  $s_i(t) \ne 0$, a stalling trajectory has $\dot{x}_i(t) = 0$ almost everywhere while the surface
  gain $\gamma_3 \nu_x$ can oppose $\gamma_6 \mathrm{sgn}(s_i)$. When $\gamma_6 < \gamma_3$, an
  admissible closed-loop Filippov trajectory on `nominalChuaCircuit` can stall at $x(t) = 0$ and
  escape repeatedly at $t = n + 1/2$ with $s_0(t) > 0$ for all $t \ge 0$
  (`exists_closed_loop_chua_counterexample_of_gamma6_lt_gamma3`). Requiring $\gamma_3 \le \gamma_6$
  rules out zero velocity at $x_i = 0$ off $\{s = 0\}$ (`closed_loop_chua_finite_time_zero`),
  whereas the single-valued ODE (`ODE.scalarSgn 0 = 0`) stabilizes unconditionally
  (`closed_loop_chua_finite_time_zero_of_ode`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2610_35613

/-! ## Sharpness Counterexample When $\gamma_6 < \gamma_3$ -/

private noncomputable def cexWidth (d0 : ℝ) (n : ℕ) : ℝ := d0 * (1 / 2 : ℝ) ^ n
private noncomputable def cexPulseN (d0 : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  -max 0 (5 * (cexWidth d0 n - |t - ((n : ℝ) + 1 / 2)|))
private noncomputable def cexPulse (d0 : ℝ) (t : ℝ) : ℝ := if t < 0 then 0 else cexPulseN d0 ⌊t⌋₊ t
private theorem cexWidth_pos {d0 : ℝ} (hd0 : 0 < d0) (n : ℕ) : 0 < cexWidth d0 n :=
  mul_pos hd0 (by positivity)
private theorem cexWidth_le {d0 : ℝ} (hd0 : 0 ≤ d0) (n : ℕ) : cexWidth d0 n ≤ d0 :=
  mul_le_of_le_one_right hd0 (pow_le_one₀ (by norm_num) (by norm_num))
private theorem cexPulse_bds {d0 : ℝ} (hd0 : 0 < d0) (t : ℝ) :
    -5 * d0 ≤ cexPulse d0 t ∧ cexPulse d0 t ≤ 0 := by
  dsimp [cexPulse]; split_ifs
  · exact ⟨by linarith, le_rfl⟩
  · dsimp [cexPulseN]; refine ⟨?_, neg_nonpos.mpr (le_max_left 0 _)⟩
    have hge : -5 * cexWidth d0 ⌊t⌋₊ ≤
        -max 0 (5 * (cexWidth d0 ⌊t⌋₊ - |t - ((⌊t⌋₊ : ℝ) + 1 / 2)|)) := by
      rw [neg_mul, neg_le_neg_iff]; exact max_le (by linarith [cexWidth_pos hd0 ⌊t⌋₊])
        (by linarith [abs_nonneg (t - ((⌊t⌋₊ : ℝ) + 1 / 2))])
    linarith [cexWidth_le hd0.le ⌊t⌋₊]
private theorem cexPulse_supp {d0 : ℝ} (hd0 : 0 < d0) (hd8 : d0 < 1 / 8) {t : ℝ}
    (hne : cexPulse d0 t ≠ 0) : 0 ≤ t ∧ |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| < cexWidth d0 ⌊t⌋₊ ∧
      (⌊t⌋₊ : ℝ) + 3 / 8 < t ∧ t < (⌊t⌋₊ : ℝ) + 5 / 8 := by
  dsimp [cexPulse] at hne; split_ifs at hne with ht0
  · exact (hne rfl).elim
  · have hlt : |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| < cexWidth d0 ⌊t⌋₊ := not_le.mp fun hge ↦
      hne (by dsimp [cexPulseN]; rw [max_eq_left (by linarith), neg_zero])
    have ha := abs_lt.mp hlt; have hw := (cexWidth_le hd0.le ⌊t⌋₊).trans_lt hd8
    exact ⟨not_lt.mp ht0, hlt, by linarith, by linarith⟩
private theorem lipschitzWith_cexPulseN (d0 : ℝ) (n : ℕ) : LipschitzWith 5 (cexPulseN d0 n) := by
  have hmax : ∀ u v : ℝ, max 0 u - max 0 v ≤ |u - v| := fun u v ↦ sub_le_iff_le_add.mpr
    (max_le (by linarith [le_max_left 0 v, abs_nonneg (u - v)])
      (by linarith [le_max_right 0 v, le_abs_self (u - v)]))
  rw [lipschitzWith_iff_dist_le_mul]; intro s t
  simp only [cexPulseN, Real.dist_eq, NNReal.coe_ofNat, neg_sub_neg]
  set c := (n : ℝ) + 1 / 2; set a := 5 * (cexWidth d0 n - |t - c|)
  set b := 5 * (cexWidth d0 n - |s - c|)
  refine (abs_sub_le_iff.mpr ⟨hmax a b, by simpa [abs_sub_comm] using hmax b a⟩).trans ?_
  rw [show a - b = 5 * (|s - c| - |t - c|) by dsimp [a, b]; ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  linarith [show |(|s - c| - |t - c|)| ≤ |s - t| by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (s - c) (t - c)]
private theorem lipschitzWith_cexPulse {d0 : ℝ} (hd0 : 0 < d0) (hd8 : d0 < 1 / 8) :
    LipschitzWith 5 (cexPulse d0) := by
  have hord : ∀ s t : ℝ, s ≤ t → |cexPulse d0 s - cexPulse d0 t| ≤ 5 * (t - s) := fun s t hst ↦ by
    by_cases hzz : cexPulse d0 s = 0 ∧ cexPulse d0 t = 0
    · rw [hzz.1, hzz.2]; simp; linarith
    · by_cases hsame : 0 ≤ s ∧ ⌊s⌋₊ = ⌊t⌋₊
      · have hl := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_cexPulseN d0 ⌊s⌋₊)) s t
        simp only [Real.dist_eq, NNReal.coe_ofNat, abs_of_nonpos (by linarith : s - t ≤ 0)] at hl
        dsimp [cexPulse]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hsame.1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (hsame.1.trans hst) h).elim, ← hsame.2]; linarith
      · have hgap : 3 / 8 ≤ t - s := by
          rcases lt_or_ge s 0 with hs0 | hs0
          · have hpt : cexPulse d0 t ≠ 0 := fun ht0 ↦
              hzz ⟨by_contra fun hs ↦ by linarith [(cexPulse_supp hd0 hd8 hs).1], ht0⟩
            linarith [(cexPulse_supp hd0 hd8 hpt).2.2.1, Nat.cast_nonneg (α := ℝ) ⌊t⌋₊]
          · have hfl : ⌊s⌋₊ < ⌊t⌋₊ := (Nat.floor_mono hst).lt_of_ne fun he ↦ hsame ⟨hs0, he⟩
            have h1 : (⌊s⌋₊ : ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hfl
            have h2 := Nat.floor_le (hs0.trans hst); have h3 := Nat.lt_floor_add_one s
            by_cases hps : cexPulse d0 s = 0
            · linarith [(cexPulse_supp hd0 hd8 (fun ht0 ↦ hzz ⟨hps, ht0⟩)).2.2.1]
            · linarith [(cexPulse_supp hd0 hd8 hps).2.2.2]
        have hdiff : |cexPulse d0 s - cexPulse d0 t| ≤ 5 * d0 := abs_sub_le_iff.mpr
          ⟨by linarith [(cexPulse_bds hd0 s).2, (cexPulse_bds hd0 t).1],
           by linarith [(cexPulse_bds hd0 t).2, (cexPulse_bds hd0 s).1]⟩
        linarith
  rw [lipschitzWith_iff_dist_le_mul]; intro s t; simp only [Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (by linarith : s - t ≤ 0), neg_sub]; exact hord s t h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ s - t)]; exact hord t s h
private theorem cexPulse_eq_zero_of_le {d0 : ℝ} (hd0 : 0 < d0) (hd8 : d0 < 1 / 8) {t : ℝ}
    (ht : t ≤ 3 / 8) : cexPulse d0 t = 0 :=
  by_contra fun hne ↦ by linarith [(cexPulse_supp hd0 hd8 hne).2.2.1, Nat.cast_nonneg (α := ℝ) ⌊t⌋₊]
private theorem cexPulse_off_unit {d0 : ℝ} (hd0 : 0 < d0) (hd8 : d0 < 1 / 8) (n : ℕ) {τ : ℝ}
    (h1 : (n : ℝ) ≤ τ) (h2 : τ ≤ (n : ℝ) + 1)
    (h3 : cexWidth d0 n ≤ |τ - ((n : ℝ) + 1 / 2)|) : cexPulse d0 τ = 0 :=
  by_contra fun hne ↦ by
    obtain ⟨_, hlt, hs1, hs2⟩ := cexPulse_supp hd0 hd8 hne
    have h1' : ⌊τ⌋₊ ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith))
    have h2' : n ≤ ⌊τ⌋₊ := Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith))
    obtain rfl : ⌊τ⌋₊ = n := le_antisymm h1' h2'; linarith
private theorem cexPulse_center {d0 : ℝ} (hd0 : 0 < d0) (n : ℕ) :
    cexPulse d0 ((n : ℝ) + 1 / 2) = -5 * cexWidth d0 n := by
  have ht0 : 0 ≤ (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfl : ⌊(n : ℝ) + 1 / 2⌋₊ = n := (Nat.floor_eq_iff ht0).mpr ⟨by linarith, by linarith⟩
  dsimp [cexPulse, cexPulseN]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht0 h).elim, hfl,
    sub_self, abs_zero, sub_zero, max_eq_right (by linarith [cexWidth_pos hd0 n])]; ring
private theorem hasDerivAt_cexPulse_of_lt {d0 : ℝ} (hd0 : 0 < d0) (hd8 : d0 < 1 / 8) {t : ℝ}
    (hin : |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| < cexWidth d0 ⌊t⌋₊) (hne : t ≠ (⌊t⌋₊ : ℝ) + 1 / 2) :
    HasDerivAt (cexPulse d0) (if t < (⌊t⌋₊ : ℝ) + 1 / 2 then -5 else 5) t := by
  set n := ⌊t⌋₊; set c := (n : ℝ) + 1 / 2; set w := cexWidth d0 n
  have hw8 := (cexWidth_le hd0.le n).trans_lt hd8; have hw0 := cexWidth_pos hd0 n
  have hnhd : ∀ τ, c - w < τ → τ < c + w → 0 < τ ∧ ⌊τ⌋₊ = n := fun τ h1 h2 ↦ by
    have h0 : 0 < τ := by dsimp [c] at h1; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨h0, (Nat.floor_eq_iff h0.le).mpr ⟨by dsimp [c] at h1; linarith,
      by dsimp [c] at h2; linarith⟩⟩
  rcases lt_or_gt_of_ne hne with hleft | hright
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hleft).elim]
    refine ((((hasDerivAt_id t).const_mul (-5)).add (hasDerivAt_const t (5 * (c - w)))).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith [(abs_lt.mp hin).1] : c - w < t) hleft]
      with τ ⟨h1, h2⟩
    obtain ⟨hτ0, hτfl⟩ := hnhd τ h1 (by linarith)
    dsimp [cexPulse, cexPulseN]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hτ0.le h).elim, hτfl,
      ← show c = (n : ℝ) + 1 / 2 from rfl, ← show w = cexWidth d0 n from rfl,
      abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hright h).elim]
    refine ((((hasDerivAt_id t).const_mul 5).sub (hasDerivAt_const t (5 * (c + w)))).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hright (by linarith [(abs_lt.mp hin).2] : t < c + w)]
      with τ ⟨h1, h2⟩
    obtain ⟨hτ0, hτfl⟩ := hnhd τ (by linarith) h2
    dsimp [cexPulse, cexPulseN]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hτ0.le h).elim, hτfl,
      ← show c = (n : ℝ) + 1 / 2 from rfl, ← show w = cexWidth d0 n from rfl,
      abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
private theorem eventuallyEq_cexPulse_zero {d0 : ℝ} (hd0 : 0 < d0) (hd8 : d0 < 1 / 8) {t : ℝ}
    (ht0 : 0 ≤ t) (hout : cexWidth d0 ⌊t⌋₊ < |t - ((⌊t⌋₊ : ℝ) + 1 / 2)|) :
    cexPulse d0 t = 0 ∧ (cexPulse d0 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ)) := by
  let ε : ℝ := min (|t - ((⌊t⌋₊ : ℝ) + 1 / 2)| - cexWidth d0 ⌊t⌋₊) (1 / 4)
  have hε : 0 < ε ∧ ε ≤ |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| - cexWidth d0 ⌊t⌋₊ ∧ ε ≤ 1 / 4 :=
    ⟨lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hz : ∀ τ ∈ Ioo (t - ε) (t + ε), cexPulse d0 τ = 0 := fun τ ⟨hτ1, hτ2⟩ ↦
    by_contra fun hne ↦ by
      obtain ⟨_, hτ_abs, hs1, hs2⟩ := cexPulse_supp hd0 hd8 hne
      rcases lt_trichotomy ⌊τ⌋₊ ⌊t⌋₊ with hlt | heq | hgt
      · have hle : (⌊τ⌋₊ : ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [Nat.floor_le ht0]
      · rw [heq] at hτ_abs; linarith [abs_sub_le t τ ((⌊t⌋₊ : ℝ) + 1 / 2),
          abs_lt.mpr ⟨(by linarith : -ε < t - τ), (by linarith : t - τ < ε)⟩]
      · have hle : (⌊t⌋₊ : ℝ) + 1 ≤ ⌊τ⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [Nat.lt_floor_add_one t]
  exact ⟨hz t ⟨by linarith, by linarith⟩,
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)) hz⟩

private def CexGoal (c : ChuaCircuit) : Prop :=
  ∃ (P : UftSmcParams) (xiBdd kBdd sigma lam uL uR : Fin 3 → ℝ)
    (eta : Fin 3 → ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
    P.gamma6 < P.gamma3 ∧ (∀ i, 0 < xiBdd i) ∧ (∀ i, 0 < kBdd i) ∧ (∀ i, 0 < sigma i) ∧
    (∀ i, 0 < lam i) ∧ (∀ i, uL i < 0) ∧ (∀ i, 0 < uR i) ∧
    (∀ T > 0, ODE.IsAbsolutelyContinuousOn x 0 T) ∧
    (∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T) ∧
    (∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| ≤ xiBdd i) ∧
    (∀ i, ∀ t ≥ 0, |eta i t| ≤ kBdd i) ∧
    (∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| + |eta i t| ≤ sigma i) ∧
    (∀ i, ∀ t ≥ 0, ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
      |satMismatch (uL i) (uR i) u| ≤ lam i) ∧
    (∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv (fun τ ↦ x τ i) t ∈
      {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        v = c.chuaDrift (x t) i + eta i t + satSignal (uL i) (uR i) u}) ∧
    (∀ t ≥ 0, 0 < P.slidingSurface x 0 t) ∧
    ¬ {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧
    (∀ n : ℕ, x ((n : ℝ) + 1 / 2) ≠ 0) ∧ ¬ (∃ T ≥ 0, ∀ t ≥ T, x t = 0)

private noncomputable def cexParams (G3 : ℝ) (hG3 : 0 < G3) : UftSmcParams :=
  { mu := fun _ ↦ 2, one_lt_mu := fun _ ↦ by norm_num, omega := 1 / 2, omega_pos := by norm_num
    omega_lt_one := by norm_num, p := 3 / 2, one_lt_p := by norm_num, p_lt_two := by norm_num
    gamma1 := 1, gamma1_pos := by norm_num, gamma2 := 1, gamma2_pos := by norm_num
    gamma3 := G3, gamma3_pos := hG3, beta := 1 / 2, beta_pos := by norm_num
    beta_lt_one := by norm_num, q := 3 / 2, one_lt_q := by norm_num, q_lt_two := by norm_num
    gamma4 := 1, gamma4_pos := by norm_num, gamma5 := 1, gamma5_pos := by norm_num
    gamma6 := 1, gamma6_pos := by norm_num }

private noncomputable def cexX0 (A slope d0 t : ℝ) : ℝ := max 0 (A - slope * t) + cexPulse d0 t
private noncomputable def cexX (A slope d0 t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then cexX0 A slope d0 t else 0

private theorem cex_surface_and_bounds {sig0 : ℝ} (hsig0 : 100 < sig0) :
    let G3 : ℝ := sig0 + 50
    let P := cexParams G3 (by linarith)
    let slope : ℝ := (sig0 + 1) + (G3 + 20) / 3
    let tHit : ℝ := 1 / (4 * (G3 + 3))
    let A : ℝ := slope * tHit
    let d0 : ℝ := 1 / (32 * (G3 + 3))
    let x := cexX A slope d0
    let sigma : Fin 3 → ℝ := fun _ ↦ sig0
    let lam : Fin 3 → ℝ := fun _ ↦ 1
    (∀ t ≤ 3 / 8, cexX0 A slope d0 t = max 0 (A - slope * t)) ∧
    (∀ t ≥ tHit, cexX0 A slope d0 t = cexPulse d0 t) ∧
    (∀ t ≥ 0, ∀ j : Fin 3, |x t j| ≤ 1) ∧
    (∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T) ∧
    (∀ t ≥ 0, 0 < P.slidingSurface x 0 t ∧ P.slidingSurface x 0 t ≤ 4) ∧
    (∀ s, 0 < s → s ≤ 4 → 1 ≤ P.reachingRateMag s ∧ P.reachingRateMag s ≤ 37) ∧
    (∀ i, ∀ t ≥ 0, ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
      |u| ≤ 3 * G3) := by
  intro G3 P slope tHit A d0 x sigma lam
  have hG3_gt : 150 < G3 := by dsimp [G3]; linarith
  have hslope_pos : 0 < slope := by dsimp [slope]; linarith
  have htHit_pos : 0 < tHit := div_pos zero_lt_one (by linarith)
  have htHit_lt : tHit < 1 / 4 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have htHit_prod : (G3 + 3) * tHit = 1 / 4 := by
    dsimp [tHit]; field_simp [show G3 + 3 ≠ 0 by linarith]
  have hA_pos : 0 < A := mul_pos hslope_pos htHit_pos
  have hA_le : A ≤ 1 / 2 := by
    nlinarith [show slope ≤ 2 * (G3 + 3) by dsimp [slope, G3]; linarith, htHit_prod, htHit_pos]
  have hd0_pos : 0 < d0 := div_pos zero_lt_one (by linarith)
  have hd0_lt : d0 < 1 / 4800 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hd0_lt8 : d0 < 1 / 8 := hd0_lt.trans (by norm_num)
  have hpulse_lip := lipschitzWith_cexPulse hd0_pos hd0_lt8
  have hx0f_cont : Continuous (cexX0 A slope d0) :=
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).add
      hpulse_lip.continuous
  have hx0f_eq_ramp : ∀ t ≤ 3 / 8, cexX0 A slope d0 t = max 0 (A - slope * t) := fun t ht ↦ by
    dsimp [cexX0]; rw [cexPulse_eq_zero_of_le hd0_pos hd0_lt8 ht, add_zero]
  have hx0f_eq_pulse : ∀ t ≥ tHit, cexX0 A slope d0 t = cexPulse d0 t := fun t ht ↦ by
    dsimp [cexX0]; rw [max_eq_left (by dsimp [A]; nlinarith [hslope_pos]), zero_add]
  have hx_abs_le : ∀ t ≥ 0, ∀ j : Fin 3, |x t j| ≤ 1 := fun t ht j ↦ by
    change |if j = 0 then cexX0 A slope d0 t else 0| ≤ 1; split_ifs
    · rcases le_total t tHit with hle | hge
      · rw [hx0f_eq_ramp t (by linarith), abs_of_nonneg (le_max_left 0 _)]
        linarith [show max 0 (A - slope * t) ≤ 1 / 2 from
          max_le (by norm_num) (by nlinarith [hA_le, hslope_pos])]
      · rw [hx0f_eq_pulse t hge, abs_of_nonpos (cexPulse_bds hd0_pos t).2]
        linarith [(cexPulse_bds hd0_pos t).1]
    · norm_num
  have hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T := fun i T hT ↦ by
    by_cases hi : i = 0
    · subst hi; change ODE.IsAbsolutelyContinuousOn (cexX0 A slope d0) 0 T
      have hlip0 : LipschitzWith 1 (fun y : ℝ ↦ max 0 y) := by
        simpa using (LipschitzWith.const (0 : ℝ)).max LipschitzWith.id
      exact ODE.isAbsolutelyContinuousOn_add
        (ODE.isAbsolutelyContinuousOn_comp_lipschitz hT.le hlip0.lipschitzOnWith (mapsTo_univ _ _)
          ⟨fun _ ↦ -slope, intervalIntegrable_const, fun t _ ↦ by simp; ring⟩)
        (ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hT.le
          hpulse_lip.lipschitzOnWith.absolutelyContinuousOnInterval)
    · exact ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp [x, cexX, hi]⟩
  have hint_int : ∀ a b,
      IntervalIntegrable (fun τ ↦ P.slidingIntegrand (cexX0 A slope d0 τ)) volume a b :=
    fun a b ↦ P.intervalIntegrable_slidingIntegrand_comp hx0f_cont.continuousOn
  have hpulse_int : ∀ a b,
      IntervalIntegrable (fun τ ↦ P.slidingIntegrand (cexPulse d0 τ)) volume a b :=
    fun a b ↦ P.intervalIntegrable_slidingIntegrand_comp hpulse_lip.continuous.continuousOn
  have hint_abs : ∀ y : ℝ, |y| ≤ 1 → |P.slidingIntegrand y| ≤ G3 + 3 := fun _ hy ↦
    (P.abs_slidingIntegrand_le_of_abs_le hy).trans (by norm_num [P, cexParams]; linarith)
  have hpulse_unit : ∀ n : ℕ, -(1 / 16) * (1 / 2 : ℝ) ^ n ≤
      ∫ τ in (n : ℝ)..((n : ℝ) + 1), P.slidingIntegrand (cexPulse d0 τ) := fun n ↦ by
    let a1 := (n : ℝ) + 1 / 2 - cexWidth d0 n; let a2 := (n : ℝ) + 1 / 2 + cexWidth d0 n
    have hw8 := (cexWidth_le hd0_pos.le n).trans_lt hd0_lt8; have hw0 := cexWidth_pos hd0_pos n
    have ha1 : (n : ℝ) ≤ a1 := by dsimp [a1]; linarith
    have ha12 : a1 ≤ a2 := by dsimp [a1, a2]; linarith
    have ha2 : a2 ≤ (n : ℝ) + 1 := by dsimp [a2]; linarith
    have hzero_on : ∀ u v, (n : ℝ) ≤ u → u ≤ v → v ≤ (n : ℝ) + 1 →
        (∀ τ ∈ Icc u v, cexWidth d0 n ≤ |τ - ((n : ℝ) + 1 / 2)|) →
        ∫ τ in u..v, P.slidingIntegrand (cexPulse d0 τ) = 0 := fun u v hu huv hv hoff ↦ by
      simpa using intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ by
        rw [uIcc_of_le huv] at hτ
        rw [cexPulse_off_unit hd0_pos hd0_lt8 n (hu.trans hτ.1) (hτ.2.trans hv) (hoff τ hτ),
          P.slidingIntegrand_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hpulse_int (n : ℝ) a1)
      (hpulse_int a1 ((n : ℝ) + 1)), ← intervalIntegral.integral_add_adjacent_intervals
      (hpulse_int a1 a2) (hpulse_int a2 ((n : ℝ) + 1)),
      hzero_on _ _ le_rfl ha1 (ha12.trans ha2) fun τ hτ ↦ by
        dsimp [a1] at hτ; rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.2],
      hzero_on _ _ (ha1.trans ha12) ha2 le_rfl fun τ hτ ↦ by
        dsimp [a2] at hτ; rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1]]
    have hge := intervalIntegral.integral_mono_on ha12 intervalIntegrable_const
      (hpulse_int a1 a2) fun τ _ ↦ (abs_le.mp (hint_abs _ (by
        rw [abs_of_nonpos (cexPulse_bds hd0_pos τ).2]; linarith [(cexPulse_bds hd0_pos τ).1]))).1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hge
    have heq : (a2 - a1) * -(G3 + 3) = -(1 / 16) * (1 / 2 : ℝ) ^ n := by
      dsimp [a1, a2, cexWidth, d0]; field_simp [show G3 + 3 ≠ 0 by linarith]; ring
    linarith
  have hpulse_N : ∀ N : ℕ, -(1 / 8) * (1 - (1 / 2 : ℝ) ^ N) ≤
      ∫ τ in (0 : ℝ)..(N : ℝ), P.slidingIntegrand (cexPulse d0 τ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
        push_cast; rw [← intervalIntegral.integral_add_adjacent_intervals (hpulse_int 0 N)
          (hpulse_int N (N + 1))]
        linarith [hpulse_unit N, show -(1 / 8) * (1 - (1 / 2 : ℝ) ^ N) +
          -(1 / 16) * (1 / 2 : ℝ) ^ N = -(1 / 8) * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
  have hramp_bds : ∀ τ ∈ Icc 0 tHit, 0 ≤ P.slidingIntegrand (cexX0 A slope d0 τ) ∧
      P.slidingIntegrand (cexX0 A slope d0 τ) ≤ G3 + 3 := fun τ hτ ↦ by
    have hnn : 0 ≤ cexX0 A slope d0 τ := by
      rw [hx0f_eq_ramp τ (by linarith [hτ.2])]; exact le_max_left 0 _
    refine ⟨?_, (le_abs_self _).trans (hint_abs _ (hx_abs_le τ hτ.1 0))⟩
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [P.slidingIntegrand_of_pos hpos]; exact (P.slidingRateMag_pos _).le
  have hp_np : ∀ a b, a ≤ b → ∫ τ in a..b, P.slidingIntegrand (cexPulse d0 τ) ≤ 0 :=
    fun a b hab ↦ (intervalIntegral.integral_mono_on hab (hpulse_int a b)
      (intervalIntegrable_const (c := (0 : ℝ))) fun τ _ ↦ by
        rcases ((cexPulse_bds hd0_pos τ).2).eq_or_lt with h0 | hneg
        · simp [h0]
        · rw [P.slidingIntegrand_of_neg hneg]; linarith [P.slidingRateMag_pos (cexPulse d0 τ)]
      ).trans_eq (by simp)
  have hs0_bds : ∀ t ≥ 0, 0 < P.slidingSurface x 0 t ∧ P.slidingSurface x 0 t ≤ 4 := fun t ht ↦ by
    have hp_zero_sub : ∀ s ≤ tHit, 0 ≤ s →
        ∫ τ in (0 : ℝ)..s, P.slidingIntegrand (cexPulse d0 τ) = 0 := fun s hs hs0 ↦ by
      simpa using intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ by
        rw [uIcc_of_le hs0] at hτ
        rw [cexPulse_eq_zero_of_le hd0_pos hd0_lt8 (by linarith [hτ.2]), P.slidingIntegrand_zero]
    have hdecomp : ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (cexX0 A slope d0 τ) =
        (∫ τ in (0 : ℝ)..min t tHit, P.slidingIntegrand (cexX0 A slope d0 τ)) +
          ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (cexPulse d0 τ) := by
      rcases le_total t tHit with hle | hge
      · rw [min_eq_left hle, hp_zero_sub t hle ht, add_zero]
      · rw [min_eq_right hge, ← intervalIntegral.integral_add_adjacent_intervals (hint_int 0 tHit)
          (hint_int tHit t), ← intervalIntegral.integral_add_adjacent_intervals (hpulse_int 0 tHit)
          (hpulse_int tHit t), hp_zero_sub tHit le_rfl htHit_pos.le, zero_add]
        congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hge] at hτ; rw [hx0f_eq_pulse τ hτ.1]
    rw [P.slidingSurface_def]
    change 0 < |cexX0 A slope d0 t| + 2 * cexX0 A slope d0 t +
        ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (cexX0 A slope d0 τ) ∧
      |cexX0 A slope d0 t| + 2 * cexX0 A slope d0 t +
        ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (cexX0 A slope d0 τ) ≤ 4
    rw [hdecomp]
    have hm_bds : 0 ≤ min t tHit ∧ min t tHit ≤ tHit := ⟨le_min ht htHit_pos.le, min_le_right _ _⟩
    have h1_up : ∫ τ in (0 : ℝ)..min t tHit, P.slidingIntegrand (cexX0 A slope d0 τ) ≤ 1 / 4 := by
      have hle := intervalIntegral.integral_mono_on hm_bds.1 (hint_int 0 _) intervalIntegrable_const
        fun τ hτ ↦ (hramp_bds τ ⟨hτ.1, hτ.2.trans hm_bds.2⟩).2
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      nlinarith [htHit_prod, hm_bds.2]
    have hp_lo : -(1 / 8) ≤ ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (cexPulse d0 τ) := by
      let N : ℕ := ⌊t⌋₊ + 1
      have htN : t ≤ (N : ℝ) := (Nat.lt_floor_add_one t).le.trans_eq (by dsimp [N]; push_cast; rfl)
      nlinarith [intervalIntegral.integral_add_adjacent_intervals (hpulse_int 0 t)
        (hpulse_int t (N : ℝ)), hpulse_N N, hp_np t (N : ℝ) htN,
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    have habs0 : |cexX0 A slope d0 t| ≤ 1 := hx_abs_le t ht 0
    refine ⟨?_, by linarith [(abs_le.mp habs0).2, hp_np 0 t ht]⟩
    rcases le_total t ((4 / 5) * tHit) with hsmall | hbig
    · rw [min_eq_left (by linarith), hp_zero_sub t (by linarith) ht, add_zero]
      have h1_nn := intervalIntegral.integral_nonneg (μ := volume) ht
        fun τ hτ ↦ (hramp_bds τ ⟨hτ.1, by linarith [hτ.2]⟩).1
      have hx_lo : A / 5 ≤ cexX0 A slope d0 t := by
        rw [hx0f_eq_ramp t (by linarith)]
        exact (by dsimp [A]; nlinarith [hslope_pos] : A / 5 ≤ A - slope * t).trans
          (le_max_right 0 _)
      linarith [abs_nonneg (cexX0 A slope d0 t)]
    · have h45_le : (4 / 5) * tHit ≤ min t tHit := le_min hbig (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_int 0 ((4 / 5) * tHit))
        (hint_int ((4 / 5) * tHit) (min t tHit))]
      have hge45 := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ (4 / 5) * tHit)
        intervalIntegrable_const (hint_int 0 ((4 / 5) * tHit)) fun τ hτ ↦ by
          have hpos : 0 < cexX0 A slope d0 τ := by
            rw [hx0f_eq_ramp τ (by linarith [hτ.2])]
            exact lt_of_lt_of_le (by dsimp [A]; nlinarith [hτ.2, hslope_pos, hA_pos])
              (le_max_right 0 _)
          rw [P.slidingIntegrand_of_pos hpos]; exact P.gamma3_le_slidingRateMag _
      simp only [P, cexParams, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge45
      have h16 :
          1 / 6 ≤ ∫ τ in (0 : ℝ)..((4 / 5) * tHit), P.slidingIntegrand (cexX0 A slope d0 τ) :=
        (show (1 / 6 : ℝ) ≤ (4 / 5) * tHit * G3 by nlinarith [htHit_prod]).trans hge45
      have h2_nn := intervalIntegral.integral_nonneg (μ := volume) h45_le
        fun τ hτ ↦ (hramp_bds τ ⟨by linarith [hτ.1], hτ.2.trans hm_bds.2⟩).1
      have hx_lo : -5 * d0 ≤ |cexX0 A slope d0 t| + 2 * cexX0 A slope d0 t := by
        rcases le_or_gt 0 (cexX0 A slope d0 t) with hnn | hneg
        · linarith [abs_nonneg (cexX0 A slope d0 t)]
        · rw [abs_of_neg hneg]; dsimp [cexX0]
          linarith [le_max_left 0 (A - slope * t), (cexPulse_bds hd0_pos t).1]
      linarith
  have hs_le4 : ∀ i, ∀ t ≥ 0, |P.slidingSurface x i t| ≤ 4 := fun i t ht ↦ by
    by_cases hi : i = 0
    · subst hi; rw [abs_of_pos (hs0_bds t ht).1]; exact (hs0_bds t ht).2
    · simp [P.slidingSurface_def, x, cexX, hi]
  have h4_rpow : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 ∧ (4 : ℝ) ^ (3 / 2 + 1 : ℝ) = 32 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hr_bds : ∀ s, 0 < s → s ≤ 4 → 1 ≤ P.reachingRateMag s ∧ P.reachingRateMag s ≤ 37 :=
    fun s hs_pos hs_le ↦ ⟨(by norm_num [P, cexParams] : (1 : ℝ) ≤ P.gamma6).trans
      (P.gamma6_le_reachingRateMag s), (P.reachingRateMag_le_of_abs_le (R := 4)
        (by rw [abs_of_pos hs_pos]; exact hs_le)).trans
        (by norm_num [P, cexParams, h4_rpow.1, h4_rpow.2])⟩
  have hu_le_uMax : ∀ i, ∀ t ≥ 0,
      ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |u| ≤ 3 * G3 := fun i t ht u hu ↦
    (P.abs_mem_uftSmcFilippovControl_le_of_abs_le sigma lam i
      (hx_abs_le t ht i) (hs_le4 i t ht) hu).trans (by
        norm_num [P, cexParams, sigma, lam, h4_rpow.1, h4_rpow.2]
        rw [abs_of_pos (show 0 < sig0 + 1 by linarith)]; dsimp [G3]; linarith)
  exact ⟨hx0f_eq_ramp, hx0f_eq_pulse, hx_abs_le, hx_ac, hs0_bds, hr_bds, hu_le_uMax⟩

private theorem exists_counterexample_aux (c : ChuaCircuit) {xi0 : ℝ} (hxi0_pos : 0 < xi0)
    (hb_le : ∀ i, c.chuaCoordBound 1 i ≤ xi0) : CexGoal c := by
  let xiBdd : Fin 3 → ℝ := fun _ ↦ xi0; let kBdd : Fin 3 → ℝ := fun _ ↦ xi0 + 60
  let sig0 : ℝ := 2 * xi0 + 100; let sigma : Fin 3 → ℝ := fun _ ↦ sig0
  let lam : Fin 3 → ℝ := fun _ ↦ 1; let G3 : ℝ := sig0 + 50
  have hsig0 : 100 < sig0 := by dsimp [sig0]; linarith
  have hG3_gt : 150 < G3 := by dsimp [G3]; linarith
  let P := cexParams G3 (by linarith)
  let uMax : ℝ := 3 * G3; let uL : Fin 3 → ℝ := fun _ ↦ -uMax; let uR : Fin 3 → ℝ := fun _ ↦ uMax
  let slope : ℝ := (sig0 + 1) + (G3 + 20) / 3
  have hslope_pos : 0 < slope := by dsimp [slope]; linarith
  let tHit : ℝ := 1 / (4 * (G3 + 3)); have htHit_pos : 0 < tHit := div_pos zero_lt_one (by linarith)
  have htHit_lt : tHit < 1 / 4 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  let A : ℝ := slope * tHit
  let d0 : ℝ := 1 / (32 * (G3 + 3)); have hd0_pos : 0 < d0 := div_pos zero_lt_one (by linarith)
  have hd0_lt8 : d0 < 1 / 8 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  let x := cexX A slope d0
  obtain ⟨hx0f_eq_ramp, hx0f_eq_pulse, hx_abs_le, hx_ac, hs0_bds, hr_bds, hu_le_uMax⟩ :=
    cex_surface_and_bounds hsig0
  let vTarget : ℝ → ℝ := fun t ↦ if t < (⌊t⌋₊ : ℝ) + 1 / 2 then -5 else 5
  let u0 : ℝ → ℝ := fun t ↦ P.uftSmcControl sigma lam 0 (x t 0) (P.slidingSurface x 0 t)
  let eta : Fin 3 → ℝ → ℝ := fun i t ↦ if i = 0 then
    if 0 ≤ t ∧ t < tHit then -slope - c.chuaDrift (x t) 0 - u0 t
    else if |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| < cexWidth d0 ⌊t⌋₊ then
      vTarget t - c.chuaDrift (x t) 0 - u0 t else 0 else 0
  have hg_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| ≤ xiBdd i := fun i t ht ↦
    (c.abs_chuaDrift_apply_le_of_abs_le (hx_abs_le t ht) i).trans (hb_le i)
  have heta_bdd : ∀ i, ∀ t ≥ 0, |eta i t| ≤ kBdd i ∧
      |c.chuaDrift (x t) i| + |eta i t| ≤ sigma i := fun i t ht ↦ by
    have hg := hg_bdd i t ht; by_cases hi : i = 0
    · subst hi; obtain ⟨hs_pos, hs_le⟩ := hs0_bds t ht
      have hm_x_lo : G3 ≤ P.slidingRateMag (x t 0) := P.gamma3_le_slidingRateMag _
      have hm_x_hi : P.slidingRateMag (x t 0) ≤ G3 + 3 :=
        (P.slidingRateMag_le_of_abs_le (hx_abs_le t ht 0)).trans
          (by norm_num [P, cexParams]; linarith)
      obtain ⟨hm_s_lo, hm_s_hi⟩ := hr_bds _ hs_pos hs_le; dsimp [eta]; split_ifs with h1 h2
      · have hx_pos : 0 < x t 0 := by
          change 0 < cexX0 A slope d0 t; rw [hx0f_eq_ramp t (by linarith [h1.2])]
          have hsub_pos : 0 < A - slope * t := by dsimp [A]; nlinarith [h1.2, hslope_pos]
          exact lt_of_lt_of_le hsub_pos (le_max_right 0 _)
        have hu0_eq : u0 t = -((sig0 + 1) +
            (P.slidingRateMag (x t 0) + P.reachingRateMag (P.slidingSurface x 0 t)) / 3) := by
          dsimp [u0]; rw [P.uftSmcControl_def, ODE.scalarSgn_of_pos hx_pos,
            ODE.scalarSgn_of_pos hs_pos]; norm_num [P, cexParams, sigma, lam]
        set R := (P.slidingRateMag (x t 0) + P.reachingRateMag (P.slidingSurface x 0 t)) / 3
        rw [hu0_eq, show -slope - c.chuaDrift (x t) 0 - -((sig0 + 1) + R) =
          (R - (G3 + 20) / 3) - c.chuaDrift (x t) 0 by dsimp [slope]; ring]
        have hR : |R - (G3 + 20) / 3| ≤ 7 := abs_le.mpr ⟨by dsimp [R]; linarith,
          by dsimp [R]; linarith⟩
        have he : |(R - (G3 + 20) / 3) - c.chuaDrift (x t) 0| ≤ xi0 + 7 :=
          (abs_sub _ _).trans (by dsimp [xiBdd] at hg; linarith)
        dsimp [kBdd, sigma, sig0, xiBdd] at hg ⊢; exact ⟨by linarith, by linarith⟩
      · have ht_gt : tHit < t := by
          linarith [(abs_lt.mp h2).1, (cexWidth_le hd0_pos.le ⌊t⌋₊).trans_lt hd0_lt8,
            Nat.cast_nonneg (α := ℝ) ⌊t⌋₊]
        have hx_neg : x t 0 < 0 := by
          change cexX0 A slope d0 t < 0; rw [hx0f_eq_pulse t ht_gt.le]; dsimp [cexPulse, cexPulseN]
          rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim, max_eq_right (by linarith)]
          linarith
        have hu0_eq : u0 t = P.slidingRateMag (x t 0) -
            P.reachingRateMag (P.slidingSurface x 0 t) - (sig0 + 1) := by
          dsimp [u0]; rw [P.uftSmcControl_def, ODE.scalarSgn_of_neg hx_neg,
            ODE.scalarSgn_of_pos hs_pos]; norm_num [P, cexParams, sigma, lam]; ring
        have hu0_abs : |u0 t| ≤ 51 := abs_le.mpr ⟨by rw [hu0_eq]; dsimp [G3] at hm_x_lo; linarith,
          by rw [hu0_eq]; dsimp [G3] at hm_x_hi; linarith⟩
        have hv_abs : |vTarget t| ≤ 5 := by dsimp [vTarget]; split_ifs <;> norm_num
        have he : |vTarget t - c.chuaDrift (x t) 0 - u0 t| ≤ xi0 + 56 := by
          dsimp [xiBdd] at hg; linarith [abs_sub (vTarget t - c.chuaDrift (x t) 0) (u0 t),
            abs_sub (vTarget t) (c.chuaDrift (x t) 0)]
        dsimp [kBdd, sigma, sig0, xiBdd] at hg ⊢; exact ⟨by linarith, by linarith⟩
      · simp only [abs_zero, add_zero]; dsimp [kBdd, sigma, sig0]; exact ⟨by linarith, by linarith⟩
    · dsimp [eta]; rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]; simp only [abs_zero, add_zero]
      dsimp [kBdd, sigma, sig0]; exact ⟨by linarith, by linarith⟩
  have hsat_bdd : ∀ i, ∀ t ≥ 0,
      ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |satMismatch (uL i) (uR i) u| ≤ lam i := fun i t ht u hu ↦ by
    have hm := abs_le.mp (hu_le_uMax i t ht u hu)
    rw [satMismatch_of_mem_Icc hm.1 hm.2, abs_zero]; norm_num [lam]
  have hx_inc : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t ∈
        {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
          v = c.chuaDrift (x t) i + eta i t + satSignal (uL i) (uR i) u} := fun i T _ ↦ by
    let cPt : ℕ → Set ℝ := fun n ↦
      {(n : ℝ) + 1 / 2 - cexWidth d0 n, (n : ℝ) + 1 / 2, (n : ℝ) + 1 / 2 + cexWidth d0 n}
    let corners : Set ℝ := ({0, tHit} : Set ℝ) ∪ ⋃ n : ℕ, cPt n
    have hcnt : corners.Countable := ({0, tHit} : Set ℝ).toFinite.countable.union
      (Set.countable_iUnion fun n ↦ (cPt n).toFinite.countable)
    have hae_nc : ∀ᵐ t ∂volume, t ∉ corners := by
      rw [ae_iff]; simpa [Classical.not_not] using hcnt.measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_nc] with t ht ht_nc
    have ht_nehit : t ≠ tHit := fun h ↦ ht_nc (Or.inl (by simp [h]))
    have hsat_id : ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        satSignal (uL i) (uR i) u = u := fun u hu ↦ by
      have hm := abs_le.mp (hu_le_uMax i t ht.1 u hu)
      rw [satSignal_eq_add_satMismatch, satMismatch_of_mem_Icc hm.1 hm.2, add_zero]
    by_cases hi : i = 0
    · subst hi; have hu_mem := P.uftSmcControl_mem_uftSmcFilippovControl sigma lam 0
        (x t 0) (P.slidingSurface x 0 t)
      rcases lt_or_gt_of_ne ht_nehit with ht_lt | ht_gt
      · have hev : (fun τ ↦ x τ 0) =ᶠ[𝓝 t] fun τ ↦ A - slope * τ := by
          filter_upwards [Iio_mem_nhds ht_lt] with τ (hτ : τ < tHit)
          change cexX0 A slope d0 τ = _; rw [hx0f_eq_ramp τ (by linarith)]
          have hsub_nn : 0 ≤ A - slope * τ := by dsimp [A]; nlinarith [hslope_pos]
          exact max_eq_right hsub_nn
        have hd : deriv (fun τ ↦ x τ 0) t = -slope :=
          ((((hasDerivAt_const t A).sub ((hasDerivAt_id t).const_mul slope)).congr_deriv
            (by ring)).congr_of_eventuallyEq hev).deriv
        have heta_eq : eta 0 t = -slope - c.chuaDrift (x t) 0 - u0 t := by
          dsimp [eta]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨ht.1, ht_lt⟩).elim
        refine ⟨u0 t, hu_mem, ?_⟩; rw [hd, hsat_id _ hu_mem, heta_eq]; ring
      · have hev_xp : (fun τ ↦ x τ 0) =ᶠ[𝓝 t] cexPulse d0 := by
          filter_upwards [Ioi_mem_nhds ht_gt] with τ (hτ : tHit < τ) using hx0f_eq_pulse τ hτ.le
        by_cases hp_in : |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| < cexWidth d0 ⌊t⌋₊
        · have ht_ne_cN : t ≠ (⌊t⌋₊ : ℝ) + 1 / 2 :=
            fun h ↦ ht_nc (Or.inr (mem_iUnion.mpr ⟨⌊t⌋₊, Or.inr (Or.inl h)⟩))
          have hd := ((hasDerivAt_cexPulse_of_lt hd0_pos hd0_lt8 hp_in ht_ne_cN
            ).congr_of_eventuallyEq hev_xp).deriv
          have heta_eq : eta 0 t = vTarget t - c.chuaDrift (x t) 0 - u0 t := by
            dsimp [eta]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt ht_gt h.2).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hp_in).elim]
          refine ⟨u0 t, hu_mem, ?_⟩; rw [hd, hsat_id _ hu_mem, heta_eq]; dsimp [vTarget]; ring
        · push Not at hp_in
          have hp_gt : cexWidth d0 ⌊t⌋₊ < |t - ((⌊t⌋₊ : ℝ) + 1 / 2)| := hp_in.lt_of_ne fun heq ↦ by
            rcases eq_or_eq_neg_of_abs_eq heq.symm with h | h
            · exact ht_nc (Or.inr (mem_iUnion.mpr ⟨⌊t⌋₊,
                Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))⟩))
            · exact ht_nc (Or.inr (mem_iUnion.mpr ⟨⌊t⌋₊, Or.inl (by linarith)⟩))
          obtain ⟨hp0, hev0⟩ := eventuallyEq_cexPulse_zero hd0_pos hd0_lt8 ht.1 hp_gt
          have hd := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev_xp.trans hev0)).deriv
          have hxt_zero : x t = 0 := by
            ext j; change (if j = 0 then cexX0 A slope d0 t else 0) = 0; split_ifs
            · rw [hx0f_eq_pulse t ht_gt.le, hp0]
            · rfl
          obtain ⟨hs_pos, hs_le⟩ := hs0_bds t ht.1; obtain ⟨hr_lo, hr_hi⟩ := hr_bds _ hs_pos hs_le
          let Rs : ℝ := P.reachingRateMag (P.slidingSurface x 0 t)
          let νx : ℝ := -(2 * (sig0 + 1) + Rs) / (G3 + sig0 + 1)
          have hden_pos : 0 < G3 + sig0 + 1 := by dsimp [sig0]; linarith
          have hνx_mem : νx ∈ ODE.setValuedSgn 0 := by
            rw [ODE.setValuedSgn_zero, mem_Icc]
            exact ⟨(le_div_iff₀ hden_pos).mpr (by dsimp [Rs, G3]; linarith),
              (div_le_iff₀ hden_pos).mpr (by dsimp [Rs, sig0]; linarith)⟩
          have h0_mem : (0 : ℝ) ∈
              P.uftSmcFilippovControl sigma lam 0 (x t 0) (P.slidingSurface x 0 t) := by
            rw [show x t 0 = 0 by rw [hxt_zero]; rfl, P.mem_uftSmcFilippovControl_iff]
            refine ⟨νx, hνx_mem, 1, by rw [ODE.setValuedSgn_of_pos hs_pos]; rfl, ?_⟩
            have hden_ne : νx + 2 ≠ 0 := by
              simpa [P, cexParams] using (P.add_mu_pos_of_mem_setValuedSgn 0 hνx_mem).ne'
            rw [P.slidingRateMag_zero]
            change (0 : ℝ) = -((sig0 + 1) * 1 + (G3 * νx + Rs * 1) / (νx + 2))
            field_simp [hden_ne]; dsimp [νx]; field_simp [hden_pos.ne']; ring
          have heta0 : eta 0 t = 0 := by
            dsimp [eta]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt ht_gt h.2).elim,
              ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hp_in h).elim]
          refine ⟨0, h0_mem, ?_⟩; rw [hd, hxt_zero, c.chuaDrift_zero, heta0, hsat_id 0 h0_mem]; simp
    · have hu_mem : -c.chuaDrift (x t) i ∈ P.uftSmcFilippovControl sigma lam i 0 0 := by
        simpa using P.sub_mem_uftSmcFilippovControl_zero sigma lam i 0
          (by dsimp [sigma, sig0, lam]; linarith)
          ((hg_bdd i t ht.1).trans (by dsimp [xiBdd, sigma, sig0, lam]; linarith))
      have hu_mem' : -c.chuaDrift (x t) i ∈
          P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t) := by
        rwa [show x t i = 0 by simp [x, cexX, hi], show P.slidingSurface x i t = 0 by
          simp [P.slidingSurface_def, x, cexX, hi]]
      have hdi : deriv (fun τ ↦ x τ i) t = 0 := by
        rw [show (fun τ ↦ x τ i) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [x, cexX, hi]]; simp
      have hetai : eta i t = 0 := by dsimp [eta]; exact ite_eq_right_iff.mpr fun hc ↦ (hi hc).elim
      refine ⟨-c.chuaDrift (x t) i, hu_mem', ?_⟩; rw [hdi, hetai, hsat_id _ hu_mem']; ring
  have hx_cN_ne : ∀ n : ℕ, x ((n : ℝ) + 1 / 2) ≠ 0 := fun n h0 ↦ by
    have hval : x ((n : ℝ) + 1 / 2) 0 = -5 * cexWidth d0 n := by
      change cexX0 A slope d0 ((n : ℝ) + 1 / 2) = _
      rw [hx0f_eq_pulse _ (by linarith [Nat.cast_nonneg (α := ℝ) n]), cexPulse_center hd0_pos n]
    have hz : x ((n : ℝ) + 1 / 2) 0 = 0 := by rw [h0]; rfl
    linarith [cexWidth_pos hd0_pos n]
  refine ⟨P, xiBdd, kBdd, sigma, lam, uL, uR, eta, x, by dsimp [P, cexParams]; linarith,
    fun _ ↦ hxi0_pos, fun _ ↦ by dsimp [kBdd]; linarith, fun _ ↦ by dsimp [sigma, sig0]; linarith,
    fun _ ↦ zero_lt_one, fun _ ↦ by dsimp [uL, uMax]; linarith,
    fun _ ↦ by dsimp [uR, uMax]; linarith,
    fun T hT ↦ isAbsolutelyContinuousOn_euclidean_iff.mpr fun i ↦ hx_ac i T hT,
    hx_ac, hg_bdd, fun i t ht ↦ (heta_bdd i t ht).1, fun i t ht ↦ (heta_bdd i t ht).2,
    hsat_bdd, hx_inc, fun t ht ↦ (hs0_bds t ht).1,
    fun ⟨t, ht, hall⟩ ↦ (hs0_bds t ht).1.ne' (hall 0), hx_cN_ne,
    fun ⟨T, _, hall⟩ ↦ hx_cN_ne (⌊T⌋₊ + 1) (hall _ (by
      have h1 : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T; push_cast; linarith))⟩

/-- **Sharpness of `P.gamma3 ≤ P.gamma6` when `P.gamma6 < P.gamma3`**: on `nominalChuaCircuit`,
there exist valid `P : UftSmcParams` with `P.gamma6 < P.gamma3`, positive channel bounds
`xiBdd kBdd sigma lam : Fin 3 → ℝ`, saturation rails `uL i < 0 < uR i`, a bounded disturbance
`eta : Fin 3 → ℝ → ℝ`, and a globally defined locally absolutely continuous closed-loop Filippov
trajectory `x : ℝ → EuclideanSpace ℝ (Fin 3)` satisfying every plant, disturbance, and saturation
bound such that `0 < P.slidingSurface x 0 t` for all `t ≥ 0` and `x ((n : ℝ) + 1 / 2) ≠ 0` for
all `n : ℕ`, so neither `{s = 0}` is reached nor does `x` converge to `0` in finite time. -/
theorem exists_closed_loop_chua_counterexample_of_gamma6_lt_gamma3 :
    ∃ (P : UftSmcParams) (xiBdd kBdd sigma lam uL uR : Fin 3 → ℝ)
      (eta : Fin 3 → ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      P.gamma6 < P.gamma3 ∧ (∀ i, 0 < xiBdd i) ∧ (∀ i, 0 < kBdd i) ∧ (∀ i, 0 < sigma i) ∧
      (∀ i, 0 < lam i) ∧ (∀ i, uL i < 0) ∧ (∀ i, 0 < uR i) ∧
      (∀ T > 0, ODE.IsAbsolutelyContinuousOn x 0 T) ∧
      (∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T) ∧
      (∀ i, ∀ t ≥ 0, |nominalChuaCircuit.chuaDrift (x t) i| ≤ xiBdd i) ∧
      (∀ i, ∀ t ≥ 0, |eta i t| ≤ kBdd i) ∧
      (∀ i, ∀ t ≥ 0, |nominalChuaCircuit.chuaDrift (x t) i| + |eta i t| ≤ sigma i) ∧
      (∀ i, ∀ t ≥ 0, ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |satMismatch (uL i) (uR i) u| ≤ lam i) ∧
      (∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv (fun τ ↦ x τ i) t ∈
        {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
          v = nominalChuaCircuit.chuaDrift (x t) i + eta i t + satSignal (uL i) (uR i) u}) ∧
      (∀ t ≥ 0, 0 < P.slidingSurface x 0 t) ∧
      ¬ {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧
      (∀ n : ℕ, x ((n : ℝ) + 1 / 2) ≠ 0) ∧ ¬ (∃ T ≥ 0, ∀ t ≥ T, x t = 0) := by
  have hp := nominalChuaCircuit.chuaCoordBound_pos zero_lt_one
  exact exists_counterexample_aux nominalChuaCircuit
    ((hp 0).trans_le (Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ 0)))
    (fun i ↦ Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i))

end Papers.arxiv_2610_35613
