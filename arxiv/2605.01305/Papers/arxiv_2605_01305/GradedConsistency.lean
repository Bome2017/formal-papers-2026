module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01305.FastConsistency
public import Papers.arxiv_2605_01305.GlobalConsistency
public import Papers.arxiv_2605_01305.GlobalConsistencyHelpers
public import Papers.arxiv_2605_01305.ShiftedTruncationError

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graded-Mesh Global Fast Consistency Analysis (Theorem 2.4 under M1 + M2)

Formalization of the graded-mesh global fast Alikhanov consistency estimates of Theorem 2.4
(`\label{err_thm}`) under conditions **M1** and **M2**, optimal grading $\gamma \ge 2 / \upsilon$,
and the joint benchmark non-vacuity witness from Himanshu Kumar Dwivedi, Matthias Ehrhardt, and
Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on
Nonuniform Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2605.01305».timeLevel_rpow_mul_localStep_sub_rpow_le_of_M2`: single-step graded
  mesh envelope under **M2**.
* `Papers.«arxiv-2605.01305».theorem24_M2`: graded-mesh global fast consistency bound under **M1**
  and **M2** with rate $O(\tau^{\min(\gamma\upsilon, 2)} + \max\{1, t_{k-1}\}\epsilon)$.
* `Papers.«arxiv-2605.01305».theorem24_M2_factored`: single factored graded-mesh estimate with
  closed-form prefactor in $(T, \alpha, \gamma, C_1, C_2)$ independent of $\upsilon$ and $k$.
* `Papers.«arxiv-2605.01305».theorem24_M2_rpow_sub_two`: corollary under the printed
  $|v'''(s)| \le C_v(1 + s^{\upsilon - 2})$ hypothesis with prefactor $2 C_v$.
* `Papers.«arxiv-2605.01305».theorem24_optimal_grading`: second-order convergence
  $O(\tau^2 + \epsilon)$ for optimal grading $\gamma \ge 2 / \upsilon$.
* `Papers.«arxiv-2605.01305».theorem24_benchmark_witness`: joint non-vacuity witness on
  `benchmarkGradedGrid` ($T = 1$, $K = 8$, $\alpha = 1/2$, $\gamma = 4$, $v(t) = t^{1/2}$).

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3, Theorem 1
  (lines 544–562).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

section GradedConsistency

/-- Single-step graded-mesh bound under **M2**: for $2 \le n \le K$,
$t_n^\alpha t_{n-1}^{\upsilon - 3} \tau_n^{3 - \alpha} \le
C_2^{3 - \upsilon} C_1^{\min(\gamma\upsilon, 2)} T^{\upsilon - \min(\gamma\upsilon, 2)/\gamma}
\tau^{\min(\gamma\upsilon, 2)}$. -/
theorem timeLevel_rpow_mul_localStep_sub_rpow_le_of_M2 {T : ℝ} {K : ℕ}
    {G : NonuniformTimeGrid T K} {γ C₁ C₂ α υ : ℝ}
    (hM2 : MeshGradedRegularity G γ C₁ C₂) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1)
    (n : ℕ) (hn2 : 2 ≤ n) (hnK : n ≤ K) :
    (G.timeLevel n hnK) ^ α *
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hnK)) ^ (υ - 3) *
        (G.localStep n (by omega) hnK) ^ (3 - α) ≤
      C₂ ^ (3 - υ) * C₁ ^ min (γ * υ) 2 * T ^ (υ - min (γ * υ) 2 / γ) *
        G.maxStep ^ min (γ * υ) 2 := by
  obtain ⟨hC1, hC2, hγ, hstep, hratio⟩ := (meshGradedRegularity_iff G γ C₁ C₂).mp hM2
  have hn1 : 1 ≤ n := by omega
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hγ_pos : 0 < γ := by linarith
  let q := min (γ * υ) 2
  have hq_pos : 0 < q := lt_min (mul_pos hγ_pos hυ0) zero_lt_two
  have hq_lt : q < 3 - α := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hυ_sub_q : 0 ≤ υ - q / γ := by
    rw [sub_nonneg, div_le_iff₀ hγ_pos, mul_comm]; exact min_le_left _ _
  let tn := G.timeLevel n hnK
  let tprev := G.timeLevel (n - 1) hnm1K
  let τn := G.localStep n hn1 hnK
  have htn_pos := G.timeLevel_pos hn1 hnK
  have htprev_pos := G.timeLevel_pos (by omega) hnm1K
  have hτn_pos := G.localStep_pos n hn1 hnK
  have hτ_pos := G.maxStep_pos (hn1.trans hnK)
  have htprev_rpow : tprev ^ (υ - 3) ≤ C₂ ^ (3 - υ) * tn ^ (υ - 3) := by
    have h1 : (C₂ * tprev) ^ (υ - 3) ≤ tn ^ (υ - 3) :=
      Real.rpow_le_rpow_of_nonpos htn_pos (hratio n hn2 hnK) (by linarith)
    rw [Real.mul_rpow hC2.le htprev_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC2.le (3 - υ))
    rw [← mul_assoc, ← Real.rpow_add hC2, show (3 - υ) + (υ - 3) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
    exact hmul
  have hτn_le_tn : τn ≤ tn := by simp only [τn, G.localStep_def]; linarith [htprev_pos]
  have hτn_le_M2 : τn ≤ C₁ * G.maxStep * tn ^ (1 - 1 / γ) := by
    have h := (hstep n hn1 hnK).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hτ_pos.le)
    linarith
  have hpow1 : τn ^ (3 - α - q) ≤ tn ^ (3 - α - q) :=
    Real.rpow_le_rpow hτn_pos.le hτn_le_tn (sub_nonneg.mpr hq_lt.le)
  have hpow2 : τn ^ q ≤ C₁ ^ q * G.maxStep ^ q * tn ^ (q - q / γ) := by
    have h := Real.rpow_le_rpow hτn_pos.le hτn_le_M2 hq_pos.le
    rw [Real.mul_rpow (mul_nonneg hC1.le hτ_pos.le) (Real.rpow_nonneg htn_pos.le _),
      Real.mul_rpow hC1.le hτ_pos.le, ← Real.rpow_mul htn_pos.le] at h
    rwa [show (1 - 1 / γ) * q = q - q / γ by ring] at h
  have hτn_split : τn ^ (3 - α) = τn ^ (3 - α - q) * τn ^ q := by
    rw [← Real.rpow_add hτn_pos, sub_add_cancel]
  have htn_comb : tn ^ α * tn ^ (υ - 3) * (tn ^ (3 - α - q) * tn ^ (q - q / γ)) =
      tn ^ (υ - q / γ) := by
    rw [← Real.rpow_add htn_pos, ← Real.rpow_add htn_pos, ← Real.rpow_add htn_pos]
    congr 1; ring
  calc tn ^ α * tprev ^ (υ - 3) * τn ^ (3 - α)
      ≤ tn ^ α * (C₂ ^ (3 - υ) * tn ^ (υ - 3)) * (τn ^ (3 - α - q) * τn ^ q) := by
        rw [hτn_split]; gcongr
    _ ≤ tn ^ α * (C₂ ^ (3 - υ) * tn ^ (υ - 3)) *
          (tn ^ (3 - α - q) * (C₁ ^ q * G.maxStep ^ q * tn ^ (q - q / γ))) := by
        gcongr
    _ = C₂ ^ (3 - υ) * C₁ ^ q *
          (tn ^ α * tn ^ (υ - 3) * (tn ^ (3 - α - q) * tn ^ (q - q / γ))) *
          G.maxStep ^ q := by ring
    _ = C₂ ^ (3 - υ) * C₁ ^ q * tn ^ (υ - q / γ) * G.maxStep ^ q := by rw [htn_comb]
    _ ≤ C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ) * G.maxStep ^ q := by
        gcongr; exact G.timeLevel_le_T n hnK

/-- Repaired Theorem 2.4 (`\label{err_thm}`), graded-mesh global consistency bound under
**M1** and **M2**: decays at rate $O(\tau^{\min(\gamma\upsilon, 2)} + \max\{1, t_{k-1}\}\epsilon)$
with explicit prefactor proportional to $C_v / (\upsilon (1 - \alpha))$. -/
theorem theorem24_M2 {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {γ C₁ C₂ : ℝ} (hM2 : MeshGradedRegularity G γ C₁ C₂)
    {α υ Cv ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 (hik.trans hkK))
        (G.shiftedTimeLevel (offsetParam α) i hi1 (hik.trans hkK)),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (Cv / (υ * (1 - α))) *
        (((11 / 2 : ℝ) * C₁ ^ (γ * υ) * T ^ (γ * υ - min (γ * υ) 2) +
            (77 / 8 : ℝ) * C₂ ^ (3 - υ) * C₁ ^ min (γ * υ) 2 *
              T ^ (υ - min (γ * υ) 2 / γ)) * (1 + T ^ (3 - υ)) *
            G.maxStep ^ min (γ * υ) 2 +
          (121 / 8 : ℝ) * Real.Gamma (2 - α) * T ^ α *
            max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε) := by
  obtain ⟨hC1, hC2, hγ, _, _⟩ := (meshGradedRegularity_iff G γ C₁ C₂).mp hM2
  have h1K : 1 ≤ K := hk1.trans hkK
  have hT_pos : 0 < T := G.T_pos h1K
  have hτ_pos : 0 < G.maxStep := G.maxStep_pos h1K
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hG2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hε0 : 0 ≤ ε := by
    let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
    have ht_lo : (1 - offsetParam α) * G.localStep k hk1 hkK ≤ tS := by
      have := G.shiftedTimeLevel_eq_add (offsetParam α) k hk1 hkK
      linarith [G.timeLevel_nonneg (k - 1) ((Nat.sub_le k 1).trans hkK)]
    exact (abs_nonneg _).trans (hSOE k hk1 le_rfl tS ⟨ht_lo, le_rfl⟩)
  have href := theorem24_M1_refined G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont
    hv'_bd hv3_bd k hk1 hkK hSOE
  let q := min (γ * υ) 2
  have hq_le : q ≤ γ * υ := min_le_left _ _
  have h1_step : (G.localStep 1 le_rfl h1K) ^ υ / υ ≤
      (C₁ ^ (γ * υ) * T ^ (γ * υ - q) / (υ * (1 - α))) * G.maxStep ^ q := by
    have hpow := Real.rpow_le_rpow (G.localStep_pos 1 le_rfl h1K).le
      (firstStep_le_of_M2 hM2 h1K) hυ0.le
    rw [← Real.rpow_mul (mul_nonneg hC1.le hτ_pos.le), Real.mul_rpow hC1.le hτ_pos.le] at hpow
    have hτ_split : G.maxStep ^ (γ * υ) = G.maxStep ^ (γ * υ - q) * G.maxStep ^ q := by
      rw [← Real.rpow_add hτ_pos, sub_add_cancel]
    have hτ_ub : G.maxStep ^ (γ * υ - q) ≤ T ^ (γ * υ - q) :=
      Real.rpow_le_rpow hτ_pos.le G.maxStep_le_T (sub_nonneg.mpr hq_le)
    have hmul : (G.localStep 1 le_rfl h1K) ^ υ ≤
        C₁ ^ (γ * υ) * T ^ (γ * υ - q) * G.maxStep ^ q := by
      rw [hτ_split] at hpow
      calc _ ≤ C₁ ^ (γ * υ) * (T ^ (γ * υ - q) * G.maxStep ^ q) :=
            hpow.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hτ_ub (Real.rpow_nonneg hτ_pos.le _))
              (Real.rpow_nonneg hC1.le _))
        _ = _ := by ring
    have h1_div : 1 / υ ≤ 1 / (υ * (1 - α)) := by
      rw [div_le_div_iff₀ hυ0 (mul_pos hυ0 h1m_pos)]; nlinarith
    calc (G.localStep 1 le_rfl h1K) ^ υ / υ
        = (G.localStep 1 le_rfl h1K) ^ υ * (1 / υ) := div_eq_mul_one_div _ _
      _ ≤ (C₁ ^ (γ * υ) * T ^ (γ * υ - q) * G.maxStep ^ q) * (1 / (υ * (1 - α))) :=
          mul_le_mul hmul h1_div (one_div_nonneg.mpr hυ0.le) (by positivity)
      _ = _ := by ring
  have h2_step : (1 / (1 - α)) * (if hk2 : 2 ≤ k then
        (Finset.Icc 2 k).attach.sup'
          (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
          (fun n ↦ (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
            (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
              ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
            (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
              ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (3 - α))
      else 0) ≤
      (C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ) / (υ * (1 - α))) * G.maxStep ^ q := by
    have hsup_bd : (if hk2 : 2 ≤ k then
          (Finset.Icc 2 k).attach.sup'
            (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
            (fun n ↦ (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
              (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
                ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
              (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (3 - α))
        else 0) ≤ C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ) * G.maxStep ^ q := by
      by_cases hk2 : 2 ≤ k
      · simp only [hk2, ↓reduceDIte]
        exact Finset.sup'_le _ _ fun n _ ↦
          timeLevel_rpow_mul_localStep_sub_rpow_le_of_M2 hM2 hα1 hυ0 hυ1 n.1
            (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans hkK)
      · simp only [hk2, ↓reduceDIte]
        positivity
    have h1_div : 1 / (1 - α) ≤ 1 / (υ * (1 - α)) := by
      rw [div_le_div_iff₀ h1m_pos (mul_pos hυ0 h1m_pos)]; nlinarith
    calc (1 / (1 - α)) * _
        ≤ (1 / (υ * (1 - α))) * (C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ) * G.maxStep ^ q) :=
          mul_le_mul h1_div hsup_bd (by
            by_cases hk2 : 2 ≤ k
            · simp only [hk2, ↓reduceDIte]
              have h0 : 0 ≤ (G.timeLevel 2 (hk2.trans hkK)) ^ α *
                  (G.timeLevel (2 - 1) ((Nat.sub_le 2 1).trans (hk2.trans hkK))) ^ (υ - 3) *
                  (G.localStep 2 (by decide) (hk2.trans hkK)) ^ (3 - α) :=
                mul_nonneg
                  (mul_nonneg (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _)
                    (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _))
                  (Real.rpow_nonneg (G.localStep_nonneg _ _ _) _)
              exact h0.trans (Finset.le_sup'
                (fun n : {m // m ∈ Finset.Icc 2 k} ↦
                  (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
                    (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
                      ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
                    (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                      ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (3 - α))
                (Finset.mem_attach _ ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩⟩))
            · simp only [hk2, ↓reduceDIte, le_rfl]) (by positivity)
      _ = _ := by ring
  have h3_step : (G.timeLevel k hkK) ^ α *
      max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ) ≤
      T ^ α * max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) *
        ε / (υ * (1 - α)) := by
    have htk : (G.timeLevel k hkK) ^ α ≤ T ^ α :=
      Real.rpow_le_rpow (G.timeLevel_nonneg k hkK) (G.timeLevel_le_T k hkK) hα0.le
    have h1_div : 1 / υ ≤ 1 / (υ * (1 - α)) := by
      rw [div_le_div_iff₀ hυ0 (mul_pos hυ0 h1m_pos)]; nlinarith
    have hmax_nn : 0 ≤ max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) := by positivity
    calc (G.timeLevel k hkK) ^ α * max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) *
          (ε / υ)
        = (G.timeLevel k hkK) ^ α * max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) *
            ε * (1 / υ) := by ring
      _ ≤ T ^ α * max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε *
            (1 / (υ * (1 - α))) := by gcongr
      _ = _ := by ring
  have hT_nn : 0 ≤ 1 + T ^ (3 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg hT_pos.le _)
  refine href.trans ?_
  calc Cv * _
      ≤ Cv * ((11 / 2 : ℝ) * (1 + T ^ (3 - υ)) *
            ((C₁ ^ (γ * υ) * T ^ (γ * υ - q) / (υ * (1 - α))) * G.maxStep ^ q) +
          (77 / 8 : ℝ) * (1 + T ^ (3 - υ)) *
            ((C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ) / (υ * (1 - α))) * G.maxStep ^ q) +
          (121 / 8 : ℝ) * Real.Gamma (2 - α) *
            (T ^ α * max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) *
              ε / (υ * (1 - α)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hCv.le
        · calc (11 / 2 : ℝ) * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ
              = (11 / 2 : ℝ) * (1 + T ^ (3 - υ)) * ((G.localStep 1 le_rfl h1K) ^ υ / υ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1_step (by positivity)
        · calc ((77 / 8 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) * _
              = (77 / 8 : ℝ) * (1 + T ^ (3 - υ)) * ((1 / (1 - α)) * _) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2_step (by positivity)
        · calc (121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
                max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)
              = (121 / 8 : ℝ) * Real.Gamma (2 - α) *
                  ((G.timeLevel k hkK) ^ α *
                    max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) := by
                  ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h3_step (by positivity)
    _ = _ := by ring

/-- Repaired Theorem 2.4 (`\label{err_thm}`), single factored graded-mesh estimate matching the
printed Eq. `(560)` structure with an explicit closed-form prefactor in $(T, \alpha, \gamma,
C_1, C_2)$ independent of $\upsilon$ and $k$. -/
theorem theorem24_M2_factored {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {γ C₁ C₂ : ℝ} (hM2 : MeshGradedRegularity G γ C₁ C₂)
    {α υ Cv ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 (hik.trans hkK))
        (G.shiftedTimeLevel (offsetParam α) i hi1 (hik.trans hkK)),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      ((((11 / 2 : ℝ) * max 1 (C₁ ^ γ) * max 1 (T ^ γ) +
          (77 / 8 : ℝ) * max 1 (C₂ ^ 3) * max 1 (C₁ ^ 2) * max 1 T) *
          (1 + max 1 (T ^ 3)) +
        (121 / 8 : ℝ) * T ^ α * max 1 T) * Cv / (υ * (1 - α))) *
        (G.maxStep ^ min (γ * υ) 2 + ε) := by
  obtain ⟨hC1, hC2, hγ, _, _⟩ := (meshGradedRegularity_iff G γ C₁ C₂).mp hM2
  have h1K : 1 ≤ K := hk1.trans hkK
  have hT_pos : 0 < T := G.T_pos h1K
  have hτ_nn : 0 ≤ G.maxStep := G.maxStep_nonneg
  have hγ_pos : 0 < γ := by linarith
  let q := min (γ * υ) 2
  have hq_nn : 0 ≤ q := le_min (mul_nonneg hγ_pos.le hυ0.le) (by norm_num)
  have hε0 : 0 ≤ ε := by
    let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
    have ht_lo : (1 - offsetParam α) * G.localStep k hk1 hkK ≤ tS := by
      have := G.shiftedTimeLevel_eq_add (offsetParam α) k hk1 hkK
      linarith [G.timeLevel_nonneg (k - 1) ((Nat.sub_le k 1).trans hkK)]
    exact (abs_nonneg _).trans (hSOE k hk1 le_rfl tS ⟨ht_lo, le_rfl⟩)
  have hT3 : T ^ (3 - υ) ≤ max 1 (T ^ 3) := by
    simpa [Real.rpow_natCast] using
      rpow_le_max_one_rpow hT_pos.le (by linarith) (by linarith : 3 - υ ≤ 3)
  have hC1γ : C₁ ^ (γ * υ) ≤ max 1 (C₁ ^ γ) :=
    rpow_le_max_one_rpow hC1.le (mul_nonneg hγ_pos.le hυ0.le) (by nlinarith)
  have hTγ : T ^ (γ * υ - q) ≤ max 1 (T ^ γ) :=
    rpow_le_max_one_rpow hT_pos.le (sub_nonneg.mpr (min_le_left _ _)) (by nlinarith)
  have hC2_3 : C₂ ^ (3 - υ) ≤ max 1 (C₂ ^ 3) := by
    simpa [Real.rpow_natCast] using
      rpow_le_max_one_rpow hC2.le (by linarith) (by linarith : 3 - υ ≤ 3)
  have hC1_2 : C₁ ^ q ≤ max 1 (C₁ ^ 2) := by
    simpa [Real.rpow_natCast] using rpow_le_max_one_rpow hC1.le hq_nn (min_le_right _ _)
  have hTυ : T ^ (υ - q / γ) ≤ max 1 T := by
    have hlo : 0 ≤ υ - q / γ := by
      rw [sub_nonneg, div_le_iff₀ hγ_pos, mul_comm]; exact min_le_left _ _
    have hhi : υ - q / γ ≤ 1 := by
      have : 0 ≤ q / γ := div_nonneg hq_nn hγ_pos.le
      linarith
    simpa [Real.rpow_one] using rpow_le_max_one_rpow hT_pos.le hlo hhi
  have hG2 : Real.Gamma (2 - α) ≤ 1 := gamma_two_sub_le_one hα0 hα1
  have htkm1 : max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) ≤ max 1 T :=
    max_le_max_left 1 (G.timeLevel_le_T _ _)
  let A : ℝ := ((11 / 2 : ℝ) * max 1 (C₁ ^ γ) * max 1 (T ^ γ) +
      (77 / 8 : ℝ) * max 1 (C₂ ^ 3) * max 1 (C₁ ^ 2) * max 1 T) * (1 + max 1 (T ^ 3))
  let B : ℝ := (121 / 8 : ℝ) * T ^ α * max 1 T
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hM2_bd := theorem24_M2 G hM1 hM2 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont
    hv'_bd hv3_bd k hk1 hkK hSOE
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hinner : ((11 / 2 : ℝ) * C₁ ^ (γ * υ) * T ^ (γ * υ - q) +
        (77 / 8 : ℝ) * C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ)) * (1 + T ^ (3 - υ)) *
        G.maxStep ^ q +
      (121 / 8 : ℝ) * Real.Gamma (2 - α) * T ^ α *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε ≤
      (A + B) * (G.maxStep ^ q + ε) := by
    have hAB1 : ((11 / 2 : ℝ) * C₁ ^ (γ * υ) * T ^ (γ * υ - q) +
          (77 / 8 : ℝ) * C₂ ^ (3 - υ) * C₁ ^ q * T ^ (υ - q / γ)) * (1 + T ^ (3 - υ)) ≤ A := by
      dsimp only [A]
      gcongr
    have hAB2 : (121 / 8 : ℝ) * Real.Gamma (2 - α) * T ^ α *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) ≤ B := by
      dsimp only [B]
      calc (121 / 8 : ℝ) * Real.Gamma (2 - α) * T ^ α *
            max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))
          ≤ (121 / 8 : ℝ) * 1 * T ^ α * max 1 T := by gcongr
        _ = (121 / 8 : ℝ) * T ^ α * max 1 T := by ring
    calc _ ≤ A * G.maxStep ^ q + B * ε := by gcongr
      _ ≤ (A + B) * G.maxStep ^ q + (A + B) * ε := by
          nlinarith [Real.rpow_nonneg hτ_nn q]
      _ = (A + B) * (G.maxStep ^ q + ε) := by ring
  refine hM2_bd.trans ?_
  calc (Cv / (υ * (1 - α))) * _
      ≤ (Cv / (υ * (1 - α))) * ((A + B) * (G.maxStep ^ q + ε)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((A + B) * Cv / (υ * (1 - α))) * (G.maxStep ^ q + ε) := by ring

/-- Printed $t^{\upsilon - 2}$ corollary of Theorem 2.4 under **M1** and **M2**, applying
`theorem24_M2_factored` with prefactor $2 C_v$. -/
theorem theorem24_M2_rpow_sub_two {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {γ C₁ C₂ : ℝ} (hM2 : MeshGradedRegularity G γ C₁ C₂)
    {α υ Cv ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 2)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 (hik.trans hkK))
        (G.shiftedTimeLevel (offsetParam α) i hi1 (hik.trans hkK)),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      ((((11 / 2 : ℝ) * max 1 (C₁ ^ γ) * max 1 (T ^ γ) +
          (77 / 8 : ℝ) * max 1 (C₂ ^ 3) * max 1 (C₁ ^ 2) * max 1 T) *
          (1 + max 1 (T ^ 3)) +
        (121 / 8 : ℝ) * T ^ α * max 1 T) * (2 * Cv) / (υ * (1 - α))) *
        (G.maxStep ^ min (γ * υ) 2 + ε) := by
  have hv'_bd2 : ∀ t ∈ Ioc 0 T, |v' t| ≤ (2 * Cv) * (1 + t ^ (υ - 1)) := fun t ht ↦
    (hv'_bd t ht).trans (by
      have hnn : 0 ≤ 1 + t ^ (υ - 1) := add_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)
      linarith [mul_nonneg hCv.le hnn])
  have hv3_bd2 : ∀ s ∈ Ioc 0 T, |v3 s| ≤ (2 * Cv) * (1 + s ^ (υ - 3)) := fun s hs ↦
    (hv3_bd s hs).trans ((mul_le_mul_of_nonneg_left
      (rpow_sub_two_le_two_mul_rpow_sub_three hs.1 hυ1) hCv.le).trans_eq (by ring))
  exact theorem24_M2_factored G hM1 hM2 hα0 hα1 hυ0 hυ1 (by linarith : 0 < 2 * Cv) hv_cont hv1
    hv2 hv3 hv3_cont hv'_bd2 hv3_bd2 k hk1 hkK hSOE

/-- Optimal-grading specialization of Theorem 2.4: whenever $\gamma \ge 2 / \upsilon$, the global
fast Alikhanov consistency error attains second-order temporal convergence $O(\tau^2 + \epsilon)$.
-/
theorem theorem24_optimal_grading {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {γ C₁ C₂ : ℝ} (hM2 : MeshGradedRegularity G γ C₁ C₂)
    {α υ Cv ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (hγ_opt : 2 / υ ≤ γ)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 (hik.trans hkK))
        (G.shiftedTimeLevel (offsetParam α) i hi1 (hik.trans hkK)),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      ((((11 / 2 : ℝ) * max 1 (C₁ ^ γ) * max 1 (T ^ γ) +
          (77 / 8 : ℝ) * max 1 (C₂ ^ 3) * max 1 (C₁ ^ 2) * max 1 T) *
          (1 + max 1 (T ^ 3)) +
        (121 / 8 : ℝ) * T ^ α * max 1 T) * Cv / (υ * (1 - α))) *
        (G.maxStep ^ 2 + ε) := by
  have hmin : min (γ * υ) 2 = 2 := min_eq_right (by linarith [(div_le_iff₀ hυ0).mp hγ_opt])
  simpa only [hmin, Real.rpow_two] using theorem24_M2_factored G hM1 hM2 hα0 hα1 hυ0 hυ1 hCv
    hv_cont hv1 hv2 hv3 hv3_cont hv'_bd hv3_bd k hk1 hkK hSOE

/-- Benchmark non-vacuity witness jointly satisfying all hypotheses of Theorem 2.4 on
`benchmarkGradedGrid` ($T = 1$, $K = 8$, $\alpha = 1/2$, $\gamma = 4$) for the weakly singular
solution $v(t) = t^{1/2}$ ($\upsilon = 1/2$, $C_v = 3/4$) and an SOE rule at tolerance
$\epsilon = 1/4$ from `soeApproximation_exists`. -/
theorem theorem24_benchmark_witness :
    let v : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
      1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ t ∈ Icc ((3 / 4 : ℝ) * (1 / 4096)) 1,
        |rlKernel (1 - 1 / 2) t - soeSurrogate s ν t| ≤ 1 / 4) ∧
      (∑ i ∈ (Finset.Icc 1 8).attach,
        complementaryKernel benchmarkGradedGrid (1 / 2) 8 i.1 (by decide) le_rfl
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError benchmarkGradedGrid (1 / 2) s ν v i.1
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2|) ≤
        (30345579 / 8 : ℝ) * (benchmarkGradedGrid.maxStep ^ 2 + 1 / 4) := by
  intro v
  obtain ⟨_, _, hSOE_ex⟩ := soeApproximation_exists
  obtain ⟨Nq, s, ν, hNq, hs, hν, herr, _⟩ :=
    hSOE_ex (1 / 2) (1 / 4) ((3 / 4 : ℝ) * (1 / 4096)) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Nq, s, ν, hNq, hs, hν, herr, ?_⟩
  let v' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)
  let v'' : ℝ → ℝ := fun t ↦ -(1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ)
  let v3 : ℝ → ℝ := fun t ↦ (3 / 8 : ℝ) * t ^ (-5 / 2 : ℝ)
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hv1 : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t ht ↦ by
    have h := Real.hasDerivAt_rpow_const (x := t) (p := (1 / 2 : ℝ)) (Or.inl ht.1.ne')
    convert h using 1; dsimp [v']; norm_num
  have hv2 : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt v' (v'' t) t := fun t ht ↦ by
    have h :=
      (Real.hasDerivAt_rpow_const (x := t) (p := (-1 / 2 : ℝ)) (Or.inl ht.1.ne')).const_mul
        (1 / 2 : ℝ)
    convert h using 1; dsimp [v'']; norm_num; ring
  have hv3 : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt v'' (v3 t) t := fun t ht ↦ by
    have h :=
      (Real.hasDerivAt_rpow_const (x := t) (p := (-3 / 2 : ℝ)) (Or.inl ht.1.ne')).const_mul
        (-(1 / 4 : ℝ))
    convert h using 1; dsimp [v3]; norm_num; ring
  have hv3_cont : ContinuousOn v3 (Ioc (0 : ℝ) 1) :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ Ioc 0 1) ↦ Or.inl ht.1.ne').const_mul _
  have hv'_bd : ∀ t ∈ Ioc (0 : ℝ) 1, |v' t| ≤ (3 / 4 : ℝ) * (1 + t ^ ((1 / 2 : ℝ) - 1)) :=
    fun t ht ↦ by
      rw [show ((1 / 2 : ℝ) - 1) = -1 / 2 by norm_num, abs_of_pos
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _))]
      have hnn : 0 ≤ t ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ht.1.le _
      linarith
  have hv3_bd : ∀ s ∈ Ioc (0 : ℝ) 1, |v3 s| ≤ (3 / 4 : ℝ) * (1 + s ^ ((1 / 2 : ℝ) - 3)) :=
    fun s hs ↦ by
      rw [show ((1 / 2 : ℝ) - 3) = -5 / 2 by norm_num, abs_of_pos
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hs.1 _))]
      have hnn : 0 ≤ s ^ (-5 / 2 : ℝ) := Real.rpow_nonneg hs.1.le _
      linarith
  have hSOE_all : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ 8),
      ∀ t ∈ Icc ((1 - offsetParam (1 / 2)) * benchmarkGradedGrid.localStep i hi1 hik)
        (benchmarkGradedGrid.shiftedTimeLevel (offsetParam (1 / 2)) i hi1 hik),
      |rlKernel (1 - 1 / 2) t - soeSurrogate s ν t| ≤ 1 / 4 := by
    intro i hi1 hik t ht
    have hθ : (1 - offsetParam (1 / 2)) = 3 / 4 := by norm_num [offsetParam_def]
    have hstep : (1 / 4096 : ℝ) ≤ benchmarkGradedGrid.localStep i hi1 hik := by
      rw [benchmarkGradedGrid_def, NonuniformTimeGrid.localStep_def, gradedTimeGrid_timeLevel,
        gradedTimeGrid_timeLevel]
      have hi_ge : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub hi1]; simp
      rw [hcast, one_mul, one_mul, Real.rpow_ofNat, Real.rpow_ofNat]
      have hpoly : (1 : ℝ) ≤ (i : ℝ) ^ 4 - ((i : ℝ) - 1) ^ 4 := by
        have hu : (0 : ℝ) ≤ (i : ℝ) - 1 := by linarith
        have hexp : (i : ℝ) ^ 4 - ((i : ℝ) - 1) ^ 4 =
            4 * ((i : ℝ) - 1) ^ 3 + 6 * ((i : ℝ) - 1) ^ 2 + 4 * ((i : ℝ) - 1) + 1 := by ring
        rw [hexp]
        have h3 : (0 : ℝ) ≤ ((i : ℝ) - 1) ^ 3 := pow_nonneg hu 3
        have h2 : (0 : ℝ) ≤ ((i : ℝ) - 1) ^ 2 := sq_nonneg _
        linarith
      calc (1 / 4096 : ℝ) ≤ ((i : ℝ) ^ 4 - ((i : ℝ) - 1) ^ 4) / 4096 := by linarith
        _ = ((i : ℝ) / 8) ^ 4 - (((i : ℝ) - 1) / 8) ^ 4 := by ring
    have ht_hi : benchmarkGradedGrid.shiftedTimeLevel (offsetParam (1 / 2)) i hi1 hik ≤ 1 :=
      (benchmarkGradedGrid.shiftedTimeLevel_lt_timeLevel (offsetParam (1 / 2)) i hi1 hik
        (offsetParam_pos (by norm_num))).le.trans (benchmarkGradedGrid.timeLevel_le_T i hik)
    refine herr t ⟨?_, ht.2.trans ht_hi⟩
    rw [hθ] at ht; linarith [ht.1, hstep]
  have hopt := theorem24_optimal_grading benchmarkGradedGrid benchmarkGradedGrid_satisfies_M1
    benchmarkGradedGrid_satisfies_M2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (2 : ℝ) / (1 / 2) ≤ 4) hv_cont hv1 hv2 hv3 hv3_cont hv'_bd hv3_bd
    8 (by decide) le_rfl hSOE_all
  refine hopt.trans_eq ?_
  have h4pow : (4 : ℝ) ^ (4 : ℝ) = 256 := by
    rw [Real.rpow_ofNat]; norm_num
  have h1_4 : (1 : ℝ) ^ (4 : ℝ) = 1 := Real.one_rpow 4
  have h1_half : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow (1 / 2)
  rw [h4pow, h1_4, h1_half]
  norm_num

end GradedConsistency

end

end Papers.arxiv_2605_01305
