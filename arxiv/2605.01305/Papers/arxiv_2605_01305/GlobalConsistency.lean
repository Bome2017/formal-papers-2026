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
public import Papers.arxiv_2605_01305.GlobalConsistencyHelpers
public import Papers.arxiv_2605_01305.ShiftedTruncationError

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Fast Consistency Analysis under M1 (Theorem 2.4)

Formalization of the nonuniform global fast Alikhanov consistency estimates of Theorem 2.4
(`\label{err_thm}`) under condition **M1** from Himanshu Kumar Dwivedi, Matthias Ehrhardt, and
Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on
Nonuniform Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2605.01305».theorem24_M1_refined`: refined global fast consistency bound under
  **M1** with $\tau_n^{3 - \alpha}$ scaling.
* `Papers.«arxiv-2605.01305».theorem24_M1`: nonuniform global fast consistency bound under **M1**
  in $\tau_n^3 \tau_{n-1}^{-\alpha}$ form.
* `Papers.«arxiv-2605.01305».theorem24_M1_rpow_sub_two`: corollary under the printed
  $|v'''(s)| \le C_v(1 + s^{\upsilon - 2})$ hypothesis with prefactor $2 C_v$.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3, Theorem 1
  (lines 544–562).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

section Theorem24

/-- Repaired Theorem 2.4 (`\label{err_thm}`), refined nonuniform global consistency bound under
**M1**: for $0 < \alpha < 1$, $\upsilon \in (0, 1)$, $v \in C([0, T]) \cap C^3((0, T])$ satisfying
$|v'(t)| \le C_v(1 + t^{\upsilon - 1})$ and $|v'''(s)| \le C_v(1 + s^{\upsilon - 3})$, and SOE
accuracy $\epsilon$,
$\sum_{i=1}^k \mathsf{C}^{(k-i,k)} |\Upsilon^i[v]| \le
C_v \Bigl(\frac{11}{2}(1 + T^{3-\upsilon})\frac{\tau_1^\upsilon}{\upsilon} +
\frac{77}{8(1 - \alpha)}(1 + T^{3-\upsilon})
\max_{2 \le n \le k} t_n^\alpha t_{n-1}^{\upsilon - 3} \tau_n^{3 - \alpha} +
\frac{121}{8}\Gamma(2 - \alpha) t_k^\alpha \max\{1, t_{k-1}\} \frac{\epsilon}{\upsilon}\Bigr)$.
-/
theorem theorem24_M1_refined {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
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
      Cv * ((11 / 2 : ℝ) * (1 + T ^ (3 - υ)) *
          (G.localStep 1 le_rfl (hk1.trans hkK)) ^ υ / υ +
        ((77 / 8 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) *
          (if hk2 : 2 ≤ k then
            (Finset.Icc 2 k).attach.sup'
              (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
              (fun n ↦ (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
                (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
                  ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
                (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                  ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (3 - α))
          else 0) +
        (121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
          max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) := by
  classical
  have h1K : 1 ≤ K := hk1.trans hkK
  have hT_pos : 0 < T := G.T_pos h1K
  have hv3_int := intervalIntegrable_sq_mul_abs_of_bd hT_pos hυ0 hv3_cont hv3_bd
  have hlem := lemma23_global_refined G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont
    hv3_int hv'_bd k hk1 hkK hSOE
  have hTpow_nn : 0 ≤ 1 + T ^ (3 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg hT_pos.le _)
  have hτ₁_pos : 0 < G.localStep 1 le_rfl h1K := G.localStep_pos 1 le_rfl h1K
  have hCD1 : complementaryKernel G α k 1 hk1 hkK le_rfl hk1 *
      alikhanovKernel G α 1 1 le_rfl h1K le_rfl le_rfl ≤ 1 :=
    complementaryKernel_mul_diag_le_one G hM1 hα0 hα1 k 1 hkK le_rfl hk1
  have hloc1 : complementaryKernel G α k 1 hk1 hkK le_rfl hk1 *
      alikhanovKernel G α 1 1 le_rfl h1K le_rfl le_rfl *
      peanoLocBound G v3 1 le_rfl h1K ≤
      3 * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by
    calc _ ≤ 1 * peanoLocBound G v3 1 le_rfl h1K :=
          mul_le_mul_of_nonneg_right hCD1 (peanoLocBound_nonneg G v3 1 le_rfl h1K)
      _ = peanoLocBound G v3 1 le_rfl h1K := one_mul _
      _ ≤ _ := peanoLocBound_first_le G hυ0 hυ1 h1K hv3_cont hv3_bd
  have hsoe_eq : (121 / 8 : ℝ) * Real.Gamma (2 - α) * (Cv / υ) * (G.timeLevel k hkK) ^ α *
      max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε =
      Cv * ((121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) := by ring
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceDIte]
    let gSup : {n // n ∈ Finset.Icc 2 k} → ℝ := fun n ↦
      (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
        (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
          ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
        (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (3 - α)
    let Msup : ℝ := (Finset.Icc 2 k).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) gSup
    have hMsup_nn : 0 ≤ Msup := by
      have h0 : 0 ≤ gSup ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩⟩ :=
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _)
            (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _))
          (Real.rpow_nonneg (G.localStep_nonneg _ _ _) _)
      exact h0.trans (Finset.le_sup' gSup (Finset.mem_attach _ _))
    have hMsup : ∀ n (hn2 : 2 ≤ n) (hnk : n ≤ k),
        (G.timeLevel n (hnk.trans hkK)) ^ α *
          (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))) ^ (υ - 3) *
          (G.localStep n (by omega) (hnk.trans hkK)) ^ (3 - α) ≤ Msup :=
      fun n hn2 hnk ↦ Finset.le_sup' gSup
        (Finset.mem_attach (Finset.Icc 2 k) ⟨n, Finset.mem_Icc.mpr ⟨hn2, hnk⟩⟩)
    let fl : ℕ → ℝ := fun i ↦
      if hi : 1 ≤ i ∧ i ≤ k then
        complementaryKernel G α k i hk1 hkK hi.1 hi.2 *
          alikhanovKernel G α i i hi.1 (hi.2.trans hkK) hi.1 le_rfl *
          peanoLocBound G v3 i hi.1 (hi.2.trans hkK)
      else 0
    have hloc_split : (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoLocBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)) =
        fl 1 + ∑ n ∈ (Finset.Icc 2 k).attach, fl n.1 := by
      have h1 : (∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl *
          peanoLocBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK)) = ∑ i ∈ Finset.Icc 1 k, fl i := by
        rw [← Finset.sum_attach (Finset.Icc 1 k) fl]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [fl, dite_eq_left (Finset.mem_Icc.mp i.2)]
      have hI1 : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hI2 : Finset.Icc 2 k = Finset.Ico 2 (k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [h1, hI1, hI2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
        ← hI2, ← Finset.sum_attach (Finset.Icc 2 k) fl]
    have hloc_tail : ∑ n ∈ (Finset.Icc 2 k).attach, fl n.1 ≤
        ((33 / 32 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
      have heq : (∑ n ∈ (Finset.Icc 2 k).attach, fl n.1) =
          ∑ n ∈ (Finset.Icc 2 k).attach,
            complementaryKernel G α k n.1 hk1 hkK
                (by have := (Finset.mem_Icc.mp n.2).1; omega) (Finset.mem_Icc.mp n.2).2 *
              alikhanovKernel G α n.1 n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                ((Finset.mem_Icc.mp n.2).2.trans hkK)
                (by have := (Finset.mem_Icc.mp n.2).1; omega) le_rfl *
              peanoLocBound G v3 n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                ((Finset.mem_Icc.mp n.2).2.trans hkK) :=
        Finset.sum_congr rfl fun n _ ↦ by
          have hn' := Finset.mem_Icc.mp n.2
          simp only [fl, dite_eq_left (⟨by omega, hn'.2⟩ : 1 ≤ n.1 ∧ n.1 ≤ k)]
      rw [heq]
      exact loc_tail_bound G hM1 hα0 hα1 hυ1 hCv hv3_cont hv3_bd k hk1 hkK Msup hMsup_nn hMsup
    let hisLeft : ℕ → ℝ := fun i ↦
      if hi : 1 ≤ i ∧ i + 1 ≤ k then
        complementaryKernel G α k i hk1 hkK hi.1 (by omega) *
          alikhanovKernel G α i i hi.1 ((by omega : i ≤ k).trans hkK) hi.1 le_rfl *
          ((5 / 2 : ℝ) * ∫ s in (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans
              ((by omega : i ≤ k).trans hkK)))..(G.timeLevel i ((by omega : i ≤ k).trans hkK)),
            (s - G.timeLevel (i - 1) ((Nat.sub_le i 1).trans
              ((by omega : i ≤ k).trans hkK))) ^ 2 * |v3 s|)
      else 0
    let hisRight : ℕ → ℝ := fun i ↦
      if hi : 1 ≤ i ∧ i + 1 ≤ k then
        complementaryKernel G α k i hk1 hkK hi.1 (by omega) *
          alikhanovKernel G α i i hi.1 ((by omega : i ≤ k).trans hkK) hi.1 le_rfl *
          ((5 / 2 : ℝ) * (G.stepRatio i hi.1 (hi.2.trans hkK) /
              (1 + G.stepRatio i hi.1 (hi.2.trans hkK))) *
            ∫ s in (G.timeLevel i ((by omega : i ≤ k).trans hkK))..
              (G.timeLevel (i + 1) (hi.2.trans hkK)),
              (G.timeLevel (i + 1) (hi.2.trans hkK) - s) ^ 2 * |v3 s|)
      else 0
    have hhis_split : (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)) =
        (hisLeft 1 + ∑ i ∈ (Finset.Icc 2 (k - 1)).attach, hisLeft i.1) +
          ∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisRight i.1 := by
      have hpt : (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
          alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
            (Finset.mem_Icc.mp i.2).1 le_rfl *
          peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
            ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)) =
          (∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisLeft i.1) +
            ∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisRight i.1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hi := Finset.mem_Icc.mp i.2
          have hik1 : i.1 + 1 ≤ k := by omega
          simp only [hisLeft, hisRight, dite_eq_left (⟨hi.1, hik1⟩ : 1 ≤ i.1 ∧ i.1 + 1 ≤ k),
            peanoHisRefined_def]
          ring
      have hleft_split : ∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisLeft i.1 =
          hisLeft 1 + ∑ i ∈ (Finset.Icc 2 (k - 1)).attach, hisLeft i.1 := by
        rw [Finset.sum_attach (Finset.Icc 1 (k - 1)) hisLeft,
          Finset.sum_attach (Finset.Icc 2 (k - 1)) hisLeft]
        have hI1 : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have hI2 : Finset.Icc 2 (k - 1) = Finset.Ico 2 k := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI1, hI2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k)]
      rw [hpt, hleft_split]
    have hhis_left1 : hisLeft 1 ≤
        (5 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by
      simp only [hisLeft, dite_eq_left (⟨le_rfl, hk2⟩ : 1 ≤ 1 ∧ 1 + 1 ≤ k)]
      have ht0 : G.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans h1K) = 0 :=
        (G.timeLevel_congr (Nat.sub_self 1) _ (Nat.zero_le K)).trans G.timeLevel_zero
      have ht1 : G.timeLevel 1 h1K = G.localStep 1 le_rfl h1K := by
        simp only [G.localStep_def, ht0, sub_zero]
      have hint_le := integral_first_sq_mul_abs_le hT_pos hυ0 (by linarith : υ < 3) hv3_cont
        hv3_bd hτ₁_pos.le (G.localStep_le_T 1 le_rfl h1K)
      have hint_nn : 0 ≤ (5 / 2 : ℝ) * ∫ s in (0 : ℝ)..(G.localStep 1 le_rfl h1K),
          s ^ 2 * |v3 s| :=
        mul_nonneg (by norm_num)
          (intervalIntegral.integral_nonneg hτ₁_pos.le fun _ _ ↦ by positivity)
      simp only [ht0, ht1, sub_zero]
      calc _ ≤ 1 * ((5 / 2 : ℝ) * ∫ s in (0 : ℝ)..(G.localStep 1 le_rfl h1K), s ^ 2 * |v3 s|) :=
            mul_le_mul_of_nonneg_right hCD1 hint_nn
        _ = (5 / 2 : ℝ) * ∫ s in (0 : ℝ)..(G.localStep 1 le_rfl h1K), s ^ 2 * |v3 s| := one_mul _
        _ ≤ (5 / 2 : ℝ) * (Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ) :=
            mul_le_mul_of_nonneg_left hint_le (by norm_num)
        _ = _ := by ring
    have hhis_left_tail : ∑ i ∈ (Finset.Icc 2 (k - 1)).attach, hisLeft i.1 ≤
        ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
      have heq : (∑ i ∈ (Finset.Icc 2 (k - 1)).attach, hisLeft i.1) =
          ∑ i ∈ (Finset.Icc 2 (k - 1)).attach,
            complementaryKernel G α k i.1 hk1 hkK
                (by have := (Finset.mem_Icc.mp i.2).1; omega)
                ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
              alikhanovKernel G α i.1 i.1 (by have := (Finset.mem_Icc.mp i.2).1; omega)
                (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
                (by have := (Finset.mem_Icc.mp i.2).1; omega) le_rfl *
              ((5 / 2 : ℝ) * ∫ s in
                (G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
                  (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
                (G.timeLevel i.1
                  (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)),
                (s - G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
                  (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK))) ^ 2 *
                  |v3 s|) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hi := Finset.mem_Icc.mp i.2
          simp only [hisLeft, dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ i.1 ∧ i.1 + 1 ≤ k)]
      rw [heq]
      exact hisLeft_tail_bound G hM1 hα0 hα1 hυ1 hCv hv3_cont hv3_bd k hk1 hkK Msup hMsup_nn hMsup
    have hhis_right : ∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisRight i.1 ≤
        ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
      have heq : (∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisRight i.1) =
          ∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
            complementaryKernel G α k i.1 hk1 hkK
                (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
              alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
                (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
                (Finset.mem_Icc.mp i.2).1 le_rfl *
              ((5 / 2 : ℝ) * (G.stepRatio i.1 (Finset.mem_Icc.mp i.2).1
                    ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) /
                  (1 + G.stepRatio i.1 (Finset.mem_Icc.mp i.2).1
                    ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK))) *
                ∫ s in
                  (G.timeLevel i.1
                    (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK))..
                  (G.timeLevel (i.1 + 1)
                    ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)),
                  (G.timeLevel (i.1 + 1)
                    ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) - s) ^
                      2 * |v3 s|) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hi := Finset.mem_Icc.mp i.2
          simp only [hisRight, dite_eq_left (⟨hi.1, by omega⟩ : 1 ≤ i.1 ∧ i.1 + 1 ≤ k)]
      rw [heq]
      exact hisRight_bound G hM1 hα0 hα1 hυ1 hCv hv3_cont hv3_bd k hk1 hkK Msup hMsup_nn hMsup
    have hfl1 : fl 1 ≤ 3 * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by
      simp only [fl, dite_eq_left (⟨le_rfl, hk1⟩ : 1 ≤ 1 ∧ 1 ≤ k)]; exact hloc1
    have hconst_le : (253 / 32 : ℝ) ≤ 77 / 8 := by norm_num
    have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
    have htail_comb : ((33 / 32 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup +
        ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup +
        ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup ≤
        ((77 / 8 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
      rw [show ((33 / 32 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup +
          ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup +
          ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup =
          ((253 / 32 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup by ring]
      gcongr
    have hfirst : fl 1 + hisLeft 1 ≤
        (11 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by
      calc fl 1 + hisLeft 1
          ≤ 3 * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ +
            (5 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ :=
            add_le_add hfl1 hhis_left1
        _ = (11 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by ring
    rw [hloc_split, hhis_split, hsoe_eq] at hlem
    calc _ ≤ (fl 1 + hisLeft 1) +
            (∑ n ∈ (Finset.Icc 2 k).attach, fl n.1 +
              ∑ i ∈ (Finset.Icc 2 (k - 1)).attach, hisLeft i.1 +
              ∑ i ∈ (Finset.Icc 1 (k - 1)).attach, hisRight i.1) +
            Cv * ((121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
              max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) :=
          hlem.trans_eq (by ring)
      _ ≤ (11 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ +
            ((77 / 8 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup +
            Cv * ((121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
              max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) :=
          add_le_add (add_le_add hfirst ((add_le_add (add_le_add hloc_tail hhis_left_tail)
            hhis_right).trans htail_comb)) le_rfl
      _ = _ := by dsimp only [Msup, gSup]; ring
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    simp only [hk2, ↓reduceDIte, mul_zero, add_zero]
    have hloc_only : (∑ i ∈ (Finset.Icc 1 1).attach,
        complementaryKernel G α 1 i.1 le_rfl hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoLocBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)) =
        complementaryKernel G α 1 1 le_rfl hkK le_rfl le_rfl *
          alikhanovKernel G α 1 1 le_rfl hkK le_rfl le_rfl *
          peanoLocBound G v3 1 le_rfl hkK :=
      Finset.sum_eq_single ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
        (fun x _ hx ↦ absurd (Subtype.ext
          (le_antisymm (Finset.mem_Icc.mp x.2).2 (Finset.mem_Icc.mp x.2).1)) hx)
        (fun h ↦ absurd (Finset.mem_attach _ _) h)
    have hhis_zero : (∑ i ∈ (Finset.Icc 1 (1 - 1)).attach,
        complementaryKernel G α 1 i.1 le_rfl hkK
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le 1 1)) *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le 1 1)).trans hkK)
          (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ 1).trans hkK)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ False.elim (by have := Finset.mem_Icc.mp i.2; omega)
    rw [hloc_only, hhis_zero, add_zero, hsoe_eq] at hlem
    have hfirst_up : 3 * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ ≤
        (11 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ := by
      have hnn : 0 ≤ Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ := by
        positivity
      calc 3 * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ
          = 3 * (Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ) := by ring
        _ ≤ (11 / 2 : ℝ) *
            (Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ) := by linarith
        _ = (11 / 2 : ℝ) * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl hkK) ^ υ / υ := by
            ring
    have hcomb := hlem.trans (add_le_add (hloc1.trans hfirst_up) le_rfl)
    exact hcomb.trans_eq (by ring)

/-- Repaired Theorem 2.4 (`\label{err_thm}`), nonuniform global consistency bound under **M1**
in the printed $\tau_n^3 \tau_{n-1}^{-\alpha}$ form. -/
theorem theorem24_M1 {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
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
      Cv * ((11 / 2 : ℝ) * (1 + T ^ (3 - υ)) *
          (G.localStep 1 le_rfl (hk1.trans hkK)) ^ υ / υ +
        ((231 / 16 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) *
          (if hk2 : 2 ≤ k then
            (Finset.Icc 2 k).attach.sup'
              (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
              (fun n ↦ (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
                (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
                  ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
                (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                  ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 3 *
                (G.localStep (n.1 - 1) (by have := (Finset.mem_Icc.mp n.2).1; omega)
                  ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (-α))
          else 0) +
        (121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
          max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) := by
  have href := theorem24_M1_refined G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont
    hv'_bd hv3_bd k hk1 hkK hSOE
  refine href.trans ?_
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceDIte]
    let g₁ : {n // n ∈ Finset.Icc 2 k} → ℝ := fun n ↦
      (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
        (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
          ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
        (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (3 - α)
    let g₂ : {n // n ∈ Finset.Icc 2 k} → ℝ := fun n ↦
      (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
        (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
          ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
        (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 3 *
        (G.localStep (n.1 - 1) (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (-α)
    let S₂ := (Finset.Icc 2 k).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) g₂
    have hsup : (Finset.Icc 2 k).attach.sup'
        (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) g₁ ≤ (3 / 2 : ℝ) * S₂ := by
      refine Finset.sup'_le _ _ fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp n.2
      have hn1 : 1 ≤ n.1 := by omega
      have hnK : n.1 ≤ K := hn'.2.trans hkK
      have hnm1_1 : 1 ≤ n.1 - 1 := by omega
      have hnm1K : n.1 - 1 ≤ K := (Nat.sub_le n.1 1).trans hnK
      have hm1 := localStep_le_three_halves_succ hM1 (n.1 - 1) hnm1_1 (by omega : n.1 - 1 + 1 ≤ K)
      rw [localStep_congr G (Nat.sub_add_cancel hn1) _ _ hn1 hnK] at hm1
      let τn := G.localStep n.1 hn1 hnK
      let τnm1 := G.localStep (n.1 - 1) hnm1_1 hnm1K
      have hτn_pos := G.localStep_pos n.1 hn1 hnK
      have hτnm1_pos := G.localStep_pos (n.1 - 1) hnm1_1 hnm1K
      have hrpow_neg : ((3 / 2 : ℝ) * τn) ^ (-α) ≤ τnm1 ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hτnm1_pos hm1 (by linarith)
      rw [Real.mul_rpow (by norm_num) hτn_pos.le] at hrpow_neg
      have hpow_32 : (3 / 2 : ℝ) ^ α ≤ 3 / 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hα1.le
      have hinv_32 : (3 / 2 : ℝ) ^ α * (3 / 2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      have hstep_neg : τn ^ (-α) ≤ (3 / 2 : ℝ) * τnm1 ^ (-α) := by
        calc τn ^ (-α) = (3 / 2 : ℝ) ^ α * ((3 / 2 : ℝ) ^ (-α) * τn ^ (-α)) := by
              rw [← mul_assoc, hinv_32, one_mul]
          _ ≤ (3 / 2 : ℝ) * τnm1 ^ (-α) :=
              mul_le_mul hpow_32 hrpow_neg (by positivity) (by norm_num)
      have hsplit : τn ^ (3 - α) = τn ^ 3 * τn ^ (-α) := by
        dsimp only [τn]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hτn_pos]
        congr 1
      have hterm : g₁ n ≤ (3 / 2 : ℝ) * g₂ n := by
        dsimp only [g₁, g₂]
        rw [show (G.localStep n.1 _ hnK) ^ (3 - α) = τn ^ 3 * τn ^ (-α) from hsplit]
        have hpref_nn : 0 ≤ (G.timeLevel n.1 hnK) ^ α *
            (G.timeLevel (n.1 - 1) hnm1K) ^ (υ - 3) :=
          mul_nonneg (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _)
            (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _)
        have hstep_mul := mul_le_mul_of_nonneg_left hstep_neg (pow_nonneg hτn_pos.le 3)
        calc (G.timeLevel n.1 hnK) ^ α * (G.timeLevel (n.1 - 1) hnm1K) ^ (υ - 3) *
              (τn ^ 3 * τn ^ (-α))
            ≤ (G.timeLevel n.1 hnK) ^ α * (G.timeLevel (n.1 - 1) hnm1K) ^ (υ - 3) *
              (τn ^ 3 * ((3 / 2 : ℝ) * τnm1 ^ (-α))) :=
              mul_le_mul_of_nonneg_left hstep_mul hpref_nn
          _ = (3 / 2 : ℝ) * ((G.timeLevel n.1 hnK) ^ α *
                (G.timeLevel (n.1 - 1) hnm1K) ^ (υ - 3) * τn ^ 3 * τnm1 ^ (-α)) := by ring
      exact hterm.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' g₂ hn) (by norm_num))
    have hT_nn : 0 ≤ 1 + T ^ (3 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg G.T_nonneg _)
    have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hmid : ((77 / 8 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) *
        ((Finset.Icc 2 k).attach.sup'
          (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) g₁) ≤
        ((231 / 16 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) * S₂ := by
      calc _ ≤ ((77 / 8 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) * ((3 / 2 : ℝ) * S₂) :=
            mul_le_mul_of_nonneg_left hsup (by positivity)
        _ = ((231 / 16 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) * S₂ := by ring
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hmid) le_rfl) hCv.le
  · simp only [hk2, ↓reduceDIte, mul_zero, add_zero, le_rfl]

/-- Printed $t^{\upsilon - 2}$ corollary of Theorem 2.4 under **M1**: replacing
$|v'''(s)| \le C_v(1 + s^{\upsilon - 3})$ by $|v'''(s)| \le C_v(1 + s^{\upsilon - 2})$ holds
with prefactor $2 C_v$ via `rpow_sub_two_le_two_mul_rpow_sub_three`. -/
theorem theorem24_M1_rpow_sub_two {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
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
      (2 * Cv) * ((11 / 2 : ℝ) * (1 + T ^ (3 - υ)) *
          (G.localStep 1 le_rfl (hk1.trans hkK)) ^ υ / υ +
        ((231 / 16 : ℝ) / (1 - α)) * (1 + T ^ (3 - υ)) *
          (if hk2 : 2 ≤ k then
            (Finset.Icc 2 k).attach.sup'
              (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
              (fun n ↦ (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ α *
                (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans
                  ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 3) *
                (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                  ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 3 *
                (G.localStep (n.1 - 1) (by have := (Finset.mem_Icc.mp n.2).1; omega)
                  ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (-α))
          else 0) +
        (121 / 8 : ℝ) * Real.Gamma (2 - α) * (G.timeLevel k hkK) ^ α *
          max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * (ε / υ)) := by
  have hv'_bd2 : ∀ t ∈ Ioc 0 T, |v' t| ≤ (2 * Cv) * (1 + t ^ (υ - 1)) := fun t ht ↦
    (hv'_bd t ht).trans (by
      have hnn : 0 ≤ 1 + t ^ (υ - 1) := add_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)
      linarith [mul_nonneg hCv.le hnn])
  have hv3_bd2 : ∀ s ∈ Ioc 0 T, |v3 s| ≤ (2 * Cv) * (1 + s ^ (υ - 3)) := fun s hs ↦
    (hv3_bd s hs).trans ((mul_le_mul_of_nonneg_left
      (rpow_sub_two_le_two_mul_rpow_sub_three hs.1 hυ1) hCv.le).trans_eq (by ring))
  exact theorem24_M1 G hM1 hα0 hα1 hυ0 hυ1 (by linarith : 0 < 2 * Cv) hv_cont hv1 hv2 hv3
    hv3_cont hv'_bd2 hv3_bd2 k hk1 hkK hSOE

end Theorem24

end

end Papers.arxiv_2605_01305
