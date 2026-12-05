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

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_01305.FastAlikhanov
public import Papers.arxiv_2605_01305.ShiftedTruncationError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled Source Discrepancies and Counterexamples (`arXiv:2605.01305`)

Machine-verified counterexamples on genuine canonical carriers (`NonuniformTimeGrid`,
`MeshStepRatioBound`, `MeshGradedRegularity`, `MeasureTheory.caputoDeriv`, and smooth real
functions) for six mathematical discrepancies in Himanshu Kumar Dwivedi, Matthias Ehrhardt, and
Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on
Nonuniform Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>), reusing the canonical
discrete kernels, SOE operators, and truncation errors from `AlikhanovKernels.lean`,
`ComplementaryKernels.lean`, `FastAlikhanov.lean`, and `ShiftedTruncationError.lean`.

## Main declarations

* `Papers.«arxiv-2605.01305».soeHistoryPrinted`, `Papers.«arxiv-2605.01305».soeHistoryTrue`:
  printed unshifted vs. true shifted SOE history integrals for Section 2.2.3.
* `Papers.«arxiv-2605.01305».erratum4GridA`, `Papers.«arxiv-2605.01305».erratum4GridB`:
  explicit 3-step nonuniform grids satisfying **M2** while violating **M1**.
* `Papers.«arxiv-2605.01305».erratum_lemma21b_printed_counterexample`: counterexample to the
  printed lower bound in Lemma 2.1(b) (undifferentiated $\omega_{1-\alpha}$ in the subtracted
  integral and out-of-range index $\rho_k$ at $k = K_t$) on uniform meshes satisfying **M1** and
  **M2**, alongside the positive contrast with $\frac{\mathrm{d}}{\mathrm{d}s}\omega_{1-\alpha}$.
* `Papers.«arxiv-2605.01305».erratum_soehistory_counterexample`: counterexample to the unshifted
  SOE history definition $\mathcal{V}_{\mathrm{his}}^l(t_k)$ anchored at $t_{k-\theta}$ rather
  than $t_{k+1-\theta}$, plus the $\tau_{n-1} \neq \tau_{n+1}$ recurrence-exponent mismatch on
  a quadratic graded mesh.
* `Papers.«arxiv-2605.01305».erratum_prefactor_counterexample`: exact evaluation on $T = 1$ and
  refutation of the un-prefactored global consistency bound in Theorem 2.5 on a uniform
  ($\gamma = 1$) mesh satisfying **M1** and **M2**.
* `Papers.«arxiv-2605.01305».erratum_theorem25_m1_counterexample`: explicit 3-step meshes
  satisfying **M2** while violating **M1** ($\rho_1 = 8$ and $\rho_1 = 16$), where discrete
  kernel dominance and monotonicity fail and the complementary kernel $\mathsf{C}^{(1,3)}$
  becomes strictly negative.
* `Papers.«arxiv-2605.01305».erratum_example32_dimension_and_ansatz_counterexample`: counterexample
  to the zero-initial-value hard-constraint ansatz on $\Omega = [0, 1]$ with nonzero initial
  datum $v_0(x) = \sin(\pi x)$, plus the 2D-vs-1D exact-solution mismatch in Example 3.2.
* `Papers.«arxiv-2605.01305».erratum_example33_traveling_wave_counterexample`: exact derivative
  evaluation at $(0, 0)$ refuting the printed PDE sign/operator, parameter condition $\rho = 1$
  vs $\rho > 1$, and 2D wave-speed scaling in Example 3.3 and Table 2.
* `Papers.«arxiv-2605.01305».erratum_alikhanovA_and_lemma21a_counterexample`: counterexample on
  $T = 2, K = 2$ ($\alpha = 1/2$) refuting the lower integration limit $t_n$ in
  $\mathbf{a}^{(k-n,k)}$ (`arXiv_preprint.tex`, line 379) and the index range / kernel argument
  in Lemma 2.1(a) (`\label{main_a}`, lines 408–409).

## Source correspondence

* `arXiv_preprint.tex`:
  - Section 2.2.2, Eq. (8) (line 379) and Lemma 2.1(a) (`\label{main_a}`, lines 408–409):
    `erratum_alikhanovA_and_lemma21a_counterexample`.
  - Section 2.2.2, Lemma 2.1(b) (`\label{monotone}`, lines 413–419):
    `erratum_lemma21b_printed_counterexample`.
  - Section 2.2.3, Eqs. (14)–(17) (`\label{eq5.1_P4}`, `\label{eq5.2_P4}`, `\label{recursive_1}`,
    lines 457–489): `erratum_soehistory_counterexample`.
  - Section 2.2.3, Eq. (12) (`\label{p_des2}`, lines 501–506) and Theorem 2.5 (`\label{err_thm2}`,
    lines 569–585): `erratum_prefactor_counterexample`, `erratum_theorem25_m1_counterexample`.
  - Section 2.4 Eq. (21) (`\label{ansatz}`, lines 686–689) and Section 3.1 Example 3.2
    (lines 1308–1319): `erratum_example32_dimension_and_ansatz_counterexample`.
  - Section 3.1 Example 3.3 (`\label{unknown_prb}`, lines 1468–1478) and Table 2
    (`\label{tab:analytical_solutions}`, lines 1486–1502):
    `erratum_example33_traveling_wave_counterexample`.
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set

/-! ### 1. Printed vs. True SOE History Integrals -/

/-- Printed SOE history integral $\mathcal{V}_{\mathrm{his}}^l(t_k) =
\int_0^{t_k} e^{-s(t_{k-\theta} - \xi)} v'(\xi)\,\mathrm{d}\xi$ anchored at $t_{k-\theta}$. -/
noncomputable def soeHistoryPrinted {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α s : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  ∫ ξ in (0 : ℝ)..(G.timeLevel k hkK),
    Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ)) * deriv v ξ

/-- Definitional unfolding of `soeHistoryPrinted`. -/
theorem soeHistoryPrinted_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α s : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    soeHistoryPrinted G α s v k hk1 hkK =
      ∫ ξ in (0 : ℝ)..(G.timeLevel k hkK),
        Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ)) * deriv v ξ := by
  rfl

/-- True SOE history integral $\int_0^{t_{k-1}} e^{-s(t_{k-\theta} - \xi)} v'(\xi)\,\mathrm{d}\xi$
over $[0, t_{k-1}]$ anchored at $t_{k-\theta}$. -/
noncomputable def soeHistoryTrue {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α s : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  ∫ ξ in (0 : ℝ)..(G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)),
    Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ)) * deriv v ξ

/-- Definitional unfolding of `soeHistoryTrue`. -/
theorem soeHistoryTrue_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α s : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    soeHistoryTrue G α s v k hk1 hkK =
      ∫ ξ in (0 : ℝ)..(G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)),
        Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ)) * deriv v ξ := by
  rfl

/-! ### 2. Private Analytical Helpers for Exact Integral and Derivative Evaluations -/

private lemma complementaryKernel_pred {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    complementaryKernel G α k (k - 1) (by omega) hkK (by omega) (Nat.sub_le k 1) =
      (alikhanovKernel G α k k (by omega) hkK (by omega) le_rfl -
        alikhanovKernel G α k (k - 1) (by omega) hkK (by omega) (Nat.sub_le k 1)) /
        (alikhanovKernel G α (k - 1) (k - 1) (by omega) ((Nat.sub_le k 1).trans hkK)
            (by omega) le_rfl *
          alikhanovKernel G α k k (by omega) hkK (by omega) le_rfl) := by
  have hk1 : 1 ≤ k := by omega
  have hkm1_1 : 1 ≤ k - 1 := by omega
  have hkm1_succ : (k - 1) + 1 ≤ k := by omega
  have h1 := complementaryKernel_offDiag G α k (k - 1) hk1 hkK hkm1_1 hkm1_succ
  have hC := complementaryKernel_congr G α rfl rfl hk1 hkK hkm1_1 (Nat.sub_le k 1)
    hk1 hkK hkm1_1 (Nat.le_of_succ_le hkm1_succ)
  have hidx : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hIcc : Finset.Icc ((k - 1) + 1) k = {k} := by rw [hidx]; exact Finset.Icc_self k
  have hmem : k ∈ Finset.Icc ((k - 1) + 1) k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have huniv : (Finset.Icc ((k - 1) + 1) k).attach = {⟨k, hmem⟩} := by
    ext ⟨x, hx⟩
    have hx_eq : x = k := by rw [hIcc, Finset.mem_singleton] at hx; exact hx
    subst hx_eq; simp
  rw [hC, h1, huniv, Finset.sum_singleton]
  have hD1 : alikhanovKernel G α k ((k - 1) + 1) (by omega) hkK (Nat.le_add_left 1 (k - 1))
      (Finset.mem_Icc.mp hmem).1 = alikhanovKernel G α k k hk1 hkK hk1 le_rfl :=
    alikhanovKernel_congr G α rfl hidx _ _ _ _ _ _ _ _
  have hD2 : alikhanovKernel G α k (k - 1) (by omega) hkK hkm1_1 (by omega) =
      alikhanovKernel G α k (k - 1) (by omega) hkK (by omega) (Nat.sub_le k 1) :=
    alikhanovKernel_congr G α rfl rfl _ _ _ _ _ _ _ _
  have hD3 : alikhanovKernel G α (k - 1) (k - 1) hkm1_1
      ((Nat.le_of_succ_le hkm1_succ).trans hkK) hkm1_1 le_rfl =
      alikhanovKernel G α (k - 1) (k - 1) (by omega) ((Nat.sub_le k 1).trans hkK)
        (by omega) le_rfl :=
    alikhanovKernel_congr G α rfl rfl _ _ _ _ _ _ _ _
  have hCdiag : complementaryKernel G α k k hk1 hkK (by omega) (Finset.mem_Icc.mp hmem).2 =
      1 / alikhanovKernel G α k k hk1 hkK hk1 le_rfl := by
    rw [complementaryKernel_congr G α rfl rfl hk1 hkK _ _ hk1 hkK hk1 le_rfl,
      complementaryKernel_diag]
  rw [hD1, hD2, hD3, hCdiag]; ring

private lemma sqrt_mul_lt_of_sq_lt (a b c : ℝ) (ha : 0 ≤ a)
    (hsq : c ^ 2 < a ^ 2 * b) : c < a * Real.sqrt b := by
  have hb : 0 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hsq' : c ^ 2 < (a * Real.sqrt b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hb]; exact hsq
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ha (Real.sqrt_nonneg b)) hsq'

private lemma sqrt_div_sq (x n d : ℝ) (hd : 0 < d) (hn : 0 ≤ n) (h : x = n / d ^ 2) :
    Real.sqrt x = Real.sqrt n / d := by
  rw [h, Real.sqrt_div hn, Real.sqrt_sq hd.le]

private lemma deriv_const_mul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ c * y ^ n) x = c * (↑n * x ^ (n - 1)) := by
  have h : HasDerivAt (fun y : ℝ ↦ c * y ^ n) (c * (↑n * x ^ (n - 1))) x := by
    simpa using ((hasDerivAt_id x).pow n).const_mul c
  exact h.deriv

private lemma rlKernel_half_eq {x : ℝ} (hx : 0 < x) :
    rlKernel (1 - 1 / 2) x = 1 / (Real.sqrt x * Real.sqrt Real.pi) := by
  rw [rlKernel_def, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring

private lemma hasDerivAt_sub_const_id (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c - x) (-1) s := by
  have h : HasDerivAt (fun x : ℝ ↦ c + -x) (0 + -1) s :=
    (hasDerivAt_const s c).add (hasDerivAt_id s).neg
  simpa only [← sub_eq_add_neg, zero_sub] using h

private lemma continuousOn_rlKernel_half_sub {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ContinuousOn (fun s ↦ rlKernel (1 - 1 / 2) (c - s)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  refine ContinuousOn.congr ?_ fun s hs ↦ rlKernel_half_eq (sub_pos.mpr (hs.2.trans_lt hbc))
  refine continuousOn_const.div ?_ fun s hs ↦ ?_
  · exact ((continuousOn_const.sub continuousOn_id).sqrt).mul continuousOn_const
  · exact mul_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr (hs.2.trans_lt hbc))).ne'
      (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma integral_rlKernel_half_sub {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∫ s in a..b, rlKernel (1 - 1 / 2) (c - s) =
      2 * (Real.sqrt (c - a) - Real.sqrt (c - b)) / Real.sqrt Real.pi := by
  let F : ℝ → ℝ := fun s ↦ -2 * Real.sqrt (c - s) / Real.sqrt Real.pi
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F (rlKernel (1 - 1 / 2) (c - s)) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hcs : 0 < c - s := sub_pos.mpr (hs.2.trans_lt hbc)
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (c - x)) (-1 / (2 * Real.sqrt (c - s))) s :=
      (hasDerivAt_sub_const_id c s).sqrt hcs.ne'
    have h3 : HasDerivAt F ((-2 * (-1 / (2 * Real.sqrt (c - s)))) / Real.sqrt Real.pi) s :=
      (h2.const_mul (-2)).div_const (Real.sqrt Real.pi)
    rw [rlKernel_half_eq hcs]
    convert h3 using 1
    have hsq : Real.sqrt (c - s) ≠ 0 := (Real.sqrt_pos.mpr hcs).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_rlKernel_half_sub hab hbc).intervalIntegrable]
  dsimp only [F]; ring

private lemma integral_rlKernel_half_to_endpoint {a c : ℝ} (hac : a ≤ c) :
    ∫ s in a..c, rlKernel (1 - 1 / 2) (c - s) =
      2 * Real.sqrt (c - a) / Real.sqrt Real.pi := by
  have hcongr : ∫ s in a..c, rlKernel (1 - 1 / 2) (c - s) =
      ∫ s in a..c, ((c - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • (1 : ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [rlKernel_def, smul_eq_mul, mul_one]; norm_num
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hcongr, intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo,
    ← riemannLiouvilleIntegral_def,
    riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) hac (1 : ℝ),
    smul_eq_mul, mul_one, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, hG32, ← Real.sqrt_eq_rpow]
  ring

private lemma integral_linear_mul_rlKernel_half {a b c m : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∫ s in a..b, (s - m) * rlKernel (1 - 1 / 2) (c - s) =
      ((2 * (c - b) * Real.sqrt (c - b) - 6 * (c - m) * Real.sqrt (c - b)) -
        (2 * (c - a) * Real.sqrt (c - a) - 6 * (c - m) * Real.sqrt (c - a))) /
        (3 * Real.sqrt Real.pi) := by
  let F : ℝ → ℝ := fun s ↦
    (2 * (c - s) * Real.sqrt (c - s) - 6 * (c - m) * Real.sqrt (c - s)) / (3 * Real.sqrt Real.pi)
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F ((s - m) * rlKernel (1 - 1 / 2) (c - s)) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hcs : 0 < c - s := sub_pos.mpr (hs.2.trans_lt hbc)
    have h1 := hasDerivAt_sub_const_id c s
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (c - x)) (-1 / (2 * Real.sqrt (c - s))) s :=
      h1.sqrt hcs.ne'
    have hprod := h1.mul h2
    have hsub := (hprod.const_mul 2).sub (h2.const_mul (6 * (c - m)))
    have hF : HasDerivAt F
        ((2 * ((-1) * Real.sqrt (c - s) + (c - s) * (-1 / (2 * Real.sqrt (c - s)))) -
          6 * (c - m) * (-1 / (2 * Real.sqrt (c - s)))) / (3 * Real.sqrt Real.pi)) s := by
      convert hsub.div_const (3 * Real.sqrt Real.pi) using 1
      ext x; dsimp only [F]; simp only [Pi.sub_apply, Pi.mul_apply]; ring
    rw [rlKernel_half_eq hcs]
    convert hF using 1
    have hsq : Real.sqrt (c - s) ≠ 0 := (Real.sqrt_pos.mpr hcs).ne'
    have hsq_sq : Real.sqrt (c - s) * Real.sqrt (c - s) = c - s := Real.mul_self_sqrt hcs.le
    field_simp
    nlinarith [hsq_sq]
  have hcont : ContinuousOn (fun s ↦ (s - m) * rlKernel (1 - 1 / 2) (c - s)) (uIcc a b) :=
    (continuousOn_id.sub continuousOn_const).mul (continuousOn_rlKernel_half_sub hab hbc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; ring

private lemma alikhanovA_half_self_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {a c τk : ℝ}
    (ha : G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) = a)
    (hc : G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK = c)
    (hτk : G.localStep k hk1 hkK = τk) (hac : a ≤ c) (hck : c ≤ G.timeLevel k hkK) :
    alikhanovA G (1 / 2) k k hk1 hkK hk1 le_rfl =
      (2 * Real.sqrt (c - a) / τk) / Real.sqrt Real.pi := by
  rw [alikhanovA_def]
  simp_rw [shiftedKernel_def]
  rw [ha, hc, hτk, min_eq_right hck, integral_rlKernel_half_to_endpoint hac]; ring

private lemma alikhanovA_half_lt_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) {a b c τn : ℝ}
    (ha : G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)) = a)
    (hb : G.timeLevel n (hnk.trans hkK) = b)
    (hc : G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK = c)
    (hτn : G.localStep n hn1 (hnk.trans hkK) = τn) (hab : a ≤ b) (hbc : b < c) :
    alikhanovA G (1 / 2) k n hk1 hkK hn1 hnk =
      (2 * (Real.sqrt (c - a) - Real.sqrt (c - b)) / τn) / Real.sqrt Real.pi := by
  rw [alikhanovA_def]
  simp_rw [shiftedKernel_def]
  rw [ha, hb, hc, hτn, min_eq_left hbc.le, integral_rlKernel_half_sub hab hbc]; ring

private lemma alikhanovB_half_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n + 1 ≤ k)
    {a b c τn τn1 : ℝ}
    (ha : G.timeLevel (n - 1) ((Nat.sub_le n 1).trans ((Nat.le_of_succ_le hnk).trans hkK)) = a)
    (hb : G.timeLevel n ((Nat.le_of_succ_le hnk).trans hkK) = b)
    (hc : G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK = c)
    (hτn : G.localStep n hn1 ((Nat.le_of_succ_le hnk).trans hkK) = τn)
    (hτn1 : G.localStep (n + 1) (Nat.le_add_left 1 n) (hnk.trans hkK) = τn1)
    (hab : a ≤ b) (hbc : b < c) :
    alikhanovB G (1 / 2) k n hk1 hkK hn1 hnk =
      (2 / (τn * (τn + τn1))) *
        (((2 * (c - b) * Real.sqrt (c - b) - 6 * (c - (a + b) / 2) * Real.sqrt (c - b)) -
          (2 * (c - a) * Real.sqrt (c - a) - 6 * (c - (a + b) / 2) * Real.sqrt (c - a))) /
          (3 * Real.sqrt Real.pi)) := by
  rw [alikhanovB_def]
  simp_rw [shiftedKernel_def]
  rw [ha, hb, hc, hτn, hτn1, integral_linear_mul_rlKernel_half hab hbc]

private lemma integral_sub_mul_deriv_rlKernel_half {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∫ s in a..b, (b - s) * ((1 / 2 : ℝ) * (c - s) ^ (-(1 / 2 : ℝ) - 1) / Real.Gamma (1 - 1 / 2)) =
      ((Real.sqrt (c - a) + (c - b) / Real.sqrt (c - a)) -
        (Real.sqrt (c - b) + (c - b) / Real.sqrt (c - b))) / Real.sqrt Real.pi := by
  let F : ℝ → ℝ := fun s ↦ -(Real.sqrt (c - s) + (c - b) / Real.sqrt (c - s)) / Real.sqrt Real.pi
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F
      ((b - s) * ((1 / 2 : ℝ) * (c - s) ^ (-(1 / 2 : ℝ) - 1) / Real.Gamma (1 - 1 / 2))) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hcs : 0 < c - s := sub_pos.mpr (hs.2.trans_lt hbc)
    have hsq_pos : 0 < Real.sqrt (c - s) := Real.sqrt_pos.mpr hcs
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (c - x)) (-1 / (2 * Real.sqrt (c - s))) s :=
      (hasDerivAt_sub_const_id c s).sqrt hcs.ne'
    have hinv := h2.inv hsq_pos.ne'
    have hdiv : HasDerivAt (fun x ↦ (c - b) / Real.sqrt (c - x))
        ((c - b) * (-(-1 / (2 * Real.sqrt (c - s))) / Real.sqrt (c - s) ^ 2)) s := by
      simpa [div_eq_mul_inv] using hinv.const_mul (c - b)
    have hF := ((h2.add hdiv).neg).div_const (Real.sqrt Real.pi)
    convert hF using 1
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      show (-(1 / 2 : ℝ) - 1 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hcs.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hcs, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsq_ne : Real.sqrt (c - s) ≠ 0 := hsq_pos.ne'
    have hsq_sq : Real.sqrt (c - s) ^ 2 = c - s := Real.sq_sqrt hcs.le
    field_simp; nlinarith [hsq_sq]
  have hpow : ContinuousOn (fun s ↦ (c - s) ^ (-(1 / 2 : ℝ) - 1)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.sub continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (sub_pos.mpr (hs.2.trans_lt hbc)).ne'
  have hcont : ContinuousOn (fun s ↦
      (b - s) * ((1 / 2 : ℝ) * (c - s) ^ (-(1 / 2 : ℝ) - 1) / Real.Gamma (1 - 1 / 2)))
      (uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.mul hpow).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; ring

private lemma integral_exp_neg_sub {a b c : ℝ} :
    ∫ ξ in a..b, Real.exp (-(c - ξ)) = Real.exp (-(c - b)) - Real.exp (-(c - a)) := by
  have hderiv : ∀ ξ : ℝ, HasDerivAt (fun x ↦ Real.exp (-(c - x))) (Real.exp (-(c - ξ))) ξ :=
    fun ξ ↦ by simpa using (hasDerivAt_sub_const_id c ξ).neg.exp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hderiv ξ)
    (Continuous.intervalIntegrable (by fun_prop) a b)

private lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hq := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  convert hq using 1
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hid : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp

private lemma deriv_half_add_half_tanh_linear (a b x : ℝ) :
    deriv (fun u ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.tanh (a * u + b)) x =
      (a / 2) * (1 - Real.tanh (a * x + b) ^ 2) := by
  have h1 : HasDerivAt (fun u ↦ a * u + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 : HasDerivAt (Real.tanh ∘ fun u ↦ a * u + b)
      ((1 - Real.tanh (a * x + b) ^ 2) * a) x :=
    (hasDerivAt_tanh (a * x + b)).comp x h1
  have h3 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.tanh (a * u + b))
      ((1 / 2 : ℝ) * ((1 - Real.tanh (a * x + b) ^ 2) * a)) x :=
    (h2.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  rw [h3.deriv]; ring

private lemma deriv_second_half_add_half_tanh_linear (a b x : ℝ) :
    deriv (fun u ↦ deriv (fun y ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.tanh (a * y + b)) u) x =
      -(a ^ 2) * Real.tanh (a * x + b) * (1 - Real.tanh (a * x + b) ^ 2) := by
  have hfun : (fun u ↦ deriv (fun y ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.tanh (a * y + b)) u) =
      fun u ↦ (a / 2) * (1 - Real.tanh (a * u + b) ^ 2) :=
    funext fun u ↦ deriv_half_add_half_tanh_linear a b u
  rw [hfun]
  have h1 : HasDerivAt (fun u ↦ a * u + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 : HasDerivAt (Real.tanh ∘ fun u ↦ a * u + b)
      ((1 - Real.tanh (a * x + b) ^ 2) * a) x :=
    (hasDerivAt_tanh (a * x + b)).comp x h1
  have h4 : HasDerivAt (fun u ↦ (a / 2) * (1 - Real.tanh (a * u + b) ^ 2))
      ((a / 2) * (-(2 * Real.tanh (a * x + b) ^ (2 - 1) *
        ((1 - Real.tanh (a * x + b) ^ 2) * a)))) x :=
    ((h2.pow 2).const_sub 1).const_mul (a / 2)
  rw [h4.deriv]; ring

/-! ### 3. Counterexample 1: Printed Lower Bound and Index Range in Lemma 2.1(b) -/

/-- Counterexample to the undifferentiated lower bound and step-ratio index range in the
discrete-kernel monotonicity inequality on uniform meshes `G₂` ($T = 2, K_t = 2$) and `G₃`
($T = 3, K_t = 3$) satisfying `MeshStepRatioBound` (**M1**) and `MeshGradedRegularity · 1 1 2`
(**M2**) at $\alpha = 1/2, k = 2, n = 1$, together with the positive contrast obtained when
differentiating $\omega_{1-\alpha}(t_{2-\theta} - s)$. -/
theorem erratum_lemma21b_printed_counterexample :
    let G₂ := gradedTimeGrid (T := 2) zero_lt_two (by decide : 1 ≤ 2) le_rfl
    let G₃ := gradedTimeGrid (T := 3) zero_lt_three (by decide : 1 ≤ 3) le_rfl
    let α : ℝ := 1 / 2
    let θ := offsetParam α
    let t₀ := G₂.timeLevel 0 (by decide)
    let t₁ := G₂.timeLevel 1 (by decide)
    let t₂θ := G₂.shiftedTimeLevel θ 2 (by decide) le_rfl
    let τ₁ := G₂.localStep 1 le_rfl (by decide)
    let ρ₁ := G₂.stepRatio 1 le_rfl (by decide)
    let b₁₂ := alikhanovB G₂ α 2 1 (by decide) le_rfl le_rfl le_rfl
    let printedMid₂ :=
      (1 + ρ₁) * b₁₂ - (1 / (5 * τ₁)) * ∫ s in t₀..t₁, (t₁ - s) * rlKernel (1 - α) (t₂θ - s)
    let printedMid₃ :=
      (1 + G₃.stepRatio 2 (by decide) le_rfl) *
          alikhanovB G₃ α 2 1 (by decide) (by decide) le_rfl le_rfl -
        (1 / (5 * G₃.localStep 1 le_rfl (by decide))) *
          ∫ s in (G₃.timeLevel 0 (by decide))..(G₃.timeLevel 1 (by decide)),
            (G₃.timeLevel 1 (by decide) - s) *
              rlKernel (1 - α) (G₃.shiftedTimeLevel θ 2 (by decide) (by decide) - s)
    let repairedMid :=
      (1 / (5 * τ₁)) * ∫ s in t₀..t₁,
        (t₁ - s) * ((1 / 2 : ℝ) * (t₂θ - s) ^ (-(1 / 2 : ℝ) - 1) / Real.Gamma (1 - α))
    MeshStepRatioBound G₂ ∧ MeshGradedRegularity G₂ 1 1 2 ∧
      MeshStepRatioBound G₃ ∧ MeshGradedRegularity G₃ 1 1 2 ∧
      printedMid₂ = (41 * Real.sqrt 7 - 63 * Real.sqrt 3) / (30 * Real.sqrt Real.pi) ∧
      printedMid₂ < 0 ∧ ¬ (0 ≤ printedMid₂) ∧
      printedMid₃ = (41 * Real.sqrt 7 - 63 * Real.sqrt 3) / (30 * Real.sqrt Real.pi) ∧
      printedMid₃ < 0 ∧ ¬ (2 + 1 ≤ 2) ∧
      0 < repairedMid ∧
      repairedMid < alikhanovKernel G₂ α 2 2 (by decide) le_rfl (by decide) le_rfl -
        alikhanovKernel G₂ α 2 1 (by decide) le_rfl le_rfl (by decide) := by
  intro G₂ G₃ α θ t₀ t₁ t₂θ τ₁ ρ₁ b₁₂ printedMid₂ printedMid₃ repairedMid
  have hM1_2 := gradedTimeGrid_satisfies_M1 zero_lt_two (by decide : 1 ≤ 2) le_rfl
  have hM2_2 := gradedTimeGrid_one_satisfies_M2 zero_lt_two (by decide : 1 ≤ 2)
  have hM1_3 := gradedTimeGrid_satisfies_M1 zero_lt_three (by decide : 1 ≤ 3) le_rfl
  have hM2_3 := gradedTimeGrid_one_satisfies_M2 zero_lt_three (by decide : 1 ≤ 3)
  have ht₀ : t₀ = 0 := by simp [t₀, G₂]
  have ht₁ : t₁ = 1 := by simp [t₁, G₂]
  have ht₂ : G₂.timeLevel 2 le_rfl = 2 := by simp [G₂]
  have hθ : θ = 1 / 4 := by norm_num [θ, α, offsetParam_def]
  have ht₂θ : t₂θ = 7 / 4 := by
    dsimp only [t₂θ]
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]
    have ht1' : G₂.timeLevel (2 - 1) (by decide) = 1 := ht₁
    rw [ht1', ht₂]; norm_num
  have hτ₁ : τ₁ = 1 := by
    dsimp only [τ₁]; rw [gradedTimeGrid_one_localStep zero_lt_two (by decide)]; norm_num
  have hτ₂ : G₂.localStep 2 (by decide) le_rfl = 1 := by
    rw [gradedTimeGrid_one_localStep zero_lt_two (by decide)]; norm_num
  have hρ₁ : ρ₁ = 1 := by
    dsimp only [ρ₁]; rw [gradedTimeGrid_one_stepRatio zero_lt_two (by decide)]
  have hsq1 := sqrt_div_sq (7 / 4 - 0) 7 2 (by norm_num) (by norm_num) (by norm_num)
  have hsq2 := sqrt_div_sq (7 / 4 - 1) 3 2 (by norm_num) (by norm_num) (by norm_num)
  have hb₁₂ : b₁₂ = ((4 * Real.sqrt 7 - 6 * Real.sqrt 3) / 6) / Real.sqrt Real.pi := by
    dsimp only [b₁₂]
    rw [alikhanovB_half_eq G₂ 2 1 (by decide) le_rfl le_rfl le_rfl ht₀ ht₁ ht₂θ hτ₁ hτ₂
      (by norm_num) (by norm_num), hsq1, hsq2]; ring
  have hint_sub : ∫ s in t₀..t₁, (t₁ - s) * rlKernel (1 - α) (t₂θ - s) =
      ((3 * Real.sqrt 3 - Real.sqrt 7) / 6) / Real.sqrt Real.pi := by
    rw [ht₀, ht₁, ht₂θ]
    have hcongr : ∫ s in (0 : ℝ)..1, (1 - s) * rlKernel (1 - 1 / 2) (7 / 4 - s) =
        -∫ s in (0 : ℝ)..1, (s - 1) * rlKernel (1 - 1 / 2) (7 / 4 - s) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, integral_linear_mul_rlKernel_half (by norm_num) (by norm_num), hsq1, hsq2]; ring
  have hmid₂_eq : printedMid₂ =
      (41 * Real.sqrt 7 - 63 * Real.sqrt 3) / (30 * Real.sqrt Real.pi) := by
    dsimp only [printedMid₂]; rw [hρ₁, hb₁₂, hτ₁, hint_sub]; ring
  have hrad_neg : 41 * Real.sqrt 7 - 63 * Real.sqrt 3 < 0 :=
    sub_neg.mpr (sqrt_mul_lt_of_sq_lt 63 3 (41 * Real.sqrt 7) (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num))
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hmid₂_neg : printedMid₂ < 0 := by
    rw [hmid₂_eq]; exact div_neg_of_neg_of_pos hrad_neg (by positivity)
  have hmid₃_eq : printedMid₃ = printedMid₂ := by
    have ht3_0 : G₃.timeLevel 0 (by decide) = 0 := by simp [G₃]
    have ht3_1 : G₃.timeLevel 1 (by decide) = 1 := by simp [G₃]
    have ht3_2 : G₃.timeLevel 2 (by decide) = 2 := by simp [G₃]; norm_num
    have hτ3_1 : G₃.localStep 1 le_rfl (by decide) = 1 := by
      rw [gradedTimeGrid_one_localStep zero_lt_three (by decide)]; norm_num
    have hτ3_2 : G₃.localStep 2 (by decide) (by decide) = 1 := by
      rw [gradedTimeGrid_one_localStep zero_lt_three (by decide)]; norm_num
    have hρ3_2 : G₃.stepRatio 2 (by decide) le_rfl = 1 := by
      rw [gradedTimeGrid_one_stepRatio zero_lt_three (by decide)]
    have ht3_2θ : G₃.shiftedTimeLevel θ 2 (by decide) (by decide) = 7 / 4 := by
      rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]
      have ht3_1' : G₃.timeLevel (2 - 1) (by decide) = 1 := ht3_1
      rw [ht3_1', ht3_2]; norm_num
    have hb3_12 : alikhanovB G₃ α 2 1 (by decide) (by decide) le_rfl le_rfl = b₁₂ := by
      rw [hb₁₂, alikhanovB_half_eq G₃ 2 1 (by decide) (by decide) le_rfl le_rfl ht3_0 ht3_1 ht3_2θ
        hτ3_1 hτ3_2 (by norm_num) (by norm_num), hsq1, hsq2]; ring
    dsimp only [printedMid₃, printedMid₂]
    rw [hρ3_2, hρ₁, hb3_12, hτ3_1, hτ₁, ht3_0, ht3_1, ht3_2θ, ht₀, ht₁, ht₂θ]
  have hrep_eq : repairedMid = (1 / Real.sqrt 7 - Real.sqrt 3 / 5) / Real.sqrt Real.pi := by
    dsimp only [repairedMid]
    rw [hτ₁, ht₀, ht₁, ht₂θ, integral_sub_mul_deriv_rlKernel_half (by norm_num) (by norm_num),
      hsq1, hsq2]
    have h7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := hpi_pos.ne'
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    field_simp; ring_nf; rw [h3sq, h7sq]; ring
  have hrep_pos : 0 < repairedMid := by
    rw [hrep_eq]
    have hlt : Real.sqrt 3 / 5 < 1 / Real.sqrt 7 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)), one_mul,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact div_pos (sub_pos.mpr hlt) hpi_pos
  have ha02 : alikhanovA G₂ α 2 2 (by decide) le_rfl (by decide) le_rfl =
      Real.sqrt 3 / Real.sqrt Real.pi := by
    rw [alikhanovA_half_self_eq G₂ (by decide) le_rfl ht₁ ht₂θ hτ₂ (by norm_num)
      (by rw [ht₂]; norm_num), hsq2]; ring
  have ha12 : alikhanovA G₂ α 2 1 (by decide) le_rfl le_rfl (by decide) =
      (Real.sqrt 7 - Real.sqrt 3) / Real.sqrt Real.pi := by
    rw [alikhanovA_half_lt_eq G₂ (by decide) le_rfl le_rfl (by decide) ht₀ ht₁ ht₂θ hτ₁
      (by norm_num) (by norm_num), hsq1, hsq2]; ring
  have hDdiff : alikhanovKernel G₂ α 2 2 (by decide) le_rfl (by decide) le_rfl -
      alikhanovKernel G₂ α 2 1 (by decide) le_rfl le_rfl (by decide) =
      (Real.sqrt 7 / 3) / Real.sqrt Real.pi := by
    rw [alikhanovKernel_diag G₂ α 2 (by decide) le_rfl,
      alikhanovKernel_first G₂ α 2 (by decide) le_rfl]
    change (alikhanovA G₂ α 2 2 (by decide) le_rfl (by decide) le_rfl + ρ₁ * b₁₂) -
      (alikhanovA G₂ α 2 1 (by decide) le_rfl le_rfl (by decide) - b₁₂) = _
    rw [ha02, ha12, hρ₁, hb₁₂]; ring
  have hrep_lt : repairedMid < alikhanovKernel G₂ α 2 2 (by decide) le_rfl (by decide) le_rfl -
      alikhanovKernel G₂ α 2 1 (by decide) le_rfl le_rfl (by decide) := by
    rw [hrep_eq, hDdiff]; refine div_lt_div_of_pos_right ?_ hpi_pos
    have h1 : 1 / Real.sqrt 7 - Real.sqrt 3 / 5 < 1 / Real.sqrt 7 := by
      linarith [div_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
        (by norm_num : (0 : ℝ) < 5)]
    have h2 : 1 / Real.sqrt 7 < Real.sqrt 7 / 3 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num), one_mul]
      calc (3 : ℝ) < 7 := by norm_num
        _ = Real.sqrt 7 * Real.sqrt 7 := (Real.mul_self_sqrt (by norm_num)).symm
    exact h1.trans h2
  refine ⟨hM1_2, hM2_2, hM1_3, hM2_3, hmid₂_eq, hmid₂_neg, not_le.mpr hmid₂_neg, ?_, ?_,
    by omega, hrep_pos, hrep_lt⟩
  · rw [hmid₃_eq, hmid₂_eq]
  · rw [hmid₃_eq]; exact hmid₂_neg

/-! ### 4. Counterexample 2: SOE History Anchor and Recurrence Step-Index Mismatch -/

/-- Counterexample on a quadratic graded mesh ($T = 1, K_t = 3, \gamma = 2$) showing that the
unshifted SOE history integral $\mathcal{V}_{\mathrm{his}}^1(t_1)$ anchored at $t_{1-\theta}$
strictly exceeds the $t_{2-\theta}$-anchored history integral required at step $k = 2$, agrees
with it only after multiplying by $e^{-s^1(t_{2-\theta} - t_{1-\theta})}$, differs from the
propagated recurrence state at $n = 1$, and exhibits a step-index discrepancy
$\tau_{n-1} \neq \tau_{n+1}$ between the two printed decay exponents at $n = 2$. -/
theorem erratum_soehistory_counterexample :
    let G := gradedTimeGrid (T := 1) zero_lt_one (by decide : 1 ≤ 3)
      (by norm_num : (1 : ℝ) ≤ 2)
    let α : ℝ := 1 / 2
    let θ := offsetParam α
    let s₁ : ℝ := 1
    let ν₁ : ℝ := 1
    let v : ℝ → ℝ := fun t ↦ t
    let t₁ := G.timeLevel 1 (by decide)
    let t₁θ := G.shiftedTimeLevel θ 1 le_rfl (by decide)
    let t₂θ := G.shiftedTimeLevel θ 2 (by decide) (by decide)
    let trueHist := ν₁ * soeHistoryTrue G α s₁ v 2 (by decide) (by decide)
    let printedHist := soeHistoryPrinted G α s₁ v 1 le_rfl (by decide)
    let recHist :=
      soeHistoryState G α s₁ (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 1 (by decide)
    let τ₁ := G.localStep 1 le_rfl (by decide)
    let τ₂ := G.localStep 2 (by decide) (by decide)
    let τ₃ := G.localStep 3 (by decide) le_rfl
    MeshStepRatioBound G ∧ MeshGradedRegularity G 2 2 4 ∧
      trueHist = Real.exp (-t₂θ) * (Real.exp t₁ - 1) ∧
      printedHist = Real.exp (-t₁θ) * (Real.exp t₁ - 1) ∧
      printedHist - trueHist > 0 ∧ printedHist ≠ trueHist ∧
      Real.exp (-s₁ * (t₂θ - t₁θ)) * printedHist = trueHist ∧
      recHist = trueHist ∧
      τ₁ = 1 / 9 ∧ τ₃ = 5 / 9 ∧ τ₁ ≠ τ₃ ∧
      Real.exp (-s₁ * (θ * τ₂ + (1 - θ) * τ₁)) ≠
        Real.exp (-s₁ * (θ * τ₂ + (1 - θ) * τ₃)) := by
  intro G α θ s₁ ν₁ v t₁ t₁θ t₂θ trueHist printedHist recHist τ₁ τ₂ τ₃
  have hM1 := gradedTimeGrid_satisfies_M1 zero_lt_one (by decide : 1 ≤ 3)
    (by norm_num : (1 : ℝ) ≤ 2)
  have hM2 : MeshGradedRegularity G 2 2 4 := by
    have h := gradedTimeGrid_satisfies_M2 zero_lt_one (by decide : 1 ≤ 3)
      (by norm_num : (1 : ℝ) ≤ 2)
    have hC1 : (2 : ℝ) * (1 : ℝ) ^ (1 / (2 : ℝ) - 1) = 2 := by norm_num
    have hC2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [hC1, hC2] at h; exact h
  have ht₀ : G.timeLevel 0 (by decide) = 0 := by simp [G]
  have ht₁ : t₁ = 1 / 9 := by simp [t₁, G]; norm_num
  have ht₂ : G.timeLevel 2 (by decide) = 4 / 9 := by simp [G]; norm_num
  have ht₃ : G.timeLevel 3 le_rfl = 1 := by simp [G]
  have hθ : θ = 1 / 4 := by norm_num [θ, α, offsetParam_def]
  have ht₁θ : t₁θ = 1 / 12 := by
    dsimp only [t₁θ]; rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht₀]
    have ht1' : G.timeLevel 1 (by decide) = 1 / 9 := ht₁
    rw [ht1']; norm_num
  have ht₂θ : t₂θ = 13 / 36 := by
    dsimp only [t₂θ]; rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]
    have ht1' : G.timeLevel (2 - 1) (by decide) = 1 / 9 := ht₁
    rw [ht1', ht₂]; norm_num
  have hderiv_v : ∀ ξ : ℝ, deriv v ξ = 1 := fun ξ ↦ by simp [v]
  have htrue : trueHist = Real.exp (-t₂θ) * (Real.exp t₁ - 1) := by
    dsimp only [trueHist]; rw [soeHistoryTrue_def]
    change 1 * ∫ ξ in (0 : ℝ)..t₁, Real.exp (-1 * (t₂θ - ξ)) * deriv v ξ = _
    have hcongr : ∫ ξ in (0 : ℝ)..t₁, Real.exp (-1 * (t₂θ - ξ)) * deriv v ξ =
        ∫ ξ in (0 : ℝ)..t₁, Real.exp (-(t₂θ - ξ)) :=
      intervalIntegral.integral_congr fun ξ _ ↦ by rw [hderiv_v ξ, mul_one, neg_one_mul]
    rw [one_mul, hcongr, integral_exp_neg_sub, sub_zero, neg_sub, Real.exp_sub, Real.exp_neg]
    have hexp_ne : Real.exp t₂θ ≠ 0 := (Real.exp_pos t₂θ).ne'
    field_simp
  have hprinted : printedHist = Real.exp (-t₁θ) * (Real.exp t₁ - 1) := by
    dsimp only [printedHist]; rw [soeHistoryPrinted_def]
    change ∫ ξ in (0 : ℝ)..t₁, Real.exp (-1 * (t₁θ - ξ)) * deriv v ξ = _
    have hcongr : ∫ ξ in (0 : ℝ)..t₁, Real.exp (-1 * (t₁θ - ξ)) * deriv v ξ =
        ∫ ξ in (0 : ℝ)..t₁, Real.exp (-(t₁θ - ξ)) :=
      intervalIntegral.integral_congr fun ξ _ ↦ by rw [hderiv_v ξ, mul_one, neg_one_mul]
    rw [hcongr, integral_exp_neg_sub, sub_zero, neg_sub, Real.exp_sub, Real.exp_neg]
    have hexp_ne : Real.exp t₁θ ≠ 0 := (Real.exp_pos t₁θ).ne'
    field_simp
  have hdiff_pos : printedHist - trueHist > 0 := by
    rw [hprinted, htrue, show Real.exp (-t₁θ) * (Real.exp t₁ - 1) -
      Real.exp (-t₂θ) * (Real.exp t₁ - 1) =
      (Real.exp (-t₁θ) - Real.exp (-t₂θ)) * (Real.exp t₁ - 1) by ring]
    exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by rw [ht₁θ, ht₂θ]; norm_num)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by rw [ht₁]; norm_num)))
  have hshift : Real.exp (-s₁ * (t₂θ - t₁θ)) * printedHist = trueHist := by
    rw [hprinted, htrue, ← mul_assoc, ← Real.exp_add]; congr 1; simp [s₁]; ring
  have hτ₁ : τ₁ = 1 / 9 := by
    dsimp only [τ₁]; rw [NonuniformTimeGrid.localStep_def]
    have ht1' : G.timeLevel 1 (by decide) = 1 / 9 := ht₁
    rw [ht1', ht₀, sub_zero]
  have hτ₂ : τ₂ = 1 / 3 := by
    dsimp only [τ₂]; rw [NonuniformTimeGrid.localStep_def]
    have ht1' : G.timeLevel (2 - 1) (by decide) = 1 / 9 := ht₁
    rw [ht₂, ht1']; norm_num
  have hτ₃ : τ₃ = 5 / 9 := by
    dsimp only [τ₃]; rw [NonuniformTimeGrid.localStep_def, ht₃, ht₂]; norm_num
  have hrec : recHist = trueHist := by
    dsimp only [recHist]; rw [soeHistoryState_succ, soeHistoryState_zero, mul_zero, zero_add]
    have hbd1 : backwardDiff (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 1 = τ₁ := by
      rw [backwardDiff_def, hτ₁]
      simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_self, zero_le, v, ht₀, sub_zero]
      exact ht₁
    have hbd2 : backwardDiff (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 2 = τ₂ := by
      rw [backwardDiff_def, hτ₂]
      simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.reduceSub, v]
      have ht1' : G.timeLevel 1 (by decide) = 1 / 9 := ht₁
      rw [ht₂, ht1']; norm_num
    have hcancel : G.stepRatio 1 le_rfl (by decide) *
        backwardDiff (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 2 -
        backwardDiff (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 1 = 0 := by
      rw [hbd1, hbd2, NonuniformTimeGrid.stepRatio_def]
      change (τ₁ / τ₂) * τ₂ - τ₁ = 0
      rw [hτ₁, hτ₂]; norm_num
    rw [hcancel, mul_zero, add_zero, hbd1, soeCoeffC_def]
    change ((1 / τ₁) * ∫ ξ in (G.timeLevel 0 (by decide))..t₁,
      Real.exp (-1 * (t₂θ - ξ))) * τ₁ = trueHist
    have hτ₁_ne : τ₁ ≠ 0 := by rw [hτ₁]; norm_num
    rw [ht₀]; simp_rw [neg_one_mul]
    rw [integral_exp_neg_sub, sub_zero, neg_sub, Real.exp_sub, htrue, Real.exp_neg]
    have hexp_ne : Real.exp t₂θ ≠ 0 := (Real.exp_pos t₂θ).ne'
    field_simp
  have hexp_neq : Real.exp (-s₁ * (θ * τ₂ + (1 - θ) * τ₁)) ≠
      Real.exp (-s₁ * (θ * τ₂ + (1 - θ) * τ₃)) := by
    intro h
    have hinj := Real.exp_injective h
    rw [hθ, hτ₁, hτ₂, hτ₃] at hinj
    norm_num [s₁] at hinj
  exact ⟨hM1, hM2, htrue, hprinted, hdiff_pos, ne_of_gt (sub_pos.mp hdiff_pos), hshift, hrec,
    hτ₁, hτ₃, by rw [hτ₁, hτ₃]; norm_num, hexp_neq⟩

/-! ### 5. Counterexample 3: Missing Prefactor in Theorem 2.5 -/

/-- Exact evaluation on the uniform mesh `G₁` ($T = 1, K_t = 2, \gamma = 1$) for
$v_1(t) = \frac{1}{6} t^3$ and refutation of the un-prefactored global consistency error bound
on the uniform mesh `G₁₆` ($T = 16, K_t = 2, \gamma = 1$) for $v_2(t) = \frac{1}{2} t^2$
($\mathcal{C}_{v_2} = 1$, $\alpha = 1/2$, $\upsilon = 1/2$) at $k = 1$, together with verification
of the prefactored bound with $\frac{11}{4}\Gamma(2 - \alpha)$. -/
theorem erratum_prefactor_counterexample :
    let G₁ := gradedTimeGrid (T := 1) zero_lt_one (by decide : 1 ≤ 2) le_rfl
    let G₁₆ := gradedTimeGrid (T := 16) (by norm_num : (0 : ℝ) < 16) (by decide : 1 ≤ 2) le_rfl
    let α : ℝ := 1 / 2
    let υ : ℝ := 1 / 2
    let v₁ : ℝ → ℝ := fun t ↦ (1 / 6) * t ^ 3
    let v₂ : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2
    let C01_1 := complementaryKernel G₁ α 1 1 le_rfl (by decide) le_rfl le_rfl
    let R1_1 := shiftedTruncError G₁ α v₁ 1 le_rfl (by decide)
    let C01_16 := complementaryKernel G₁₆ α 1 1 le_rfl (by decide) le_rfl le_rfl
    let R1_16 := shiftedTruncError G₁₆ α v₂ 1 le_rfl (by decide)
    let rhs₁₆ := (1 : ℝ) * ((G₁₆.localStep 1 le_rfl (by decide)) ^ (υ + α) / υ)
    MeshStepRatioBound G₁ ∧ MeshGradedRegularity G₁ 1 1 2 ∧
      MeshStepRatioBound G₁₆ ∧ MeshGradedRegularity G₁₆ 1 1 2 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, |deriv (deriv v₁) t| ≤ 1 * (1 + t ^ (υ - 2))) ∧
      (∀ t ∈ Ioc (0 : ℝ) 16, |deriv (deriv v₂) t| ≤ 1 * (1 + t ^ (υ - 2))) ∧
      |R1_1| = 7 / 1024 ∧
      C01_1 * |R1_1| = (7 * Real.sqrt Real.pi) / (1024 * Real.sqrt 6) ∧
      |R1_16| = 6 ∧
      C01_16 * |R1_16| = 4 * Real.sqrt (6 * Real.pi) ∧
      rhs₁₆ = 16 ∧
      rhs₁₆ < C01_16 * |R1_16| ∧
      (C01_16 * |R1_16|) ^ 2 / rhs₁₆ ^ 2 = 3 * Real.pi / 8 ∧
      (9 : ℝ) / 8 < (C01_16 * |R1_16|) ^ 2 / rhs₁₆ ^ 2 ∧
      C01_16 * |R1_16| < (11 / 4 : ℝ) * Real.Gamma (2 - α) * rhs₁₆ := by
  intro G₁ G₁₆ α υ v₁ v₂ C01_1 R1_1 C01_16 R1_16 rhs₁₆
  have hM1_1 := gradedTimeGrid_satisfies_M1 zero_lt_one (by decide : 1 ≤ 2) le_rfl
  have hM2_1 := gradedTimeGrid_one_satisfies_M2 zero_lt_one (by decide : 1 ≤ 2)
  have hM1_16 := gradedTimeGrid_satisfies_M1 (by norm_num : (0 : ℝ) < 16) (by decide : 1 ≤ 2) le_rfl
  have hM2_16 := gradedTimeGrid_one_satisfies_M2 (by norm_num : (0 : ℝ) < 16) (by decide : 1 ≤ 2)
  have hv₁_reg : ∀ t ∈ Ioc (0 : ℝ) 1, |deriv (deriv v₁) t| ≤ 1 * (1 + t ^ (υ - 2)) := by
    intro t ht
    have hd1 : deriv v₁ = fun x : ℝ ↦ (1 / 2) * x ^ 2 :=
      funext fun x ↦ by dsimp only [v₁]; rw [deriv_const_mul_pow]; norm_num; ring
    have hd2 : deriv (deriv v₁) t = t := by
      rw [hd1, deriv_const_mul_pow]; norm_num; ring
    rw [hd2, abs_of_pos ht.1, one_mul]
    linarith [ht.2, Real.rpow_nonneg ht.1.le (υ - 2)]
  have hv₂_reg : ∀ t ∈ Ioc (0 : ℝ) 16, |deriv (deriv v₂) t| ≤ 1 * (1 + t ^ (υ - 2)) := by
    intro t ht
    have hd1 : deriv v₂ = fun x : ℝ ↦ x :=
      funext fun x ↦ by dsimp only [v₂]; rw [deriv_const_mul_pow]; norm_num; ring
    have hd2 : deriv (deriv v₂) t = 1 := by rw [hd1]; exact (hasDerivAt_id t).deriv
    rw [hd2, abs_one, one_mul]
    linarith [Real.rpow_nonneg ht.1.le (υ - 2)]
  have hθ : offsetParam α = 1 / 4 := by norm_num [α, offsetParam_def]
  have hR1_1 : |R1_1| = 7 / 1024 := by
    have ht0 : G₁.timeLevel 0 (by decide) = 0 := by simp [G₁]
    have ht1 : G₁.timeLevel 1 (by decide) = 1 / 2 := by simp [G₁]
    have ht1θ : G₁.shiftedTimeLevel (offsetParam α) 1 le_rfl (by decide) = 3 / 8 := by
      rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
    dsimp only [R1_1]; rw [shiftedTruncError_def, ht1θ, hθ, ht0, ht1]; norm_num [v₁]
  have hD01_1 : alikhanovKernel G₁ α 1 1 le_rfl (by decide) le_rfl le_rfl =
      Real.sqrt 6 / Real.sqrt Real.pi := by
    have ht0 : G₁.timeLevel 0 (by decide) = 0 := by simp [G₁]
    have ht1 : G₁.timeLevel 1 (by decide) = 1 / 2 := by simp [G₁]
    have hτ1 : G₁.localStep 1 le_rfl (by decide) = 1 / 2 := by
      rw [gradedTimeGrid_one_localStep zero_lt_one (by decide)]; norm_num
    have ht1θ : G₁.shiftedTimeLevel (offsetParam α) 1 le_rfl (by decide) = 3 / 8 := by
      rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
    rw [alikhanovKernel_one, alikhanovA_half_self_eq G₁ le_rfl (by decide) ht0 ht1θ hτ1
      (by norm_num) (by rw [ht1]; norm_num),
      sqrt_div_sq _ 6 4 (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hprod_1 : C01_1 * |R1_1| = (7 * Real.sqrt Real.pi) / (1024 * Real.sqrt 6) := by
    dsimp only [C01_1]; rw [complementaryKernel_diag, hD01_1, hR1_1, one_div_div]; ring
  have hR1_16 : |R1_16| = 6 := by
    have ht0 : G₁₆.timeLevel 0 (by decide) = 0 := by simp [G₁₆]
    have ht1 : G₁₆.timeLevel 1 (by decide) = 8 := by simp [G₁₆]; norm_num
    have ht1θ : G₁₆.shiftedTimeLevel (offsetParam α) 1 le_rfl (by decide) = 6 := by
      rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
    dsimp only [R1_16]; rw [shiftedTruncError_def, ht1θ, hθ, ht0, ht1]; norm_num [v₂]
  have hsq6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  have hD01_16 : alikhanovKernel G₁₆ α 1 1 le_rfl (by decide) le_rfl le_rfl =
      Real.sqrt 3 / (2 * Real.sqrt (2 * Real.pi)) := by
    have ht0 : G₁₆.timeLevel 0 (by decide) = 0 := by simp [G₁₆]
    have ht1 : G₁₆.timeLevel 1 (by decide) = 8 := by simp [G₁₆]; norm_num
    have hτ1 : G₁₆.localStep 1 le_rfl (by decide) = 8 := by
      rw [gradedTimeGrid_one_localStep (by norm_num) (by decide)]; norm_num
    have ht1θ : G₁₆.shiftedTimeLevel (offsetParam α) 1 le_rfl (by decide) = 6 := by
      rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
    rw [alikhanovKernel_one, alikhanovA_half_self_eq G₁₆ le_rfl (by decide) ht0 ht1θ hτ1
      (by norm_num) (by rw [ht1]; norm_num), sub_zero, Real.sqrt_mul (by norm_num) Real.pi, hsq6]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hprod_16 : C01_16 * |R1_16| = 4 * Real.sqrt (6 * Real.pi) := by
    dsimp only [C01_16]; rw [complementaryKernel_diag, hD01_16, hR1_16]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.sqrt_mul (by norm_num) Real.pi, Real.sqrt_mul (by norm_num) Real.pi, hsq6]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hrhs_16 : rhs₁₆ = 16 := by
    have hτ1 : G₁₆.localStep 1 le_rfl (by decide) = 8 := by
      rw [gradedTimeGrid_one_localStep (by norm_num) (by decide)]; norm_num
    dsimp only [rhs₁₆]; rw [hτ1]; norm_num [υ, α]
  have h6pi_nonneg : 0 ≤ 6 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  have hprod_nonneg : 0 ≤ C01_16 * |R1_16| := by
    rw [hprod_16]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hratio_eq : (C01_16 * |R1_16|) ^ 2 / rhs₁₆ ^ 2 = 3 * Real.pi / 8 := by
    rw [hprod_16, hrhs_16, mul_pow, Real.sq_sqrt h6pi_nonneg]; ring
  have hratio_gt : (9 : ℝ) / 8 < (C01_16 * |R1_16|) ^ 2 / rhs₁₆ ^ 2 := by
    rw [hratio_eq]; linarith [Real.pi_gt_three]
  have hrhs_lt : rhs₁₆ < C01_16 * |R1_16| := by
    have hsq : rhs₁₆ ^ 2 < (C01_16 * |R1_16|) ^ 2 := by
      rw [hprod_16, hrhs_16, mul_pow, Real.sq_sqrt h6pi_nonneg]; linarith [Real.pi_gt_three]
    exact lt_of_pow_lt_pow_left₀ 2 hprod_nonneg hsq
  have hrep_lt : C01_16 * |R1_16| < (11 / 4 : ℝ) * Real.Gamma (2 - α) * rhs₁₆ := by
    have hG32 : Real.Gamma (2 - α) = (1 / 2) * Real.sqrt Real.pi := by
      rw [show (2 - α : ℝ) = 1 / 2 + 1 by norm_num [α], Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    rw [hprod_16, hrhs_16, hG32, Real.sqrt_mul (by norm_num) Real.pi]
    have hlt := sqrt_mul_lt_of_sq_lt 22 1 (4 * Real.sqrt 6) (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [Real.sqrt_one, mul_one] at hlt
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    nlinarith
  exact ⟨hM1_1, hM2_1, hM1_16, hM2_16, hv₁_reg, hv₂_reg, hR1_1, hprod_1, hR1_16, hprod_16,
    hrhs_16, hrhs_lt, hratio_eq, hratio_gt, hrep_lt⟩

/-! ### 6. Counterexample 4: Step-Ratio Condition M1 Necessity for Kernel Sign and Dominance -/

/-- Explicit 3-step nonuniform grid $0 = t_0 < t_1 = 1/2 < t_2 = 9/16 < t_3 = 1$ with step sizes
$\tau_1 = 1/2, \tau_2 = 1/16, \tau_3 = 7/16$ and adjacent step ratios $\rho_1 = 8 > 3/2$ and
$\rho_2 = 1/7$. -/
noncomputable def erratum4GridA : NonuniformTimeGrid 1 3 where
  node i := ![0, 1 / 2, 9 / 16, 1] i
  node_zero := by norm_num
  node_last := by norm_num
  strictMono_node := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Explicit 3-step nonuniform grid $0 = t_0 < t_1 = 1/2 < t_2 = 17/32 < t_3 = 1$ with step sizes
$\tau_1 = 1/2, \tau_2 = 1/32, \tau_3 = 15/32$ and adjacent step ratios $\rho_1 = 16 > 3/2$ and
$\rho_2 = 1/15$. -/
noncomputable def erratum4GridB : NonuniformTimeGrid 1 3 where
  node i := ![0, 1 / 2, 17 / 32, 1] i
  node_zero := by norm_num
  node_last := by norm_num
  strictMono_node := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

private lemma erratum4Grid_satisfies_M2 (G : NonuniformTimeGrid 1 3)
    (h1 : G.localStep 1 le_rfl (by decide) = 1 / 2)
    (h2 : G.localStep 2 (by decide) (by decide) ≤ 1 / 2)
    (h3 : G.localStep 3 (by decide) le_rfl ≤ 1 / 2)
    (hr2 : G.timeLevel 2 (by decide) ≤ 2 * G.timeLevel 1 (by decide))
    (hr3 : G.timeLevel 3 le_rfl ≤ 2 * G.timeLevel 2 (by decide)) :
    MeshGradedRegularity G 1 1 2 := by
  refine ⟨by norm_num, by norm_num, le_rfl, ?_, ?_⟩
  · intro n hn1 hn3
    have hmax : G.maxStep = 1 / 2 := by
      obtain ⟨k, hk1, hk3, hk_eq⟩ := G.exists_localStep_eq_maxStep (by decide)
      have hle : G.localStep k hk1 hk3 ≤ 1 / 2 := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
        · exact h1.le
        · exact h2
        · exact h3
      linarith [hk_eq, h1 ▸ G.localStep_le_maxStep 1 le_rfl (by decide)]
    rw [hmax, show (1 - 1 / (1 : ℝ)) = 0 by norm_num]
    simp only [Real.rpow_zero, mul_one, min_self]
    exact (G.localStep_le_maxStep n hn1 hn3).trans hmax.le
  · intro n hn2 hn3
    rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> assumption

/-- Counterexample showing that the pointwise mesh condition **M2** without step-ratio
regularity **M1** does not preserve discrete kernel dominance, kernel monotonicity, or
nonnegativity of the complementary convolution kernels at $\alpha = 1/2$:
on `erratum4GridA` ($\rho_1 = 8 > 3/2$), leading-kernel dominance and the difference lower
bound fail; on `erratum4GridB` ($\rho_1 = 16 > 3/2$), $\mathcal{D}^{(1,3)} - \mathcal{D}^{(0,3)} =
\frac{4\sqrt{2}(975\sqrt{113} - 10304)}{765\sqrt{\pi}} > 0$ and the complementary kernel
$\mathsf{C}^{(1,3)}$ is strictly negative. -/
theorem erratum_theorem25_m1_counterexample :
    let α : ℝ := 1 / 2
    let θ := offsetParam α
    let D03_A := alikhanovKernel erratum4GridA α 3 3 (by decide) le_rfl (by decide) le_rfl
    let D13_A := alikhanovKernel erratum4GridA α 3 2 (by decide) le_rfl (by decide) (by decide)
    let D03_B := alikhanovKernel erratum4GridB α 3 3 (by decide) le_rfl (by decide) le_rfl
    let D13_B := alikhanovKernel erratum4GridB α 3 2 (by decide) le_rfl (by decide) (by decide)
    let C13_B := complementaryKernel erratum4GridB α 3 2 (by decide) le_rfl (by decide) (by decide)
    MeshGradedRegularity erratum4GridA 1 1 2 ∧ ¬ MeshStepRatioBound erratum4GridA ∧
      erratum4GridA.stepRatio 1 le_rfl (by decide) = 8 ∧
      MeshGradedRegularity erratum4GridB 1 1 2 ∧ ¬ MeshStepRatioBound erratum4GridB ∧
      erratum4GridB.stepRatio 1 le_rfl (by decide) = 16 ∧
      D03_A = 55 / (21 * Real.sqrt Real.pi) ∧
      D13_A = (132 * Real.sqrt 57 - 935) / (27 * Real.sqrt Real.pi) ∧
      ((1 - 2 * θ) / (1 - θ)) * D03_A < D13_A ∧
      D03_A - D13_A < (4 / (11 * erratum4GridA.localStep 3 (by decide) le_rfl)) *
        ∫ s in (erratum4GridA.timeLevel 2 (by decide))..(erratum4GridA.timeLevel 3 le_rfl),
          rlKernel (1 - α) (erratum4GridA.timeLevel 3 le_rfl - s) ∧
      D13_B - D03_B =
        (4 * Real.sqrt 2 * (975 * Real.sqrt 113 - 10304)) / (765 * Real.sqrt Real.pi) ∧
      0 < D13_B - D03_B ∧ D03_B - D13_B < 0 ∧ C13_B < 0 := by
  intro α θ D03_A D13_A D03_B D13_B C13_B
  have hθ : θ = 1 / 4 := by norm_num [θ, α, offsetParam_def]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := hpi_pos.ne'
  have hA_t0 : erratum4GridA.timeLevel 0 (by decide) = 0 := by simp [erratum4GridA]
  have hA_t1 : erratum4GridA.timeLevel 1 (by decide) = 1 / 2 := by simp [erratum4GridA]
  have hA_t2 : erratum4GridA.timeLevel 2 (by decide) = 9 / 16 := by simp [erratum4GridA]
  have hA_t3 : erratum4GridA.timeLevel 3 le_rfl = 1 := by simp [erratum4GridA]
  have hA_τ1 : erratum4GridA.localStep 1 le_rfl (by decide) = 1 / 2 := by
    rw [NonuniformTimeGrid.localStep_def, hA_t1, hA_t0, sub_zero]
  have hA_τ2 : erratum4GridA.localStep 2 (by decide) (by decide) = 1 / 16 := by
    rw [NonuniformTimeGrid.localStep_def, hA_t2, hA_t1]; norm_num
  have hA_τ3 : erratum4GridA.localStep 3 (by decide) le_rfl = 7 / 16 := by
    rw [NonuniformTimeGrid.localStep_def, hA_t3, hA_t2]; norm_num
  have hM2_A := erratum4Grid_satisfies_M2 erratum4GridA hA_τ1 (by rw [hA_τ2]; norm_num)
    (by rw [hA_τ3]; norm_num) (by rw [hA_t1, hA_t2]; norm_num) (by rw [hA_t2, hA_t3]; norm_num)
  have hρA1 : erratum4GridA.stepRatio 1 le_rfl (by decide) = 8 := by
    rw [NonuniformTimeGrid.stepRatio_def, hA_τ1, hA_τ2]; norm_num
  have hnotM1_A : ¬ MeshStepRatioBound erratum4GridA := fun hM1 ↦ by
    linarith [hM1 1 le_rfl (by decide), hρA1]
  have hA_ρ2 : erratum4GridA.stepRatio 2 (by decide) le_rfl = 1 / 7 := by
    rw [NonuniformTimeGrid.stepRatio_def, hA_τ2, hA_τ3]; norm_num
  have hA_t3θ : erratum4GridA.shiftedTimeLevel θ 3 (by decide) le_rfl = 57 / 64 := by
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, hA_t2, hA_t3]; norm_num
  have hA_sq21 := sqrt_div_sq (57 / 64 - 9 / 16) 21 8 (by norm_num) (by norm_num) (by norm_num)
  have hA_sq25 : Real.sqrt (57 / 64 - 1 / 2) = 5 / 8 := by
    rw [sqrt_div_sq _ 25 8 (by norm_num) (by norm_num) (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA_sq57 := sqrt_div_sq (57 / 64 - 0) 57 8 (by norm_num) (by norm_num) (by norm_num)
  have hA_b23 : alikhanovB erratum4GridA α 3 2 (by decide) le_rfl (by decide) le_rfl =
      ((55 - 12 * Real.sqrt 21) / 3) / Real.sqrt Real.pi := by
    rw [alikhanovB_half_eq erratum4GridA 3 2 (by decide) le_rfl (by decide) le_rfl
      hA_t1 hA_t2 hA_t3θ hA_τ2 hA_τ3 (by norm_num) (by norm_num), hA_sq25, hA_sq21]; ring
  have hD03_A : D03_A = 55 / (21 * Real.sqrt Real.pi) := by
    dsimp only [D03_A]
    rw [alikhanovKernel_diag erratum4GridA α 3 (by decide) le_rfl,
      alikhanovA_half_self_eq erratum4GridA (by decide) le_rfl hA_t2 hA_t3θ hA_τ3 (by norm_num)
        (by rw [hA_t3]; norm_num), hA_sq21, hA_ρ2, hA_b23]
    field_simp; ring
  have hD13_A : D13_A = (132 * Real.sqrt 57 - 935) / (27 * Real.sqrt Real.pi) := by
    dsimp only [D13_A]
    rw [alikhanovKernel_mid erratum4GridA α 3 2 le_rfl le_rfl le_rfl,
      alikhanovA_half_lt_eq erratum4GridA (by decide) le_rfl (by decide) (by decide) hA_t1 hA_t2
        hA_t3θ hA_τ2 (by norm_num) (by norm_num), hA_sq25, hA_sq21, hρA1, hA_b23,
      alikhanovB_half_eq erratum4GridA 3 1 (by decide) le_rfl le_rfl (by decide) hA_t0 hA_t1 hA_t3θ
        hA_τ1 hA_τ2 (by norm_num) (by norm_num), hA_sq57, hA_sq25]
    field_simp; ring
  have h21c_A : ((1 - 2 * θ) / (1 - θ)) * D03_A < D13_A := by
    rw [hθ, hD03_A, hD13_A, show (1 - 2 * (1 / 4 : ℝ)) / (1 - 1 / 4) = 2 / 3 by norm_num]
    have heq : (132 * Real.sqrt 57 - 935) / (27 * Real.sqrt Real.pi) -
        (2 / 3) * (55 / (21 * Real.sqrt Real.pi)) =
        (924 * Real.sqrt 57 - 6875) / (189 * Real.sqrt Real.pi) := by field_simp; ring
    have hlt := sqrt_mul_lt_of_sq_lt 924 57 6875 (by norm_num) (by norm_num)
    have hsub_pos : 0 < (132 * Real.sqrt 57 - 935) / (27 * Real.sqrt Real.pi) -
        (2 / 3) * (55 / (21 * Real.sqrt Real.pi)) := by
      rw [heq]; exact div_pos (sub_pos.mpr hlt) (by positivity)
    linarith
  have h21a_A : D03_A - D13_A < (4 / (11 * erratum4GridA.localStep 3 (by decide) le_rfl)) *
      ∫ s in (erratum4GridA.timeLevel 2 (by decide))..(erratum4GridA.timeLevel 3 le_rfl),
        rlKernel (1 - α) (erratum4GridA.timeLevel 3 le_rfl - s) := by
    rw [hA_τ3, hA_t2, hA_t3]
    change D03_A - D13_A <
      (4 / (11 * (7 / 16 : ℝ))) * ∫ s in (9 / 16 : ℝ)..1, rlKernel (1 - 1 / 2) (1 - s)
    rw [integral_rlKernel_half_to_endpoint (by norm_num),
      sqrt_div_sq _ 7 4 (by norm_num) (by norm_num) (by norm_num), hD03_A, hD13_A]
    have heq : (4 / (11 * (7 / 16 : ℝ))) * (2 * (Real.sqrt 7 / 4) / Real.sqrt Real.pi) -
        (55 / (21 * Real.sqrt Real.pi) -
          (132 * Real.sqrt 57 - 935) / (27 * Real.sqrt Real.pi)) =
        (864 * Real.sqrt 7 + 10164 * Real.sqrt 57 - 77440) / (2079 * Real.sqrt Real.pi) := by
      field_simp; ring
    have hlt7 := sqrt_mul_lt_of_sq_lt 864 7 2285 (by norm_num) (by norm_num)
    have hlt57 := sqrt_mul_lt_of_sq_lt 10164 57 76736 (by norm_num) (by norm_num)
    have hsub_pos : 0 < (4 / (11 * (7 / 16 : ℝ))) * (2 * (Real.sqrt 7 / 4) / Real.sqrt Real.pi) -
        (55 / (21 * Real.sqrt Real.pi) -
          (132 * Real.sqrt 57 - 935) / (27 * Real.sqrt Real.pi)) := by
      rw [heq]; exact div_pos (by linarith) (by positivity)
    linarith
  have hB_t0 : erratum4GridB.timeLevel 0 (by decide) = 0 := by simp [erratum4GridB]
  have hB_t1 : erratum4GridB.timeLevel 1 (by decide) = 1 / 2 := by simp [erratum4GridB]
  have hB_t2 : erratum4GridB.timeLevel 2 (by decide) = 17 / 32 := by simp [erratum4GridB]
  have hB_t3 : erratum4GridB.timeLevel 3 le_rfl = 1 := by simp [erratum4GridB]
  have hB_τ1 : erratum4GridB.localStep 1 le_rfl (by decide) = 1 / 2 := by
    rw [NonuniformTimeGrid.localStep_def, hB_t1, hB_t0, sub_zero]
  have hB_τ2 : erratum4GridB.localStep 2 (by decide) (by decide) = 1 / 32 := by
    rw [NonuniformTimeGrid.localStep_def, hB_t2, hB_t1]; norm_num
  have hB_τ3 : erratum4GridB.localStep 3 (by decide) le_rfl = 15 / 32 := by
    rw [NonuniformTimeGrid.localStep_def, hB_t3, hB_t2]; norm_num
  have hM2_B := erratum4Grid_satisfies_M2 erratum4GridB hB_τ1 (by rw [hB_τ2]; norm_num)
    (by rw [hB_τ3]; norm_num) (by rw [hB_t1, hB_t2]; norm_num) (by rw [hB_t2, hB_t3]; norm_num)
  have hρB1 : erratum4GridB.stepRatio 1 le_rfl (by decide) = 16 := by
    rw [NonuniformTimeGrid.stepRatio_def, hB_τ1, hB_τ2]; norm_num
  have hnotM1_B : ¬ MeshStepRatioBound erratum4GridB := fun hM1 ↦ by
    linarith [hM1 1 le_rfl (by decide), hρB1]
  have hB_ρ2 : erratum4GridB.stepRatio 2 (by decide) le_rfl = 1 / 15 := by
    rw [NonuniformTimeGrid.stepRatio_def, hB_τ2, hB_τ3]; norm_num
  have hB_t3θ : erratum4GridB.shiftedTimeLevel θ 3 (by decide) le_rfl = 113 / 128 := by
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, hB_t2, hB_t3]; norm_num
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden82 : (113 / 128 - 17 / 32 : ℝ) = 45 / (8 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hB_sq45 : Real.sqrt (113 / 128 - 17 / 32) = 3 * Real.sqrt 5 / (8 * Real.sqrt 2) := by
    rw [sqrt_div_sq _ 45 (8 * Real.sqrt 2) (by positivity) (by norm_num) hden82,
      show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num) 5,
      Real.sqrt_sq (by norm_num)]
  have hB_sq49 : Real.sqrt (113 / 128 - 1 / 2) = 7 / (8 * Real.sqrt 2) := by
    rw [sqrt_div_sq _ 49 (8 * Real.sqrt 2) (by positivity) (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num),
      show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB_sq113 := sqrt_div_sq (113 / 128 - 0) 113 (8 * Real.sqrt 2) (by positivity)
    (by norm_num) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hB_b23 : alikhanovB erratum4GridB α 3 2 (by decide) le_rfl (by decide) le_rfl =
      ((161 - 72 * Real.sqrt 5) * Real.sqrt 2 / 6) / Real.sqrt Real.pi := by
    rw [alikhanovB_half_eq erratum4GridB 3 2 (by decide) le_rfl (by decide) le_rfl hB_t1 hB_t2
      hB_t3θ hB_τ2 hB_τ3 (by norm_num) (by norm_num), hB_sq49, hB_sq45]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hD03_B : D03_B = (161 * Real.sqrt 2 / 90) / Real.sqrt Real.pi := by
    dsimp only [D03_B]
    rw [alikhanovKernel_diag erratum4GridB α 3 (by decide) le_rfl,
      alikhanovA_half_self_eq erratum4GridB (by decide) le_rfl hB_t2 hB_t3θ hB_τ3 (by norm_num)
        (by rw [hB_t3]; norm_num), hB_sq45, hB_ρ2, hB_b23]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hD13_B : D13_B =
      ((520 * Real.sqrt 113 - 5313) * Real.sqrt 2 / 102) / Real.sqrt Real.pi := by
    dsimp only [D13_B]
    rw [alikhanovKernel_mid erratum4GridB α 3 2 le_rfl le_rfl le_rfl,
      alikhanovA_half_lt_eq erratum4GridB (by decide) le_rfl (by decide) (by decide) hB_t1 hB_t2
        hB_t3θ hB_τ2 (by norm_num) (by norm_num), hB_sq49, hB_sq45, hρB1, hB_b23,
      alikhanovB_half_eq erratum4GridB 3 1 (by decide) le_rfl le_rfl (by decide) hB_t0 hB_t1 hB_t3θ
        hB_τ1 hB_τ2 (by norm_num) (by norm_num), hB_sq113, hB_sq49]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hB_diff_eq : D13_B - D03_B =
      (4 * Real.sqrt 2 * (975 * Real.sqrt 113 - 10304)) / (765 * Real.sqrt Real.pi) := by
    rw [hD13_B, hD03_B]; field_simp; ring
  have hB_diff_pos : 0 < D13_B - D03_B := by
    rw [hB_diff_eq]
    have hlt := sqrt_mul_lt_of_sq_lt 975 113 10304 (by norm_num) (by norm_num)
    exact div_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
      (sub_pos.mpr hlt)) (by positivity)
  have hD02_B_pos :
      0 < alikhanovKernel erratum4GridB α 2 2 (by decide) (by decide) (by decide) le_rfl := by
    have hB_t2θ : erratum4GridB.shiftedTimeLevel θ 2 (by decide) (by decide) = 67 / 128 := by
      rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]
      have ht1' : erratum4GridB.timeLevel (2 - 1) (by decide) = 1 / 2 := hB_t1
      rw [ht1', hB_t2]; norm_num
    have hsq3 := sqrt_div_sq (67 / 128 - 1 / 2) 3 (8 * Real.sqrt 2) (by positivity) (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    have hsq67 := sqrt_div_sq (67 / 128 - 0) 67 (8 * Real.sqrt 2) (by positivity) (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    have hb12 : alikhanovB erratum4GridB α 2 1 (by decide) (by decide) le_rfl le_rfl =
        ((19 * Real.sqrt 67 - 51 * Real.sqrt 3) * Real.sqrt 2 / 204) / Real.sqrt Real.pi := by
      rw [alikhanovB_half_eq erratum4GridB 2 1 (by decide) (by decide) le_rfl le_rfl hB_t0 hB_t1
        hB_t2θ hB_τ1 hB_τ2 (by norm_num) (by norm_num), hsq67, hsq3]
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    have ha02 : alikhanovA erratum4GridB α 2 2 (by decide) (by decide) (by decide) le_rfl =
        (4 * Real.sqrt 3 * Real.sqrt 2) / Real.sqrt Real.pi := by
      rw [alikhanovA_half_self_eq erratum4GridB (by decide) (by decide) hB_t1 hB_t2θ hB_τ2
        (by norm_num) (by rw [hB_t2]; norm_num), hsq3]
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    have hD02_eq : alikhanovKernel erratum4GridB α 2 2 (by decide) (by decide) (by decide) le_rfl =
        (76 * Real.sqrt 67 * Real.sqrt 2 / 51) / Real.sqrt Real.pi := by
      rw [alikhanovKernel_diag erratum4GridB α 2 le_rfl (by decide), ha02, hρB1, hb12]; ring
    rw [hD02_eq]; positivity
  have hC13_B_neg : C13_B < 0 := by
    dsimp only [C13_B]
    rw [complementaryKernel_pred erratum4GridB α (by decide) le_rfl]
    change (D03_B - D13_B) /
      (alikhanovKernel erratum4GridB α 2 2 (by decide) (by decide) (by decide) le_rfl * D03_B) < 0
    have hD03_pos : 0 < D03_B := by rw [hD03_B]; positivity
    exact div_neg_of_neg_of_pos (sub_neg.mpr (sub_pos.mp hB_diff_pos))
      (mul_pos hD02_B_pos hD03_pos)
  exact ⟨hM2_A, hnotM1_A, hρA1, hM2_B, hnotM1_B, hρB1, hD03_A, hD13_A, h21c_A, h21a_A,
    hB_diff_eq, hB_diff_pos, sub_neg.mpr (sub_pos.mp hB_diff_pos), hC13_B_neg⟩

/-! ### 7. Counterexample 5: Initial-Condition Ansatz and Dimension Mismatch in Example 3.2 -/

/-- Counterexample on $\Omega = [0, 1]$ with nonzero initial datum $v_0(x) = \sin(\pi x)$:
every hard-constrained trial function $\tilde{v}(x, t) = t \cdot x(1 - x) \cdot w(x, t)$ vanishes
at $t = 0$ and fails $\tilde{v}(1/2, 0) = v_0(1/2) = 1$, whereas the shifted ansatz
$\hat{v}(x, t) = v_0(x) + t \cdot x(1 - x) \cdot w(x, t)$ satisfies both initial and Dirichlet
boundary conditions; moreover, the 2D expression $(1 + \omega_{1+\alpha}(t))\sin(\pi x)\sin(\pi y)$
vanishes along $y = 0$, whereas the 1D solution $v_{\mathrm{1D}}(x, t) =
(1 + \omega_{1+\alpha}(t))\sin(\pi x)$ satisfies $({}^C D_{0^+}^\alpha v_{\mathrm{1D}}(x, \cdot))(t)
= \sin(\pi x)$. -/
theorem erratum_example32_dimension_and_ansatz_counterexample :
    let v₀ : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    let v₁D : ℝ → ℝ → ℝ → ℝ := fun α x t ↦ (1 + rlKernel (1 + α) t) * Real.sin (Real.pi * x)
    let v₂D : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun α x y t ↦ (1 + rlKernel (1 + α) t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      v₀ (1 / 2) = 1 ∧ v₀ (1 / 2) ≠ 0 ∧
      (∀ w : ℝ → ℝ → ℝ, (0 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / 2)) * w (1 / 2) 0 = 0 ∧
        (0 : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / 2)) * w (1 / 2) 0 ≠ v₀ (1 / 2)) ∧
      (∀ (w : ℝ → ℝ → ℝ) (x t : ℝ),
        let vHat := fun x' t' ↦ v₀ x' + t' * (x' * (1 - x')) * w x' t'
        vHat x 0 = v₀ x ∧ vHat 0 t = 0 ∧ vHat 1 t = 0) ∧
      (∀ {α t : ℝ}, 0 < α → α < 1 → 0 < t →
        v₂D α (1 / 2) 0 t = 0 ∧ v₂D α (1 / 2) 0 t ≠ 1 + rlKernel (1 + α) t) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 → ∀ x t : ℝ,
        v₁D α x 0 = v₀ x ∧ v₁D α 0 t = 0 ∧ v₁D α 1 t = 0) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 → ∀ x : ℝ, ∀ {t : ℝ}, 0 < t →
        caputoDeriv α 0 (v₁D α x) t = Real.sin (Real.pi * x)) := by
  intro v₀ v₁D v₂D
  have hmem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem_Icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem_Ioo
  have hv₀_half : v₀ (1 / 2) = 1 := by
    dsimp only [v₀]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  refine ⟨hmem_Ioo, hmem_Icc, hv₀_half, by rw [hv₀_half]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; refine ⟨by ring, ?_⟩; rw [hv₀_half]; norm_num
  · intro w x t; refine ⟨by ring, ?_, ?_⟩ <;> simp [v₀]
  · intro α t hα0 _ ht
    have hker : 0 < rlKernel (1 + α) t := by
      rw [rlKernel_def, show (1 + α - 1 : ℝ) = α by ring]
      exact div_pos (Real.rpow_pos_of_pos ht α) (Real.Gamma_pos_of_pos (by linarith))
    have hv2_zero : v₂D α (1 / 2) 0 t = 0 := by simp [v₂D]
    refine ⟨hv2_zero, ?_⟩; rw [hv2_zero]; linarith
  · intro α hα0 _ x t
    have hker0 : rlKernel (1 + α) 0 = 0 := by
      rw [rlKernel_def, show (1 + α - 1 : ℝ) = α by ring, Real.zero_rpow hα0.ne', zero_div]
    refine ⟨?_, ?_, ?_⟩ <;> simp [v₁D, v₀, hker0]
  · intro α hα0 hα1 x t ht
    have hG_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
    let c : ℝ := Real.sin (Real.pi * x) / Real.Gamma (1 + α)
    have hderiv_eq : ∀ s ∈ Ioo (0 : ℝ) t,
        deriv (v₁D α x) s = c * deriv (fun u : ℝ ↦ (u - 0) ^ α) s := by
      intro s hs
      have h1 : HasDerivAt (fun u : ℝ ↦ (u - 0) ^ α) (1 * α * (s - 0) ^ (α - 1)) s :=
        ((hasDerivAt_id' s).sub_const 0).rpow_const (p := α) (Or.inl (sub_pos.mpr hs.1).ne')
      have hr : ∀ u : ℝ, rlKernel (1 + α) u = (u - 0) ^ α / Real.Gamma (1 + α) := fun u ↦ by
        rw [rlKernel_def]; ring_nf
      have hker_deriv : HasDerivAt (fun u ↦ 1 + rlKernel (1 + α) u)
          ((1 * α * (s - 0) ^ (α - 1)) / Real.Gamma (1 + α)) s := by
        simp_rw [hr]
        exact (h1.div_const (Real.Gamma (1 + α))).const_add 1
      have h2 : HasDerivAt (v₁D α x)
          (((1 * α * (s - 0) ^ (α - 1)) / Real.Gamma (1 + α)) * Real.sin (Real.pi * x)) s := by
        simpa [v₁D] using hker_deriv.mul_const (Real.sin (Real.pi * x))
      rw [h1.deriv, h2.deriv]; dsimp only [c]; ring
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv_eq]
    have hsmul : (fun s : ℝ ↦ c * deriv (fun u : ℝ ↦ (u - 0) ^ α) s) =
        c • deriv (fun u : ℝ ↦ (u - 0) ^ α) := rfl
    rw [hsmul, riemannLiouvilleIntegral_const_smul, ← caputoDeriv_def,
      caputoDeriv_sub_rpow hα1 hα0 ht, sub_zero, sub_self, Real.rpow_zero,
      show α + 1 - α = 1 by ring, Real.Gamma_one, div_one, mul_one,
      show α + 1 = 1 + α by ring, smul_eq_mul]
    dsimp only [c]
    exact div_mul_cancel₀ _ hG_pos.ne'

/-! ### 8. Counterexample 6: Traveling-Wave PDE Sign, Parameter, and Scaling -/

/-- Exact evaluation of the 1D and 2D Fisher–Nagumo traveling waves at $(0, 0)$, showing that:
1. With diffusion $-v_{xx}$ and reaction sign $+v(v - 1)(\rho - v)$, the residual at $(0, 0)$ equals
   $-(2\rho - 1) / 4 < 0$ for all $\rho > 1$ (and $-3/4$ at $\rho = 2$).
2. With the advection operator $\partial_t v + \partial_x v + v(v - 1)(\rho - v)$, the residual at
   $(0, 0)$ equals $\frac{1}{2\sqrt{8}} - \frac{2\rho - 1}{4} < 0$ for all $\rho > 1$.
3. With the repaired Fisher–Nagumo operator $\partial_t v - \partial_{xx} v - v(v - 1)(\rho - v)$,
   the residual vanishes identically at every $(x, t) \in \mathbb{R} \times \mathbb{R}$.
4. Setting $\rho = 1$ contradicts $\rho > 1$, and omitting $1/\sqrt{8}$ in the temporal argument of
   the 2D traveling wave yields a nonzero residual at $(0, 0, 0)$ for all $\rho > 1$. -/
theorem erratum_example33_traveling_wave_counterexample :
    let v₁D : ℝ → ℝ → ℝ → ℝ := fun ρ x t ↦
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Real.tanh ((1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2)))
    let v₂D : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun ρ φ x y t ↦
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Real.tanh ((1 / Real.sqrt 8) * (x * Real.sin φ + y * Real.cos φ) -
          t * ((2 * ρ - 1) / Real.sqrt 2))
    (∀ ρ : ℝ,
      v₁D ρ 0 0 = 1 / 2 ∧
      deriv (fun t ↦ v₁D ρ 0 t) 0 = -(2 * ρ - 1) / 8 ∧
      deriv (fun x ↦ v₁D ρ x 0) 0 = 1 / (2 * Real.sqrt 8) ∧
      deriv (fun x ↦ deriv (fun y ↦ v₁D ρ y 0) x) 0 = 0 ∧
      v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) = -(2 * ρ - 1) / 8 ∧
      deriv (fun t ↦ v₁D ρ 0 t) 0 - deriv (fun x ↦ deriv (fun y ↦ v₁D ρ y 0) x) 0 +
        v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) = -(2 * ρ - 1) / 4) ∧
    (deriv (fun t ↦ v₁D 2 0 t) 0 - deriv (fun x ↦ deriv (fun y ↦ v₁D 2 y 0) x) 0 +
      v₁D 2 0 0 * (v₁D 2 0 0 - 1) * (2 - v₁D 2 0 0) = -3 / 4) ∧
    (∀ {ρ : ℝ}, 1 < ρ →
      deriv (fun t ↦ v₁D ρ 0 t) 0 - deriv (fun x ↦ deriv (fun y ↦ v₁D ρ y 0) x) 0 +
        v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) < 0 ∧
      deriv (fun t ↦ v₁D ρ 0 t) 0 + deriv (fun x ↦ v₁D ρ x 0) 0 +
        v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) < 0) ∧
    (∀ ρ x t : ℝ,
      deriv (fun s ↦ v₁D ρ x s) t - deriv (fun u ↦ deriv (fun y ↦ v₁D ρ y t) u) x -
        v₁D ρ x t * (v₁D ρ x t - 1) * (ρ - v₁D ρ x t) = 0) ∧
    ¬ ((1 : ℝ) > 1) ∧
    (∀ {ρ : ℝ}, 1 < ρ → ∀ φ : ℝ,
      deriv (fun t ↦ v₂D ρ φ 0 0 t) 0 = -(2 * ρ - 1) / (2 * Real.sqrt 2) ∧
      deriv (fun t ↦ v₂D ρ φ 0 0 t) 0 -
        (deriv (fun x ↦ deriv (fun u ↦ v₂D ρ φ u 0 0) x) 0 +
          deriv (fun y ↦ deriv (fun u ↦ v₂D ρ φ 0 u 0) y) 0) -
        v₂D ρ φ 0 0 0 * (v₂D ρ φ 0 0 0 - 1) * (ρ - v₂D ρ φ 0 0 0) ≠ 0) := by
  intro v₁D v₂D
  have hsq82 : Real.sqrt 8 * Real.sqrt 2 = 4 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
      show (8 * 2 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv82 : (1 / Real.sqrt 8) * (1 / Real.sqrt 2) = 1 / 4 := by
    rw [one_div_mul_one_div, hsq82]
  have hsq8_sq : (1 / Real.sqrt 8) ^ 2 = 1 / 8 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have harg : ∀ ρ x s : ℝ, (1 / Real.sqrt 8) * (x - s * ((2 * ρ - 1) / Real.sqrt 2)) =
      -((2 * ρ - 1) / 4) * s + (1 / Real.sqrt 8) * x := fun ρ x s ↦ by
    calc (1 / Real.sqrt 8) * (x - s * ((2 * ρ - 1) / Real.sqrt 2))
        = -((1 / Real.sqrt 8) * (1 / Real.sqrt 2)) * (2 * ρ - 1) * s +
            (1 / Real.sqrt 8) * x := by ring
      _ = -((2 * ρ - 1) / 4) * s + (1 / Real.sqrt 8) * x := by rw [hinv82]; ring
  have hdt : ∀ ρ x t : ℝ, deriv (fun s ↦ v₁D ρ x s) t = -((2 * ρ - 1) / 8) *
      (1 - Real.tanh ((1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2))) ^ 2) := by
    intro ρ x t
    have hfun : (fun s ↦ v₁D ρ x s) = fun s ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        Real.tanh (-((2 * ρ - 1) / 4) * s + (1 / Real.sqrt 8) * x) :=
      funext fun s ↦ by dsimp only [v₁D]; rw [harg ρ x s]
    rw [hfun, deriv_half_add_half_tanh_linear, harg ρ x t]; ring
  have harg_x : ∀ ρ t x : ℝ, (1 / Real.sqrt 8) * x +
      (-(1 / Real.sqrt 8) * (t * ((2 * ρ - 1) / Real.sqrt 2))) =
      (1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2)) := fun ρ t x ↦ by ring
  have hfun_x : ∀ ρ t : ℝ, (fun u ↦ v₁D ρ u t) = fun u ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
      Real.tanh ((1 / Real.sqrt 8) * u +
        (-(1 / Real.sqrt 8) * (t * ((2 * ρ - 1) / Real.sqrt 2)))) :=
    fun ρ t ↦ funext fun u ↦ by dsimp only [v₁D]; rw [harg_x]
  have hdx : ∀ ρ t x : ℝ, deriv (fun u ↦ v₁D ρ u t) x = (1 / (2 * Real.sqrt 8)) *
      (1 - Real.tanh ((1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2))) ^ 2) := by
    intro ρ t x; rw [hfun_x ρ t, deriv_half_add_half_tanh_linear, harg_x]; ring
  have hdxx : ∀ ρ t x : ℝ, deriv (fun u ↦ deriv (fun y ↦ v₁D ρ y t) u) x =
      -(1 / 8) * Real.tanh ((1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2))) *
        (1 - Real.tanh ((1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2))) ^ 2) :=
    fun ρ t x ↦ by rw [hfun_x ρ t, deriv_second_half_add_half_tanh_linear, hsq8_sq, harg_x]
  have h1D_at0 : ∀ ρ : ℝ, v₁D ρ 0 0 = 1 / 2 ∧
      deriv (fun t ↦ v₁D ρ 0 t) 0 = -(2 * ρ - 1) / 8 ∧
      deriv (fun x ↦ v₁D ρ x 0) 0 = 1 / (2 * Real.sqrt 8) ∧
      deriv (fun x ↦ deriv (fun y ↦ v₁D ρ y 0) x) 0 = 0 ∧
      v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) = -(2 * ρ - 1) / 8 ∧
      deriv (fun t ↦ v₁D ρ 0 t) 0 - deriv (fun x ↦ deriv (fun y ↦ v₁D ρ y 0) x) 0 +
        v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) = -(2 * ρ - 1) / 4 := by
    intro ρ
    have hv0 : v₁D ρ 0 0 = 1 / 2 := by simp [v₁D]
    have hdt0 : deriv (fun t ↦ v₁D ρ 0 t) 0 = -(2 * ρ - 1) / 8 := by rw [hdt ρ 0 0]; simp; ring
    have hdx0 : deriv (fun x ↦ v₁D ρ x 0) 0 = 1 / (2 * Real.sqrt 8) := by rw [hdx ρ 0 0]; simp
    have hdxx0 : deriv (fun x ↦ deriv (fun y ↦ v₁D ρ y 0) x) 0 = 0 := by rw [hdxx ρ 0 0]; simp
    have hreact0 : v₁D ρ 0 0 * (v₁D ρ 0 0 - 1) * (ρ - v₁D ρ 0 0) = -(2 * ρ - 1) / 8 := by
      rw [hv0]; ring
    refine ⟨hv0, hdt0, hdx0, hdxx0, hreact0, ?_⟩; rw [hdt0, hdxx0, hreact0]; ring
  refine ⟨h1D_at0, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [(h1D_at0 2).2.2.2.2.2]; norm_num
  · intro ρ hρ; obtain ⟨_, hdt0, hdx0, _, hreact0, hres0⟩ := h1D_at0 ρ
    refine ⟨by rw [hres0]; linarith, ?_⟩; rw [hdt0, hdx0, hreact0]
    have hsq8_gt2 := sqrt_mul_lt_of_sq_lt 1 8 2 (by norm_num) (by norm_num)
    rw [one_mul] at hsq8_gt2
    have hadv_lt : 1 / (2 * Real.sqrt 8) < 1 / 4 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
    linarith
  · intro ρ x t; rw [hdt ρ x t, hdxx ρ t x]
    set z := (1 / Real.sqrt 8) * (x - t * ((2 * ρ - 1) / Real.sqrt 2))
    have hv_eq : v₁D ρ x t = (1 + Real.tanh z) / 2 := by dsimp only [v₁D, z]; ring
    rw [hv_eq]; ring
  · intro ρ hρ φ
    have hdt2D : deriv (fun t ↦ v₂D ρ φ 0 0 t) 0 = -(2 * ρ - 1) / (2 * Real.sqrt 2) := by
      have hfun : (fun t ↦ v₂D ρ φ 0 0 t) = fun t ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Real.tanh (-((2 * ρ - 1) / Real.sqrt 2) * t + 0) :=
        funext fun t ↦ by dsimp only [v₂D]; congr 3; ring
      rw [hfun, deriv_half_add_half_tanh_linear]; simp; ring
    have hdxx2D : deriv (fun x ↦ deriv (fun u ↦ v₂D ρ φ u 0 0) x) 0 = 0 := by
      have hfun : (fun u ↦ v₂D ρ φ u 0 0) = fun u ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Real.tanh ((Real.sin φ / Real.sqrt 8) * u + 0) :=
        funext fun u ↦ by dsimp only [v₂D]; congr 3; ring
      rw [hfun, deriv_second_half_add_half_tanh_linear]; simp
    have hdyy2D : deriv (fun y ↦ deriv (fun u ↦ v₂D ρ φ 0 u 0) y) 0 = 0 := by
      have hfun : (fun u ↦ v₂D ρ φ 0 u 0) = fun u ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Real.tanh ((Real.cos φ / Real.sqrt 8) * u + 0) :=
        funext fun u ↦ by dsimp only [v₂D]; congr 3; ring
      rw [hfun, deriv_second_half_add_half_tanh_linear]; simp
    have hv2D0 : v₂D ρ φ 0 0 0 = 1 / 2 := by simp [v₂D]
    refine ⟨hdt2D, ?_⟩; rw [hdt2D, hdxx2D, hdyy2D, hv2D0]; intro hzero
    have hnum_pos : 0 < 2 * ρ - 1 := by linarith
    have heq : (2 * ρ - 1) / (2 * Real.sqrt 2) = (2 * ρ - 1) / 8 := by
      have h1 : -(2 * ρ - 1) / (2 * Real.sqrt 2) = -((2 * ρ - 1) / (2 * Real.sqrt 2)) := by ring
      have h2 : (1 / 2 : ℝ) * (1 / 2 - 1) * (ρ - 1 / 2) = -(2 * ρ - 1) / 8 := by ring
      linarith
    rw [div_eq_div_iff (by positivity) (by norm_num)] at heq
    have h8 : (8 : ℝ) = 2 * Real.sqrt 2 := mul_left_cancel₀ hnum_pos.ne' heq
    have hsq : (8 : ℝ) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by rw [h8]
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-! ### 9. Counterexample 7: Printed Lower Limit in $\mathbf{a}^{(k-n,k)}$ and Lemma 2.1(a) -/

/-- Counterexample on the uniform 2-step grid ($T = 2, K = 2$, $\alpha = 1/2$) satisfying **M1** and
**M2**, refuting the printed lower limit $t_n$ in the definition of $\mathbf{a}^{(k-n,k)}$
(`arXiv_preprint.tex`, line 379) and the printed lower bound in Lemma 2.1(a) (`\label{main_a}`,
lines 408–409):
1. At $k = 2, n = 1$, $\min\{t_1, t_{2-\theta}\} = t_1 = 1$, so the printed integral
   $\frac{1}{\tau_1} \int_{t_1}^{\min\{t_1, t_{2-\theta}\}} \omega_{1-\alpha}(t_{2-\theta} - s)\,
   \mathrm{d}s$ equals $0$, whereas `alikhanovA` equals $(\sqrt{7} - \sqrt{3})/\sqrt{\pi} > 0$;
   moreover at $k = 1, n = 1$, $\min\{t_1, t_{1-\theta}\} = 3/4 < 1 = t_1$, reversing the limits.
2. In Lemma 2.1(a), the printed range $1 \le n \le k$ hits $n = k = 1$, where the index
   $k - n - 1$ underflows (yielding $\mathcal{D}^{(0,1)} - \mathcal{D}^{(0,1)} = 0 <
   \frac{8}{11\sqrt{\pi}} = \frac{4}{11\tau_1}\int_{t_0}^{t_1} \omega_{1-\alpha}(t_1 - s)\,
   \mathrm{d}s$), while for $k = 2, n = 1$, every $s \in (t_1, t_2] = (1, 2]$ makes the printed
   kernel argument $t_n - s = 1 - s$ strictly negative. -/
theorem erratum_alikhanovA_and_lemma21a_counterexample :
    let G := gradedTimeGrid (T := 2) zero_lt_two (by decide : 1 ≤ 2) le_rfl
    let α : ℝ := 1 / 2
    let θ := offsetParam α
    let t₀ := G.timeLevel 0 (by decide)
    let t₁ := G.timeLevel 1 (by decide)
    let t₂ := G.timeLevel 2 le_rfl
    let t₁θ := G.shiftedTimeLevel θ 1 le_rfl (by decide)
    let t₂θ := G.shiftedTimeLevel θ 2 (by decide) le_rfl
    let τ₁ := G.localStep 1 le_rfl (by decide)
    let printedA₁₂ := (1 / τ₁) * ∫ s in t₁..(min t₁ t₂θ), shiftedKernel G α 2 (by decide) le_rfl s
    let rhs₁₁ := (4 / (11 * τ₁)) * ∫ s in t₀..t₁, rlKernel (1 - α) (t₁ - s)
    MeshStepRatioBound G ∧ MeshGradedRegularity G 1 1 2 ∧
      printedA₁₂ = 0 ∧
      alikhanovA G α 2 1 (by decide) le_rfl le_rfl (by decide) =
        (Real.sqrt 7 - Real.sqrt 3) / Real.sqrt Real.pi ∧
      printedA₁₂ < alikhanovA G α 2 1 (by decide) le_rfl le_rfl (by decide) ∧
      min t₁ t₁θ < t₁ ∧
      ¬ (1 + 1 ≤ 1) ∧
      (alikhanovKernel G α 1 1 le_rfl (by decide) le_rfl le_rfl -
        alikhanovKernel G α 1 1 le_rfl (by decide) le_rfl le_rfl = 0) ∧
      rhs₁₁ = 8 / (11 * Real.sqrt Real.pi) ∧
      0 < rhs₁₁ ∧
      (∀ s ∈ Ioc t₁ t₂, t₁ - s < 0) ∧
      (4 / (11 * τ₁)) * ∫ s in t₀..t₁, rlKernel (1 - α) (t₂ - s) ≤
        alikhanovKernel G α 2 1 (by decide) le_rfl le_rfl (by decide) := by
  intro G α θ t₀ t₁ t₂ t₁θ t₂θ τ₁ printedA₁₂ rhs₁₁
  have hM1 := gradedTimeGrid_satisfies_M1 zero_lt_two (by decide : 1 ≤ 2) le_rfl
  have hM2 := gradedTimeGrid_one_satisfies_M2 zero_lt_two (by decide : 1 ≤ 2)
  have ht₀ : t₀ = 0 := by simp [t₀, G]
  have ht₁ : t₁ = 1 := by simp [t₁, G]
  have ht₂ : t₂ = 2 := by simp [t₂, G]
  have hθ : θ = 1 / 4 := by norm_num [θ, α, offsetParam_def]
  have ht₁θ : t₁θ = 3 / 4 := by
    dsimp only [t₁θ]; rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]
    have ht0' : G.timeLevel (1 - 1) (by decide) = 0 := ht₀
    have ht1' : G.timeLevel 1 (by decide) = 1 := ht₁
    rw [ht0', ht1']; norm_num
  have ht₂θ : t₂θ = 7 / 4 := by
    dsimp only [t₂θ]; rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]
    have ht1' : G.timeLevel (2 - 1) (by decide) = 1 := ht₁
    have ht2' : G.timeLevel 2 (by decide) = 2 := ht₂
    rw [ht1', ht2']; norm_num
  have hτ₁ : τ₁ = 1 := by
    dsimp only [τ₁]; rw [gradedTimeGrid_one_localStep zero_lt_two (by decide)]; norm_num
  have hmin₂ : min t₁ t₂θ = t₁ := min_eq_left (by rw [ht₁, ht₂θ]; norm_num)
  have hprintedA₁₂ : printedA₁₂ = 0 := by
    dsimp only [printedA₁₂]; rw [hmin₂, intervalIntegral.integral_same, mul_zero]
  have ha₁₂ : alikhanovA G α 2 1 (by decide) le_rfl le_rfl (by decide) =
      (Real.sqrt 7 - Real.sqrt 3) / Real.sqrt Real.pi := by
    have hsq1 := sqrt_div_sq (7 / 4 - 0) 7 2 (by norm_num) (by norm_num) (by norm_num)
    have hsq2 := sqrt_div_sq (7 / 4 - 1) 3 2 (by norm_num) (by norm_num) (by norm_num)
    rw [alikhanovA_half_lt_eq G (k := 2) (n := 1) (by decide) le_rfl le_rfl (by decide)
      ht₀ ht₁ ht₂θ hτ₁ (by norm_num) (by norm_num), hsq1, hsq2]; ring
  have ha₁₂_pos : 0 < alikhanovA G α 2 1 (by decide) le_rfl le_rfl (by decide) := by
    rw [ha₁₂]
    exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
      (Real.sqrt_pos.mpr Real.pi_pos)
  have hmin₁ : min t₁ t₁θ < t₁ := by rw [ht₁, ht₁θ]; norm_num
  have hrhs₁₁ : rhs₁₁ = 8 / (11 * Real.sqrt Real.pi) := by
    dsimp only [rhs₁₁]
    rw [hτ₁, ht₀, ht₁, integral_rlKernel_half_to_endpoint (by norm_num), sub_zero, Real.sqrt_one]
    ring
  have hrhs₁₁_pos : 0 < rhs₁₁ := by rw [hrhs₁₁]; positivity
  refine ⟨hM1, hM2, hprintedA₁₂, ha₁₂, ?_, hmin₁, by omega, sub_self _, hrhs₁₁, hrhs₁₁_pos,
    ?_, ?_⟩
  · rw [hprintedA₁₂]; exact ha₁₂_pos
  · intro s hs; rw [ht₁] at hs ⊢; linarith [hs.1]
  · exact lemma21_a_lower G hM1 (by norm_num) (by norm_num) 2 1 (by decide) le_rfl le_rfl
      (by decide)

end

end Papers.arxiv_2605_01305
