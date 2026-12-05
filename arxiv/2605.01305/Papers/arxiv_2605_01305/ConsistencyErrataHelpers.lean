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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_01305.FastConsistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical and Discrete Kernel Helpers for Consistency Errata (`arXiv:2605.01305`)

Helper lemmas supporting the machine-verified counterexamples for Lemma 2.3 and Theorem 2.4 of
Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive
Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>).

## Main declarations

* Elementary real, continuity, and derivative helpers: `sqrt_mul_lt_of_sq_lt`, `sqrt_div_sq`,
  `hasDerivAt_sub_const_id`, `continuous_ite_le`, `hasDerivAt_ite_le`.
* Explicit $\alpha = 1/2$ Riemann–Liouville, Alikhanov, and complementary kernel evaluations:
  `rlKernel_half_eq`, `integral_rlKernel_half_to_endpoint`, `alikhanovA_half_self_eq`,
  `alikhanovA_half_lt_eq`, `alikhanovB_half_eq`, `complementaryKernel_pred`.
* SOE perturbation bounds on linear functions and uniform-mesh discrete kernel bounds:
  `soeSurrogate_perturb_err`, `fastConsistencyError_linear_perturb_lb`,
  `uniform_sum_alikhanovKernel_le`, `uniform_tail_complementary_sum_lb`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3: Lemma 2.3
  (`\label{lemma23}`, lines 511–538) and Theorem 2.4 (`\label{err_thm}`, lines 544–562).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-- Deduces $c < a \sqrt{b}$ from $0 \le a$ and $c^2 < a^2 b$. -/
theorem sqrt_mul_lt_of_sq_lt (a b c : ℝ) (ha : 0 ≤ a)
    (hsq : c ^ 2 < a ^ 2 * b) : c < a * Real.sqrt b := by
  have hb : 0 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hsq' : c ^ 2 < (a * Real.sqrt b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hb]; exact hsq
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ha (Real.sqrt_nonneg b)) hsq'

/-- Evaluates $\sqrt{n / d^2} = \sqrt{n} / d$ for $0 < d$ and $0 \le n$. -/
theorem sqrt_div_sq (x n d : ℝ) (hd : 0 < d) (hn : 0 ≤ n) (h : x = n / d ^ 2) :
    Real.sqrt x = Real.sqrt n / d := by
  rw [h, Real.sqrt_div hn, Real.sqrt_sq hd.le]

/-- Derivative of $x \mapsto c - x$ is $-1$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_sub_const_id (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c - x) (-1) s := by
  have h : HasDerivAt (fun x : ℝ ↦ c + -x) (0 + -1) s :=
    (hasDerivAt_const s c).add (hasDerivAt_id s).neg
  simpa only [← sub_eq_add_neg, zero_sub] using h

/-- Gluing two continuous functions across $t \le c$ when $f(c) = g(c)$ yields a continuous
function. -/
theorem continuous_ite_le {c : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f c = g c) : Continuous (fun t ↦ if t ≤ c then f t else g t) :=
  Continuous.if (fun x hx ↦ by
    have hx' : x = c := by
      change x ∈ frontier (Iic c) at hx
      simpa [frontier_Iic] using hx
    simp [hx', hfg]) hf hg

/-- Piecewise differentiable gluing at $c$ when $f(c) = g(c)$ and $f'(c) = g'(c)$. -/
theorem hasDerivAt_ite_le {c : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hfg : f c = g c) (hfg' : f' c = g' c) (t : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ c then f x else g x) (if t ≤ c then f' t else g' t) t := by
  rcases lt_trichotomy t c with hlt | hEq | hgt
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hlt.le).elim)]
    exact (hf t).congr_of_eventuallyEq
      ((eventually_lt_nhds hlt).mono fun x hx ↦ ite_eq_left_iff.mpr (fun hn ↦ (hn hx.le).elim))
  · rw [hEq, ite_eq_left_iff.mpr (fun hn ↦ (hn le_rfl).elim),
      hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro k hk
    have hf0 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp (hf c)) hk
    have hg0 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp (hg c)) hk
    filter_upwards [hf0, hg0] with h hhf hhg
    by_cases hc : c + h ≤ c
    · simpa only [hc, ↓reduceIte, le_rfl] using hhf
    · simpa only [hc, ↓reduceIte, le_rfl, hfg, hfg'] using hhg
  · rw [ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr hgt hle).elim)]
    exact (hg t).congr_of_eventuallyEq
      ((eventually_gt_nhds hgt).mono fun x hx ↦
        ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr hx hle).elim))

/-- Explicit evaluation of the Riemann–Liouville kernel for $\alpha = 1/2$:
$\omega_{1/2}(x) = (\sqrt{x}\sqrt{\pi})^{-1}$ for $x > 0$. -/
theorem rlKernel_half_eq {x : ℝ} (hx : 0 < x) :
    rlKernel (1 - 1 / 2) x = 1 / (Real.sqrt x * Real.sqrt Real.pi) := by
  rw [rlKernel_def, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring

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
    intro s hs; rw [uIcc_of_le hab] at hs
    have hcs : 0 < c - s := sub_pos.mpr (hs.2.trans_lt hbc)
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (c - x)) (-1 / (2 * Real.sqrt (c - s))) s :=
      (hasDerivAt_sub_const_id c s).sqrt hcs.ne'
    have h3 : HasDerivAt F ((-2 * (-1 / (2 * Real.sqrt (c - s)))) / Real.sqrt Real.pi) s :=
      (h2.const_mul (-2)).div_const (Real.sqrt Real.pi)
    rw [rlKernel_half_eq hcs]
    refine h3.congr_deriv ?_
    have hsq : Real.sqrt (c - s) ≠ 0 := (Real.sqrt_pos.mpr hcs).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_rlKernel_half_sub hab hbc).intervalIntegrable]
  dsimp only [F]; ring

/-- Closed-form integral $\int_a^c \omega_{1/2}(c - s)\,ds = 2\sqrt{c - a}/\sqrt{\pi}$
for $a \le c$. -/
theorem integral_rlKernel_half_to_endpoint {a c : ℝ} (hac : a ≤ c) :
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
    intro s hs; rw [uIcc_of_le hab] at hs
    have hcs : 0 < c - s := sub_pos.mpr (hs.2.trans_lt hbc)
    have h1 := hasDerivAt_sub_const_id c s
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (c - x)) (-1 / (2 * Real.sqrt (c - s))) s :=
      h1.sqrt hcs.ne'
    have hF0 : HasDerivAt
        (fun x ↦ (2 * (c - x) * Real.sqrt (c - x) - 6 * (c - m) * Real.sqrt (c - x)) /
          (3 * Real.sqrt Real.pi))
        ((2 * ((-1) * Real.sqrt (c - s) + (c - s) * (-1 / (2 * Real.sqrt (c - s)))) -
          6 * (c - m) * (-1 / (2 * Real.sqrt (c - s)))) / (3 * Real.sqrt Real.pi)) s := by
      convert (((h1.mul h2).const_mul 2).sub (h2.const_mul (6 * (c - m)))).div_const
        (3 * Real.sqrt Real.pi) using 1
      ext y; simp only [Pi.sub_apply, Pi.mul_apply]; ring
    rw [rlKernel_half_eq hcs]
    refine hF0.congr_deriv ?_
    have hsq : Real.sqrt (c - s) ≠ 0 := (Real.sqrt_pos.mpr hcs).ne'
    have hsq_sq : Real.sqrt (c - s) * Real.sqrt (c - s) = c - s := Real.mul_self_sqrt hcs.le
    field_simp; nlinarith [hsq_sq]
  have hcont : ContinuousOn (fun s ↦ (s - m) * rlKernel (1 - 1 / 2) (c - s)) (uIcc a b) :=
    (continuousOn_id.sub continuousOn_const).mul (continuousOn_rlKernel_half_sub hab hbc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; ring

/-- Exact formula for diagonal $a_{0}^{(k)}$ at $\alpha = 1/2$. -/
theorem alikhanovA_half_self_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {a c τk : ℝ}
    (ha : G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) = a)
    (hc : G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK = c)
    (hτk : G.localStep k hk1 hkK = τk) (hac : a ≤ c) (hck : c ≤ G.timeLevel k hkK) :
    alikhanovA G (1 / 2) k k hk1 hkK hk1 le_rfl =
      (2 * Real.sqrt (c - a) / τk) / Real.sqrt Real.pi := by
  rw [alikhanovA_def]
  simp_rw [shiftedKernel_def]
  rw [ha, hc, hτk, min_eq_right hck, integral_rlKernel_half_to_endpoint hac]; ring

/-- Exact formula for off-diagonal $a_{k-n}^{(k)}$ ($n \le k$) at $\alpha = 1/2$. -/
theorem alikhanovA_half_lt_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hn1 : 1 ≤ n) (hnk : n ≤ k) {a b c τn : ℝ}
    (ha : G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK)) = a)
    (hb : G.timeLevel n (hnk.trans hkK) = b)
    (hc : G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK = c)
    (hτn : G.localStep n hn1 (hnk.trans hkK) = τn) (hab : a ≤ b) (hbc : b < c) :
    alikhanovA G (1 / 2) k n hk1 hkK hn1 hnk =
      (2 * (Real.sqrt (c - a) - Real.sqrt (c - b)) / τn) / Real.sqrt Real.pi := by
  rw [alikhanovA_def]
  simp_rw [shiftedKernel_def]
  rw [ha, hb, hc, hτn, min_eq_left hbc.le, integral_rlKernel_half_sub hab hbc]; ring

/-- Exact formula for Alikhanov coefficient $b_{k-n}^{(k)}$ ($n + 1 \le k$) at $\alpha = 1/2$. -/
theorem alikhanovB_half_eq {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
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

/-- Sub-diagonal complementary kernel evaluation $\mathsf{C}^{(1,k)}$ for $k \ge 2$. -/
theorem complementaryKernel_pred {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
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

/-- Appending one slow-decaying exponential $(s_{\mathrm{app}}, \frac{9}{10}\epsilon)$ to an
$\epsilon/20$-accurate SOE surrogate preserves positivity and achieves uniform $\epsilon$
accuracy on $[a_0, T_0]$. -/
theorem soeSurrogate_perturb_err {Nq₀ : ℕ} (s₀ ν₀ : Fin Nq₀ → ℝ)
    {sApp α ε a₀ T₀ : ℝ} (hsApp : 0 < sApp) (hε : 0 < ε) (ha₀ : 0 ≤ a₀)
    (hs₀ : ∀ l, 0 < s₀ l) (hν₀ : ∀ l, 0 < ν₀ l)
    (herr₀ : ∀ t ∈ Icc a₀ T₀, |rlKernel (1 - α) t - soeSurrogate s₀ ν₀ t| ≤ ε / 20) :
    let s : Fin (Nq₀ + 1) → ℝ := Fin.cons sApp s₀
    let ν : Fin (Nq₀ + 1) → ℝ := Fin.cons ((9 / 10) * ε) ν₀
    1 ≤ Nq₀ + 1 ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ t : ℝ, soeSurrogate s ν t =
        (9 / 10) * ε * Real.exp (-sApp * t) + soeSurrogate s₀ ν₀ t) ∧
      (∀ t ∈ Icc a₀ T₀, |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) := by
  intro s ν
  have hsurr : ∀ t : ℝ, soeSurrogate s ν t =
      (9 / 10) * ε * Real.exp (-sApp * t) + soeSurrogate s₀ ν₀ t := fun t ↦ by
    rw [soeSurrogate_def, Fin.sum_univ_succ, soeSurrogate_def]; simp [s, ν]
  refine ⟨Nat.le_add_left 1 Nq₀, Fin.cases hsApp hs₀,
    Fin.cases (by positivity : 0 < (9 / 10 : ℝ) * ε) hν₀, hsurr, ?_⟩
  intro t ht
  rw [hsurr t]
  have htri := abs_sub_le (rlKernel (1 - α) t) (soeSurrogate s₀ ν₀ t)
    ((9 / 10) * ε * Real.exp (-sApp * t) + soeSurrogate s₀ ν₀ t)
  have h1 := herr₀ t ht
  have h2 : |soeSurrogate s₀ ν₀ t -
      ((9 / 10) * ε * Real.exp (-sApp * t) + soeSurrogate s₀ ν₀ t)| ≤ (9 / 10) * ε := by
    rw [show soeSurrogate s₀ ν₀ t - ((9 / 10) * ε * Real.exp (-sApp * t) + soeSurrogate s₀ ν₀ t) =
      -((9 / 10) * ε * Real.exp (-sApp * t)) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (9 / 10) * ε), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-sApp * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ha₀, ht.1])
    nlinarith
  linarith

private lemma fastConsistencyError_linear {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s ν : Fin Nq → ℝ) (M : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    fastConsistencyError G α s ν (fun t ↦ M * t) k hk1 hkK =
      M * ∫ ξ in (0 : ℝ)..(G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)),
        (shiftedKernel G α k hk1 hkK ξ -
          soeSurrogate s ν (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ)) := by
  let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hkm1K : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  let tkm1 := G.timeLevel (k - 1) hkm1K
  have htS0 : 0 < tS := G.shiftedTimeLevel_pos (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)
  have ht0_km1 : 0 ≤ tkm1 := G.timeLevel_nonneg _ _
  have hkm1_lt : tkm1 ≤ tS :=
    (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)).le
  let vGrid : ℕ → ℝ := fun j ↦ if hj : j ≤ K then M * G.timeLevel j hj else 0
  have hbd_step : ∀ m (hm1 : 1 ≤ m) (hmK : m ≤ K),
      backwardDiff vGrid m = M * G.localStep m hm1 hmK := fun m hm1 hmK ↦ by
    have hmm1K : m - 1 ≤ K := (Nat.sub_le m 1).trans hmK
    rw [backwardDiff_def, G.localStep_def]
    simp only [vGrid, hmK, hmm1K, ↓reduceDIte]; ring
  have hquad : ∀ m (hm1 : 1 ≤ m) (hmK : m + 1 ≤ K) (ξ : ℝ),
      quadInterpDeriv G vGrid m hm1 hmK ξ = M := fun m hm1 hmK ξ ↦ by
    have hmle : m ≤ K := Nat.le_of_succ_le hmK
    have hτm_ne : G.localStep m hm1 hmle ≠ 0 := (G.localStep_pos m hm1 hmle).ne'
    have hτm1_ne : G.localStep (m + 1) (Nat.le_add_left 1 m) hmK ≠ 0 :=
      (G.localStep_pos (m + 1) (Nat.le_add_left 1 m) hmK).ne'
    rw [quadInterpDeriv_def, hbd_step m hm1 hmle, hbd_step (m + 1) (Nat.le_add_left 1 m) hmK,
      NonuniformTimeGrid.stepRatio_def]
    field_simp; ring
  have hcap : MeasureTheory.caputoDeriv α 0 (fun t ↦ M * t) tS =
      M * ∫ ξ in (0 : ℝ)..tS, shiftedKernel G α k hk1 hkK ξ := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      intervalIntegral.integral_of_le htS0.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
    have hd : deriv (fun t : ℝ ↦ M * t) ξ = M := by simp
    rw [hd, smul_eq_mul, shiftedKernel_def, rlKernel_def]; ring
  have hcont_soe : Continuous (fun ξ : ℝ ↦ soeSurrogate s ν (tS - ξ)) :=
    (contDiff_soeSurrogate s ν).continuous.comp (continuous_const.sub continuous_id)
  have hfast : fastAlikhanovCaputo G α s ν vGrid k hk1 hkK =
      M * (∫ ξ in tkm1..tS, shiftedKernel G α k hk1 hkK ξ) +
        M * ∫ ξ in (0 : ℝ)..tkm1, soeSurrogate s ν (tS - ξ) := by
    rw [fastAlikhanovCaputo_eq_interpolant_integral G hα0 s ν vGrid k hk1 hkK,
      hbd_step k hk1 hkK]
    have hτk_ne : G.localStep k hk1 hkK ≠ 0 := (G.localStep_pos k hk1 hkK).ne'
    have h1 : (∫ ξ in tkm1..tS,
        shiftedKernel G α k hk1 hkK ξ * (M * G.localStep k hk1 hkK / G.localStep k hk1 hkK)) =
        M * ∫ ξ in tkm1..tS, shiftedKernel G α k hk1 hkK ξ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      have hdiv : M * G.localStep k hk1 hkK / G.localStep k hk1 hkK = M := by field_simp
      rw [hdiv]; ring
    have h2 : (∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
        ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
            (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
          (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
          soeSurrogate s ν (tS - ξ) *
            quadInterpDeriv G vGrid m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ) =
        M * ∫ ξ in (0 : ℝ)..tkm1, soeSurrogate s ν (tS - ξ) := by
      let nodes : ℕ → ℝ := fun n ↦ G.timeLevel (min n K) (min_le_right n K)
      have hbij : (∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            soeSurrogate s ν (tS - ξ) *
              quadInterpDeriv G vGrid m.1 (Finset.mem_Icc.mp m.2).1
                ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ) =
          M * ∑ n ∈ Finset.range (k - 1),
            ∫ ξ in (nodes n)..(nodes (n + 1)), soeSurrogate s ν (tS - ξ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ m.1 - 1)
          (fun m _ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp m.2; omega))
          (fun m₁ _ m₂ _ h ↦ Subtype.ext (by
            have h1 := Finset.mem_Icc.mp m₁.2; have h2 := Finset.mem_Icc.mp m₂.2; omega))
          (fun n hn ↦ ⟨⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by
            rw [Finset.mem_range] at hn; omega⟩⟩, Finset.mem_attach _ _, by simp⟩)
          (fun m _ ↦ by
            have hm := Finset.mem_Icc.mp m.2
            have h_eq : ∀ ξ, soeSurrogate s ν (tS - ξ) *
                quadInterpDeriv G vGrid m.1 hm.1 ((by omega : m.1 + 1 ≤ k).trans hkK) ξ =
                M * soeSurrogate s ν (tS - ξ) := fun ξ ↦ by
              rw [hquad m.1 hm.1 ((by omega : m.1 + 1 ≤ k).trans hkK) ξ]; ring
            rw [intervalIntegral.integral_congr fun ξ _ ↦ h_eq ξ,
              intervalIntegral.integral_const_mul]
            congr 1
            have hn1 : G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
                ((hm.2.trans (Nat.sub_le k 1)).trans hkK)) = nodes (m.1 - 1) :=
              G.timeLevel_congr (by omega) _ _
            have hn2 : G.timeLevel m.1 ((hm.2.trans (Nat.sub_le k 1)).trans hkK) =
                nodes (m.1 - 1 + 1) :=
              G.timeLevel_congr (by omega) _ _
            rw [hn1, hn2])
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := nodes)
        (n := k - 1) (f := fun ξ ↦ soeSurrogate s ν (tS - ξ))
        (fun _ _ ↦ hcont_soe.intervalIntegrable _ _)
      have h0 : nodes 0 = 0 :=
        (G.timeLevel_congr (Nat.zero_min K) (min_le_right 0 K) (Nat.zero_le K)).trans
          G.timeLevel_zero
      have hl : nodes (k - 1) = tkm1 := G.timeLevel_congr (by omega) _ _
      rw [hbij, hadj, h0, hl]
    rw [h1, h2]
  have hi_ker1 := intervalIntegrable_shiftedKernel G hα1 k hk1 hkK ht0_km1 hkm1_lt
  have hi_ker2 := intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hkm1_lt le_rfl
  have hker_split := (intervalIntegral.integral_add_adjacent_intervals hi_ker1 hi_ker2).symm
  rw [fastConsistencyError_def]
  change MeasureTheory.caputoDeriv α 0 (fun t ↦ M * t) tS -
      fastAlikhanovCaputo G α s ν vGrid k hk1 hkK = _
  rw [hcap, hfast, hker_split, intervalIntegral.integral_sub hi_ker1
    (hcont_soe.intervalIntegrable _ _)]
  ring

/-- Lower bound on the fast consistency error $|\Upsilon^k[M t]|$ for a perturbed SOE surrogate
when $e^{-s_{\mathrm{app}}(t_{k-\theta} - \xi)} \ge c$ on $[0, t_{k-1}]$. -/
theorem fastConsistencyError_linear_perturb_lb {T : ℝ} {K Nq₀ : ℕ}
    (G : NonuniformTimeGrid T K) {s₀ ν₀ : Fin Nq₀ → ℝ} {sApp ε a₀ T₀ c M : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M)
    (herr₀ : ∀ t ∈ Icc a₀ T₀, |rlKernel (1 - 1 / 2) t - soeSurrogate s₀ ν₀ t| ≤ ε / 20)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hmem : ∀ ξ ∈ Icc (0 : ℝ) (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)),
      G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK - ξ ∈ Icc a₀ T₀)
    (hexp : ∀ ξ ∈ Icc (0 : ℝ) (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)),
      c ≤ Real.exp (-sApp * (G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK - ξ))) :
    let s : Fin (Nq₀ + 1) → ℝ := Fin.cons sApp s₀
    let ν : Fin (Nq₀ + 1) → ℝ := Fin.cons ((9 / 10) * ε) ν₀
    ((9 / 10) * c - 1 / 20) * M * (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε ≤
      |fastConsistencyError G (1 / 2) s ν (fun t ↦ M * t) k hk1 hkK| := by
  intro s ν
  have hkm1K : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  let a := G.timeLevel (k - 1) hkm1K
  let tS := G.shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK
  have ha_nn : 0 ≤ a := G.timeLevel_nonneg _ _
  have ha_lt : a < tS :=
    G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam (1 / 2)) k hk1 hkK
      (offsetParam_lt_one (by norm_num))
  have hsurr : ∀ t : ℝ, soeSurrogate s ν t =
      (9 / 10) * ε * Real.exp (-sApp * t) + soeSurrogate s₀ ν₀ t := fun t ↦ by
    rw [soeSurrogate_def, Fin.sum_univ_succ, soeSurrogate_def]; simp [s, ν]
  have hcont_ker : ContinuousOn (fun ξ ↦ shiftedKernel G (1 / 2) k hk1 hkK ξ) (Icc 0 a) :=
    continuousOn_shiftedKernel G (1 / 2) k hk1 hkK ha_lt
  have hcont_s0 : ContinuousOn (fun ξ ↦ soeSurrogate s₀ ν₀ (tS - ξ)) (Icc 0 a) :=
    ((contDiff_soeSurrogate s₀ ν₀).continuous.comp (continuous_const.sub continuous_id))
      |>.continuousOn
  have hcont_app : ContinuousOn (fun ξ ↦ (9 / 10) * ε * Real.exp (-sApp * (tS - ξ)))
      (Icc 0 a) := (by fun_prop : Continuous fun ξ : ℝ ↦ _).continuousOn
  have hsplit : (∫ ξ in (0 : ℝ)..a,
      (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s ν (tS - ξ))) =
      (∫ ξ in (0 : ℝ)..a, (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s₀ ν₀ (tS - ξ))) -
      ∫ ξ in (0 : ℝ)..a, (9 / 10) * ε * Real.exp (-sApp * (tS - ξ)) := by
    have hfn : (fun ξ ↦ shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s ν (tS - ξ)) =
        fun ξ ↦ (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s₀ ν₀ (tS - ξ)) -
          (9 / 10) * ε * Real.exp (-sApp * (tS - ξ)) := by
      ext ξ; rw [hsurr (tS - ξ)]; ring
    rw [hfn]
    exact intervalIntegral.integral_sub
      ((hcont_ker.sub hcont_s0).intervalIntegrable_of_Icc ha_nn)
      (hcont_app.intervalIntegrable_of_Icc ha_nn)
  have hIerr : |∫ ξ in (0 : ℝ)..a,
      (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s₀ ν₀ (tS - ξ))| ≤ (ε / 20) * a := by
    rw [← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le ha_nn
      (f := fun ξ ↦ shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s₀ ν₀ (tS - ξ))
      (ae_of_all _ fun ξ hξ ↦ by
        rw [Real.norm_eq_abs, shiftedKernel_def]
        exact herr₀ (tS - ξ) (hmem ξ ⟨hξ.1.le, hξ.2⟩))
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := a) (c := ε / 20))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbd
    linarith
  have hIapp : (9 / 10) * ε * c * a ≤
      ∫ ξ in (0 : ℝ)..a, (9 / 10) * ε * Real.exp (-sApp * (tS - ξ)) := by
    have hlo : ∫ ξ in (0 : ℝ)..a, (9 / 10 : ℝ) * ε * c = (9 / 10) * ε * c * a := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    rw [← hlo]
    refine intervalIntegral.integral_mono_on ha_nn (intervalIntegrable_const (μ := volume))
      (hcont_app.intervalIntegrable_of_Icc ha_nn) fun ξ hξ ↦
      mul_le_mul_of_nonneg_left (hexp ξ hξ) (by positivity)
  have habs_int : ((9 / 10) * c - 1 / 20) * a * ε ≤
      |∫ ξ in (0 : ℝ)..a, (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s ν (tS - ξ))| := by
    have hupper := (abs_le.mp hIerr).2
    have hneg : ∫ ξ in (0 : ℝ)..a,
        (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s ν (tS - ξ)) ≤
        -((9 / 10) * c - 1 / 20) * a * ε := by rw [hsplit]; linarith
    exact le_trans (by linarith) (neg_le_abs _)
  rw [fastConsistencyError_linear G (by norm_num) (by norm_num) s ν M k hk1 hkK,
    abs_mul, abs_of_nonneg hM]
  calc ((9 / 10) * c - 1 / 20) * M * a * ε = M * (((9 / 10) * c - 1 / 20) * a * ε) := by ring
    _ ≤ M * |∫ ξ in (0 : ℝ)..a,
          (shiftedKernel G (1 / 2) k hk1 hkK ξ - soeSurrogate s ν (tS - ξ))| :=
        mul_le_mul_of_nonneg_left habs_int hM

/-- Upper bound for the row sum $\sum_{j=1}^i D^{(i)}_j$ on the uniform grid (`gradedTimeGrid`
with $\gamma = 1$). -/
theorem uniform_sum_alikhanovKernel_le {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    let G := gradedTimeGrid hT hK le_rfl
    ∑ j ∈ (Finset.Icc 1 i).attach,
      alikhanovKernel G α i j hi1 hiK (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2 ≤
      T ^ (1 - α) / ((T / (K : ℝ)) * Real.Gamma (2 - α)) := by
  intro G
  let w : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hbd : ∀ n (hn1 : 1 ≤ n), backwardDiff w n = 1 := fun n hn1 ↦ by
    rw [backwardDiff_def]; simp only [w, Nat.cast_sub hn1, Nat.cast_one]; ring
  have hcap_eq : (∑ j ∈ (Finset.Icc 1 i).attach,
      alikhanovKernel G α i j hi1 hiK (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2) =
      alikhanovDiscreteCaputo G α w i hi1 hiK := by
    rw [alikhanovDiscreteCaputo_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbd j.1 (Finset.mem_Icc.mp j.2).1, mul_one]
  have hab_eq : alikhanovDiscreteCaputo G α w i hi1 hiK =
      alikhanovA G α i i hi1 hiK hi1 le_rfl +
        ∑ n ∈ (Finset.Icc 1 (i - 1)).attach,
          alikhanovA G α i n.1 hi1 hiK (Finset.mem_Icc.mp n.2).1
            ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i 1)) := by
    rw [alikhanovDiscreteCaputo_eq_ab_sum, hbd i hi1, mul_one]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn := Finset.mem_Icc.mp n.2
    have hn1_le : n.1 + 1 ≤ i := by omega
    have hK2 : 2 ≤ K := by omega
    rw [hbd n.1 hn.1, hbd (n.1 + 1) (Nat.le_add_left 1 n.1),
      gradedTimeGrid_one_stepRatio hT hK2 n.1 hn.1 (hn1_le.trans hiK)]; ring
  let τ : ℝ := T / (K : ℝ)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hτ_pos : 0 < τ := div_pos hT hK_pos
  have hG2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let tS := G.shiftedTimeLevel (offsetParam α) i hi1 hiK
  let φ : ℕ → ℝ := fun m ↦
    (max 0 (tS - G.timeLevel (min m i) ((min_le_right m i).trans hiK))) ^ (1 - α) /
      (τ * Real.Gamma (2 - α))
  have hsumA_lt : (∑ n ∈ (Finset.Icc 1 (i - 1)).attach,
      alikhanovA G α i n.1 hi1 hiK (Finset.mem_Icc.mp n.2).1
        ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i 1))) =
      φ 0 - φ (i - 1) := by
    have hbij : (∑ n ∈ (Finset.Icc 1 (i - 1)).attach,
        alikhanovA G α i n.1 hi1 hiK (Finset.mem_Icc.mp n.2).1
          ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i 1))) =
        ∑ m ∈ Finset.range (i - 1), (φ m - φ (m + 1)) := by
      refine Finset.sum_bij (fun n _ ↦ n.1 - 1)
        (fun n _ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp n.2; omega))
        (fun n₁ _ n₂ _ h ↦ Subtype.ext (by
          have h1 := Finset.mem_Icc.mp n₁.2; have h2 := Finset.mem_Icc.mp n₂.2; omega))
        (fun m hm ↦ ⟨⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
          rw [Finset.mem_range] at hm; omega⟩⟩, Finset.mem_attach _ _, by simp⟩)
        (fun n _ ↦ by
          have hn := Finset.mem_Icc.mp n.2
          have hlt : n.1 < i := by omega
          have hltS := timeLevel_lt_shiftedTimeLevel G hα1 hi1 hiK hlt
          have hprev_lt : G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans (hlt.le.trans hiK)) <
              tS :=
            (G.timeLevel_mono ((Nat.sub_le n.1 1).trans (hlt.le.trans hiK)) (hlt.le.trans hiK)
              (Nat.sub_le n.1 1)).trans_lt hltS
          have hmin : min (G.timeLevel n.1 (hn.2.trans ((Nat.sub_le i 1).trans hiK))) tS =
              G.timeLevel n.1 (hn.2.trans ((Nat.sub_le i 1).trans hiK)) :=
            min_eq_left (by simpa using hltS.le)
          rw [alikhanovA_eq G hα1 i n.1 hi1 hiK hn.1 (hn.2.trans (Nat.sub_le i 1)),
            gradedTimeGrid_one_localStep hT hK n.1 hn.1 (hn.2.trans ((Nat.sub_le i 1).trans hiK)),
            show G.shiftedTimeLevel (offsetParam α) i hi1 hiK = tS from rfl, hmin]
          have hφ1 : φ (n.1 - 1) = (tS - G.timeLevel (n.1 - 1)
              ((Nat.sub_le n.1 1).trans (hn.2.trans ((Nat.sub_le i 1).trans hiK)))) ^ (1 - α) /
              (τ * Real.Gamma (2 - α)) := by
            dsimp only [φ]
            rw [G.timeLevel_congr (min_eq_left (by omega)) _ (by omega),
              max_eq_right (sub_nonneg.mpr hprev_lt.le)]
          have hφ2 : φ (n.1 - 1 + 1) = (tS - G.timeLevel n.1
              (hn.2.trans ((Nat.sub_le i 1).trans hiK))) ^ (1 - α) /
              (τ * Real.Gamma (2 - α)) := by
            dsimp only [φ]
            rw [G.timeLevel_congr (show min (n.1 - 1 + 1) i = n.1 by omega) _ _,
              max_eq_right (sub_nonneg.mpr (by simpa using hltS.le))]
          rw [hφ1, hφ2]; ring)
    rw [hbij, Finset.sum_range_sub']
  have hlast_i : alikhanovA G α i i hi1 hiK hi1 le_rfl = φ (i - 1) := by
    rw [alikhanovA_eq G hα1 i i hi1 hiK hi1 le_rfl, gradedTimeGrid_one_localStep hT hK i hi1 hiK]
    have hmin : min (G.timeLevel i hiK) tS = tS :=
      min_eq_right (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) i hi1 hiK
        (offsetParam_pos hα0)).le
    have ht_lt : G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK) < tS :=
      G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) i hi1 hiK (offsetParam_lt_one hα1)
    rw [show G.shiftedTimeLevel (offsetParam α) i hi1 hiK = tS from rfl, hmin, sub_self,
      Real.zero_rpow (sub_pos.mpr hα1).ne', sub_zero]
    dsimp only [φ]
    rw [G.timeLevel_congr (min_eq_left (Nat.sub_le i 1)) _ (by omega),
      max_eq_right (sub_nonneg.mpr ht_lt.le)]
  have hφ0 : φ 0 = tS ^ (1 - α) / (τ * Real.Gamma (2 - α)) := by
    dsimp only [φ]
    have htS_pos : 0 < tS :=
      G.shiftedTimeLevel_pos (offsetParam α) i hi1 hiK (offsetParam_lt_one hα1)
    rw [G.timeLevel_congr (min_eq_left (Nat.zero_le i)) _ (Nat.zero_le K), G.timeLevel_zero,
      sub_zero, max_eq_right htS_pos.le]
  have hsum_eq : (∑ j ∈ (Finset.Icc 1 i).attach,
      alikhanovKernel G α i j hi1 hiK (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2) =
      tS ^ (1 - α) / (τ * Real.Gamma (2 - α)) := by
    rw [hcap_eq, hab_eq, hsumA_lt, hlast_i, hφ0]; ring
  rw [hsum_eq]
  have htS_pos : 0 < tS := G.shiftedTimeLevel_pos (offsetParam α) i hi1 hiK (offsetParam_lt_one hα1)
  have htS_le : tS ≤ T :=
    (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) i hi1 hiK (offsetParam_pos hα0)).le.trans
      (G.timeLevel_le_T i hiK)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow htS_pos.le htS_le (sub_pos.mpr hα1).le)
    (mul_pos hτ_pos hG2_pos).le

/-- Uniform lower bound for the tail sum $\sum_{i = M + 1}^{2M} \mathsf{C}^{(2M - i, 2M)}$
on the $2M$-step uniform grid (`gradedTimeGrid` with $\gamma = 1$). -/
theorem uniform_tail_complementary_sum_lb {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let K : ℕ := 2 * M
    let G := gradedTimeGrid hT (by omega : 1 ≤ K) le_rfl
    (M : ℝ) * ((T / (K : ℝ)) * Real.Gamma (2 - α)) / T ^ (1 - α) ≤
      ∑ i ∈ (Finset.Icc (M + 1) K).attach,
        complementaryKernel G α K i.1 (by omega) le_rfl
          (Nat.le_trans (Nat.le_add_left 1 M) (Finset.mem_Icc.mp i.2).1)
          (Finset.mem_Icc.mp i.2).2 := by
  intro K G
  classical
  have hK : 1 ≤ K := by omega
  have hM1 := gradedTimeGrid_satisfies_M1 hT hK le_rfl
  let F : ℕ → ℕ → ℝ := fun i j ↦
    if h : M + 1 ≤ j ∧ j ≤ i ∧ i ≤ K then
      complementaryKernel G α K i hK le_rfl (by omega) h.2.2 *
        alikhanovKernel G α i j (by omega) h.2.2 (by omega) h.2.1
    else 0
  have hlhs : (∑ j ∈ Finset.Icc (M + 1) K, ∑ i ∈ Finset.Icc j K, F i j) = M := by
    have hterm : ∀ j ∈ Finset.Icc (M + 1) K, ∑ i ∈ Finset.Icc j K, F i j = 1 := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hvol := sum_complementaryKernel_mul_alikhanovKernel G hM1 hα0 hα1 K j le_rfl
        (by omega) hj'.2
      rw [← hvol, ← Finset.sum_attach (Finset.Icc j K) (fun i ↦ F i j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := Finset.mem_Icc.mp i.2
      simp only [F, hj'.1, hi.1, hi.2, and_self, ↓reduceDIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    have hcard : K + 1 - (M + 1) = M := by omega
    rw [hcard, nsmul_eq_mul, mul_one]
  have hswap : (∑ j ∈ Finset.Icc (M + 1) K, ∑ i ∈ Finset.Icc j K, F i j) =
      ∑ i ∈ Finset.Icc (M + 1) K, ∑ j ∈ Finset.Icc (M + 1) i, F i j := by
    have hL : (∑ j ∈ Finset.Icc (M + 1) K, ∑ i ∈ Finset.Icc j K, F i j) =
        ∑ j ∈ Finset.Icc (M + 1) K, ∑ i ∈ Finset.Icc (M + 1) K,
          if j ≤ i then F i j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      have hsub : Finset.Icc j K = (Finset.Icc (M + 1) K).filter (fun i ↦ j ≤ i) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter]
    have hR : (∑ i ∈ Finset.Icc (M + 1) K, ∑ j ∈ Finset.Icc (M + 1) i, F i j) =
        ∑ i ∈ Finset.Icc (M + 1) K, ∑ j ∈ Finset.Icc (M + 1) K,
          if j ≤ i then F i j else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      have hsub : Finset.Icc (M + 1) i = (Finset.Icc (M + 1) K).filter (fun j ↦ j ≤ i) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
  let U : ℝ := T ^ (1 - α) / ((T / (K : ℝ)) * Real.Gamma (2 - α))
  have hrhs_le : (∑ i ∈ Finset.Icc (M + 1) K, ∑ j ∈ Finset.Icc (M + 1) i, F i j) ≤
      U * ∑ i ∈ (Finset.Icc (M + 1) K).attach,
        complementaryKernel G α K i.1 hK le_rfl
          (Nat.le_trans (Nat.le_add_left 1 M) (Finset.mem_Icc.mp i.2).1)
          (Finset.mem_Icc.mp i.2).2 := by
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc (M + 1) K)
      (fun i ↦ ∑ j ∈ Finset.Icc (M + 1) i, F i j)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    have hi1 : 1 ≤ i.1 := Nat.le_trans (Nat.le_add_left 1 M) hi.1
    have hCi_nn : 0 ≤ complementaryKernel G α K i.1 hK le_rfl hi1 hi.2 :=
      (complementaryKernel_pos G hM1 hα0 hα1 K i.1 hK le_rfl hi1 hi.2).le
    let gD : ℕ → ℝ := fun j ↦
      if hj : 1 ≤ j ∧ j ≤ i.1 then alikhanovKernel G α i.1 j (by omega) hi.2 hj.1 hj.2 else 0
    have hsum_F : (∑ j ∈ Finset.Icc (M + 1) i.1, F i.1 j) =
        complementaryKernel G α K i.1 hK le_rfl hi1 hi.2 *
          ∑ j ∈ Finset.Icc (M + 1) i.1, gD j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      simp only [F, gD, hj'.1, hj'.2, hi.2, (by omega : 1 ≤ j), and_self, ↓reduceDIte]
    have hgD_sub : ∑ j ∈ Finset.Icc (M + 1) i.1, gD j ≤ ∑ j ∈ Finset.Icc 1 i.1, gD j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
        fun j _ _ ↦ by
          by_cases hj : 1 ≤ j ∧ j ≤ i.1
          · simp only [gD, hj]
            exact (alikhanovKernel_pos G hM1 hα0 hα1 i.1 j (by omega) hi.2 hj.1 hj.2).le
          · simp [gD, hj]
    have hgD_le : ∑ j ∈ Finset.Icc 1 i.1, gD j ≤ U := by
      have h1 := uniform_sum_alikhanovKernel_le hT hK hα0 hα1 i.1 hi1 hi.2
      have h_eq : (∑ j ∈ Finset.Icc 1 i.1, gD j) =
          ∑ j ∈ (Finset.Icc 1 i.1).attach,
            alikhanovKernel G α i.1 j.1 hi1 hi.2
              (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2 := by
        rw [← Finset.sum_attach (Finset.Icc 1 i.1) gD]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := Finset.mem_Icc.mp j.2
        simp only [gD, hj.1, hj.2, and_self, ↓reduceDIte]
      rw [h_eq]; exact h1
    rw [hsum_F, mul_comm U]
    exact mul_le_mul_of_nonneg_left (hgD_sub.trans hgD_le) hCi_nn
  have hM_le : (M : ℝ) ≤ U * ∑ i ∈ (Finset.Icc (M + 1) K).attach,
      complementaryKernel G α K i.1 hK le_rfl
        (Nat.le_trans (Nat.le_add_left 1 M) (Finset.mem_Icc.mp i.2).1)
        (Finset.mem_Icc.mp i.2).2 := by
    linarith [hlhs, hswap, hrhs_le]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hG2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hT_pow_pos : 0 < T ^ (1 - α) := Real.rpow_pos_of_pos hT _
  have hU_pos : 0 < U := div_pos hT_pow_pos (mul_pos (div_pos hT hK_pos) hG2_pos)
  calc (M : ℝ) * ((T / (K : ℝ)) * Real.Gamma (2 - α)) / T ^ (1 - α)
      = (M : ℝ) / U := by dsimp only [U]; field_simp
    _ ≤ _ := (div_le_iff₀' hU_pos).mpr hM_le

end

end Papers.arxiv_2605_01305
