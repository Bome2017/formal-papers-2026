module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00714.Transmutation
public import Papers.arxiv_2604_00714.TransmutationOperators
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transmuted Volterra Fractional Integral Equation (Section 7, Example 7.9)

This module formalizes Example 7.9 in Section 7
of Daniel Cao Labora and Marc Jornet, *"Characterizations of fractional operators via integral
transforms"* (`arXiv:2604.00714v2`, `formato_plano_sin_color.tex`, lines 678–688), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main contents

1. **One-parameter Mittag-Leffler series** (`mittagLefflerOne`): Power series
   $\mathcal{E}_\alpha(x) = \sum_{n=0}^\infty x^n / \Gamma(\alpha n + 1)$ for $\alpha > 0$, with
   absolute convergence (`summable_mittagLefflerOne_term_abs`), continuity
   (`continuous_mittagLefflerOne`), evaluation at zero (`mittagLefflerOne_zero`), and positivity
   (`mittagLefflerOne_pos`).
2. **Standard Volterra Riemann–Liouville equation**: Term-by-term integration
   (`riemannLiouvilleIntegral_mittagLefflerOne`, `volterra_rl_mittagLefflerOne`), proving
   $y(\tau) = x_a + \lambda I_{a_0}^\alpha y(\tau)$ for $y(\tau) = x_a \mathcal{E}_\alpha(\lambda
   (\tau - a_0)^\alpha)$, $\alpha > 0$, and $\tau \ge a_0$.
3. **One-dimensional transmuted integral bridge**: Exact equality between the 1D transmuted
   Riemann–Liouville integral (`transmutedRLIntegral`) and
   `MeasureTheory.riemannLiouvilleIntegral` (`transmutedRLIntegral_fin1_eq_riemannLiouville`).
4. **Example 7.9 (`example_7_9_volterra_mittagLeffler`)**: Continuity of
   $x(t) = x_a \mathcal{E}_\alpha(\lambda (\phi(t) - \phi(a))^\alpha)$ on $[a, T]$,
   $y = x \circ \phi^{-1}$, the transformed Volterra equation,
   the pointwise transmuted Volterra equation, and the $\mathrm{L}^1((a, T),
   \mathrm{d}(\mathrm{volume} \circ \phi))$ operator equation for `transmutedRLOpOpen`.
5. **Non-vacuity witness** (`example_7_9_nonvacuity_witness`): Instantiation on $[0, 1]$ with
   $\alpha = 1/2 \in (0, 1)$, $x_a = 1$, $\lambda = 1$, and $\phi(t) = t^3$.
-/

public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. One-Parameter Mittag-Leffler Function $\mathcal{E}_\alpha$ -/

/-- One-parameter Mittag-Leffler function
$\mathcal{E}_\alpha(x) = \sum_{n=0}^\infty \frac{x^n}{\Gamma(\alpha n + 1)}$. -/
noncomputable def mittagLefflerOne (α x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / Real.Gamma (α * n + 1)

/-- Unfolding equality for `mittagLefflerOne`. -/
lemma mittagLefflerOne_def (α : ℝ) :
    mittagLefflerOne α = fun x ↦ ∑' n : ℕ, x ^ n / Real.Gamma (α * n + 1) := by rfl

/-- Pointwise evaluation of `mittagLefflerOne`. -/
@[simp, grind =]
lemma mittagLefflerOne_apply (α x : ℝ) :
    mittagLefflerOne α x = ∑' n : ℕ, x ^ n / Real.Gamma (α * n + 1) := by rfl

private lemma exists_pos_le_gamma_on_Icc :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Icc (1 : ℝ) 2, c ≤ Real.Gamma u := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := fun u hu ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num, by norm_num⟩ hcont
  exact ⟨Real.Gamma u₀, Real.Gamma_pos_of_pos (by linarith [hu₀.1]), fun u hu ↦ hmin hu⟩

private lemma factorial_mul_gamma_le_gamma_add {u : ℝ} (hu : 1 ≤ u) :
    ∀ k : ℕ, (k.factorial : ℝ) * Real.Gamma u ≤ Real.Gamma (u + k)
  | 0 => by simp
  | k + 1 => by
    have ih := factorial_mul_gamma_le_gamma_add hu k
    have hpos : 0 < u + (k : ℝ) := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos.ne',
      Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by push_cast; linarith) ih (by positivity) hpos.le

private lemma exists_pos_factorial_le_gamma :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 1 ≤ y → ∀ q : ℕ, (q : ℝ) + 1 ≤ y →
      (q.factorial : ℝ) * c ≤ Real.Gamma y := by
  obtain ⟨c, hc, hmin⟩ := exists_pos_le_gamma_on_Icc
  refine ⟨c, hc, fun y hy q hq ↦ ?_⟩
  let m : ℕ := ⌊y⌋₊ - 1
  have hm_eq : (m : ℝ) + 1 = (⌊y⌋₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_floor (by norm_num; linarith) : 1 ≤ ⌊y⌋₊)
  have hu_mem : y - m ∈ Icc (1 : ℝ) 2 :=
    ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ y)], by linarith [Nat.lt_floor_add_one y]⟩
  have hqm : q ≤ m := by have : q + 1 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith); omega
  calc (q.factorial : ℝ) * c
      ≤ (m.factorial : ℝ) * c :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hqm)) hc.le
    _ ≤ (m.factorial : ℝ) * Real.Gamma (y - m) :=
        mul_le_mul_of_nonneg_left (hmin (y - m) hu_mem) (Nat.cast_nonneg _)
    _ ≤ Real.Gamma ((y - m) + m) := factorial_mul_gamma_le_gamma_add hu_mem.1 m
    _ = Real.Gamma y := by ring_nf

private lemma summable_comp_div_nat {p : ℕ} (hp : 0 < p) {f : ℕ → ℝ}
    (hf_nn : ∀ q, 0 ≤ f q) (hf : Summable f) :
    Summable (fun n : ℕ ↦ f (n / p)) := by
  refine summable_of_sum_le (c := (p : ℝ) * ∑' q, f q) (fun n ↦ hf_nn (n / p)) fun s ↦ ?_
  let N : ℕ := s.sup (· / p) + 1
  let g : ℕ × ℕ → ℕ := fun qr ↦ qr.1 * p + qr.2
  have hsub : s ⊆ (Finset.range N ×ˢ Finset.range p).image g := fun n hn ↦ by
    rw [Finset.mem_image]
    refine ⟨(n / p, n % p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := (· / p)) hn)),
      Finset.mem_range.mpr (Nat.mod_lt n hp)⟩, by dsimp only [g]; rw [mul_comm, Nat.div_add_mod]⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n ↦ f (n / p)) hsub
    fun _ _ _ ↦ hf_nn _
  have h2 : ∑ n ∈ (Finset.range N ×ˢ Finset.range p).image g, f (n / p) ≤
      ∑ qr ∈ Finset.range N ×ˢ Finset.range p, f (g qr / p) :=
    Finset.sum_image_le_of_nonneg fun _ _ ↦ hf_nn _
  have h3 : ∑ qr ∈ Finset.range N ×ˢ Finset.range p, f (g qr / p) =
      (p : ℝ) * ∑ q ∈ Finset.range N, f q := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hterm : ∀ r ∈ Finset.range p, f (g (q, r) / p) = f q := fun r hr ↦ by
      dsimp only [g]
      rw [mul_comm q p, Nat.mul_add_div hp, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : (p : ℝ) * ∑ q ∈ Finset.range N, f q ≤ (p : ℝ) * ∑' q, f q :=
    mul_le_mul_of_nonneg_left (hf.sum_le_tsum (Finset.range N) fun q _ ↦ hf_nn q)
      (Nat.cast_nonneg p)
  exact h1.trans (h2.trans (h3.le.trans h4))

/-- Absolute summability of the one-parameter Mittag-Leffler series for $\alpha > 0$ and
$R \ge 0$. -/
theorem summable_mittagLefflerOne_term_abs {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n / Real.Gamma (α * n + 1) := by
  obtain ⟨c, hc, hgam⟩ := exists_pos_factorial_le_gamma
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / α)
  have hp_pos : 0 < p := by exact_mod_cast lt_trans (div_pos one_pos hα) hp
  have hαp : 1 ≤ α * p := ((div_lt_iff₀' hα).mp hp).le
  let M : ℝ := max R 1
  have hsum_div : Summable fun n : ℕ ↦ (M ^ p) ^ (n / p) / ((n / p).factorial : ℝ) :=
    summable_comp_div_nat hp_pos (fun _ ↦ by positivity) (Real.summable_pow_div_factorial (M ^ p))
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg hR n)
    (Real.Gamma_pos_of_pos (by positivity)).le) (fun n ↦ ?_) (hsum_div.mul_left (M ^ p / c))
  have hdiv_le : ((n / p : ℕ) : ℝ) + 1 ≤ α * n + 1 := by
    have h1 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (n / p)) hαp
    have hnp : ((n / p : ℕ) : ℝ) * p ≤ n := by exact_mod_cast Nat.div_mul_le_self n p
    linarith [mul_le_mul_of_nonneg_left hnp hα.le]
  have hgam_n := hgam (α * n + 1)
    (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]) (n / p) hdiv_le
  have hn_lt : n ≤ (n / p + 1) * p := by
    have hmod := Nat.mod_lt n hp_pos
    have hdiv : n = (n / p) * p + n % p := by rw [mul_comm, Nat.div_add_mod]
    nlinarith
  have hnum_le : R ^ n ≤ M ^ p * (M ^ p) ^ (n / p) := by
    calc R ^ n ≤ M ^ n := pow_le_pow_left₀ hR (le_max_left R 1) n
      _ ≤ M ^ ((n / p + 1) * p) := pow_le_pow_right₀ (le_max_right R 1) hn_lt
      _ = M ^ (p + p * (n / p)) := by congr 1; ring
      _ = M ^ p * (M ^ p) ^ (n / p) := by rw [pow_add, pow_mul]
  calc R ^ n / Real.Gamma (α * n + 1)
      ≤ (M ^ p * (M ^ p) ^ (n / p)) / (((n / p).factorial : ℝ) * c) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hgam_n
    _ = M ^ p / c * ((M ^ p) ^ (n / p) / ((n / p).factorial : ℝ)) := by ring

/-- Summability of the one-parameter Mittag-Leffler series for $\alpha > 0$ and
$x \in \mathbb{R}$. -/
theorem summable_mittagLefflerOne_term {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable fun n : ℕ ↦ x ^ n / Real.Gamma (α * n + 1) := by
  refine Summable.of_norm ?_
  have hEq : (fun n : ℕ ↦ ‖x ^ n / Real.Gamma (α * n + 1)‖) =
      fun n : ℕ ↦ |x| ^ n / Real.Gamma (α * n + 1) := by
    ext n
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  rw [hEq]
  exact summable_mittagLefflerOne_term_abs hα (abs_nonneg x)

/-- `HasSum` representation of `mittagLefflerOne` for $\alpha > 0$. -/
theorem hasSum_mittagLefflerOne {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / Real.Gamma (α * n + 1)) (mittagLefflerOne α x) :=
  (summable_mittagLefflerOne_term hα x).hasSum

/-- $\mathcal{E}_\alpha(0) = 1$. -/
theorem mittagLefflerOne_zero (α : ℝ) : mittagLefflerOne α 0 = 1 := by
  rw [mittagLefflerOne_apply, tsum_eq_single 0]
  · simp [Real.Gamma_one]
  · intro n hn; rw [zero_pow hn, zero_div]

/-- $\mathcal{E}_\alpha(x) > 0$ for $\alpha > 0$ and $x \ge 0$. -/
theorem mittagLefflerOne_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 < mittagLefflerOne α x := by
  have hle : (1 : ℝ) ≤ mittagLefflerOne α x := by
    have h0 : x ^ 0 / Real.Gamma (α * (0 : ℕ) + 1) = 1 := by simp [Real.Gamma_one]
    rw [← h0, mittagLefflerOne_apply]
    exact (summable_mittagLefflerOne_term hα x).le_tsum 0 fun n _ ↦
      div_nonneg (pow_nonneg hx n) (Real.Gamma_pos_of_pos (by positivity)).le
  linarith

/-- Continuity of $x \mapsto \mathcal{E}_\alpha(x)$ on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_mittagLefflerOne {α : ℝ} (hα : 0 < α) :
    Continuous (mittagLefflerOne α) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := |x₀| + 1
  have hcontOn : ContinuousOn (mittagLefflerOne α) (Icc (-R) R) := by
    rw [mittagLefflerOne_def]
    refine continuousOn_tsum (u := fun n : ℕ ↦ R ^ n / Real.Gamma (α * n + 1))
      (fun n ↦ ((continuous_pow n).div_const _).continuousOn)
      (summable_mittagLefflerOne_term_abs hα (by positivity)) fun n x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) n)
      (Real.Gamma_pos_of_pos (by positivity)).le
  exact hcontOn.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le x₀]) (by linarith [le_abs_self x₀]))

/-! ### 2. Standard Volterra Riemann–Liouville Identity for `mittagLefflerOne` -/

private lemma riemannLiouvilleIntegral_mittagLefflerOne_aux {α a₀ τ lam : ℝ}
    (hα : 0 < α) (hτ : a₀ < τ) :
    lam * riemannLiouvilleIntegral α a₀
        (fun s ↦ mittagLefflerOne α (lam * (s - a₀) ^ α)) τ =
      mittagLefflerOne α (lam * (τ - a₀) ^ α) - 1 := by
  let K : ℝ → ℝ := fun s ↦ (τ - s) ^ (α - 1) / Real.Gamma α
  let F : ℕ → ℝ → ℝ := fun n s ↦
    K s * ((lam * (s - a₀) ^ α) ^ n / Real.Gamma (α * n + 1))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hτ_pos : 0 < τ - a₀ := sub_pos.mpr hτ
  have hF_eq : ∀ (n : ℕ) (s : ℝ), s ∈ Ioo a₀ τ →
      F n s = (lam ^ n / Real.Gamma (α * n + 1)) * (K s * (s - a₀) ^ (α * n)) := by
    intro n s hs
    dsimp only [F]
    rw [mul_pow, ← Real.rpow_natCast ((s - a₀) ^ α) n, ← Real.rpow_mul (sub_nonneg.mpr hs.1.le)]
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioo a₀ τ)) := fun n ↦ by
    have hcont : ContinuousOn (fun s : ℝ ↦ (s - a₀) ^ (α * n)) (Icc a₀ τ) :=
      ContinuousOn.rpow_const (continuous_id.sub continuous_const).continuousOn
        fun _ _ ↦ Or.inr (by positivity)
    have hrl := riemannLiouvilleIntegrable_iff.mp (hcont.riemannLiouvilleIntegrable hα)
    have hmul : Integrable (fun s ↦ (lam ^ n / Real.Gamma (α * n + 1)) *
        (K s * (s - a₀) ^ (α * n))) (volume.restrict (Ioo a₀ τ)) := by
      simpa only [K, smul_eq_mul] using hrl.const_mul (lam ^ n / Real.Gamma (α * n + 1))
    exact hmul.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                         exact (hF_eq n s hs).symm)
  have hF_term_int : ∀ n : ℕ,
      ∫ s in Ioo a₀ τ, F n s =
        lam ^ n * (τ - a₀) ^ (α * ((n + 1 : ℕ) : ℝ)) /
          Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) := fun n ↦ by
    have hcongr : ∫ s in Ioo a₀ τ, F n s =
        (lam ^ n / Real.Gamma (α * n + 1)) *
          riemannLiouvilleIntegral α a₀ (fun s ↦ (s - a₀) ^ (α * n)) τ := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        simpa only [smul_eq_mul] using hF_eq n s hs
    have hβ : (-1 : ℝ) < α * n := by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]
    rw [hcongr, riemannLiouvilleIntegral_sub_rpow hα hβ hτ]
    have hGn : Real.Gamma (α * n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hαn : α + α * (n : ℝ) = α * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hαn]
    field_simp [hGn]
  have hF_norm_le : ∀ n : ℕ,
      ∫ s in Ioo a₀ τ, ‖F n s‖ ≤
        (|lam| * (τ - a₀) ^ α) ^ n / Real.Gamma (α * n + 1) *
          ((τ - a₀) ^ α / Real.Gamma (α + 1)) := fun n ↦ by
    have hGn_pos : 0 < Real.Gamma (α * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    let c : ℝ := (|lam| * (τ - a₀) ^ α) ^ n / Real.Gamma (α * n + 1)
    have hK_int : Integrable K (volume.restrict (Ioo a₀ τ)) := by
      have hrl := riemannLiouvilleIntegrable_iff.mp
        ((continuousOn_const (s := Icc a₀ τ) (c := (1 : ℝ))).riemannLiouvilleIntegrable hα)
      simpa only [K, IntegrableOn, smul_eq_mul, mul_one] using hrl
    have hmono : ∫ s in Ioo a₀ τ, ‖F n s‖ ≤ ∫ s in Ioo a₀ τ, c * K s := by
      refine setIntegral_mono_on (hF_int n).norm (hK_int.const_mul c) measurableSet_Ioo
        fun s hs ↦ ?_
      have hKs_nn : 0 ≤ K s := div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hGα.le
      have hpow_le := Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (sub_le_sub_right hs.2.le a₀) hα.le
      have hnum_le := pow_le_pow_left₀
        (mul_nonneg (abs_nonneg lam) (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _))
        (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg lam)) n
      dsimp only [F, c]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKs_nn, abs_div, abs_of_pos hGn_pos, abs_pow,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _), mul_comm (K s)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le hGn_pos.le) hKs_nn
    have hK_eval : ∫ s in Ioo a₀ τ, c * K s = c * ((τ - a₀) ^ α / Real.Gamma (α + 1)) := by
      have hconst := riemannLiouvilleIntegral_const hα hτ.le (1 : ℝ)
      rw [riemannLiouvilleIntegral_def] at hconst
      simp only [smul_eq_mul, mul_one] at hconst
      rw [integral_const_mul, show (∫ s in Ioo a₀ τ, K s) = (τ - a₀) ^ α / Real.Gamma (α + 1)
        from hconst]
    exact hmono.trans_eq hK_eval
  have hF_sum : Summable fun n : ℕ ↦ ∫ s in Ioo a₀ τ, ‖F n s‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
      ((summable_mittagLefflerOne_term_abs hα (by positivity)).mul_right _)
  have hHasSum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : ∫ s in Ioo a₀ τ, (∑' n : ℕ, F n s) =
      riemannLiouvilleIntegral α a₀
        (fun s ↦ mittagLefflerOne α (lam * (s - a₀) ^ α)) τ := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul]
    exact ((hasSum_mittagLefflerOne hα (lam * (s - a₀) ^ α)).mul_left (K s)).tsum_eq
  rw [htsum_eq] at hHasSum_int
  have hHasSum_mul : HasSum
      (fun n : ℕ ↦ (lam * (τ - a₀) ^ α) ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1))
      (lam * riemannLiouvilleIntegral α a₀
        (fun s ↦ mittagLefflerOne α (lam * (s - a₀) ^ α)) τ) := by
    refine (hHasSum_int.mul_left lam).congr_fun fun n ↦ ?_
    rw [hF_term_int n, mul_pow, ← Real.rpow_natCast ((τ - a₀) ^ α) (n + 1),
      ← Real.rpow_mul hτ_pos.le, pow_succ']
    ring
  have hHasSum_rhs : HasSum
      (fun n : ℕ ↦ (lam * (τ - a₀) ^ α) ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1))
      (mittagLefflerOne α (lam * (τ - a₀) ^ α) - 1) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      (lam * (τ - a₀) ^ α) ^ n / Real.Gamma (α * n + 1)) 1).mpr
      (hasSum_mittagLefflerOne hα (lam * (τ - a₀) ^ α))
    simpa [Finset.sum_range_one, Real.Gamma_one] using hshift
  exact hHasSum_mul.unique hHasSum_rhs

/-- **Volterra Riemann–Liouville identity for `mittagLefflerOne`**:
for $\alpha > 0$, $a_0 \le \tau$, and $\lambda \in \mathbb{R}$,
$\lambda I_{a_0}^\alpha \bigl[\mathcal{E}_\alpha(\lambda (\cdot - a_0)^\alpha)\bigr](\tau) =
\mathcal{E}_\alpha(\lambda (\tau - a_0)^\alpha) - 1$. -/
theorem riemannLiouvilleIntegral_mittagLefflerOne {α a₀ τ lam : ℝ}
    (hα : 0 < α) (hτ : a₀ ≤ τ) :
    lam * riemannLiouvilleIntegral α a₀
        (fun s ↦ mittagLefflerOne α (lam * (s - a₀) ^ α)) τ =
      mittagLefflerOne α (lam * (τ - a₀) ^ α) - 1 := by
  rcases hτ.eq_or_lt with rfl | hlt
  · rw [riemannLiouvilleIntegral_same, mul_zero, sub_self, Real.zero_rpow hα.ne', mul_zero,
      mittagLefflerOne_zero, sub_self]
  · exact riemannLiouvilleIntegral_mittagLefflerOne_aux hα hlt

/-- **Standard Volterra equation**: for $\alpha > 0$, $a_0 \le \tau$, and
$x_a, \lambda \in \mathbb{R}$, the function
$y(\tau) = x_a \mathcal{E}_\alpha(\lambda (\tau - a_0)^\alpha)$ satisfies
$y(\tau) = x_a + \lambda I_{a_0}^\alpha y(\tau)$. -/
theorem volterra_rl_mittagLefflerOne {α a₀ τ x_a lam : ℝ}
    (hα : 0 < α) (hτ : a₀ ≤ τ) :
    x_a * mittagLefflerOne α (lam * (τ - a₀) ^ α) =
      x_a + lam * riemannLiouvilleIntegral α a₀
        (fun s ↦ x_a * mittagLefflerOne α (lam * (s - a₀) ^ α)) τ := by
  have hsmul : riemannLiouvilleIntegral α a₀
      (fun s ↦ x_a * mittagLefflerOne α (lam * (s - a₀) ^ α)) τ =
      x_a * riemannLiouvilleIntegral α a₀
        (fun s ↦ mittagLefflerOne α (lam * (s - a₀) ^ α)) τ := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      riemannLiouvilleIntegral_const_smul α a₀ x_a
        (fun s ↦ mittagLefflerOne α (lam * (s - a₀) ^ α)) τ
  rw [hsmul]
  linarith [congrArg (x_a * ·) (riemannLiouvilleIntegral_mittagLefflerOne (lam := lam) hα hτ)]

/-! ### 3. 1D Bridge Between `transmutedRLIntegral` and `riemannLiouvilleIntegral` -/

private lemma lift1D_isContinuousBoxStrictlyIncreasing {a T : ℝ} {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Icc a T)) (hφ_cont : ContinuousOn φ (Icc a T)) :
    IsContinuousBoxStrictlyIncreasing (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ T)
      (fun s _ ↦ φ (s 0)) :=
  isContinuousBoxStrictlyIncreasing_iff.mpr ⟨fun _ ↦ φ,
    fun _ i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl,
    fun _ ↦ hφ_mono, fun _ ↦ hφ_cont⟩

/-- **1D transmutation bridge (`\label{hol}` to scalar Riemann–Liouville)**:
for a continuous strictly increasing $\phi : [a, T] \to \mathbb{R}$, any $y : \mathbb{R} \to
\mathbb{R}$, and every $t \in [a, T]$, the 1D transmuted Riemann–Liouville integral of
$y \circ \phi$ equals $I_{\phi(a)}^\alpha y(\phi(t))$. -/
theorem transmutedRLIntegral_fin1_eq_riemannLiouville {a T α : ℝ} {φ y : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Icc a T)) (hφ_cont : ContinuousOn φ (Icc a T))
    {t : ℝ} (ht : t ∈ Icc a T) :
    transmutedRLIntegral (fun s : Fin 1 → ℝ ↦ fun _ ↦ φ (s 0)) volume
        (fun _ ↦ a) (fun _ ↦ T) (fun _ ↦ α) (fun s ↦ y (φ (s 0))) (fun _ ↦ t) =
      riemannLiouvilleIntegral α (φ a) y (φ t) := by
  let φ₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun s _ ↦ φ (s 0)
  let a₁ : Fin 1 → ℝ := fun _ ↦ a
  let T₁ : Fin 1 → ℝ := fun _ ↦ T
  let t₁ : Fin 1 → ℝ := fun _ ↦ t
  have hφ₁ := lift1D_isContinuousBoxStrictlyIncreasing hφ_mono hφ_cont
  have ht₁ : t₁ ∈ closedBox a₁ T₁ := mem_closedBox_iff.mpr fun _ ↦ ht
  have hsub : closedBox a₁ t₁ ⊆ closedBox a₁ T₁ := fun s hs ↦
    mem_closedBox_iff.mpr fun i ↦ ⟨(mem_closedBox_iff.mp hs i).1,
      (mem_closedBox_iff.mp hs i).2.trans ht.2⟩
  let g : (Fin 1 → ℝ) → ℝ := fun u ↦
    multidimRLKernel (fun _ : Fin 1 ↦ α) (φ₁ t₁ - u) * y (u 0)
  rw [transmutedRLIntegral_def, transmutedKernelIntegral_apply]
  have hchg := setIntegral_pullbackBoxMeasure_eq hφ₁.isBoxStrictlyIncreasing volume
    (measurableSet_closedBox a₁ t₁) hsub g
  have hlhs : ∫ s in closedBox a₁ t₁,
      multidimRLKernel (fun _ : Fin 1 ↦ α) (φ₁ t₁ - φ₁ s) * y (φ (s 0))
        ∂(pullbackBoxMeasure φ₁ volume a₁ T₁) =
      ∫ u in closedBox (φ₁ a₁) (φ₁ t₁), g u := by
    rw [← hφ₁.image_closedBox_sub ht₁, hchg]
  rw [hlhs, riemannLiouvilleIntegral_def]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Icc (φ a) (φ t) = closedBox (φ₁ a₁) (φ₁ t₁) := by
    ext u
    simp only [mem_preimage, e, MeasurableEquiv.funUnique_apply, mem_Icc, mem_closedBox_iff,
      φ₁, a₁, t₁]
    exact ⟨fun h i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h, fun h ↦ h 0⟩
  have hfun : ∀ u : Fin 1 → ℝ,
      g u = ((φ t - e u) ^ (α - 1) / Real.Gamma α) • y (e u) := fun u ↦ by
    simp only [g, e, MeasurableEquiv.funUnique_apply, multidimRLKernel_apply, Fin.prod_univ_one,
      Pi.sub_apply, φ₁, t₁, smul_eq_mul, Fin.default_eq_zero]
  simp_rw [hfun]
  rw [← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun τ ↦ ((φ t - τ) ^ (α - 1) / Real.Gamma α) • y τ) (Icc (φ a) (φ t)),
    integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]

/-! ### 4. Example 7.9: Transmuted Volterra Equation and Solution -/

/-- Explicit solution $x(t) = x_a \mathcal{E}_\alpha(\lambda (\phi(t) - \phi(a))^\alpha)$ of the
transmuted Volterra integral equation `\label{enunc}` in Example 7.9. -/
noncomputable def volterraMittagLefflerSol (a α x_a lam : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  x_a * mittagLefflerOne α (lam * (φ t - φ a) ^ α)

/-- Unfolding equality for `volterraMittagLefflerSol`. -/
lemma volterraMittagLefflerSol_def (a α x_a lam : ℝ) (φ : ℝ → ℝ) :
    volterraMittagLefflerSol a α x_a lam φ =
      fun t ↦ x_a * mittagLefflerOne α (lam * (φ t - φ a) ^ α) := by rfl

/-- Pointwise evaluation of `volterraMittagLefflerSol`. -/
@[simp, grind =]
lemma volterraMittagLefflerSol_apply (a α x_a lam : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    volterraMittagLefflerSol a α x_a lam φ t =
      x_a * mittagLefflerOne α (lam * (φ t - φ a) ^ α) := by rfl

/-- Continuity of $x(t) = x_a \mathcal{E}_\alpha(\lambda (\phi(t) - \phi(a))^\alpha)$ on
$[a, T]$. -/
theorem continuousOn_volterraMittagLefflerSol {a T α x_a lam : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a T)) :
    ContinuousOn (volterraMittagLefflerSol a α x_a lam φ) (Icc a T) := by
  have hpow : ContinuousOn (fun t ↦ (φ t - φ a) ^ α) (Icc a T) :=
    ContinuousOn.rpow_const (hφ_cont.sub continuousOn_const) fun _ _ ↦ Or.inr hα.le
  rw [volterraMittagLefflerSol_def]
  exact continuousOn_const.mul
    ((continuous_mittagLefflerOne hα).comp_continuousOn (continuousOn_const.mul hpow))

/-- **Example 7.9**:
For $a < T$, $\alpha > 0$ (in particular $\alpha \in (0, 1)$), $x_a, \lambda \in \mathbb{R}$, and a
continuous strictly increasing $\phi : [a, T] \to \mathbb{R}$, let
$x(t) = x_a \mathcal{E}_\alpha(\lambda (\phi(t) - \phi(a))^\alpha)$ and
$y(\tau) = x_a \mathcal{E}_\alpha(\lambda (\tau - \phi(a))^\alpha)$.
Then $x$ is continuous on $[a, T]$, $y = x \circ \phi^{-1}$ on $[\phi(a), \phi(T)]$, $y$ solves
`\label{set}`, $x$ solves `\label{enunc}` pointwise with
`\label{hol}`, and the corresponding $\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi))$
element `xLp` satisfies the bounded operator equation for `transmutedRLOpOpen`. -/
theorem example_7_9_volterra_mittagLeffler {a T α x_a lam : ℝ}
    (haT : a < T) (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Icc a T)) (hφ_cont : ContinuousOn φ (Icc a T)) :
    let φ₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun s _ ↦ φ (s 0)
    let a₁ : Fin 1 → ℝ := fun _ ↦ a
    let T₁ : Fin 1 → ℝ := fun _ ↦ T
    let x : ℝ → ℝ := volterraMittagLefflerSol a α x_a lam φ
    let y : ℝ → ℝ := fun τ ↦ x_a * mittagLefflerOne α (lam * (τ - φ a) ^ α)
    ContinuousOn x (Icc a T) ∧
      EqOn (fun τ ↦ x (boxInv φ₁ a₁ T₁ (fun _ ↦ τ) 0)) y (Icc (φ a) (φ T)) ∧
      (∀ τ ∈ Icc (φ a) (φ T),
        y τ = x_a + lam * riemannLiouvilleIntegral α (φ a) y τ) ∧
      (∀ t ∈ Icc a T,
        x t = x_a + lam *
          transmutedRLIntegral φ₁ volume a₁ T₁ (fun _ ↦ α) (fun s ↦ x (s 0)) (fun _ ↦ t)) ∧
      ∃ (hφ₁ : IsContinuousBoxStrictlyIncreasing a₁ T₁ φ₁)
        (xLp : Lp ℝ 1 (pullbackOpenBoxMeasure φ₁ volume a₁ T₁)),
        (∀ᵐ t ∂(pullbackOpenBoxMeasure φ₁ volume a₁ T₁), xLp t = x (t 0)) ∧
        xLp = x_a • pullbackConstOne (fun _ ↦ haT) hφ₁ +
          lam • transmutedRLOpOpen (fun _ ↦ haT) hφ₁ (fun _ ↦ α) (fun _ ↦ hα.le) xLp := by
  dsimp only
  let φ₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun s _ ↦ φ (s 0)
  let a₁ : Fin 1 → ℝ := fun _ ↦ a
  let T₁ : Fin 1 → ℝ := fun _ ↦ T
  let x : ℝ → ℝ := volterraMittagLefflerSol a α x_a lam φ
  let y : ℝ → ℝ := fun τ ↦ x_a * mittagLefflerOne α (lam * (τ - φ a) ^ α)
  have hφ₁ := lift1D_isContinuousBoxStrictlyIncreasing hφ_mono hφ_cont
  have hcont_x : ContinuousOn x (Icc a T) := continuousOn_volterraMittagLefflerSol hα hφ_cont
  have hcomsy : EqOn (fun τ ↦ x (boxInv φ₁ a₁ T₁ (fun _ ↦ τ) 0)) y (Icc (φ a) (φ T)) := by
    intro τ hτ
    have hright := boxInv_rightInv (fun _ ↦ haT.le) hφ₁
      (mem_closedBox_iff.mpr fun _ : Fin 1 ↦ hτ)
    have hφ_inv : φ (boxInv φ₁ a₁ T₁ (fun _ ↦ τ) 0) = τ := congrFun hright 0
    simp only [x, y, volterraMittagLefflerSol_apply, hφ_inv]
  have hset : ∀ τ ∈ Icc (φ a) (φ T),
      y τ = x_a + lam * riemannLiouvilleIntegral α (φ a) y τ :=
    fun τ hτ ↦ volterra_rl_mittagLefflerOne hα hτ.1
  have henunc : ∀ t ∈ Icc a T,
      x t = x_a + lam *
        transmutedRLIntegral φ₁ volume a₁ T₁ (fun _ ↦ α) (fun s ↦ x (s 0)) (fun _ ↦ t) := by
    intro t ht
    have hφt : φ t ∈ Icc (φ a) (φ T) :=
      ⟨hφ_mono.monotoneOn ⟨le_rfl, haT.le⟩ ht ht.1,
        hφ_mono.monotoneOn ht ⟨haT.le, le_rfl⟩ ht.2⟩
    have hbridge := transmutedRLIntegral_fin1_eq_riemannLiouville (α := α) (y := y)
      hφ_mono hφ_cont ht
    change y (φ t) = x_a + lam *
      transmutedRLIntegral φ₁ volume a₁ T₁ (fun _ ↦ α) (fun s ↦ y (φ (s 0))) (fun _ ↦ t)
    rw [hbridge]
    exact hset (φ t) hφt
  refine ⟨hcont_x, hcomsy, hset, henunc, hφ₁, ?_⟩
  have hcont_y : ContinuousOn y (Icc (φ a) (φ T)) :=
    continuousOn_volterraMittagLefflerSol (φ := id) hα continuousOn_id
  let yCont : C(closedBox (φ₁ a₁) (φ₁ T₁), ℝ) :=
    ⟨fun u ↦ y (u.1 0), hcont_y.comp_continuous ((continuous_apply 0).comp continuous_subtype_val)
      fun u ↦ mem_closedBox_iff.mp u.2 0⟩
  let xLp : Lp ℝ 1 (pullbackOpenBoxMeasure φ₁ volume a₁ T₁) :=
    compOpLpOpenEquiv (fun _ ↦ haT.le) hφ₁ volume 1 (contToLp (hφ₁.lt_of_lt fun _ ↦ haT) 1 yCont)
  have hxLp_ae : ∀ᵐ t ∂(pullbackOpenBoxMeasure φ₁ volume a₁ T₁), xLp t = x (t 0) := by
    have h1 := coeFn_compOpLpOpenEquiv (fun _ ↦ haT.le) hφ₁ volume 1
      (contToLp (hφ₁.lt_of_lt fun _ ↦ haT) 1 yCont)
    have hmp : MeasurePreserving (clampMap φ₁ (fun _ ↦ haT.le))
        (pullbackOpenBoxMeasure φ₁ volume a₁ T₁) (volume.restrict (openBox (φ₁ a₁) (φ₁ T₁))) := by
      rw [← hφ₁.image_openBox (fun _ ↦ haT.le)]
      exact measurePreserving_clampMap_pullbackOpenBoxMeasure (fun _ ↦ haT.le)
        hφ₁.isBoxStrictlyIncreasing volume
    have h3 := hmp.quasiMeasurePreserving.ae_eq_comp
      (coeFn_contToLp (hφ₁.lt_of_lt fun _ ↦ haT) 1 yCont)
    filter_upwards [h1, h3, ae_mem_openBox_pullbackOpenBoxMeasure φ₁ volume] with t ht1 ht3 htOpen
    have htCl := openBox_subset_closedBox a₁ T₁ htOpen
    have hclamp := clampMap_eq_on_closedBox φ₁ (fun _ ↦ haT.le) htCl
    have hφt_cl : φ₁ t ∈ closedBox (φ₁ a₁) (φ₁ T₁) :=
      hφ₁.isBoxStrictlyIncreasing.image_closedBox_subset ⟨t, htCl, rfl⟩
    have ht3' : contToLp (hφ₁.lt_of_lt fun _ ↦ haT) 1 yCont (φ₁ t) =
        y ((clampToClosedBox (fun i ↦ (hφ₁.lt_of_lt (fun _ ↦ haT) i).le) (φ₁ t)).1 0) := by
      simpa only [Function.comp_apply, hclamp, yCont, ContinuousMap.coe_mk] using ht3
    rw [ht1, ht3', clampToClosedBox_eq_self _ hφt_cl]
    rfl
  refine ⟨xLp, hxLp_ae, Lp.ext ?_⟩
  have hrl := (corollary_7_8_transmutation_rl (fun _ ↦ haT) hφ₁ (fun _ ↦ α)
    (fun _ ↦ hα.le)).2 (fun _ ↦ hα) xLp
  have hxLp_box : ∀ᵐ s ∂(pullbackBoxMeasure φ₁ volume a₁ T₁), xLp s = x (s 0) :=
    pullbackOpenBoxMeasure_eq_pullbackBoxMeasure_volume (fun _ ↦ haT.le) hφ₁ ▸ hxLp_ae
  filter_upwards [hxLp_ae,
    Lp.coeFn_add (x_a • pullbackConstOne (fun _ ↦ haT) hφ₁)
      (lam • transmutedRLOpOpen (fun _ ↦ haT) hφ₁ (fun _ ↦ α) (fun _ ↦ hα.le) xLp),
    Lp.coeFn_smul x_a (pullbackConstOne (fun _ ↦ haT) hφ₁),
    Lp.coeFn_smul lam (transmutedRLOpOpen (fun _ ↦ haT) hφ₁ (fun _ ↦ α) (fun _ ↦ hα.le) xLp),
    coeFn_pullbackConstOne (fun _ ↦ haT) hφ₁, hrl,
    ae_mem_openBox_pullbackOpenBoxMeasure φ₁ volume]
    with t ht_x ht_add ht_s1 ht_s2 ht_one ht_rl htOpen
  rw [ht_x, ht_add, Pi.add_apply, ht_s1, Pi.smul_apply, smul_eq_mul, ht_one, mul_one,
    ht_s2, Pi.smul_apply, smul_eq_mul, ht_rl]
  have ht0 : t 0 ∈ Icc a T := mem_closedBox_iff.mp (openBox_subset_closedBox a₁ T₁ htOpen) 0
  have ht_fun : t = fun _ : Fin 1 ↦ t 0 := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have hint_congr : transmutedRLIntegral φ₁ volume a₁ T₁ (fun _ ↦ α) xLp t =
      transmutedRLIntegral φ₁ volume a₁ T₁ (fun _ ↦ α) (fun s ↦ x (s 0)) (fun _ ↦ t 0) := by
    rw [transmutedRLIntegral_def, transmutedKernelIntegral_apply,
      transmutedRLIntegral_def, transmutedKernelIntegral_apply]
    conv_lhs => rw [ht_fun]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr
      Measure.restrict_le_self.absolutelyContinuous hxLp_box] with s hs
    rw [hs]
  rw [hint_congr]
  exact henunc (t 0) ht0

/-! ### 5. Concrete Non-Vacuity Witness for Example 7.9 -/

/-- **Non-vacuity witness for Example 7.9**: on $[0, 1]$ with $\alpha = 1/2 \in (0, 1)$,
$x_a = 1$, $\lambda = 1$, and $\phi(t) = t^3$, the explicit solution
$x(t) = \mathcal{E}_{1/2}(t^{3/2})$ is continuous, strictly positive at $t = 1$, and solves both
the pointwise transmuted Volterra equation `\label{enunc}` and the $\mathrm{L}^1$ operator
equation. -/
theorem example_7_9_nonvacuity_witness :
    let φ : ℝ → ℝ := fun t ↦ t ^ 3
    let φ₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun s _ ↦ φ (s 0)
    let a₁ : Fin 1 → ℝ := fun _ ↦ 0
    let T₁ : Fin 1 → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := volterraMittagLefflerSol 0 (1 / 2) 1 1 φ
    (1 / 2 : ℝ) ∈ Ioo 0 1 ∧
      ContinuousOn x (Icc 0 1) ∧
      0 < x 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        x t = 1 + 1 *
          transmutedRLIntegral φ₁ volume a₁ T₁ (fun _ ↦ 1 / 2) (fun s ↦ x (s 0)) (fun _ ↦ t)) ∧
      ∃ (hφ₁ : IsContinuousBoxStrictlyIncreasing a₁ T₁ φ₁)
        (xLp : Lp ℝ 1 (pullbackOpenBoxMeasure φ₁ volume a₁ T₁)),
        (∀ᵐ t ∂(pullbackOpenBoxMeasure φ₁ volume a₁ T₁), xLp t = x (t 0)) ∧
        xLp = (1 : ℝ) • pullbackConstOne (fun _ ↦ zero_lt_one) hφ₁ +
          (1 : ℝ) • transmutedRLOpOpen (fun _ ↦ zero_lt_one) hφ₁
            (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) xLp := by
  dsimp only
  have hmono : StrictMonoOn (fun t : ℝ ↦ t ^ 3) (Icc 0 1) :=
    (Odd.strictMono_pow (by decide : Odd 3)).strictMonoOn _
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 3) (Icc 0 1) :=
    (continuous_pow 3).continuousOn
  rcases example_7_9_volterra_mittagLeffler (a := 0) (T := 1) (α := 1 / 2)
    (x_a := 1) (lam := 1) zero_lt_one (by norm_num) hmono hcont with
    ⟨hx_cont, _, _, henunc, hφ₁, xLp, hxLp_ae, hxLp_eq⟩
  have hx1_pos : 0 < volterraMittagLefflerSol 0 (1 / 2) 1 1 (fun t ↦ t ^ 3) 1 := by
    rw [volterraMittagLefflerSol_apply,
      show (1 : ℝ) * ((1 : ℝ) ^ 3 - (0 : ℝ) ^ 3) ^ (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    exact mittagLefflerOne_pos (by norm_num) (by norm_num)
  exact ⟨⟨by norm_num, by norm_num⟩, hx_cont, hx1_pos, henunc, hφ₁, xLp, hxLp_ae, hxLp_eq⟩

end Papers.arxiv_2604_00714
