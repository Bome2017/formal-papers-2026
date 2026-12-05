module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Concentration and
   Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach",
   arXiv:2607.17595 (v1), https://arxiv.org/abs/2607.17595v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2607_17595.AuxLemmas

/-!
# Tighter Martingale-Difference Square-Norm Constants for $\ell_p$ and $\ell_\infty$ Norms

This module formalizes the tighter constants $\zeta_1(\ell_p, d) = p - 1$ for $2 \le p < \infty$
and $\zeta_1(\ell_\infty, d) = (2 \log d - 1) e$ for $d \ge 3$ from Appendix A.2 of
Siddharth Chandak, *Concentration and Mean-Square Bounds for Contractive Stochastic Approximation:
A Unified Elementary Approach* (`arXiv:2607.17595v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_17595.piLpSqGrad`: the dual pairing / gradient linear functional of
  $\frac{1}{2}\|x\|_p^2$ on $\ell_p^d$.
- `Papers.arxiv_2607_17595.piLp_norm_add_sq_le`: the $(p - 1)$-smoothness inequality
  $\|x + y\|_p^2 \le \|x\|_p^2 + 2 \langle \nabla(\frac{1}{2}\|x\|_p^2), y \rangle
  + (p - 1)\|y\|_p^2$ for $2 \le p < \infty$ (Beck 2017, Example 5.11).
- `Papers.arxiv_2607_17595.integral_norm_sum_mds_sq_le_lp`,
  `Papers.arxiv_2607_17595.lemma_xi_k_bound_lp`: for any $\ell_p^d$-valued
  $L^2$ martingale difference sequence ($2 \le p < \infty$),
  $\mathbb{E}[\|\sum_{i<k} M_i\|_p^2] \le (p - 1) \sum_{i<k} \mathbb{E}[\|M_i\|_p^2]$ and the
  corresponding averaged-noise bound on `xi`, yielding $\zeta_1(\ell_p, d) = p - 1$.
- `Papers.arxiv_2607_17595.piLp_norm_inf_le` and
  `Papers.arxiv_2607_17595.piLp_norm_le_card_rpow_mul_norm_inf`: the sharp norm comparison
  $\|x\|_\infty \le \|x\|_p \le d^{1/p} \|x\|_\infty$ for $1 \le p < \infty$.
- `Papers.arxiv_2607_17595.integral_norm_sum_mds_sq_le_linf`,
  `Papers.arxiv_2607_17595.lemma_xi_k_bound_linf`: for $d \ge 3$ and any
  $\ell_\infty^d$-valued $L^2$ martingale difference sequence, choosing $p = 2 \log d$ gives
  $\mathbb{E}[\|\sum_{i<k} M_i\|_\infty^2] \le (2 \log d - 1) e
  \sum_{i<k} \mathbb{E}[\|M_i\|_\infty^2]$ and the corresponding averaged-noise bound on `xi`,
  yielding $\zeta_1(\ell_\infty, d) \le (2 \log d - 1) e$.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2607_17595

/-! ## Section 1: $(p - 1)$-Smoothness of $\frac{1}{2}\|x\|_p^2$ on $\ell_p^d$ -/

/-- The $i$-th component of the gradient $\nabla(\frac{1}{2}\|x\|_p^2)$ on $\ell_p^d$:
$(\sum_j |x_j|^p)^{2/p - 1} x_i |x_i|^{p - 2}$. At $x = 0$, $x_i = 0$ makes every component $0$. -/
noncomputable def piLpSqGradCoord {d : ℕ} (p : ℝ)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) (i : Fin d) : ℝ :=
  (∑ j : Fin d, |x j| ^ p) ^ (2 / p - 1) * (x i * |x i| ^ (p - 2))

/-- Definitional expansion of `piLpSqGradCoord`. -/
theorem piLpSqGradCoord_def {d : ℕ} (p : ℝ)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) (i : Fin d) :
    piLpSqGradCoord p x i =
      (∑ j : Fin d, |x j| ^ p) ^ (2 / p - 1) * (x i * |x i| ^ (p - 2)) := by rfl

@[simp, grind =]
theorem piLpSqGradCoord_zero {d : ℕ} (p : ℝ) (i : Fin d) :
    piLpSqGradCoord p (0 : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) i = 0 := by
  simp [piLpSqGradCoord]

/-- The directional derivative pairing $\langle \nabla(\frac{1}{2}\|x\|_p^2), y \rangle$ on
$\ell_p^d$. -/
noncomputable def piLpSqGrad {d : ℕ} (p : ℝ)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) : ℝ :=
  ∑ i : Fin d, piLpSqGradCoord p x i * y i

/-- Definitional expansion of `piLpSqGrad`. -/
theorem piLpSqGrad_def {d : ℕ} (p : ℝ)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    piLpSqGrad p x y = ∑ i : Fin d, piLpSqGradCoord p x i * y i := by rfl

@[simp, grind =]
theorem piLpSqGrad_zero_left {d : ℕ} (p : ℝ)
    (y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    piLpSqGrad p 0 y = 0 := by
  simp [piLpSqGrad]

@[simp, grind =]
theorem piLpSqGrad_zero_right {d : ℕ} (p : ℝ)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    piLpSqGrad p x 0 = 0 := by
  simp [piLpSqGrad]

/-- Additivity of `piLpSqGrad` in its second argument. -/
theorem piLpSqGrad_add_right {d : ℕ} (p : ℝ)
    (x y₁ y₂ : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    piLpSqGrad p x (y₁ + y₂) = piLpSqGrad p x y₁ + piLpSqGrad p x y₂ := by
  simp only [piLpSqGrad, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `piLpSqGrad` in its second argument. -/
theorem piLpSqGrad_smul_right {d : ℕ} (p : ℝ) (c : ℝ)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    piLpSqGrad p x (c • y) = c * piLpSqGrad p x y := by
  simp only [piLpSqGrad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- On $\ell_p^d$ with $0 < p < \infty$, $\|x\|_p = (\sum_i |x_i|^p)^{1/p}$. -/
theorem piLp_norm_eq_rpow_sum {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖x‖ = (∑ i : Fin d, |x i| ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [hp_toReal]; exact hp)]
  simp only [hp_toReal, Real.norm_eq_abs]

/-- On $\ell_p^d$ with $0 < p < \infty$, $\|x\|_p^2 = (\sum_i |x_i|^p)^{2/p}$. -/
theorem piLp_norm_sq_eq_rpow_sum {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖x‖ ^ 2 = (∑ i : Fin d, |x i| ^ p) ^ (2 / p) := by
  rw [piLp_norm_eq_rpow_sum hp x, ← Real.rpow_natCast, Nat.cast_ofNat]
  have hsum : 0 ≤ ∑ i : Fin d, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_mul hsum]
  ring_nf

/-- On $\ell_p^d$ with $0 < p < \infty$, $\|x\|_p^p = \sum_i |x_i|^p$. -/
theorem piLp_norm_rpow_eq_sum {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖x‖ ^ p = ∑ i : Fin d, |x i| ^ p := by
  rw [piLp_norm_eq_rpow_sum hp x]
  have hsum : 0 ≤ ∑ i : Fin d, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Every coordinate of $\nabla(\frac{1}{2}\|x\|_p^2)$ is bounded in magnitude by $\|x\|_p$
when $2 \le p < \infty$. -/
theorem abs_piLpSqGradCoord_le_norm {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) (i : Fin d) :
    |piLpSqGradCoord p x i| ≤ ‖x‖ := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsum_eq : ∑ j : Fin d, |x j| ^ p = ‖x‖ ^ p := (piLp_norm_rpow_eq_sum hp0 x).symm
    have hxi_le : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [piLpSqGradCoord, hsum_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hnorm_pos.le]
    have hexp1 : p * (2 / p - 1) = 2 - p := by
      field_simp [hp0.ne']
    rw [hexp1]
    have hpow_le : |x i| * |x i| ^ (p - 2) ≤ ‖x‖ * ‖x‖ ^ (p - 2) :=
      mul_le_mul hxi_le (Real.rpow_le_rpow (abs_nonneg _) hxi_le (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _) hnorm_pos.le
    calc
      ‖x‖ ^ (2 - p) * (|x i| * |x i| ^ (p - 2))
        ≤ ‖x‖ ^ (2 - p) * (‖x‖ * ‖x‖ ^ (p - 2)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ‖x‖ ^ (2 - p) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (p - 2)) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ ((2 - p) + (1 + (p - 2))) := by
          rw [← Real.rpow_add hnorm_pos, ← Real.rpow_add hnorm_pos]
      _ = ‖x‖ := by
          have : (2 - p) + (1 + (p - 2)) = (1 : ℝ) := by ring
          rw [this, Real.rpow_one]

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem hasDerivAt_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
  have h : (fun s : ℝ ↦ s ^ 2) = (fun s : ℝ ↦ s * s) := by ext s; ring
  rw [h]
  convert (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t) using 1
  ring

private theorem sq_rpow_half_eq_abs_rpow {p : ℝ} (a : ℝ) :
    (a ^ 2) ^ (p / 2) = |a| ^ p := by
  have h1 : a ^ 2 = |a| ^ (2 : ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [h1, ← Real.rpow_mul (abs_nonneg a)]
  ring_nf

private theorem sq_rpow_half_sub_one_eq_abs_rpow {p : ℝ} (a : ℝ) :
    (a ^ 2) ^ (p / 2 - 1) = |a| ^ (p - 2) := by
  have h1 : a ^ 2 = |a| ^ (2 : ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [h1, ← Real.rpow_mul (abs_nonneg a)]
  ring_nf

private theorem rpow_bound_second_deriv_sum {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (q y : Fin d → ℝ) (hq : ∀ i, 0 < q i) {Sy : ℝ}
    (hSy_eq : Sy = ∑ i : Fin d, |y i| ^ p) (hSy : 0 < Sy)
    {S : ℝ} (hS_eq : S = ∑ i : Fin d, (q i) ^ (p / 2)) (hS : 0 < S) :
    S ^ (2 / p - 1) * (∑ i : Fin d, (y i) ^ 2 * (q i) ^ (p / 2 - 1)) ≤ Sy ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 2) / p := div_nonneg (by linarith) hp0.le
  have hw2 : 0 ≤ 2 / p := div_nonneg zero_le_two hp0.le
  have hw12 : (p - 2) / p + 2 / p = 1 := by
    rw [← add_div, sub_add_cancel, div_self hp0.ne']
  have hterm : ∀ i : Fin d,
      S ^ (2 / p - 1) * ((y i) ^ 2 * (q i) ^ (p / 2 - 1)) / Sy ^ (2 / p) ≤
        ((p - 2) / p) * ((q i) ^ (p / 2) / S) + (2 / p) * (|y i| ^ p / Sy) := by
    intro i
    have hqi_pos : 0 < q i := hq i
    have ha : 0 ≤ (q i) ^ (p / 2) / S :=
      div_nonneg (Real.rpow_nonneg hqi_pos.le _) hS.le
    have hb : 0 ≤ |y i| ^ p / Sy :=
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hSy.le
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hw12
    have ha_pow : ((q i) ^ (p / 2) / S) ^ ((p - 2) / p) =
        S ^ (2 / p - 1) * (q i) ^ (p / 2 - 1) := by
      rw [Real.div_rpow (Real.rpow_nonneg hqi_pos.le _) hS.le,
        ← Real.rpow_mul hqi_pos.le, div_eq_mul_inv, ← Real.rpow_neg hS.le]
      have e1 : p / 2 * ((p - 2) / p) = p / 2 - 1 := by field_simp [hp0.ne']
      have e2 : -((p - 2) / p) = 2 / p - 1 := by field_simp [hp0.ne']; ring
      rw [e1, e2, mul_comm]
    have hb_pow : (|y i| ^ p / Sy) ^ (2 / p) = (y i) ^ 2 / Sy ^ (2 / p) := by
      rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hSy.le,
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
        Real.rpow_two, sq_abs]
    calc
      S ^ (2 / p - 1) * ((y i) ^ 2 * (q i) ^ (p / 2 - 1)) / Sy ^ (2 / p)
        = (S ^ (2 / p - 1) * (q i) ^ (p / 2 - 1)) * ((y i) ^ 2 / Sy ^ (2 / p)) := by ring
      _ = ((q i) ^ (p / 2) / S) ^ ((p - 2) / p) * (|y i| ^ p / Sy) ^ (2 / p) := by
          rw [ha_pow, hb_pow]
      _ ≤ ((p - 2) / p) * ((q i) ^ (p / 2) / S) + (2 / p) * (|y i| ^ p / Sy) := hgm
  have hsum_le :
      (S ^ (2 / p - 1) * (∑ i : Fin d, (y i) ^ 2 * (q i) ^ (p / 2 - 1))) / Sy ^ (2 / p) ≤ 1 := by
    rw [Finset.mul_sum, Finset.sum_div]
    calc
      ∑ i : Fin d, S ^ (2 / p - 1) * ((y i) ^ 2 * (q i) ^ (p / 2 - 1)) / Sy ^ (2 / p)
        ≤ ∑ i : Fin d, (((p - 2) / p) * ((q i) ^ (p / 2) / S) +
            (2 / p) * (|y i| ^ p / Sy)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((p - 2) / p) * ((∑ i : Fin d, (q i) ^ (p / 2)) / S) +
          (2 / p) * ((∑ i : Fin d, |y i| ^ p) / Sy) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by
          rw [← hS_eq, ← hSy_eq, div_self hS.ne', div_self hSy.ne', mul_one, mul_one, hw12]
  exact (div_le_one (by positivity)).mp hsum_le

private theorem quadratic_upper_bound_of_second_deriv_le
    {φ φ' φ'' : ℝ → ℝ} {M : ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hM : ∀ t, φ'' t ≤ 2 * M) :
    φ 1 ≤ φ 0 + φ' 0 + M := by
  let Ψ : ℝ → ℝ := fun t ↦ φ 0 + φ' 0 * t + M * t ^ 2 - φ t
  let Ψ' : ℝ → ℝ := fun t ↦ φ' 0 + 2 * M * t - φ' t
  let Ψ'' : ℝ → ℝ := fun t ↦ 2 * M - φ'' t
  have hΨ : ∀ t, HasDerivAt Ψ (Ψ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ φ 0 + φ' 0 * s) (φ' 0) t := by
      simpa using (hasDerivAt_id t).const_mul (φ' 0) |>.const_add (φ 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ M * s ^ 2) (2 * M * t) t := by
      convert (hasDerivAt_sq t).const_mul M using 1
      ring
    exact (h1.add h2).sub (hφ t)
  have hΨ' : ∀ t, HasDerivAt Ψ' (Ψ'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ φ' 0 + 2 * M * s) (2 * M) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * M) |>.const_add (φ' 0)
    exact h1.sub (hφ' t)
  have hΨ'_mono : Monotone Ψ' := by
    apply monotone_of_deriv_nonneg (fun t ↦ (hΨ' t).differentiableAt)
    intro t
    rw [(hΨ' t).deriv]
    linarith [hM t]
  have hΨ_diff : Differentiable ℝ Ψ := fun t ↦ (hΨ t).differentiableAt
  have hΨ_mono : MonotoneOn Ψ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hΨ_diff.continuous.continuousOn
    · exact hΨ_diff.differentiableOn
    · intro t ht
      rw [(hΨ t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      have h0 : Ψ' 0 = 0 := by simp [Ψ']
      linarith [hΨ'_mono ht0]
  have h01 : Ψ 0 ≤ Ψ 1 :=
    hΨ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  dsimp only [Ψ] at h01
  linarith

private theorem reg_piLp_norm_add_sq_le {d : ℕ} [Nonempty (Fin d)] {p : ℝ} (hp : 2 ≤ p)
    (x y : Fin d → ℝ) {Sy : ℝ} (hSy_eq : Sy = ∑ i : Fin d, |y i| ^ p) (hSy : 0 < Sy)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ i : Fin d, ((x i + y i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p) ≤
      (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p) +
        2 * (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p - 1) *
          (∑ i : Fin d, x i * y i * ((x i) ^ 2 + ε) ^ (p / 2 - 1)) +
        (p - 1) * Sy ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  let q : Fin d → ℝ → ℝ := fun i t ↦ (x i + t * y i) ^ 2 + ε
  let u : Fin d → ℝ → ℝ := fun i t ↦ (q i t) ^ (p / 2)
  let u' : Fin d → ℝ → ℝ := fun i t ↦ p * (x i + t * y i) * y i * (q i t) ^ (p / 2 - 1)
  let u'' : Fin d → ℝ → ℝ := fun i t ↦
    p * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) +
      p * (p - 2) * (y i) ^ 2 * (x i + t * y i) ^ 2 * (q i t) ^ (p / 2 - 1 - 1)
  let S : ℝ → ℝ := fun t ↦ ∑ i : Fin d, u i t
  let S' : ℝ → ℝ := fun t ↦ ∑ i : Fin d, u' i t
  let S'' : ℝ → ℝ := fun t ↦ ∑ i : Fin d, u'' i t
  let φ : ℝ → ℝ := fun t ↦ (S t) ^ (2 / p)
  let φ' : ℝ → ℝ := fun t ↦ (2 / p) * (S t) ^ (2 / p - 1) * S' t
  let φ'' : ℝ → ℝ := fun t ↦
    (2 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 1 - 1) * S' t) * S' t +
      (2 / p) * (S t) ^ (2 / p - 1) * S'' t
  have hq_pos : ∀ i t, 0 < q i t := fun i t ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hS_pos : ∀ t, 0 < S t := fun t ↦
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hq_pos i t) _) Finset.univ_nonempty
  have hlin : ∀ i t, HasDerivAt (fun s : ℝ ↦ x i + s * y i) (y i) t := by
    intro i t
    simpa using ((hasDerivAt_id' t).mul_const (y i)).const_add (x i)
  have hq_deriv : ∀ i t, HasDerivAt (q i) (2 * (x i + t * y i) * y i) t := by
    intro i t
    have h : (fun s : ℝ ↦ (x i + s * y i) ^ 2) =
        (fun s : ℝ ↦ (x i + s * y i) * (x i + s * y i)) := by ext s; ring
    have hsq : HasDerivAt (fun s : ℝ ↦ (x i + s * y i) ^ 2) (2 * (x i + t * y i) * y i) t := by
      rw [h]
      convert (hlin i t).fun_mul (hlin i t) using 1
      ring
    simpa [q] using hsq.add_const ε
  have hu_deriv : ∀ i t, HasDerivAt (u i) (u' i t) t := by
    intro i t
    convert (hq_deriv i t).rpow_const (p := p / 2) (Or.inl (hq_pos i t).ne') using 1
    dsimp only [u']
    ring
  have hu'_deriv : ∀ i t, HasDerivAt (u' i) (u'' i t) t := by
    intro i t
    have h1 : HasDerivAt (fun s : ℝ ↦ p * (x i + s * y i) * y i) (p * (y i) ^ 2) t := by
      convert ((hlin i t).const_mul p).mul_const (y i) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (q i s) ^ (p / 2 - 1))
        ((p / 2 - 1) * (q i t) ^ (p / 2 - 1 - 1) * (2 * (x i + t * y i) * y i)) t := by
      convert (hq_deriv i t).rpow_const (p := p / 2 - 1) (Or.inl (hq_pos i t).ne') using 1
      ring
    convert h1.mul h2 using 1
    dsimp only [u'']
    ring
  have hS_deriv : ∀ t, HasDerivAt S (S' t) t := fun t ↦
    HasDerivAt.fun_sum fun i _ ↦ hu_deriv i t
  have hS'_deriv : ∀ t, HasDerivAt S' (S'' t) t := fun t ↦
    HasDerivAt.fun_sum fun i _ ↦ hu'_deriv i t
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    convert (hS_deriv t).rpow_const (p := 2 / p) (Or.inl (hS_pos t).ne') using 1
    dsimp only [φ']
    ring
  have hφ'_deriv : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 / p) * (S s) ^ (2 / p - 1))
        ((2 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 1 - 1) * S' t)) t := by
      convert ((hS_deriv t).rpow_const (p := 2 / p - 1) (Or.inl (hS_pos t).ne')).const_mul (2 / p)
        using 1
      ring
    exact h1.mul (hS'_deriv t)
  have hu''_le : ∀ i t, u'' i t ≤ p * (p - 1) * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) := by
    intro i t
    have hq_ge : (x i + t * y i) ^ 2 ≤ q i t := by
      dsimp only [q]; linarith
    have hpow_eq : q i t * (q i t) ^ (p / 2 - 1 - 1) = (q i t) ^ (p / 2 - 1) := by
      have := Real.rpow_add (hq_pos i t) 1 (p / 2 - 1 - 1)
      rw [Real.rpow_one] at this
      rw [← this]
      ring_nf
    have hterm2 :
        (x i + t * y i) ^ 2 * (q i t) ^ (p / 2 - 1 - 1) ≤ (q i t) ^ (p / 2 - 1) := by
      rw [← hpow_eq]
      exact mul_le_mul_of_nonneg_right hq_ge (Real.rpow_nonneg (hq_pos i t).le _)
    have hcoef_nonneg : 0 ≤ p * (p - 2) * (y i) ^ 2 :=
      mul_nonneg (mul_nonneg hp0.le (by linarith)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hterm2 hcoef_nonneg
    dsimp only [u'']
    calc
      p * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) +
          p * (p - 2) * (y i) ^ 2 * (x i + t * y i) ^ 2 * (q i t) ^ (p / 2 - 1 - 1)
        = p * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) +
            (p * (p - 2) * (y i) ^ 2) * ((x i + t * y i) ^ 2 * (q i t) ^ (p / 2 - 1 - 1)) := by
          ring
      _ ≤ p * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) +
            (p * (p - 2) * (y i) ^ 2) * (q i t) ^ (p / 2 - 1) := by
          linarith
      _ = p * (p - 1) * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) := by ring
  have hS''_le : ∀ t, S'' t ≤ p * (p - 1) * ∑ i : Fin d, (y i) ^ 2 * (q i t) ^ (p / 2 - 1) := by
    intro t
    calc
      S'' t ≤ ∑ i : Fin d, p * (p - 1) * (y i) ^ 2 * (q i t) ^ (p / 2 - 1) :=
        Finset.sum_le_sum fun i _ ↦ hu''_le i t
      _ = p * (p - 1) * ∑ i : Fin d, (y i) ^ 2 * (q i t) ^ (p / 2 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hφ''_le : ∀ t, φ'' t ≤ 2 * ((p - 1) * Sy ^ (2 / p)) := by
    intro t
    have h2p_sub_one : 2 / p - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hp0]
      exact hp
    have hfirst_nonpos :
        (2 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 1 - 1) * S' t) * S' t ≤ 0 := by
      have : (2 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 1 - 1) * S' t) * S' t =
          (2 / p - 1) * ((2 / p) * (S t) ^ (2 / p - 1 - 1) * (S' t) ^ 2) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg h2p_sub_one
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hS_pos t).le _)) (sq_nonneg _))
    have hbound :=
      rpow_bound_second_deriv_sum hp (fun i ↦ q i t) y (fun i ↦ hq_pos i t)
        hSy_eq hSy rfl (hS_pos t)
    have h2p1_nonneg : 0 ≤ 2 * (p - 1) := by linarith
    have hS''_mul :=
      mul_le_mul_of_nonneg_left (hS''_le t)
        (mul_nonneg (by positivity : 0 ≤ 2 / p) (Real.rpow_nonneg (hS_pos t).le (2 / p - 1)))
    have hbound_mul := mul_le_mul_of_nonneg_left hbound h2p1_nonneg
    dsimp only [φ'']
    calc
      (2 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 1 - 1) * S' t) * S' t +
          (2 / p) * (S t) ^ (2 / p - 1) * S'' t
        ≤ (2 / p) * (S t) ^ (2 / p - 1) * S'' t := by linarith
      _ ≤ (2 / p) * (S t) ^ (2 / p - 1) *
            (p * (p - 1) * ∑ i : Fin d, (y i) ^ 2 * (q i t) ^ (p / 2 - 1)) := hS''_mul
      _ = 2 * (p - 1) * ((S t) ^ (2 / p - 1) *
            (∑ i : Fin d, (y i) ^ 2 * (q i t) ^ (p / 2 - 1))) := by
          field_simp [hp0.ne']
      _ ≤ 2 * (p - 1) * Sy ^ (2 / p) := hbound_mul
      _ = 2 * ((p - 1) * Sy ^ (2 / p)) := by ring
  have hmain := quadratic_upper_bound_of_second_deriv_le hφ_deriv hφ'_deriv hφ''_le
  have hφ1 : φ 1 = (∑ i : Fin d, ((x i + y i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p) := by
    dsimp only [φ, S, u, q]
    simp
  have hφ0 : φ 0 = (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p) := by
    dsimp only [φ, S, u, q]
    simp
  have hφ'0 : φ' 0 = 2 * (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p - 1) *
      (∑ i : Fin d, x i * y i * ((x i) ^ 2 + ε) ^ (p / 2 - 1)) := by
    dsimp only [φ', S, S', u, u', q]
    simp only [zero_mul, add_zero]
    have hsum_p : (∑ x_1 : Fin d, p * x x_1 * y x_1 * ((x x_1) ^ 2 + ε) ^ (p / 2 - 1)) =
        p * ∑ x_1 : Fin d, x x_1 * y x_1 * ((x x_1) ^ 2 + ε) ^ (p / 2 - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_p]
    field_simp [hp0.ne']
  linarith

/-- The $(p - 1)$-smoothness inequality for $\frac{1}{2}\|x\|_p^2$ on $\ell_p^d$
($2 \le p < \infty$, Beck 2017, Example 5.11):
$\|x + y\|_p^2 \le \|x\|_p^2 + 2 \langle \nabla(\frac{1}{2}\|x\|_p^2), y \rangle
+ (p - 1)\|y\|_p^2$. -/
theorem piLp_norm_add_sq_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * piLpSqGrad p x y + (p - 1) * ‖y‖ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  by_cases hd : d = 0
  · subst hd
    have hx0 : x = 0 := Subsingleton.elim _ _
    have hy0 : y = 0 := Subsingleton.elim _ _
    subst hx0 hy0
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    by_cases hy : y = 0
    · subst hy; simp
    · by_cases hx : x = 0
      · subst hx
        simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, piLpSqGrad_zero_left, mul_zero]
        nlinarith [sq_nonneg ‖y‖]
      · have hSx_pos : 0 < ∑ i : Fin d, |x i| ^ p := by
          rw [← piLp_norm_rpow_eq_sum hp0 x]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) p
        have hSy_pos : 0 < ∑ i : Fin d, |y i| ^ p := by
          rw [← piLp_norm_rpow_eq_sum hp0 y]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p
        let fL : ℝ → ℝ := fun ε ↦
          (∑ i : Fin d, ((x i + y i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p)
        let fR : ℝ → ℝ := fun ε ↦
          (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p) +
            2 * (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p - 1) *
              (∑ i : Fin d, x i * y i * ((x i) ^ 2 + ε) ^ (p / 2 - 1)) +
            (p - 1) * (∑ i : Fin d, |y i| ^ p) ^ (2 / p)
        have h_half_cont : ∀ a : ℝ,
            Continuous (fun ε : ℝ ↦ (a ^ 2 + ε) ^ (p / 2)) := fun a ↦
          (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)
        have h_sub_one_cont : ∀ a : ℝ,
            Continuous (fun ε : ℝ ↦ (a ^ 2 + ε) ^ (p / 2 - 1)) := fun a ↦
          (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
        have hS0_eq : (∑ i : Fin d, ((x i) ^ 2 + (0 : ℝ)) ^ (p / 2)) = ∑ i : Fin d, |x i| ^ p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_zero, sq_rpow_half_eq_abs_rpow]
        have hfL_cont : ContinuousAt fL 0 :=
          ((continuous_finset_sum_real _ fun i _ ↦ h_half_cont (x i + y i)).rpow_const
            fun _ ↦ Or.inr (by positivity)).continuousAt
        have hfR_cont : ContinuousAt fR 0 := by
          have hS_cont : ContinuousAt (fun ε : ℝ ↦ ∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) 0 :=
            (continuous_finset_sum_real _ fun i _ ↦ h_half_cont (x i)).continuousAt
          have h1 : ContinuousAt
              (fun ε : ℝ ↦ (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p)) 0 :=
            hS_cont.rpow_const (Or.inr (by positivity))
          have h2 : ContinuousAt
              (fun ε : ℝ ↦ (∑ i : Fin d, ((x i) ^ 2 + ε) ^ (p / 2)) ^ (2 / p - 1)) 0 :=
            hS_cont.rpow_const (Or.inl (by rw [hS0_eq]; exact hSx_pos.ne'))
          have h3 : ContinuousAt
              (fun ε : ℝ ↦ ∑ i : Fin d, x i * y i * ((x i) ^ 2 + ε) ^ (p / 2 - 1)) 0 :=
            (continuous_finset_sum_real _ fun i _ ↦
              continuous_const.mul (h_sub_one_cont (x i))).continuousAt
          exact (h1.add ((continuousAt_const.mul h2).mul h3)).add continuousAt_const
        have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), fL ε ≤ fR ε := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact reg_piLp_norm_add_sq_le hp (fun i ↦ x i) (fun i ↦ y i) rfl hSy_pos hε
        have h0_le : fL 0 ≤ fR 0 :=
          le_of_tendsto_of_tendsto hfL_cont.continuousWithinAt hfR_cont.continuousWithinAt h_ev
        have hfL0 : fL 0 = ‖x + y‖ ^ 2 := by
          dsimp only [fL]
          rw [piLp_norm_sq_eq_rpow_sum hp0 (x + y)]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_zero, PiLp.add_apply, sq_rpow_half_eq_abs_rpow]
        have hfR0 : fR 0 = ‖x‖ ^ 2 + 2 * piLpSqGrad p x y + (p - 1) * ‖y‖ ^ 2 := by
          dsimp only [fR]
          rw [hS0_eq, ← piLp_norm_sq_eq_rpow_sum hp0 x, ← piLp_norm_sq_eq_rpow_sum hp0 y]
          have hgrad_eq :
              (∑ i : Fin d, |x i| ^ p) ^ (2 / p - 1) *
                  (∑ i : Fin d, x i * y i * ((x i) ^ 2 + 0) ^ (p / 2 - 1)) =
                piLpSqGrad p x y := by
            rw [piLpSqGrad, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [piLpSqGradCoord, add_zero, sq_rpow_half_sub_one_eq_abs_rpow]
            ring
          rw [mul_assoc, hgrad_eq]
        linarith

/-! ## Section 2: Martingale-Difference Square-Norm Bound on $\ell_p^d$ -/

/-- Each gradient component $x \mapsto \nabla(\frac{1}{2}\|x\|_p^2)_i$ is continuous on
$\ell_p^d$ for $2 \le p < \infty$. -/
theorem continuous_piLpSqGradCoord {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin d) :
    Continuous (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ↦
      piLpSqGradCoord p x i) := by
  have hp0 : 0 < p := by linarith
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, piLpSqGradCoord_zero]
    have hnorm0 :
        Filter.Tendsto (fun y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ↦ ‖y‖)
          (nhds 0) (nhds 0) := by
      simpa using continuous_norm.tendsto (0 : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ))
    refine squeeze_zero_norm (fun y ↦ ?_) hnorm0
    simpa [Real.norm_eq_abs] using abs_piLpSqGradCoord_le_norm hp y i
  · have hSx : ∑ j : Fin d, |x j| ^ p ≠ 0 := by
      rw [← piLp_norm_rpow_eq_sum hp0 x]
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) p).ne'
    have hcoord : ∀ j : Fin d,
        Continuous (fun y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ↦ y j) :=
      fun j ↦ PiLp.continuous_apply (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) j
    have hsum : ContinuousAt
        (fun y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ↦ ∑ j : Fin d, |y j| ^ p) x :=
      (continuous_finset_sum_real _ fun j _ ↦
        ((hcoord j).abs.rpow_const fun _ ↦ Or.inr hp0.le)).continuousAt
    have h1 : ContinuousAt
        (fun y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ↦
          (∑ j : Fin d, |y j| ^ p) ^ (2 / p - 1)) x :=
      hsum.rpow_const (Or.inl hSx)
    have h2 : ContinuousAt
        (fun y : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ↦
          y i * |y i| ^ (p - 2)) x :=
      ((hcoord i).mul
        ((hcoord i).abs.rpow_const fun _ ↦ Or.inr (by linarith))).continuousAt
    exact h1.mul h2

private theorem stronglyMeasurable_piLpSqGradCoord
    {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {S : Ω → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)}
    (hS : StronglyMeasurable[m] S) (i : Fin d) :
    StronglyMeasurable[m] (fun ω ↦ piLpSqGradCoord p (S ω) i) :=
  (continuous_piLpSqGradCoord hp i).comp_stronglyMeasurable hS

private theorem memLp_piLpSqGradCoord
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {S : Ω → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)}
    (hS : MemLp S 2 μ) (i : Fin d) :
    MemLp (fun ω ↦ piLpSqGradCoord p (S ω) i) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ piLpSqGradCoord p (S ω) i) μ :=
    (continuous_piLpSqGradCoord hp i).comp_aestronglyMeasurable hS.aestronglyMeasurable
  refine MemLp.of_le hS.norm haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_piLpSqGradCoord_le_norm hp (S ω) i

private theorem memLp_piLp_coord
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {V : Ω → PiLp q (fun _ : Fin d ↦ ℝ)} (hV : MemLp V 2 μ) (i : Fin d) :
    MemLp (fun ω ↦ V ω i) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ V ω i) μ :=
    (PiLp.continuous_apply q (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      hV.aestronglyMeasurable
  refine MemLp.of_le hV.norm haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_norm] using PiLp.norm_apply_le (V ω) i

/-- Single-step expectation inequality for $\ell_p^d$ ($2 \le p < \infty$): if $S$ is
$\mathcal{F}$-measurable in $L^2(\mu)$ and $V \in L^2(\mu)$ satisfies
$\mathbb{E}[V \mid \mathcal{F}] = 0$ almost surely, then
$\mathbb{E}[\|S + V\|_p^2] \le \mathbb{E}[\|S\|_p^2] + (p - 1)\mathbb{E}[\|V\|_p^2]$. -/
theorem integral_norm_add_mds_sq_le_lp
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hm : m ≤ m₀)
    {S V : Ω → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)}
    (hS_meas : StronglyMeasurable[m] S) (hS_L2 : MemLp S 2 μ)
    (hV_L2 : MemLp V 2 μ) (hV_cond : μ[V | m] =ᵐ[μ] 0) :
    ∫ ω, ‖S ω + V ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖S ω‖ ^ 2 ∂μ + (p - 1) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have h_prod_int : ∀ i : Fin d,
      Integrable (fun ω ↦ piLpSqGradCoord p (S ω) i * V ω i) μ := fun i ↦
    (memLp_piLpSqGradCoord hp hS_L2 i).integrable_mul (memLp_piLp_coord hV_L2 i)
  have h_grad_int : Integrable (fun ω ↦ piLpSqGrad p (S ω) (V ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ h_prod_int i
  have h_grad_zero : ∫ ω, piLpSqGrad p (S ω) (V ω) ∂μ = 0 := by
    simp only [piLpSqGrad]
    rw [integral_finsetSum _ fun i _ ↦ h_prod_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let L : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) →L[ℝ] ℝ :=
      PiLp.proj (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) i
    have hV_int : Integrable V μ := hV_L2.integrable one_le_two
    have hVi_int : Integrable (fun ω ↦ V ω i) μ := (memLp_piLp_coord hV_L2 i).integrable one_le_two
    have hVi_cond : μ[fun ω ↦ V ω i | m] =ᵐ[μ] 0 := by
      have hcomp := L.comp_condExp_comm hV_int (m := m)
      refine hcomp.symm.trans ?_
      filter_upwards [hV_cond] with ω hω
      simp [L, hω]
    have hmul_cond :
        μ[fun ω ↦ piLpSqGradCoord p (S ω) i * V ω i | m] =ᵐ[μ]
          fun ω ↦ piLpSqGradCoord p (S ω) i * μ[fun ω ↦ V ω i | m] ω :=
      condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_piLpSqGradCoord hp hS_meas i) (h_prod_int i) hVi_int
    have hzero_cond :
        μ[fun ω ↦ piLpSqGradCoord p (S ω) i * V ω i | m] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      refine hmul_cond.trans ?_
      filter_upwards [hVi_cond] with ω hω
      change piLpSqGradCoord p (S ω) i * μ[fun ω ↦ V ω i | m] ω = 0
      rw [hω, Pi.zero_apply, mul_zero]
    rw [← integral_condExp hm, integral_congr_ae hzero_cond, integral_zero]
  have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ := hS_L2.norm.integrable_sq
  have hV_sq_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV_L2.norm.integrable_sq
  have hSV_sq_int : Integrable (fun ω ↦ ‖S ω + V ω‖ ^ 2) μ := (hS_L2.add hV_L2).norm.integrable_sq
  have h_s_plus_g : Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * piLpSqGrad p (S ω) (V ω)) μ :=
    hS_sq_int.add (h_grad_int.const_mul 2)
  have h_p1_V : Integrable (fun ω ↦ (p - 1) * ‖V ω‖ ^ 2) μ :=
    hV_sq_int.const_mul (p - 1)
  have h_rhs_int :
      Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * piLpSqGrad p (S ω) (V ω) + (p - 1) * ‖V ω‖ ^ 2) μ :=
    h_s_plus_g.add h_p1_V
  have h_le := integral_mono hSV_sq_int h_rhs_int fun ω ↦ piLp_norm_add_sq_le hp (S ω) (V ω)
  have h_rhs_eq :
      (∫ ω, ‖S ω‖ ^ 2 + 2 * piLpSqGrad p (S ω) (V ω) + (p - 1) * ‖V ω‖ ^ 2 ∂μ) =
        ∫ ω, ‖S ω‖ ^ 2 ∂μ + (p - 1) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
    rw [integral_add h_s_plus_g h_p1_V, integral_add hS_sq_int (h_grad_int.const_mul 2),
      integral_const_mul, integral_const_mul, h_grad_zero, mul_zero, add_zero]
  linarith

private theorem stronglyMeasurable_sum_range
    {Ω E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) (M : ℕ → Ω → E)
    (hM : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.range k, M i ω) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact stronglyMeasurable_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hM k)

/-- Tighter martingale-difference square-norm bound on $\ell_p^d$ ($2 \le p < \infty$):
$\mathbb{E}[\|\sum_{i<k} M_i\|_p^2] \le (p - 1) \sum_{i<k} \mathbb{E}[\|M_i\|_p^2]$,
establishing $\zeta_1(\ell_p, d) = p - 1$. -/
theorem integral_norm_sum_mds_sq_le_lp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (ℱ : Filtration ℕ m₀)
    (M : ℕ → Ω → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ))
    (hM_adapt : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i))
    (hM_L2 : ∀ i, MemLp (M i) 2 μ)
    (hM_mds : ∀ i, μ[M i | ℱ i] =ᵐ[μ] 0) (k : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range k, M i ω‖ ^ 2 ∂μ ≤
      (p - 1) * ∑ i ∈ Finset.range k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hS_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.range k, M i ω) :=
      stronglyMeasurable_sum_range ℱ M hM_adapt k
    have hS_L2 : MemLp (fun ω ↦ ∑ i ∈ Finset.range k, M i ω) 2 μ :=
      memLp_finsetSum (Finset.range k) (f := M) fun i _ ↦ hM_L2 i
    have hstep :=
      integral_norm_add_mds_sq_le_lp hp (ℱ.le k) hS_meas hS_L2 (hM_L2 k) (hM_mds k)
    simp only [Finset.sum_range_succ]
    linarith

/-! ## Section 3: Norm Equivalence and $\zeta_1(\ell_\infty, d) \le (2 \log d - 1) e$ ($d \ge 3$) -/

/-- For any $x \in \mathbb{R}^d$ and $1 \le p < \infty$, $\|x\|_\infty \le \|x\|_p$. -/
theorem piLp_norm_inf_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin d → ℝ) :
    ‖WithLp.toLp ∞ x‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp⟩
  rw [PiLp.norm_eq_ciSup]
  by_cases hd : d = 0
  · subst hd; simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    refine ciSup_le fun i ↦ ?_
    exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- For any $x \in \mathbb{R}^d$ and $1 \le p < \infty$, $\|x\|_p \le d^{1/p} \|x\|_\infty$. -/
theorem piLp_norm_le_card_rpow_mul_norm_inf {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin d → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ ≤ (d : ℝ) ^ (1 / p) * ‖WithLp.toLp ∞ x‖ := by
  have hp0 : 0 < p := by linarith
  rw [piLp_norm_eq_rpow_sum hp0 (WithLp.toLp (ENNReal.ofReal p) x)]
  have hsum_le :
      ∑ i : Fin d, |x i| ^ p ≤ (d : ℝ) * ‖WithLp.toLp ∞ x‖ ^ p := by
    calc
      ∑ i : Fin d, |x i| ^ p
        ≤ ∑ _i : Fin d, ‖WithLp.toLp ∞ x‖ ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi : |x i| ≤ ‖WithLp.toLp ∞ x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ∞ x) i
          exact Real.rpow_le_rpow (abs_nonneg _) hxi hp0.le
      _ = (d : ℝ) * ‖WithLp.toLp ∞ x‖ ^ p := by
          simp
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hinf_nonneg : 0 ≤ ‖WithLp.toLp ∞ x‖ := norm_nonneg _
  calc
    (∑ i : Fin d, |x i| ^ p) ^ (1 / p)
      ≤ ((d : ℝ) * ‖WithLp.toLp ∞ x‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hsum_nonneg hsum_le (by positivity)
    _ = (d : ℝ) ^ (1 / p) * (‖WithLp.toLp ∞ x‖ ^ p) ^ (1 / p) :=
        Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg hinf_nonneg _)
    _ = (d : ℝ) ^ (1 / p) * ‖WithLp.toLp ∞ x‖ := by
        rw [← Real.rpow_mul hinf_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Elementary proof that $e < 3$ via $(5/6)^6 \le e^{-1}$. -/
private theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have h3 : Real.exp (-1 / 6) ^ 6 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h3] at h2
  have h4 : (1 : ℝ) < 3 * (5 / 6 : ℝ) ^ 6 := by norm_num
  have h5 : (1 : ℝ) < 3 * Real.exp (-1) := lt_of_lt_of_le h4 (by linarith)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h6 := mul_lt_mul_of_pos_right h5 hexp_pos
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h6
  exact h6

private noncomputable def piLpInftyToLpCLM {d : ℕ} (p : ℝ) :
    PiLp ∞ (fun _ : Fin d ↦ ℝ) →L[ℝ] PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
  ((PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin d ↦ ℝ)).trans
    (PiLp.continuousLinearEquiv (ENNReal.ofReal p) ℝ
      (fun _ : Fin d ↦ ℝ)).symm).toContinuousLinearMap

private theorem piLpInftyToLpCLM_apply {d : ℕ} (p : ℝ)
    (x : PiLp ∞ (fun _ : Fin d ↦ ℝ)) :
    piLpInftyToLpCLM p x = WithLp.toLp (ENNReal.ofReal p) x.ofLp := by rfl

/-- For any $2 \le p < \infty$ and any $\ell_\infty^d$-valued $L^2$ martingale difference
sequence, $\mathbb{E}[\|\sum_{i<k} M_i\|_\infty^2] \le (p - 1) d^{2/p}
\sum_{i<k} \mathbb{E}[\|M_i\|_\infty^2]$. -/
theorem integral_norm_sum_mds_sq_le_linf_of_lp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (ℱ : Filtration ℕ m₀)
    (M : ℕ → Ω → PiLp ∞ (fun _ : Fin d ↦ ℝ))
    (hM_adapt : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i))
    (hM_L2 : ∀ i, MemLp (M i) 2 μ)
    (hM_mds : ∀ i, μ[M i | ℱ i] =ᵐ[μ] 0) (k : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range k, M i ω‖ ^ 2 ∂μ ≤
      (p - 1) * (d : ℝ) ^ (2 / p) * ∑ i ∈ Finset.range k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
  have hp1 : 1 ≤ p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1⟩
  let e := piLpInftyToLpCLM (d := d) p
  let Mp : ℕ → Ω → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) := fun i ↦ e ∘ M i
  have hMp_adapt : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Mp i) := fun i ↦
    e.continuous.comp_stronglyMeasurable (hM_adapt i)
  have hMp_L2 : ∀ i, MemLp (Mp i) 2 μ := fun i ↦
    e.comp_memLp' (hM_L2 i)
  have hMp_mds : ∀ i, μ[Mp i | ℱ i] =ᵐ[μ] 0 := by
    intro i
    have hcomp :=
      e.comp_condExp_comm ((hM_L2 i).integrable one_le_two) (m := ℱ i)
    refine hcomp.symm.trans ?_
    filter_upwards [hM_mds i] with ω hω
    change e (μ[M i | ℱ i] ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  have hlp := integral_norm_sum_mds_sq_le_lp hp ℱ Mp hMp_adapt hMp_L2 hMp_mds k
  have h_sum_L2 : MemLp (fun ω ↦ ∑ i ∈ Finset.range k, M i ω) 2 μ :=
    memLp_finsetSum (Finset.range k) (f := M) fun i _ ↦ hM_L2 i
  have h_sum_Mp_L2 : MemLp (fun ω ↦ ∑ i ∈ Finset.range k, Mp i ω) 2 μ :=
    memLp_finsetSum (Finset.range k) (f := Mp) fun i _ ↦ hMp_L2 i
  have h_lhs_le :
      ∫ ω, ‖∑ i ∈ Finset.range k, M i ω‖ ^ 2 ∂μ ≤
        ∫ ω, ‖∑ i ∈ Finset.range k, Mp i ω‖ ^ 2 ∂μ := by
    refine integral_mono h_sum_L2.norm.integrable_sq h_sum_Mp_L2.norm.integrable_sq fun ω ↦ ?_
    have h_eq : e (∑ i ∈ Finset.range k, M i ω) = ∑ i ∈ Finset.range k, Mp i ω :=
      map_sum e _ _
    rw [← h_eq]
    dsimp only [e]
    rw [piLpInftyToLpCLM_apply]
    have hnorm := piLp_norm_inf_le hp1 (∑ i ∈ Finset.range k, M i ω).ofLp
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h_rhs_le :
      ∀ i, ∫ ω, ‖Mp i ω‖ ^ 2 ∂μ ≤ (d : ℝ) ^ (2 / p) * ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
    intro i
    rw [← integral_const_mul]
    refine integral_mono (hMp_L2 i).norm.integrable_sq
      (((hM_L2 i).norm.integrable_sq).const_mul ((d : ℝ) ^ (2 / p))) fun ω ↦ ?_
    have hnorm : ‖Mp i ω‖ ≤ (d : ℝ) ^ (1 / p) * ‖M i ω‖ := by
      dsimp only [Mp, Function.comp_apply, e]
      rw [piLpInftyToLpCLM_apply]
      exact piLp_norm_le_card_rpow_mul_norm_inf hp1 (M i ω).ofLp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc
      ‖Mp i ω‖ ^ 2 ≤ ((d : ℝ) ^ (1 / p) * ‖M i ω‖) ^ 2 := hsq
      _ = ((d : ℝ) ^ (1 / p)) ^ (2 : ℕ) * ‖M i ω‖ ^ 2 := mul_pow _ _ 2
      _ = (d : ℝ) ^ (2 / p) * ‖M i ω‖ ^ 2 := by
          rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / p)), Nat.cast_ofNat,
            ← Real.rpow_mul (Nat.cast_nonneg d)]
          ring_nf
  calc
    ∫ ω, ‖∑ i ∈ Finset.range k, M i ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖∑ i ∈ Finset.range k, Mp i ω‖ ^ 2 ∂μ := h_lhs_le
    _ ≤ (p - 1) * ∑ i ∈ Finset.range k, ∫ ω, ‖Mp i ω‖ ^ 2 ∂μ := hlp
    _ ≤ (p - 1) * ∑ i ∈ Finset.range k, ((d : ℝ) ^ (2 / p) * ∫ ω, ‖M i ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_rhs_le i) (by linarith)
    _ = (p - 1) * (d : ℝ) ^ (2 / p) * ∑ i ∈ Finset.range k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
        rw [← Finset.mul_sum, mul_assoc]

/-- Tighter martingale-difference square-norm bound on $\ell_\infty^d$ for $d \ge 3$: choosing
$p = 2 \log d$ gives $d^{2/p} = e$ and $\mathbb{E}[\|\sum_{i<k} M_i\|_\infty^2] \le
(2 \log d - 1) e \sum_{i<k} \mathbb{E}[\|M_i\|_\infty^2]$, establishing
$\zeta_1(\ell_\infty, d) \le (2 \log d - 1) e$. -/
theorem integral_norm_sum_mds_sq_le_linf
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (ℱ : Filtration ℕ m₀)
    (M : ℕ → Ω → PiLp ∞ (fun _ : Fin d ↦ ℝ))
    (hM_adapt : ∀ i, StronglyMeasurable[ℱ (i + 1)] (M i))
    (hM_L2 : ∀ i, MemLp (M i) 2 μ)
    (hM_mds : ∀ i, μ[M i | ℱ i] =ᵐ[μ] 0) (k : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range k, M i ω‖ ^ 2 ∂μ ≤
      (2 * Real.log (d : ℝ) - 1) * Real.exp 1 *
        ∑ i ∈ Finset.range k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hlog_gt_one : 1 < Real.log (d : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hd_pos]
    exact lt_of_lt_of_le exp_one_lt_three hd_cast
  have hp : 2 ≤ 2 * Real.log (d : ℝ) := by linarith
  have hlog_ne : Real.log (d : ℝ) ≠ 0 := by linarith
  have hd_rpow : (d : ℝ) ^ (2 / (2 * Real.log (d : ℝ))) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hd_pos]
    congr 1
    field_simp [hlog_ne]
  simpa [hd_rpow] using
    integral_norm_sum_mds_sq_le_linf_of_lp hp ℱ M hM_adapt hM_L2 hM_mds k

private theorem sum_xiWeight_sq_mul_integral_le
    {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ → Ω → E) (β h : ℝ) (k : ℕ)
    (hβ_nonneg : ∀ j < k, 0 ≤ stepsize β h j)
    (hβ_le_one : ∀ j < k, stepsize β h j ≤ 1) :
    ∑ i ∈ Finset.range k, ∫ ω, ‖xiWeight β h k i • M i ω‖ ^ 2 ∂μ ≤
      ∑ i ∈ Finset.range k,
        (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hP_nonneg : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) :=
    Finset.prod_nonneg fun j hj ↦ by linarith [hβ_le_one j (Finset.mem_Ico.mp hj).2]
  have hP_le_one : ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) ≤ 1 := by
    calc ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)
        ≤ ∏ _j ∈ Finset.Ico (i + 1) k, (1 : ℝ) := by
          gcongr with j hj
          · intro j hj; linarith [hβ_le_one j (Finset.mem_Ico.mp hj).2]
          · linarith [hβ_nonneg j (Finset.mem_Ico.mp hj).2]
      _ = 1 := Finset.prod_const_one
  have hxiW_sq :
      xiWeight β h k i ^ 2 ≤
        stepsize β h i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
    rw [xiWeight_def, mul_pow, sq (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j))]
    have hP_sq :
        (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
            (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) ≤
          (∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) * 1 :=
      mul_le_mul_of_nonneg_left hP_le_one hP_nonneg
    rw [mul_one] at hP_sq
    exact mul_le_mul_of_nonneg_left hP_sq (sq_nonneg _)
  have hint_eq :
      ∫ ω, ‖xiWeight β h k i • M i ω‖ ^ 2 ∂μ =
        xiWeight β h k i ^ 2 * ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact integral_const_mul _ _
  rw [hint_eq]
  have hint_nonneg : 0 ≤ ∫ ω, ‖M i ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  calc xiWeight β h k i ^ 2 * ∫ ω, ‖M i ω‖ ^ 2 ∂μ
      ≤ (stepsize β h i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j)) *
          ∫ ω, ‖M i ω‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_right hxiW_sq hint_nonneg
    _ = (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by ring

/-- Second-moment upper bound for the averaged noise sequence $\xi_k$ on $\ell_p^d$
($2 \le p < \infty$) with the tighter constant $\zeta_1(\ell_p, d) = p - 1$. -/
theorem lemma_xi_k_bound_lp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {ℱ : Filtration ℕ m₀}
    {M : ℕ → Ω → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)}
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ i, MemLp (M i) 2 μ)
    (β h : ℝ) (k : ℕ)
    (hβ_nonneg : ∀ j < k, 0 ≤ stepsize β h j)
    (hβ_le_one : ∀ j < k, stepsize β h j ≤ 1) :
    ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ ≤
      (p - 1) * ∑ i ∈ Finset.range k,
        (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
  have hsmul := hM.smul_deterministic (xiWeight β h k)
  have hsum := integral_norm_sum_mds_sq_le_lp hp ℱ
    (fun i ω ↦ xiWeight β h k i • M i ω)
    hsmul.stronglyMeasurable_succ
    (fun i ↦ (hM_L2 i).const_smul (xiWeight β h k i))
    hsmul.condExp_ae_eq_zero k
  have hxi_eq : ∀ ω, xi β h (fun i ↦ M i ω) k = ∑ i ∈ Finset.range k, xiWeight β h k i • M i ω :=
    fun ω ↦ by rw [xi_eq_sum]; simp_rw [← xiWeight_def]
  simp_rw [hxi_eq]
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (sum_xiWeight_sq_mul_integral_le M β h k hβ_nonneg hβ_le_one) (by linarith))

/-- Second-moment upper bound for the averaged noise sequence $\xi_k$ on $\ell_\infty^d$
($d \ge 3$) with the tighter constant $\zeta_1(\ell_\infty, d) = (2 \log d - 1) e$. -/
theorem lemma_xi_k_bound_linf
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) {ℱ : Filtration ℕ m₀}
    {M : ℕ → Ω → PiLp ∞ (fun _ : Fin d ↦ ℝ)}
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ i, MemLp (M i) 2 μ)
    (β h : ℝ) (k : ℕ)
    (hβ_nonneg : ∀ j < k, 0 ≤ stepsize β h j)
    (hβ_le_one : ∀ j < k, stepsize β h j ≤ 1) :
    ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ ≤
      (2 * Real.log (d : ℝ) - 1) * Real.exp 1 * ∑ i ∈ Finset.range k,
        (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - stepsize β h j) := by
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hlog_gt_one : 1 < Real.log (d : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le exp_one_lt_three hd_cast
  have hsmul := hM.smul_deterministic (xiWeight β h k)
  have hsum := integral_norm_sum_mds_sq_le_linf hd ℱ
    (fun i ω ↦ xiWeight β h k i • M i ω)
    hsmul.stronglyMeasurable_succ
    (fun i ↦ (hM_L2 i).const_smul (xiWeight β h k i))
    hsmul.condExp_ae_eq_zero k
  have hxi_eq : ∀ ω, xi β h (fun i ↦ M i ω) k = ∑ i ∈ Finset.range k, xiWeight β h k i • M i ω :=
    fun ω ↦ by rw [xi_eq_sum]; simp_rw [← xiWeight_def]
  simp_rw [hxi_eq]
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (sum_xiWeight_sq_mul_integral_le M β h k hβ_nonneg hβ_le_one)
    (mul_nonneg (by linarith) (Real.exp_pos 1).le))

end Papers.arxiv_2607_17595
