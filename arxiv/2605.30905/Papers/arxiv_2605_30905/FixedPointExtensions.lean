module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, "A Unifying View of Anchoring
   via Operator-Side Tikhonov Regularization", arXiv:2605.30905,
   https://arxiv.org/abs/2605.30905v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_30905.Halpern
import Mathlib.Algebra.Field.GeomSum

/-!
# Fixed-Point Extensions: Episodic Warm-Restart and Viscosity Halpern Schemes

Formalizes the two fixed-point extensions of operator-side Tikhonov tracking in Appendix B of
`arXiv:2605.30905` (`arXiv:2605.30905v1`): the episodic warm-restart Halpern continuation scheme
with geometric phase rate $12 R \cdot 2^{-K}$ and $O(R / N_K)$ total-iteration complexity, and the
Moudafi–Xu viscosity approximation scheme replacing the constant anchor by a
$(1 - \rho)$-contraction $g$, proved under standard Lean axioms.

## Main declarations

- Episodic warm-restart Halpern scheme: `episodicHalpernSeq`, `episodicDelta`,
  `episodicDelta_eq_inv_pow`, `episodicSteps`, `episodicTotalSteps`, `episodicTotalSteps_pos`,
  `norm_sub_episodicHalpernSeq_le`, `norm_sub_episodicHalpernSeq_le_totalSteps`,
  `isBigO_episodicHalpernSeq_residual`, `episodicHalpern_residual_bound`.
- Viscosity variant: `viscosityRegMap`, `viscosityHalpernSeq`, `viscosityDelta`,
  `lipschitzWith_viscosityRegMap`, `contractingWith_viscosityRegMap`,
  `norm_viscosityHalpernSeq_sub_fixedPt_le`, `norm_sub_viscosityHalpernSeq_le_of_schedule`,
  `norm_sub_viscosityHalpernSeq_le`, `fixedPointResidual_viscosityHalpernSeq_le`.

## Source correspondence

Anchored to `appendix_viscosity.tex` (`arXiv:2605.30905v1`):
- `\label{app:fixed-point-extensions}`, `\label{prop:episodic_halpern}`
  (`appendix_viscosity.tex:1-73`): `episodicHalpernSeq`, `episodicDelta`, `episodicSteps`,
  `episodicTotalSteps`, `episodicTotalSteps_pos`, `norm_sub_episodicHalpernSeq_le`,
  `norm_sub_episodicHalpernSeq_le_totalSteps`, `isBigO_episodicHalpernSeq_residual`,
  `episodicHalpern_residual_bound`.
- `\label{app:viscosity}`, `\label{prop:halpern_viscosity}`
  (`appendix_viscosity.tex:75-161`): `viscosityRegMap`, `viscosityHalpernSeq`, `viscosityDelta`,
  `lipschitzWith_viscosityRegMap`, `contractingWith_viscosityRegMap`,
  `norm_viscosityHalpernSeq_sub_fixedPt_le`, `norm_sub_viscosityHalpernSeq_le_of_schedule`,
  `norm_sub_viscosityHalpernSeq_le`, `fixedPointResidual_viscosityHalpernSeq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open Set Finset Filter
open scoped NNReal

/-! ### Episodic Warm-Restart Halpern Scheme -/

section EpisodicHalpern

/-- Episodic warm-restart Halpern phase sequence $x_{k+1} = (T_k)^{[t_k]}(x_k)$ initialized at
$x_0$, where $T_k(x) = (1 - \delta_k) T(x) + \delta_k x_0$. -/
def episodicHalpernSeq {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) (t : ℕ → ℕ) : ℕ → X
  | 0 => x₀
  | k + 1 => (regFixedPointMap T x₀ (δ k))^[t k] (episodicHalpernSeq T x₀ δ t k)

theorem episodicHalpernSeq_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) (t : ℕ → ℕ) :
    ∀ k : ℕ, episodicHalpernSeq T x₀ δ t k =
      match k with
      | 0 => x₀
      | m + 1 => (regFixedPointMap T x₀ (δ m))^[t m] (episodicHalpernSeq T x₀ δ t m) := by
  intro k; cases k <;> rfl

@[simp, grind =]
theorem episodicHalpernSeq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) (t : ℕ → ℕ) :
    episodicHalpernSeq T x₀ δ t 0 = x₀ := by rfl

@[simp, grind =]
theorem episodicHalpernSeq_succ {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) (δ : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ) :
    episodicHalpernSeq T x₀ δ t (k + 1) =
      (regFixedPointMap T x₀ (δ k))^[t k] (episodicHalpernSeq T x₀ δ t k) := by rfl

/-- Geometric regularization schedule $\delta_k = 2^{-k}$ for the episodic Halpern scheme. -/
noncomputable def episodicDelta (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℤ))

theorem episodicDelta_def : episodicDelta = fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) := by rfl

@[simp, grind =]
theorem episodicDelta_apply (k : ℕ) : episodicDelta k = (2 : ℝ) ^ (-(k : ℤ)) := by rfl

/-- Representation of `episodicDelta` as the inverse of a natural power
$((2 : \mathbb{R})^k)^{-1}$. -/
theorem episodicDelta_eq_inv_pow (k : ℕ) : episodicDelta k = ((2 : ℝ) ^ k)⁻¹ := by
  rw [episodicDelta_apply, zpow_neg, zpow_natCast]

/-- Inner Picard iteration count $t_k = \lceil \ln(4) / \delta_k \rceil$ at phase $k$. -/
noncomputable def episodicSteps (k : ℕ) : ℕ := ⌈Real.log 4 / episodicDelta k⌉₊

theorem episodicSteps_def : episodicSteps = fun k : ℕ ↦ ⌈Real.log 4 / episodicDelta k⌉₊ := by rfl

@[simp, grind =]
theorem episodicSteps_apply (k : ℕ) : episodicSteps k = ⌈Real.log 4 / episodicDelta k⌉₊ := by rfl

/-- Cumulative inner Picard iteration count $N_K = \sum_{j=0}^{K-1} t_j$ after $K$ phases. -/
noncomputable def episodicTotalSteps (K : ℕ) : ℕ := ∑ j ∈ Finset.range K, episodicSteps j

theorem episodicTotalSteps_def :
    episodicTotalSteps = fun K : ℕ ↦ ∑ j ∈ Finset.range K, episodicSteps j := by rfl

@[simp, grind =]
theorem episodicTotalSteps_apply (K : ℕ) :
    episodicTotalSteps K = ∑ j ∈ Finset.range K, episodicSteps j := by rfl

private theorem episodicDelta_pos (k : ℕ) : 0 < episodicDelta k := by
  rw [episodicDelta_eq_inv_pow]; positivity

private theorem episodicDelta_le_one (k : ℕ) : episodicDelta k ≤ 1 := by
  rw [episodicDelta_eq_inv_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

private theorem episodicDelta_mem_Icc (k : ℕ) : episodicDelta k ∈ Set.Icc 0 1 :=
  ⟨(episodicDelta_pos k).le, episodicDelta_le_one k⟩

private theorem episodicDelta_pred_eq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    episodicDelta (k - 1) = 2 * episodicDelta k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, episodicDelta_eq_inv_pow, episodicDelta_eq_inv_pow, pow_succ]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [h2m]

private theorem norm_iterate_sub_apply_iterate_le {X : Type*} [SeminormedAddCommGroup X]
    {S : X → X} {q : ℝ≥0} (hS : LipschitzWith q S) (x : X) (n : ℕ) :
    ‖S^[n] x - S (S^[n] x)‖ ≤ (q : ℝ) ^ n * ‖x - S x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ‖S (S^[n] x) - S (S (S^[n] x))‖ ≤ (q : ℝ) * ‖S^[n] x - S (S^[n] x)‖ := by
      simpa only [dist_eq_norm] using hS.dist_le_mul (S^[n] x) (S (S^[n] x))
    calc ‖S (S^[n] x) - S (S (S^[n] x))‖
        ≤ (q : ℝ) * ((q : ℝ) ^ n * ‖x - S x‖) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg q))
      _ = (q : ℝ) ^ (n + 1) * ‖x - S x‖ := by rw [pow_succ', mul_assoc]

private theorem norm_episodicHalpernSeq_sub_fixedPt_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, δ k ∈ Set.Icc 0 1) (t : ℕ → ℕ) (k : ℕ) :
    ‖episodicHalpernSeq T x₀ δ t k - xStar‖ ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [episodicHalpernSeq_succ]
    generalize t k = n
    induction n with
    | zero => exact ih
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact norm_regFixedPointMap_sub_fixedPt_le hT x₀ hxStar (hδ k) ihn le_rfl

private theorem one_sub_episodicDelta_pow_le_quarter (k : ℕ) :
    (1 - episodicDelta k) ^ episodicSteps k ≤ 1 / 4 := by
  set d := episodicDelta k
  set m := episodicSteps k
  have hd_pos : 0 < d := episodicDelta_pos k
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr (episodicDelta_le_one k)
  have hexp1 : 1 - d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  have hdm : Real.log 4 ≤ (m : ℝ) * d :=
    (div_le_iff₀ hd_pos).mp (Nat.le_ceil (Real.log 4 / d))
  calc (1 - d) ^ m
      ≤ (Real.exp (-d)) ^ m := pow_le_pow_left₀ h1d hexp1 m
    _ = Real.exp (-((m : ℝ) * d)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (neg_le_neg hdm)
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]

/-- Geometric phase-wise residual bound for the episodic Halpern scheme: after $K \ge 1$ phases with
$\delta_k = 2^{-k}$ and $t_k = \lceil \ln(4) / \delta_k \rceil$,
$\|x_K - T(x_K)\| \le 12 \|x_0 - x^*\| \cdot 2^{-K}$. -/
theorem norm_sub_episodicHalpernSeq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {K : ℕ} (hK : 1 ≤ K) :
    ‖episodicHalpernSeq T x₀ episodicDelta episodicSteps K -
        T (episodicHalpernSeq T x₀ episodicDelta episodicSteps K)‖ ≤
      12 * ‖x₀ - xStar‖ * (2 : ℝ) ^ (-(K : ℤ)) := by
  set R : ℝ := ‖x₀ - xStar‖
  have hR : 0 ≤ R := norm_nonneg _
  let xSeq : ℕ → X := episodicHalpernSeq T x₀ episodicDelta episodicSteps
  have hAnchor : ∀ m : ℕ, ‖T (xSeq m) - x₀‖ ≤ 2 * R := fun m ↦ by
    have hball := norm_episodicHalpernSeq_sub_fixedPt_le
      hT x₀ hxStar episodicDelta_mem_Icc episodicSteps m
    have hTx : ‖T (xSeq m) - T xStar‖ ≤ ‖xSeq m - xStar‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul (xSeq m) xStar
    calc ‖T (xSeq m) - x₀‖
        ≤ ‖T (xSeq m) - T xStar‖ + ‖T xStar - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖T (xSeq m) - T xStar‖ + R := by rw [hxStar.eq, norm_sub_rev xStar x₀]
      _ ≤ R + R := add_le_add_left (hTx.trans hball) R
      _ = 2 * R := by ring
  let E : ℕ → ℝ := fun m ↦ ‖xSeq m - regFixedPointMap T x₀ (episodicDelta (m - 1)) (xSeq m)‖
  have hE_ind : ∀ m : ℕ, 1 ≤ m → E m ≤ 4 * R * episodicDelta (m - 1) := by
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction n with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self]
      have hd₀ : episodicDelta 0 = 1 := by simp [episodicDelta_apply]
      have hfix₀ : Function.IsFixedPt (regFixedPointMap T x₀ 1) x₀ := by
        simp [Function.IsFixedPt, regFixedPointMap_apply]
      have hx₁ : xSeq 1 = x₀ := by
        dsimp only [xSeq]; rw [episodicHalpernSeq_succ, episodicHalpernSeq_zero, hd₀]
        exact hfix₀.iterate (episodicSteps 0)
      dsimp only [E]; rw [hx₁, hd₀, hfix₀.eq, sub_self, norm_zero, mul_one]; positivity
    | succ n ih =>
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have ihn := ih hn1
      set k : ℕ := n + 1
      have hdk_le : episodicDelta k ≤ 1 := episodicDelta_le_one k
      have h1k : 0 ≤ 1 - episodicDelta k := sub_nonneg.mpr hdk_le
      have hiter : E (k + 1) ≤ (1 - episodicDelta k) ^ episodicSteps k *
          ‖xSeq k - regFixedPointMap T x₀ (episodicDelta k) (xSeq k)‖ := by
        dsimp only [E, xSeq]; rw [Nat.add_sub_cancel, episodicHalpernSeq_succ]
        simpa only [Real.coe_toNNReal _ h1k] using
          norm_iterate_sub_apply_iterate_le (lipschitzWith_regFixedPointMap hT x₀ hdk_le)
            (xSeq k) (episodicSteps k)
      have hpred := episodicDelta_pred_eq_two_mul hn1
      have hdk_pos : 0 < episodicDelta k := episodicDelta_pos k
      have hdrift : ‖xSeq k - regFixedPointMap T x₀ (episodicDelta k) (xSeq k)‖ ≤
          E k + 2 * R * episodicDelta k := by
        refine (norm_sub_le_norm_sub_add_norm_sub (xSeq k)
          (regFixedPointMap T x₀ (episodicDelta (k - 1)) (xSeq k)) _).trans ?_
        rw [regFixedPointMap_sub_regFixedPointMap, show episodicDelta (k - 1) - episodicDelta k =
          episodicDelta k by linarith, norm_smul, Real.norm_of_nonneg hdk_pos.le,
          norm_sub_rev x₀ (T (xSeq k))]
        linarith [mul_le_mul_of_nonneg_left (hAnchor k) hdk_pos.le]
      rw [Nat.add_sub_cancel]
      calc E (k + 1)
          ≤ (1 - episodicDelta k) ^ episodicSteps k * (E k + 2 * R * episodicDelta k) :=
            hiter.trans (mul_le_mul_of_nonneg_left hdrift (pow_nonneg h1k _))
        _ ≤ (1 / 4) * (E k + 2 * R * episodicDelta k) :=
            mul_le_mul_of_nonneg_right (one_sub_episodicDelta_pow_le_quarter k) (by positivity)
        _ ≤ (1 / 4) * (4 * R * (2 * episodicDelta k) + 2 * R * episodicDelta k) := by
            rw [← hpred]; gcongr
        _ ≤ 4 * R * episodicDelta k := by nlinarith
  have hEK := hE_ind K hK
  have hd_prev_nn : 0 ≤ episodicDelta (K - 1) := (episodicDelta_pos (K - 1)).le
  have hbias : ‖regFixedPointMap T x₀ (episodicDelta (K - 1)) (xSeq K) - T (xSeq K)‖ ≤
      2 * R * episodicDelta (K - 1) := by
    rw [regFixedPointMap_sub_apply, norm_smul, Real.norm_of_nonneg hd_prev_nn,
      norm_sub_rev x₀ (T (xSeq K))]
    linarith [mul_le_mul_of_nonneg_left (hAnchor K) hd_prev_nn]
  have htot : ‖xSeq K - T (xSeq K)‖ ≤ 6 * R * episodicDelta (K - 1) := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (xSeq K)
      (regFixedPointMap T x₀ (episodicDelta (K - 1)) (xSeq K)) (T (xSeq K))]
  exact htot.trans_eq (by rw [episodicDelta_pred_eq_two_mul hK, episodicDelta_apply]; ring)

/-- Strict positivity of the cumulative inner step count $N_K$ for every $K \ge 1$. -/
theorem episodicTotalSteps_pos {K : ℕ} (hK : 1 ≤ K) : 0 < episodicTotalSteps K := by
  have hlog4 : 0 < Real.log 4 := by
    rw [← Real.log_one]; exact Real.log_lt_log zero_lt_one (by norm_num)
  have ht₀ : 0 < episodicSteps 0 := by
    rw [episodicSteps_apply, episodicDelta_apply, Nat.cast_zero, neg_zero, zpow_zero, div_one]
    exact Nat.ceil_pos.mpr hlog4
  exact lt_of_lt_of_le ht₀ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)))

private theorem episodicTotalSteps_cast_le (K : ℕ) :
    (episodicTotalSteps K : ℝ) ≤ (Real.log 4 + 1) * ((2 : ℝ) ^ K - 1) := by
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  rw [episodicTotalSteps_apply, Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.range K,
      (episodicSteps j : ℝ) ≤ (Real.log 4 + 1) * (2 : ℝ) ^ j := fun j _ ↦ by
    have hceil : (episodicSteps j : ℝ) ≤ Real.log 4 * (2 : ℝ) ^ j + 1 := by
      rw [episodicSteps_apply, episodicDelta_eq_inv_pow, div_inv_eq_mul]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  calc ∑ j ∈ Finset.range K, (episodicSteps j : ℝ)
      ≤ ∑ j ∈ Finset.range K, (Real.log 4 + 1) * (2 : ℝ) ^ j := Finset.sum_le_sum hterm
    _ = (Real.log 4 + 1) * ∑ j ∈ Finset.range K, (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
    _ = (Real.log 4 + 1) * ((2 : ℝ) ^ K - 1) := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) K]; ring

/-- Explicit total-step complexity bound for the episodic Halpern scheme: after $K \ge 1$ phases,
$\|x_K - T(x_K)\| \le 12 (\ln 4 + 1) \|x_0 - x^*\| / N_K$. -/
theorem norm_sub_episodicHalpernSeq_le_totalSteps {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {K : ℕ} (hK : 1 ≤ K) :
    ‖episodicHalpernSeq T x₀ episodicDelta episodicSteps K -
        T (episodicHalpernSeq T x₀ episodicDelta episodicSteps K)‖ ≤
      12 * (Real.log 4 + 1) * (‖x₀ - xStar‖ / (episodicTotalSteps K : ℝ)) := by
  have hNK_pos : 0 < (episodicTotalSteps K : ℝ) := Nat.cast_pos.mpr (episodicTotalSteps_pos hK)
  have hlog_pos : 0 < Real.log 4 + 1 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hzpow_le : (2 : ℝ) ^ (-(K : ℤ)) ≤ (Real.log 4 + 1) / (episodicTotalSteps K : ℝ) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) hNK_pos]
    linarith [episodicTotalSteps_cast_le K]
  calc ‖episodicHalpernSeq T x₀ episodicDelta episodicSteps K -
          T (episodicHalpernSeq T x₀ episodicDelta episodicSteps K)‖
      ≤ 12 * ‖x₀ - xStar‖ * (2 : ℝ) ^ (-(K : ℤ)) := norm_sub_episodicHalpernSeq_le hT x₀ hxStar hK
    _ ≤ 12 * ‖x₀ - xStar‖ * ((Real.log 4 + 1) / (episodicTotalSteps K : ℝ)) :=
        mul_le_mul_of_nonneg_left hzpow_le (by positivity)
    _ = 12 * (Real.log 4 + 1) * (‖x₀ - xStar‖ / (episodicTotalSteps K : ℝ)) := by ring

/-- Asymptotic $O(\|x_0 - x^*\| / N_K)$ residual rate of the episodic Halpern scheme as
$K \to \infty$. -/
theorem isBigO_episodicHalpernSeq_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) :
    Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ ‖episodicHalpernSeq T x₀ episodicDelta episodicSteps K -
        T (episodicHalpernSeq T x₀ episodicDelta episodicSteps K)‖)
      (fun K : ℕ ↦ ‖x₀ - xStar‖ / (episodicTotalSteps K : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (12 * (Real.log 4 + 1)) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact norm_sub_episodicHalpernSeq_le_totalSteps hT x₀ hxStar hK

/-- Combined episodic Halpern residual theorem packaging both the geometric phase bound
$12 \|x_0 - x^*\| \cdot 2^{-K}$ for $K \ge 1$ and the $O(\|x_0 - x^*\| / N_K)$ total-iteration
asymptotic rate. -/
theorem episodicHalpern_residual_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) :
    (∀ K : ℕ, 1 ≤ K →
      ‖episodicHalpernSeq T x₀ episodicDelta episodicSteps K -
          T (episodicHalpernSeq T x₀ episodicDelta episodicSteps K)‖ ≤
        12 * ‖x₀ - xStar‖ * (2 : ℝ) ^ (-(K : ℤ))) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ ‖episodicHalpernSeq T x₀ episodicDelta episodicSteps K -
        T (episodicHalpernSeq T x₀ episodicDelta episodicSteps K)‖)
      (fun K : ℕ ↦ ‖x₀ - xStar‖ / (episodicTotalSteps K : ℝ)) :=
  ⟨fun _ hK ↦ norm_sub_episodicHalpernSeq_le hT x₀ hxStar hK,
    isBigO_episodicHalpernSeq_residual hT x₀ hxStar⟩

end EpisodicHalpern

/-! ### Viscosity Fixed-Point Variant -/

section ViscosityHalpern

/-- Viscosity-regularized fixed-point map $T_\delta(x) = (1 - \delta) T(x) + \delta g(x)$ blending
a nonexpansive operator $T$ with a contraction $g$. -/
def viscosityRegMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (δ : ℝ) (x : X) : X :=
  (1 - δ) • T x + δ • g x

theorem viscosityRegMap_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (δ : ℝ) :
    viscosityRegMap T g δ = fun x : X ↦ (1 - δ) • T x + δ • g x := by rfl

@[simp, grind =]
theorem viscosityRegMap_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (δ : ℝ) (x : X) :
    viscosityRegMap T g δ x = (1 - δ) • T x + δ • g x := by rfl

/-- Viscosity Halpern iteration $x_{k+1} = (1 - \delta_k) T(x_k) + \delta_k g(x_k)$ initialized at
$x_0$. -/
def viscosityHalpernSeq {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (x₀ : X) (δ : ℕ → ℝ) : ℕ → X
  | 0 => x₀
  | k + 1 => viscosityRegMap T g (δ k) (viscosityHalpernSeq T g x₀ δ k)

theorem viscosityHalpernSeq_def {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (x₀ : X) (δ : ℕ → ℝ) :
    ∀ k : ℕ, viscosityHalpernSeq T g x₀ δ k =
      match k with
      | 0 => x₀
      | m + 1 => viscosityRegMap T g (δ m) (viscosityHalpernSeq T g x₀ δ m) := by
  intro k; cases k <;> rfl

@[simp, grind =]
theorem viscosityHalpernSeq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (x₀ : X) (δ : ℕ → ℝ) :
    viscosityHalpernSeq T g x₀ δ 0 = x₀ := by rfl

@[simp, grind =]
theorem viscosityHalpernSeq_succ {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (x₀ : X) (δ : ℕ → ℝ) (k : ℕ) :
    viscosityHalpernSeq T g x₀ δ (k + 1) =
      viscosityRegMap T g (δ k) (viscosityHalpernSeq T g x₀ δ k) := by rfl

/-- Canonical viscosity regularization schedule $\delta_k = 2 / (\rho k + 2)$. -/
noncomputable def viscosityDelta (ρ : ℝ) (k : ℕ) : ℝ := 2 / (ρ * (k : ℝ) + 2)

theorem viscosityDelta_def (ρ : ℝ) :
    viscosityDelta ρ = fun k : ℕ ↦ 2 / (ρ * (k : ℝ) + 2) := by rfl

@[simp, grind =]
theorem viscosityDelta_apply (ρ : ℝ) (k : ℕ) :
    viscosityDelta ρ k = 2 / (ρ * (k : ℝ) + 2) := by rfl

/-- Lipschitz bound $\|T_\delta(x) - T_\delta(y)\| \le (1 - \rho \delta) \|x - y\|$ when $T$ is
nonexpansive, $g$ is $(1 - \rho)$-Lipschitz with $\rho \le 1$, and $\delta \in [0, 1]$. -/
theorem lipschitzWith_viscosityRegMap {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ} (hρ_le : ρ ≤ 1)
    (hg : LipschitzWith (Real.toNNReal (1 - ρ)) g) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) :
    LipschitzWith (Real.toNNReal (1 - ρ * δ)) (viscosityRegMap T g δ) := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have h1ρδ : 0 ≤ 1 - ρ * δ := by nlinarith [hδ.1, hδ.2, hρ_le]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ h1ρδ, dist_eq_norm, dist_eq_norm, viscosityRegMap_apply,
    viscosityRegMap_apply]
  have hsplit : ((1 - δ) • T x + δ • g x) - ((1 - δ) • T y + δ • g y) =
      (1 - δ) • (T x - T y) + δ • (g x - g y) := by rw [smul_sub, smul_sub]; abel
  have hTx : ‖T x - T y‖ ≤ ‖x - y‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x y
  have hgx : ‖g x - g y‖ ≤ (1 - ρ) * ‖x - y‖ := by
    simpa only [Real.coe_toNNReal _ h1ρ, dist_eq_norm] using hg.dist_le_mul x y
  calc ‖((1 - δ) • T x + δ • g x) - ((1 - δ) • T y + δ • g y)‖
      ≤ ‖(1 - δ) • (T x - T y)‖ + ‖δ • (g x - g y)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = (1 - δ) * ‖T x - T y‖ + δ * ‖g x - g y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1δ, Real.norm_of_nonneg hδ.1]
    _ ≤ (1 - δ) * ‖x - y‖ + δ * ((1 - ρ) * ‖x - y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hTx h1δ) (mul_le_mul_of_nonneg_left hgx hδ.1)
    _ = (1 - ρ * δ) * ‖x - y‖ := by ring

/-- Contraction property of `viscosityRegMap` with factor $1 - \rho \delta$ when $\rho, \delta \in
(0, 1]$. -/
theorem contractingWith_viscosityRegMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hg : ContractingWith (Real.toNNReal (1 - ρ)) g)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    ContractingWith (Real.toNNReal (1 - ρ * δ)) (viscosityRegMap T g δ) := by
  have h1ρδ : 0 ≤ 1 - ρ * δ := by nlinarith
  refine ⟨?_, lipschitzWith_viscosityRegMap hT hρ_le hg.2 ⟨hδ_pos.le, hδ_le⟩⟩
  change ((Real.toNNReal (1 - ρ * δ) : ℝ≥0) : ℝ) < 1
  rw [Real.coe_toNNReal _ h1ρδ]; nlinarith [mul_pos hρ_pos hδ_pos]

private theorem norm_contraction_sub_le_of_ball {X : Type*} [NormedAddCommGroup X] {g : X → X}
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hg : ContractingWith (Real.toNNReal (1 - ρ)) g)
    {x xStar : X} {R : ℝ} (hx : ‖x - xStar‖ ≤ R) (hgStar : ‖g xStar - xStar‖ / ρ ≤ R) :
    ‖g x - xStar‖ ≤ R := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hgx : ‖g x - g xStar‖ ≤ (1 - ρ) * ‖x - xStar‖ := by
    simpa only [Real.coe_toNNReal _ h1ρ, dist_eq_norm] using hg.2.dist_le_mul x xStar
  have hgStar' : ‖g xStar - xStar‖ ≤ ρ * R := by
    have hmul := mul_le_mul_of_nonneg_left hgStar hρ_pos.le
    rwa [mul_div_cancel₀ _ hρ_pos.ne'] at hmul
  calc ‖g x - xStar‖
      ≤ ‖g x - g xStar‖ + ‖g xStar - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 - ρ) * R + ρ * R := add_le_add (hgx.trans (mul_le_mul_of_nonneg_left hx h1ρ)) hgStar'
    _ = R := by ring

private theorem norm_viscosityRegMap_sub_fixedPt_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ 1) (hg : ContractingWith (Real.toNNReal (1 - ρ)) g) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    {x : X} {R : ℝ} (hx : ‖x - xStar‖ ≤ R) (hgStar : ‖g xStar - xStar‖ / ρ ≤ R) :
    ‖viscosityRegMap T g δ x - xStar‖ ≤ R := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hsplit : viscosityRegMap T g δ x - xStar =
      (1 - δ) • (T x - T xStar) + δ • (g x - xStar) := by
    simp only [viscosityRegMap_apply, hxStar.eq, sub_smul, one_smul, smul_sub]; abel
  have hTx_lip : ‖T x - T xStar‖ ≤ ‖x - xStar‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x xStar
  have hTx : ‖T x - T xStar‖ ≤ R := hTx_lip.trans hx
  have hgx := norm_contraction_sub_le_of_ball hρ_pos hρ_le hg hx hgStar
  calc ‖viscosityRegMap T g δ x - xStar‖
      ≤ ‖(1 - δ) • (T x - T xStar)‖ + ‖δ • (g x - xStar)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = (1 - δ) * ‖T x - T xStar‖ + δ * ‖g x - xStar‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1δ, Real.norm_of_nonneg hδ.1]
    _ ≤ (1 - δ) * R + δ * R :=
        add_le_add (mul_le_mul_of_nonneg_left hTx h1δ) (mul_le_mul_of_nonneg_left hgx hδ.1)
    _ = R := by ring

/-- Ball invariance of viscosity Halpern iterates in $B(x^*, R)$ with
$R = \max\{\|x_0 - x^*\|, \|g(x^*) - x^*\| / \rho\}$ whenever $\delta_k \in [0, 1]$ for all $k$. -/
theorem norm_viscosityHalpernSeq_sub_fixedPt_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ 1) (hg : ContractingWith (Real.toNNReal (1 - ρ)) g) (x₀ : X) {xStar : X}
    (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, δ k ∈ Set.Icc 0 1) (k : ℕ) :
    ‖viscosityHalpernSeq T g x₀ δ k - xStar‖ ≤
      max ‖x₀ - xStar‖ (‖g xStar - xStar‖ / ρ) := by
  induction k with
  | zero => rw [viscosityHalpernSeq_zero]; exact le_max_left _ _
  | succ k ih =>
    exact norm_viscosityRegMap_sub_fixedPt_le hT hρ_pos hρ_le hg hxStar (hδ k) ih
      (le_max_right _ _)

private theorem viscosityRegMap_sub_viscosityRegMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (δ₁ δ₂ : ℝ) (x : X) :
    viscosityRegMap T g δ₁ x - viscosityRegMap T g δ₂ x = (δ₁ - δ₂) • (g x - T x) := by
  simp only [viscosityRegMap_apply, sub_smul, one_smul, smul_sub]; abel

private theorem viscosityRegMap_sub_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T g : X → X) (δ : ℝ) (x : X) :
    viscosityRegMap T g δ x - T x = δ • (g x - T x) := by
  simp only [viscosityRegMap_apply, sub_smul, one_smul, smul_sub]; abel

/-- Schedule-parameterized viscosity Halpern residual bound: for any schedule
$\delta_k = 2 / (\rho k + 2)$ with $\rho \in (0, 1]$, a $(1 - \rho)$-contraction $g$, and any
$x^* \in \mathrm{Fix}(T)$, $\|x_k - T(x_k)\| \le 8 R / (\rho k + 2 - \rho)$ for all $k \ge 1$. -/
theorem norm_sub_viscosityHalpernSeq_le_of_schedule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hg : ContractingWith (Real.toNNReal (1 - ρ)) g)
    (x₀ : X) {xStar : X} (hxStar : xStar ∈ Function.fixedPoints T) {δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, δ k = 2 / (ρ * (k : ℝ) + 2)) {k : ℕ} (hk : 1 ≤ k) :
    ‖viscosityHalpernSeq T g x₀ δ k - T (viscosityHalpernSeq T g x₀ δ k)‖ ≤
      8 * max ‖x₀ - xStar‖ (‖g xStar - xStar‖ / ρ) / (ρ * (k : ℝ) + 2 - ρ) := by
  set R : ℝ := max ‖x₀ - xStar‖ (‖g xStar - xStar‖ / ρ)
  have hR : 0 ≤ R := (norm_nonneg (x₀ - xStar)).trans (le_max_left _ _)
  have hδ_Icc : ∀ m : ℕ, δ m ∈ Set.Icc 0 1 := fun m ↦ by
    rw [hδ m]; have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact ⟨div_nonneg zero_le_two (by positivity), (div_le_one₀ (by positivity)).mpr (by nlinarith)⟩
  have hδ_sched : ∀ m : ℕ, δ m = (2 / ρ) / ((m : ℝ) + 2 / ρ) := fun m ↦ by
    rw [hδ m]; field_simp [hρ_pos.ne']
  set xSeq : ℕ → X := viscosityHalpernSeq T g x₀ δ
  have hTg_bound : ∀ m : ℕ, ‖T (xSeq m) - g (xSeq m)‖ ≤ 2 * R := fun m ↦ by
    have hxm := norm_viscosityHalpernSeq_sub_fixedPt_le hT hρ_pos hρ_le hg x₀ hxStar hδ_Icc m
    have hTx : ‖T (xSeq m) - xStar‖ ≤ R := by
      have hlip : ‖T (xSeq m) - T xStar‖ ≤ ‖xSeq m - xStar‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul (xSeq m) xStar
      rw [hxStar.eq] at hlip; exact hlip.trans hxm
    have hgx := norm_contraction_sub_le_of_ball hρ_pos hρ_le hg hxm (le_max_right _ _)
    calc ‖T (xSeq m) - g (xSeq m)‖
        = ‖(T (xSeq m) - xStar) - (g (xSeq m) - xStar)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖T (xSeq m) - xStar‖ + ‖g (xSeq m) - xStar‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  let E : ℕ → ℝ := fun m ↦ ‖xSeq m - viscosityRegMap T g (δ (m - 1)) (xSeq m)‖
  have hE₁ : E 1 ≤ 2 * R := by
    have hx₁ := norm_viscosityHalpernSeq_sub_fixedPt_le hT hρ_pos hρ_le hg x₀ hxStar hδ_Icc 1
    have hT₀x₁ := norm_viscosityRegMap_sub_fixedPt_le hT hρ_pos hρ_le hg hxStar (hδ_Icc 0) hx₁
      (le_max_right _ _)
    dsimp only [E]; rw [Nat.sub_self, ← sub_sub_sub_cancel_right (xSeq 1) _ xStar]
    exact (norm_sub_le _ _).trans (by linarith)
  have hrec : ∀ m : ℕ, 1 ≤ m →
      E (m + 1) ≤ (1 - ρ * δ m) * (E m + 2 * (δ (m - 1) - δ m) * R) := fun m hm ↦ by
    have h1ρδ : 0 ≤ 1 - ρ * δ m := by nlinarith [(hδ_Icc m).1, (hδ_Icc m).2, hρ_le]
    have hstep1 : E (m + 1) ≤ (1 - ρ * δ m) * ‖xSeq m - viscosityRegMap T g (δ m) (xSeq m)‖ := by
      dsimp only [E, xSeq]; rw [Nat.add_sub_cancel, viscosityHalpernSeq_succ]
      simpa only [Real.coe_toNNReal _ h1ρδ, dist_eq_norm] using
        (lipschitzWith_viscosityRegMap hT hρ_le hg.2 (hδ_Icc m)).dist_le_mul (xSeq m) _
    have hδ_diff_nn : 0 ≤ δ (m - 1) - δ m := by
      have hsub := recurrenceSchedule_sub (α := 2 / ρ) (β := 2 / ρ) (div_pos two_pos hρ_pos) hm
      simp only [recurrenceSchedule_apply, ← hδ_sched] at hsub; rw [hsub]
      have hpos_β : 0 < 2 / ρ := div_pos two_pos hρ_pos
      have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      exact div_nonneg hpos_β.le (mul_nonneg (by linarith) (by positivity))
    have hmid : ‖xSeq m - viscosityRegMap T g (δ m) (xSeq m)‖ ≤
        E m + 2 * (δ (m - 1) - δ m) * R := by
      refine (norm_sub_le_norm_sub_add_norm_sub (xSeq m)
        (viscosityRegMap T g (δ (m - 1)) (xSeq m)) _).trans ?_
      rw [viscosityRegMap_sub_viscosityRegMap, norm_smul, Real.norm_of_nonneg hδ_diff_nn,
        norm_sub_rev (g (xSeq m)) (T (xSeq m))]
      linarith [mul_le_mul_of_nonneg_left (hTg_bound m) hδ_diff_nn]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hmid h1ρδ)
  have hγα : ρ * (2 / ρ) = 2 := mul_div_cancel₀ 2 hρ_pos.ne'
  have hβ_ge : ρ * (2 / ρ) ≤ 2 / ρ := by rw [hγα, le_div_iff₀ hρ_pos]; linarith
  have hEk : ‖xSeq k - viscosityRegMap T g (δ (k - 1)) (xSeq k)‖ ≤
      4 * R / (ρ * (k : ℝ) + 2 - ρ) := by
    have hbound := scalar_recurrence_bound_of_schedule
      two_pos (div_pos two_pos hρ_pos) (div_pos two_pos hρ_pos) hρ_pos hR
      (by linarith [hγα]) hβ_ge hδ_sched hE₁ hrec hk
    have hmax : max (2 * (2 / ρ) / (ρ * (2 / ρ) - 1)) (2 * (2 / ρ)) = 4 / ρ := by
      rw [hγα, show (2 : ℝ) - 1 = 1 by ring, div_one, show 2 * (2 / ρ) = 4 / ρ by ring, max_self]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hden_pos : 0 < (k : ℝ) + 2 / ρ - 1 := by linarith [div_pos two_pos hρ_pos]
    have hden₂ : ρ * (k : ℝ) + 2 - ρ ≠ 0 := by linarith [mul_nonneg hρ_pos.le (sub_nonneg.mpr hk1)]
    have hsimp : R * (4 / ρ) / ((k : ℝ) + 2 / ρ - 1) = 4 * R / (ρ * (k : ℝ) + 2 - ρ) := by
      field_simp [hρ_pos.ne', hden_pos.ne', hden₂]
    rwa [hmax, hsimp] at hbound
  have hδ_prev_nn : 0 ≤ δ (k - 1) := (hδ_Icc (k - 1)).1
  have hδ_prev_eq : δ (k - 1) = 2 / (ρ * (k : ℝ) + 2 - ρ) := by
    rw [hδ (k - 1), Nat.cast_sub hk, Nat.cast_one]; congr 1; ring
  have hbias : ‖viscosityRegMap T g (δ (k - 1)) (xSeq k) - T (xSeq k)‖ ≤
      4 * R / (ρ * (k : ℝ) + 2 - ρ) := by
    rw [viscosityRegMap_sub_apply, norm_smul, Real.norm_of_nonneg hδ_prev_nn,
      norm_sub_rev (g (xSeq k)) (T (xSeq k))]
    calc δ (k - 1) * ‖T (xSeq k) - g (xSeq k)‖
        ≤ δ (k - 1) * (2 * R) := mul_le_mul_of_nonneg_left (hTg_bound k) hδ_prev_nn
      _ = 4 * R / (ρ * (k : ℝ) + 2 - ρ) := by rw [hδ_prev_eq]; ring
  calc ‖xSeq k - T (xSeq k)‖
      ≤ ‖xSeq k - viscosityRegMap T g (δ (k - 1)) (xSeq k)‖ +
          ‖viscosityRegMap T g (δ (k - 1)) (xSeq k) - T (xSeq k)‖ :=
        norm_sub_le_norm_sub_add_norm_sub (xSeq k)
          (viscosityRegMap T g (δ (k - 1)) (xSeq k)) (T (xSeq k))
    _ ≤ 4 * R / (ρ * (k : ℝ) + 2 - ρ) + 4 * R / (ρ * (k : ℝ) + 2 - ρ) := add_le_add hEk hbias
    _ = 8 * R / (ρ * (k : ℝ) + 2 - ρ) := by ring

/-- Viscosity Halpern residual bound: for $\delta_k = 2 / (\rho k + 2)$ with $\rho \in (0, 1]$, a
$(1 - \rho)$-contraction $g$, and any fixed point $x^* \in \mathrm{Fix}(T)$ of a nonexpansive map
$T$, $\|x_k - T(x_k)\| \le 8 R / (\rho k + 2 - \rho)$ for all $k \ge 1$, where
$R = \max\{\|x_0 - x^*\|, \|g(x^*) - x^*\| / \rho\}$. -/
theorem norm_sub_viscosityHalpernSeq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hg : ContractingWith (Real.toNNReal (1 - ρ)) g)
    (x₀ : X) {xStar : X} (hxStar : xStar ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    ‖viscosityHalpernSeq T g x₀ (viscosityDelta ρ) k -
        T (viscosityHalpernSeq T g x₀ (viscosityDelta ρ) k)‖ ≤
      8 * max ‖x₀ - xStar‖ (‖g xStar - xStar‖ / ρ) / (ρ * (k : ℝ) + 2 - ρ) :=
  norm_sub_viscosityHalpernSeq_le_of_schedule hT hρ_pos hρ_le hg x₀ hxStar (viscosityDelta_apply ρ)
    hk

/-- `fixedPointResidual` form of the viscosity Halpern residual bound. -/
theorem fixedPointResidual_viscosityHalpernSeq_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T g : X → X} (hT : LipschitzWith 1 T) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hg : ContractingWith (Real.toNNReal (1 - ρ)) g)
    (x₀ : X) {xStar : X} (hxStar : xStar ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    fixedPointResidual T (viscosityHalpernSeq T g x₀ (viscosityDelta ρ) k) ≤
      8 * max ‖x₀ - xStar‖ (‖g xStar - xStar‖ / ρ) / (ρ * (k : ℝ) + 2 - ρ) := by
  rw [fixedPointResidual_eq_norm_sub]
  exact norm_sub_viscosityHalpernSeq_le hT hρ_pos hρ_le hg x₀ hxStar hk

end ViscosityHalpern

end Papers.arxiv_2605_30905
