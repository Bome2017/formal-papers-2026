module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dilworth, Denka Kutzarova, Mikhail
   Ostrovskii, Thomas Speckhofer, "Quotients of $L_1$ by subsequences of the Haar system have
   cotype 2", arXiv:2609.31542, https://arxiv.org/abs/2609.31542v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.WeakTransform.BurkholderWeak

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Conditional and Excess Estimates for the Bourgain–Davis Inequality

This module establishes the first two steps of the Bourgain–Davis vector-valued martingale
transform inequality (Section 4 of Dilworth, Kutzarova, Ostrovskii, and Speckhofer,
`arXiv:2609.31542v1`), on arbitrary discrete filtrations and finite measure spaces:

1. **Explicit Bourgain–Davis constant** (`Papers.arxiv_2609_31542.bourgainDavisConst`):
   $C_p = 2 \bigl(\frac{2}{p} \cdot 2^p (1 + K_p)\bigr)^{1/p}$ where $K_p = 2^p / (1 - p)$ is
   `MeasureTheory.burkholderWeakMomentConst`, evaluating at $p = 1 / 2$ to $576 + 256\sqrt{2}$.
2. **Conditional-expectation martingale transform**
   (`Papers.arxiv_2609_31542.condExpMartingaleTransform`):
   $(Tf)(\omega) = \mathbb{E}_\mu[f \mid \mathcal{F}_0](\omega) +
   \sum_{k=0}^{m-1} a_{k+1}(\omega) (\mathbb{E}_\mu[f \mid \mathcal{F}_{k+1}](\omega) -
   \mathbb{E}_\mu[f \mid \mathcal{F}_k](\omega))$, together with recurrence, congruence,
   measurability, and integrability properties.
3. **Post-time-$s$ conditional estimate and stopping-time threshold excess bound**
   (`Papers.arxiv_2609_31542.condExp_mean_partialSups_sub_condExpMartingaleTransform_rpow_le`,
   `Papers.arxiv_2609_31542.integral_posPart_partialSups_condExpMartingaleTransform_le`):
   applying Burkholder's conditional fractional maximal inequality to the Doob martingales
   $\mathbb{E}_\mu[f_i \mid \mathcal{F}_k]$ and concavity of $u \mapsto u^p$ yields
   $\mathbb{E}_\mu[Z_s \mid \mathcal{F}_s] \le 2^p K_p F_s^p$ almost everywhere, and
   first-passage stopping decomposition over $\{G^* > t\}$ yields
   $\int_\Omega \max(G^* - t, 0) \, d\mu \le 2^p (1 + K_p) \int_{\{G^* > t\}} (F^*)^p \, d\mu$.

## Main declarations

* `Papers.arxiv_2609_31542.bourgainDavisConst`,
  `Papers.arxiv_2609_31542.bourgainDavisConst_pos`,
  `Papers.arxiv_2609_31542.bourgainDavisConst_sq`,
  `Papers.arxiv_2609_31542.bourgainDavisConst_half`,
  `Papers.arxiv_2609_31542.bourgainDavisConst_half_pos`.
* `Papers.arxiv_2609_31542.condExpMartingaleTransform`,
  `Papers.arxiv_2609_31542.condExpMartingaleTransform_zero`,
  `Papers.arxiv_2609_31542.condExpMartingaleTransform_succ`,
  `Papers.arxiv_2609_31542.condExpMartingaleTransform_const_one`,
  `Papers.arxiv_2609_31542.stronglyMeasurable_condExpMartingaleTransform`,
  `Papers.arxiv_2609_31542.integrable_condExpMartingaleTransform`.
* `Papers.arxiv_2609_31542.condExp_mean_partialSups_sub_condExpMartingaleTransform_rpow_le`,
  `Papers.arxiv_2609_31542.integral_posPart_partialSups_condExpMartingaleTransform_le`.

## Source correspondence

* `main.tex` (Section 4, lines 307–455):
  - Conditional-expectation martingale transform $Tf_i$ (lines 320–323):
    `Papers.arxiv_2609_31542.condExpMartingaleTransform`.
  - `\label{eq:conditional}` (Step 1, lines 377–417):
    `Papers.arxiv_2609_31542.condExp_mean_partialSups_sub_condExpMartingaleTransform_rpow_le`.
  - `\label{eq:1}`, and `\label{eq:excess}` (Step 2, lines 419–455):
    `Papers.arxiv_2609_31542.integral_posPart_partialSups_condExpMartingaleTransform_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_31542

/-! ### 1. Explicit Bourgain–Davis Constant -/

section BourgainDavisConst

/-- Explicit constant $C_p = 2 \bigl(\frac{2}{p} \cdot 2^p (1 + K_p)\bigr)^{1/p}$ in the
Bourgain–Davis vector-valued martingale transform inequality for $0 < p < 1$, where
$K_p = 2^p / (1 - p)$ is `burkholderWeakMomentConst p`. -/
noncomputable def bourgainDavisConst (p : ℝ) : ℝ :=
  2 * ((2 / p) * ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p))) ^ (1 / p)

/-- Definitional equation for `bourgainDavisConst`. -/
theorem bourgainDavisConst_def (p : ℝ) :
    bourgainDavisConst p =
      2 * ((2 / p) * ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p))) ^ (1 / p) := (rfl)

/-- Strict positivity of `bourgainDavisConst p` for $0 < p < 1$. -/
theorem bourgainDavisConst_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < bourgainDavisConst p := by
  rw [bourgainDavisConst_def]
  have hK : 0 < burkholderWeakMomentConst p := burkholderWeakMomentConst_pos hp1
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (by positivity) (1 / p))

/-- Squared form of `bourgainDavisConst p` for $0 < p < 1$:
$C_p^2 = 4 \bigl(\frac{2}{p} \cdot 2^p (1 + K_p)\bigr)^{2/p}$. -/
theorem bourgainDavisConst_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bourgainDavisConst p ^ 2 =
      4 * ((2 / p) * ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p))) ^ (2 / p) := by
  rw [bourgainDavisConst_def, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; congr 1
  have hK : 0 < burkholderWeakMomentConst p := burkholderWeakMomentConst_pos hp1
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring

/-- Closed-form evaluation of `bourgainDavisConst` at $p = 1 / 2$: $C_{1/2} = 576 + 256\sqrt{2}$. -/
theorem bourgainDavisConst_half : bourgainDavisConst (1 / 2) = 576 + 256 * √2 := by
  rw [bourgainDavisConst_def, burkholderWeakMomentConst_def]
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  rw [(Real.sqrt_eq_rpow 2).symm, show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  calc 2 * (4 * (√2 * (1 + √2 / (1 / 2)))) ^ 2
      = 2 * (16 + 4 * √2) ^ 2 := by
        congr 2; calc 4 * (√2 * (1 + √2 / (1 / 2))) = 4 * √2 + 8 * √2 ^ 2 := by ring
          _ = 16 + 4 * √2 := by rw [hsq2]; ring
    _ = 512 + 256 * √2 + 32 * √2 ^ 2 := by ring
    _ = 576 + 256 * √2 := by rw [hsq2]; ring

/-- Strict positivity of `bourgainDavisConst (1 / 2)`. -/
theorem bourgainDavisConst_half_pos : 0 < bourgainDavisConst (1 / 2) :=
  bourgainDavisConst_pos (by norm_num) (by norm_num)

end BourgainDavisConst

/-! ### 2. Conditional-Expectation Martingale Transform -/

section CondExpMartingaleTransform

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Conditional-expectation martingale transform
$(Tf)(\omega) = \mathbb{E}_\mu[f \mid \mathcal{F}_0](\omega) +
\sum_{k=0}^{m-1} a_{k+1}(\omega) (\mathbb{E}_\mu[f \mid \mathcal{F}_{k+1}](\omega) -
\mathbb{E}_\mu[f \mid \mathcal{F}_k](\omega))$ of $f : \Omega \to \mathbb{R}$ up to horizon $m$. -/
noncomputable def condExpMartingaleTransform (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (m : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  μ[f | ℱ 0] ω + martingaleTransform a (fun k ↦ μ[f | ℱ k]) m ω

/-- Definitional equation for `condExpMartingaleTransform`. -/
theorem condExpMartingaleTransform_def (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (m : ℕ) (f : Ω → ℝ) (ω : Ω) :
    condExpMartingaleTransform μ ℱ a m f ω =
      μ[f | ℱ 0] ω + martingaleTransform a (fun k ↦ μ[f | ℱ k]) m ω := (rfl)

@[simp, grind =]
theorem condExpMartingaleTransform_zero (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (f : Ω → ℝ) (ω : Ω) :
    condExpMartingaleTransform μ ℱ a 0 f ω = μ[f | ℱ 0] ω := by
  simp [condExpMartingaleTransform_def]

@[simp, grind =]
theorem condExpMartingaleTransform_succ (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (k : ℕ) (f : Ω → ℝ) (ω : Ω) :
    condExpMartingaleTransform μ ℱ a (k + 1) f ω =
      condExpMartingaleTransform μ ℱ a k f ω +
        a (k + 1) ω * (μ[f | ℱ (k + 1)] ω - μ[f | ℱ k] ω) := by
  rw [condExpMartingaleTransform_def, martingaleTransform_succ, smul_eq_mul, ← add_assoc,
    ← condExpMartingaleTransform_def]

/-- Single-step difference identity for `condExpMartingaleTransform`. -/
theorem condExpMartingaleTransform_sub_prev (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (a : ℕ → Ω → ℝ) (k : ℕ) (f : Ω → ℝ) (ω : Ω) :
    condExpMartingaleTransform μ ℱ a (k + 1) f ω - condExpMartingaleTransform μ ℱ a k f ω =
      a (k + 1) ω * (μ[f | ℱ (k + 1)] ω - μ[f | ℱ k] ω) := by
  rw [condExpMartingaleTransform_succ, add_sub_cancel_left]

/-- Differences of `condExpMartingaleTransform` coincide with differences of
`martingaleTransform`. -/
theorem condExpMartingaleTransform_sub_eq_martingaleTransform_sub
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (a : ℕ → Ω → ℝ) (j k : ℕ) (f : Ω → ℝ) (ω : Ω) :
    condExpMartingaleTransform μ ℱ a j f ω - condExpMartingaleTransform μ ℱ a k f ω =
      martingaleTransform a (fun n ↦ μ[f | ℱ n]) j ω -
        martingaleTransform a (fun n ↦ μ[f | ℱ n]) k ω := by
  rw [condExpMartingaleTransform_def, condExpMartingaleTransform_def, add_sub_add_left_eq_sub]

/-- With unit multipliers $a \equiv 1$, `condExpMartingaleTransform` telescopes to
$\mathbb{E}_\mu[f \mid \mathcal{F}_m]$. -/
@[simp]
theorem condExpMartingaleTransform_const_one (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (m : ℕ) (f : Ω → ℝ) (ω : Ω) :
    condExpMartingaleTransform μ ℱ (fun _ _ ↦ 1) m f ω = μ[f | ℱ m] ω := by
  rw [condExpMartingaleTransform_def, martingaleTransform_const_one, add_sub_cancel]

/-- Almost-everywhere congruence of `condExpMartingaleTransform` with respect to multipliers on
indices $k < m$. -/
theorem condExpMartingaleTransform_congr_multiplier {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {a b : ℕ → Ω → ℝ} {m : ℕ} (hab : ∀ k < m, a (k + 1) =ᵐ[μ] b (k + 1)) (f : Ω → ℝ) :
    condExpMartingaleTransform μ ℱ a m f =ᵐ[μ] condExpMartingaleTransform μ ℱ b m f := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun ω ↦ by simp
  | succ k ih =>
    filter_upwards [ih fun j hj ↦ hab j (Nat.lt_succ_of_lt hj), hab k (Nat.lt_succ_self k)]
      with ω hih hk
    simp only [condExpMartingaleTransform_succ, hih, hk]

/-- `condExpMartingaleTransform μ ℱ a m f` is strongly $\mathcal{F}_m$-measurable whenever the
multipliers $a_{k+1}$ are strongly $\mathcal{F}_k$-measurable for $k < m$. -/
theorem stronglyMeasurable_condExpMartingaleTransform (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    {a : ℕ → Ω → ℝ} {m : ℕ} (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (f : Ω → ℝ) :
    StronglyMeasurable[ℱ m] (condExpMartingaleTransform μ ℱ a m f) := by
  induction m with
  | zero =>
    change StronglyMeasurable[ℱ 0] (fun ω ↦ condExpMartingaleTransform μ ℱ a 0 f ω)
    simp only [condExpMartingaleTransform_zero]; exact stronglyMeasurable_condExp
  | succ k ih =>
    have hprev := (ih fun j hj ↦ ha_meas j (Nat.lt_succ_of_lt hj)).mono (ℱ.mono (Nat.le_succ k))
    have ha_k := (ha_meas k (Nat.lt_succ_self k)).mono (ℱ.mono (Nat.le_succ k))
    have hdiff : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ μ[f | ℱ (k + 1)] ω - μ[f | ℱ k] ω) :=
      stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
    change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ condExpMartingaleTransform μ ℱ a (k + 1) f ω)
    simp_rw [condExpMartingaleTransform_succ]; exact hprev.add (ha_k.mul hdiff)

/-- Integrability of `condExpMartingaleTransform μ ℱ a m f` when $a_{k+1}$ is
$\mathcal{F}_k$-measurable and bounded by $1$ almost everywhere for $k < m$. -/
theorem integrable_condExpMartingaleTransform {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1) (f : Ω → ℝ) :
    Integrable (condExpMartingaleTransform μ ℱ a m f) μ := by
  induction m with
  | zero =>
    change Integrable (fun ω ↦ condExpMartingaleTransform μ ℱ a 0 f ω) μ
    simp only [condExpMartingaleTransform_zero]; exact integrable_condExp
  | succ k ih =>
    have hprev := ih (fun j hj ↦ ha_meas j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ ha_bdd j (Nat.lt_succ_of_lt hj))
    have hterm : Integrable (fun ω ↦ a (k + 1) ω • (μ[f | ℱ (k + 1)] ω - μ[f | ℱ k] ω)) μ :=
      (integrable_condExp.sub integrable_condExp).bdd_smul 1
        ((ha_meas k (Nat.lt_succ_self k)).mono (ℱ.le k)).aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using ha_bdd k (Nat.lt_succ_self k))
    change Integrable (fun ω ↦ condExpMartingaleTransform μ ℱ a (k + 1) f ω) μ
    simp_rw [condExpMartingaleTransform_succ, ← smul_eq_mul]; exact hprev.add hterm

end CondExpMartingaleTransform

/-! ### 3. Elementary Concavity, Subadditivity, and Clamped Multiplier Helpers -/

section Helpers

/-- Pointwise evaluation of `partialSups` on a family of functions. -/
lemma partialSups_pi_apply {Ω β : Type*} [SemilatticeSup β]
    (g : ℕ → Ω → β) (k : ℕ) (ω : Ω) :
    partialSups g k ω = partialSups (fun j ↦ g j ω) k := by
  induction k with
  | zero => simp only [partialSups_zero]
  | succ k ih =>
    have h1 : partialSups g (k + 1) = partialSups g k ⊔ g (k + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ g k
    have h2 : partialSups (fun j ↦ g j ω) (k + 1) =
        partialSups (fun j ↦ g j ω) k ⊔ g (k + 1) ω := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ (fun j ↦ g j ω) k
    rw [h1, h2, Pi.sup_apply, ih]

/-- Congruence for `partialSups` up to index `m`: if two sequences agree for all `k ≤ m`,
their `m`-th partial suprema coincide. -/
lemma partialSups_congr_upto {β : Type*} [SemilatticeSup β]
    {g₁ g₂ : ℕ → β} (m : ℕ) (h : ∀ k ≤ m, g₁ k = g₂ k) :
    partialSups g₁ m = partialSups g₂ m := by
  induction m with
  | zero => simp only [partialSups_zero]; exact h 0 le_rfl
  | succ k ih =>
    have h1 : partialSups g₁ (k + 1) = partialSups g₁ k ⊔ g₁ (k + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ g₁ k
    have h2 : partialSups g₂ (k + 1) = partialSups g₂ k ⊔ g₂ (k + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ g₂ k
    rw [h1, h2, ih fun j hj ↦ h j (Nat.le_succ_of_le hj), h (k + 1) le_rfl]

/-- For `0 ≤ z` and `0 < p < 1`, the fractional power satisfies `z ^ p ≤ 1 + z`. -/
lemma rpow_le_one_add_of_zero_lt_lt_one {z p : ℝ} (hz : 0 ≤ z)
    (hp0 : 0 < p) (hp1 : p < 1) : z ^ p ≤ 1 + z := by
  by_cases hz1 : z ≤ 1
  · exact (Real.rpow_le_rpow hz hz1 hp0.le).trans (by rw [Real.one_rpow]; linarith)
  · push Not at hz1
    exact (Real.rpow_le_rpow_of_exponent_le hz1.le hp1.le).trans (by rw [Real.rpow_one]; linarith)

private lemma rpow_add_le_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (x + y) ^ p ≤ x ^ p + y ^ p := by
  by_cases hxy0 : x + y = 0
  · rw [show x = 0 by linarith, show y = 0 by linarith, add_zero, Real.zero_rpow hp0.ne', add_zero]
  · have hxy_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy0)
    have hunit : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ p := fun u hu0 hu1 ↦ by
      by_cases hu : u = 0
      · rw [hu, Real.zero_rpow hp0.ne']
      · exact (Real.rpow_one u).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hu0 (Ne.symm hu)) hu1 hp1)
    have hu := hunit (x / (x + y)) (div_nonneg hx hxy_pos.le)
      ((div_le_one hxy_pos).mpr (by linarith))
    have hv := hunit (y / (x + y)) (div_nonneg hy hxy_pos.le)
      ((div_le_one hxy_pos).mpr (by linarith))
    rw [Real.div_rpow hx hxy_pos.le] at hu; rw [Real.div_rpow hy hxy_pos.le] at hv
    refine (one_le_div (Real.rpow_pos_of_pos hxy_pos p)).mp ?_
    calc (1 : ℝ) = x / (x + y) + y / (x + y) := by rw [← add_div, div_self hxy_pos.ne']
      _ ≤ x ^ p / (x + y) ^ p + y ^ p / (x + y) ^ p := add_le_add hu hv
      _ = (x ^ p + y ^ p) / (x + y) ^ p := (add_div _ _ _).symm

private lemma abs_rpow_le_add_abs_sub_rpow {u v p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |u| ^ p ≤ |v| ^ p + |u - v| ^ p :=
  calc |u| ^ p = |v + (u - v)| ^ p := by rw [add_sub_cancel]
    _ ≤ (|v| + |u - v|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le
    _ ≤ |v| ^ p + |u - v| ^ p := rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1

private lemma mean_rpow_le_rpow_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (x i) ^ p ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, x i) ^ p := by
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_sum : ∑ _ ∈ (Finset.univ : Finset ι), (1 / (Fintype.card ι : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  have hconc := (Real.strictConcaveOn_rpow hp0 hp1).concaveOn.le_map_sum
    (fun _ _ ↦ by positivity : ∀ _ ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ))
    hw_sum (fun i _ ↦ hx i : ∀ i ∈ (Finset.univ : Finset ι), x i ∈ Ici (0 : ℝ))
  simpa only [smul_eq_mul, Finset.mul_sum] using hconc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Horizon-truncated and `[-1, 1]`-clamped multiplier sequence agreeing with `a` almost
everywhere on `k < m` and bounded everywhere by `1`. -/
def clampTruncMultiplier (m : ℕ) (a : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => if k < m then max (-1) (min 1 (a (k + 1) ω)) else 0

/-- Definitional equation for `clampTruncMultiplier`. -/
theorem clampTruncMultiplier_def (m : ℕ) (a : ℕ → Ω → ℝ) :
    clampTruncMultiplier m a = fun
      | 0, _ => 0
      | k + 1, ω => if k < m then max (-1) (min 1 (a (k + 1) ω)) else 0 :=
  (rfl)

@[simp, grind =]
theorem clampTruncMultiplier_zero (m : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) :
    clampTruncMultiplier m a 0 ω = 0 :=
  (rfl)

@[simp, grind =]
theorem clampTruncMultiplier_succ (m : ℕ) (a : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    clampTruncMultiplier m a (k + 1) ω =
      if k < m then max (-1) (min 1 (a (k + 1) ω)) else 0 :=
  (rfl)

/-- Every clamped truncated multiplier `clampTruncMultiplier m a (k + 1) ω` has absolute value
at most `1`. -/
lemma abs_clampTruncMultiplier_le_one (m : ℕ) (a : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    |clampTruncMultiplier m a (k + 1) ω| ≤ 1 := by
  rw [clampTruncMultiplier_succ]
  split_ifs
  · exact abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩
  · simp

/-- If `a (k + 1)` is strongly `ℱ k`-measurable for all `k < m`, then every
`clampTruncMultiplier m a (k + 1)` is strongly `ℱ k`-measurable. -/
lemma stronglyMeasurable_clampTruncMultiplier {ℱ : Filtration ℕ mΩ} {m : ℕ}
    {a : ℕ → Ω → ℝ} (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1))) (k : ℕ) :
    StronglyMeasurable[ℱ k] (clampTruncMultiplier m a (k + 1)) := by
  change StronglyMeasurable[ℱ k] (fun ω ↦ if k < m then max (-1) (min 1 (a (k + 1) ω)) else 0)
  by_cases hk : k < m
  · simp_rw [ite_eq_left hk]
    change StronglyMeasurable[ℱ k] ((fun x : ℝ ↦ max (-1) (min 1 x)) ∘ a (k + 1))
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      (ha_meas k hk)
  · simp_rw [ite_eq_right hk]; exact stronglyMeasurable_zero

private lemma clampTruncMultiplier_ae_eq {μ : Measure Ω} {m : ℕ} {a : ℕ → Ω → ℝ}
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1) {k : ℕ} (hk : k < m) :
    clampTruncMultiplier m a (k + 1) =ᵐ[μ] a (k + 1) := by
  filter_upwards [ha_bdd k hk] with ω hω
  change (if k < m then max (-1) (min 1 (a (k + 1) ω)) else 0) = a (k + 1) ω
  rw [ite_eq_left hk]; rw [abs_le] at hω; rw [min_eq_right hω.2, max_eq_right hω.1]

/-- Almost everywhere simultaneously across all indices `i` and horizons `k ≤ m`, the conditional
martingale transform with clamped multipliers `clampTruncMultiplier m a` agrees with that of
`a`. -/
lemma condExpMartingaleTransform_clampTruncMultiplier_ae_eq_all {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {m : ℕ} {a : ℕ → Ω → ℝ}
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1) {ι : Type*} (f : ι → Ω → ℝ) :
    ∀ᵐ ω ∂μ, ∀ (i : ι), ∀ k ≤ m,
      condExpMartingaleTransform μ ℱ (clampTruncMultiplier m a) k (f i) ω =
        condExpMartingaleTransform μ ℱ a k (f i) ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range m,
      clampTruncMultiplier m a (j + 1) ω = a (j + 1) ω :=
    (eventually_all_finset (Finset.range m)).mpr fun j hj ↦
      clampTruncMultiplier_ae_eq ha_bdd (Finset.mem_range.mp hj)
  filter_upwards [hall] with ω hω i k hkm
  rw [condExpMartingaleTransform_def, condExpMartingaleTransform_def,
    martingaleTransform_def, martingaleTransform_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hω j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hkm))]

/-- Running partial suprema of a strongly adapted real-valued process form a strongly adapted
process. -/
lemma stronglyAdapted_partialSups_of_adapted {ℱ : Filtration ℕ mΩ}
    {V : ℕ → Ω → ℝ} (hV : StronglyAdapted ℱ V) : StronglyAdapted ℱ (partialSups V) := by
  intro k; induction k with
  | zero => rw [partialSups_zero]; exact hV 0
  | succ k ih =>
    have hsucc : partialSups V (k + 1) = partialSups V k ⊔ V (k + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ V k
    rw [hsucc]
    exact (continuous_fst.max continuous_snd).comp_stronglyMeasurable
      ((ih.mono (ℱ.mono (Nat.le_succ k))).prodMk (hV (k + 1)))

/-- Averaged $p$-th power of the absolute martingale transforms `(1 / |ι|) ∑ i, |T f_i|^p`. -/
noncomputable def avgTransRpow {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → Ω → ℝ) (p : ℝ) (f : ι → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |condExpMartingaleTransform μ ℱ H k (f i) ω| ^ p

/-- Definitional equation for `avgTransRpow`. -/
theorem avgTransRpow_def {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → Ω → ℝ) (p : ℝ) (f : ι → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    avgTransRpow μ ℱ H p f k ω =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |condExpMartingaleTransform μ ℱ H k (f i) ω| ^ p :=
  (rfl)

/-- The averaged `p`-th power `avgTransRpow μ ℱ H p f k ω` is pointwise non-negative. -/
lemma avgTransRpow_nonneg {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → Ω → ℝ) (p : ℝ) (f : ι → Ω → ℝ)
    (k : ℕ) (ω : Ω) : 0 ≤ avgTransRpow μ ℱ H p f k ω :=
  mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- The running partial supremum of `avgTransRpow μ ℱ H p f` is pointwise non-negative. -/
lemma partialSups_avgTransRpow_nonneg {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → Ω → ℝ) (p : ℝ) (f : ι → Ω → ℝ)
    (m : ℕ) (ω : Ω) : 0 ≤ partialSups (avgTransRpow μ ℱ H p f) m ω := by
  rw [partialSups_pi_apply]
  exact le_trans (avgTransRpow_nonneg μ ℱ H p f 0 ω)
    (le_partialSups_of_le (fun j ↦ avgTransRpow μ ℱ H p f j ω) (Nat.zero_le m))

/-- For `0 < p` and predictable multipliers `H`, the averaged `p`-th power process
`avgTransRpow μ ℱ H p f` is strongly `ℱ`-adapted. -/
lemma stronglyAdapted_avgTransRpow {ι : Type*} [Fintype ι]
    (μ : Measure Ω) {ℱ : Filtration ℕ mΩ} {H : ℕ → Ω → ℝ}
    (hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) {p : ℝ} (hp0 : 0 < p)
    (f : ι → Ω → ℝ) : StronglyAdapted ℱ (avgTransRpow μ ℱ H p f) := fun k ↦
  stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable
      (stronglyMeasurable_condExpMartingaleTransform μ ℱ (m := k) (fun j _ ↦ hH_meas j) (f i)).norm)

end Helpers

/-! ### 4. Step 1 (Post-Time-$s$ Conditional Bound) and Step 2 (Excess Bound) -/

section ConditionalAndExcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private def firstPassageSlice (G : ℕ → Ω → ℝ) (t : ℝ) (s : ℕ) : Set Ω :=
  {ω | t < G s ω} ∩ ⋂ j ∈ Finset.range s, {ω | G j ω ≤ t}

private lemma measurableSet_firstPassageSlice {G : ℕ → Ω → ℝ}
    (hG : StronglyAdapted ℱ G) (t : ℝ) (s : ℕ) :
    MeasurableSet[ℱ s] (firstPassageSlice G t s) :=
  (measurableSet_lt measurable_const (hG s).measurable).inter
    (Finset.measurableSet_biInter (Finset.range s) fun j hj ↦
      ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hj)) _
        (measurableSet_le (hG j).measurable measurable_const))

private lemma disjoint_firstPassageSlice (G : ℕ → Ω → ℝ) (t : ℝ) {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) :
    Disjoint (firstPassageSlice G t s₁) (firstPassageSlice G t s₂) := by
  rw [Set.disjoint_left]; intro ω h₁ h₂
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact not_lt_of_ge ((Set.mem_iInter₂.mp h₂.2) s₁ (Finset.mem_range.mpr hlt))
      (Set.mem_ofPred_eq.mp h₁.1)
  · exact hne rfl
  · exact not_lt_of_ge ((Set.mem_iInter₂.mp h₁.2) s₂ (Finset.mem_range.mpr hgt))
      (Set.mem_ofPred_eq.mp h₂.1)

private lemma biUnion_firstPassageSlice_eq (G : ℕ → Ω → ℝ) (t : ℝ) (m : ℕ) :
    (⋃ s ∈ Finset.range (m + 1), firstPassageSlice G t s) = {ω | t < partialSups G m ω} := by
  classical
  ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · rintro ⟨s, hs, hω⟩; rw [partialSups_pi_apply]
    exact hω.1.trans_le (le_partialSups_of_le (fun j ↦ G j ω)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
  · intro hgt
    have hex : ∃ k, t < G k ω := by
      by_contra hno; push Not at hno; rw [partialSups_pi_apply] at hgt
      exact not_lt_of_ge (partialSups_le (fun j ↦ G j ω) m t fun j _ ↦ hno j) hgt
    let s := Nat.find hex
    have hs_le_m : s ≤ m := by
      by_contra hgt_m; push Not at hgt_m; rw [partialSups_pi_apply] at hgt
      exact not_lt_of_ge (partialSups_le (fun j ↦ G j ω) m t fun j hj ↦
        not_lt.mp (Nat.find_min hex (lt_of_le_of_lt hj hgt_m))) hgt
    exact ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le_m), Nat.find_spec hex,
      Set.mem_iInter₂.mpr fun j hj ↦ not_lt.mp (Nat.find_min hex (Finset.mem_range.mp hj))⟩

private lemma condExp_avgAbs_ae_all {ι : Type*} [Fintype ι]
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) (m : ℕ) :
    let c : ℝ := 1 / (Fintype.card ι : ℝ)
    let F : Ω → ℝ := fun ω ↦ c * ∑ i : ι, |f i ω|
    ∀ᵐ ω ∂μ, ∀ k ≤ m,
      0 ≤ μ[F | ℱ k] ω ∧ c * ∑ i : ι, |μ[f i | ℱ k] ω| ≤ μ[F | ℱ k] ω := by
  let c : ℝ := 1 / (Fintype.card ι : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg zero_le_one (Nat.cast_nonneg _)
  let F : Ω → ℝ := fun ω ↦ c * ∑ i : ι, |f i ω|
  have hstep : ∀ k ∈ Finset.range (m + 1), ∀ᵐ ω ∂μ,
      0 ≤ μ[F | ℱ k] ω ∧ c * ∑ i : ι, |μ[f i | ℱ k] ω| ≤ μ[F | ℱ k] ω := by
    intro k _
    have hnn : 0 ≤ᵐ[μ] μ[F | ℱ k] :=
      condExp_nonneg (ae_of_all _ fun _ ↦
        mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have habs : ∀ i : ι, (fun ω ↦ |μ[f i | ℱ k] ω|) ≤ᵐ[μ] μ[fun ω' ↦ |f i ω'| | ℱ k] :=
      fun i ↦ abs_condExp_ae_le_condExp_abs (f i)
    have hsum := (condExp_finsetSum (s := Finset.univ) (fun i _ ↦ (hf i).abs) (ℱ k)).symm
    have hsmul_eq : c • (∑ i : ι, fun ω' ↦ |f i ω'|) = F := by
      ext ω'; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F]
    have hsmul := (condExp_smul (μ := μ) c (∑ i : ι, fun ω' ↦ |f i ω'|) (ℱ k)).symm
    rw [hsmul_eq] at hsmul
    filter_upwards [hnn, ae_all_iff.mpr habs, hsum, hsmul] with ω hnnω habsω hsumω hsmulω
    refine ⟨hnnω, ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsumω hsmulω
    calc c * ∑ i : ι, |μ[f i | ℱ k] ω|
        ≤ c * ∑ i : ι, μ[fun ω' ↦ |f i ω'| | ℱ k] ω :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ habsω i) hc_nn
      _ = μ[F | ℱ k] ω := by rw [hsumω]; exact hsmulω
  filter_upwards [(eventually_all_finset (Finset.range (m + 1))).mpr hstep] with ω hω k hkm
  exact hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))

private lemma ae_posPart_le_sum_firstPassageSlice
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ → Ω → ℝ} {m : ℕ}
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) {t : ℝ} (ht : 0 < t) :
    let H := clampTruncMultiplier m a
    let c : ℝ := 1 / (Fintype.card ι : ℝ)
    let F : Ω → ℝ := fun ω ↦ c * ∑ i : ι, |f i ω|
    let Fstar : Ω → ℝ := partialSups (fun k ↦ μ[F | ℱ k]) m
    let GH := avgTransRpow μ ℱ H p f
    let ZH : ℕ → Ω → ℝ := fun s ω ↦ c * ∑ i : ι,
      (partialSups (fun l ω' ↦
        |condExpMartingaleTransform μ ℱ H (s + l) (f i) ω' -
          condExpMartingaleTransform μ ℱ H s (f i) ω'|) (m - s) ω) ^ p
    ∀ᵐ ω ∂μ, max (partialSups GH m ω - t) 0 ≤
      ∑ s ∈ Finset.range (m + 1),
        (firstPassageSlice GH t s).indicator
          (fun ω' ↦ (2 : ℝ) ^ p * (Fstar ω') ^ p + ZH s ω') ω := by
  let H := clampTruncMultiplier m a
  let c : ℝ := 1 / (Fintype.card ι : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg zero_le_one (Nat.cast_nonneg _)
  let F : Ω → ℝ := fun ω ↦ c * ∑ i : ι, |f i ω|
  let Fseq : ℕ → Ω → ℝ := fun k ↦ μ[F | ℱ k]
  let Fstar : Ω → ℝ := partialSups Fseq m
  let gH : ι → ℕ → Ω → ℝ := fun i k ↦ condExpMartingaleTransform μ ℱ H k (f i)
  let GH := avgTransRpow μ ℱ H p f
  let ZH : ℕ → Ω → ℝ := fun s ω ↦ c * ∑ i : ι,
    (partialSups (fun l ω' ↦ |gH i (s + l) ω' - gH i s ω'|) (m - s) ω) ^ p
  let S : ℕ → Set Ω := firstPassageSlice GH t
  filter_upwards [condExp_avgAbs_ae_all hf m] with ω hFω
  have hFs_nn : 0 ≤ Fstar ω := by
    dsimp only [Fstar]; rw [partialSups_pi_apply]
    exact le_trans (hFω 0 (Nat.zero_le m)).1
      (le_partialSups_of_le (fun k ↦ Fseq k ω) (Nat.zero_le m))
  have hZH_nn : ∀ s, 0 ≤ ZH s ω := fun s ↦
    mul_nonneg hc_nn (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
      (by rw [partialSups_pi_apply]
          exact le_trans (abs_nonneg _)
            (le_partialSups_of_le (fun l ↦ |gH i (s + l) ω - gH i s ω|) (Nat.zero_le _))) p)
  have hrhs_nn : 0 ≤ ∑ s ∈ Finset.range (m + 1),
      (S s).indicator (fun ω' ↦ (2 : ℝ) ^ p * (Fstar ω') ^ p + ZH s ω') ω :=
    Finset.sum_nonneg fun s _ ↦ Set.indicator_apply_nonneg fun _ ↦
      add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg hFs_nn p))
        (hZH_nn s)
  by_cases hmem : ω ∈ ⋃ s ∈ Finset.range (m + 1), S s
  · obtain ⟨s, hs_range, hωs⟩ := Set.mem_iUnion₂.mp hmem
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_range)
    have hsum_single : (∑ j ∈ Finset.range (m + 1),
          (S j).indicator (fun ω' ↦ (2 : ℝ) ^ p * (Fstar ω') ^ p + ZH j ω') ω) =
        (2 : ℝ) ^ p * (Fstar ω) ^ p + ZH s ω := by
      rw [Finset.sum_eq_single s (fun j _ hjs ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_firstPassageSlice GH t hjs.symm) hωs) _)
        (fun h ↦ (h hs_range).elim), Set.indicator_of_mem hωs]
    rw [hsum_single]
    have hGs_le : GH s ω ≤ t + (2 : ℝ) ^ p * (Fstar ω) ^ p := by
      cases s with
      | zero =>
        have h0 : GH 0 ω ≤ (Fseq 0 ω) ^ p := by
          dsimp only [GH, avgTransRpow]; simp_rw [condExpMartingaleTransform_zero]
          exact (mean_rpow_le_rpow_mean (fun _ ↦ abs_nonneg _) hp0 hp1).trans
            (Real.rpow_le_rpow (mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (hFω 0 (Nat.zero_le m)).2 hp0.le)
        have hF0_le : Fseq 0 ω ≤ Fstar ω := by
          dsimp only [Fstar]; rw [partialSups_pi_apply]
          exact le_partialSups_of_le (fun k ↦ Fseq k ω) (Nat.zero_le m)
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ p :=
          (Real.one_rpow p).symm.trans_le (Real.rpow_le_rpow zero_le_one one_le_two hp0.le)
        have hFp_le : (Fseq 0 ω) ^ p ≤ (2 : ℝ) ^ p * (Fstar ω) ^ p :=
          (Real.rpow_le_rpow (hFω 0 (Nat.zero_le m)).1 hF0_le hp0.le).trans
            ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hFs_nn p)))
        linarith [h0, hFp_le, ht]
      | succ r =>
        have hGr_le_t : GH r ω ≤ t :=
          (Set.mem_iInter₂.mp hωs.2) r (Finset.mem_range.mpr (Nat.lt_succ_self r))
        have hjump_i : ∀ i : ι, |gH i (r + 1) ω| ^ p ≤
            |gH i r ω| ^ p + |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω| ^ p := fun i ↦ by
          have h1 := abs_rpow_le_add_abs_sub_rpow (u := gH i (r + 1) ω) (v := gH i r ω) hp0 hp1.le
          have hdiff : |gH i (r + 1) ω - gH i r ω| ≤
              |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω| := by
            dsimp only [gH]; rw [condExpMartingaleTransform_sub_prev, abs_mul]
            exact (mul_le_mul_of_nonneg_right
              (abs_clampTruncMultiplier_le_one m a r ω) (abs_nonneg _)).trans (one_mul _).le
          exact h1.trans (by gcongr)
        have hstep : GH (r + 1) ω ≤ GH r ω +
            c * ∑ i : ι, |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω| ^ p := by
          dsimp only [GH, avgTransRpow, gH]
          calc c * ∑ i : ι, |gH i (r + 1) ω| ^ p
              ≤ c * ∑ i : ι, (|gH i r ω| ^ p +
                  |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω| ^ p) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hjump_i i) hc_nn
            _ = c * ∑ i : ι, |gH i r ω| ^ p +
                  c * ∑ i : ι, |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω| ^ p := by
                rw [Finset.sum_add_distrib, mul_add]
        have hconc := mean_rpow_le_rpow_mean
          (fun i : ι ↦ abs_nonneg (μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω)) hp0 hp1
        have hrm : r ≤ m := Nat.le_of_succ_le hsm
        have hFr1 : Fseq (r + 1) ω ≤ Fstar ω := by
          dsimp only [Fstar]; rw [partialSups_pi_apply]
          exact le_partialSups_of_le (fun k ↦ Fseq k ω) hsm
        have hFr : Fseq r ω ≤ Fstar ω := by
          dsimp only [Fstar]; rw [partialSups_pi_apply]
          exact le_partialSups_of_le (fun k ↦ Fseq k ω) hrm
        have htri : c * ∑ i : ι, |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω| ≤ 2 * Fstar ω :=
          calc c * ∑ i : ι, |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω|
              ≤ c * ∑ i : ι, (|μ[f i | ℱ (r + 1)] ω| + |μ[f i | ℱ r] ω|) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ abs_sub _ _) hc_nn
            _ = c * ∑ i : ι, |μ[f i | ℱ (r + 1)] ω| +
                  c * ∑ i : ι, |μ[f i | ℱ r] ω| := by rw [Finset.sum_add_distrib, mul_add]
            _ ≤ Fseq (r + 1) ω + Fseq r ω := add_le_add (hFω (r + 1) hsm).2 (hFω r hrm).2
            _ ≤ 2 * Fstar ω := by linarith
        have hrpow_tri : (c * ∑ i : ι, |μ[f i | ℱ (r + 1)] ω - μ[f i | ℱ r] ω|) ^ p ≤
            (2 : ℝ) ^ p * (Fstar ω) ^ p :=
          (Real.rpow_le_rpow (mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            htri hp0.le).trans_eq (Real.mul_rpow zero_le_two hFs_nn)
        linarith [hGr_le_t, hstep, hconc, hrpow_tri]
    have hGk_all : ∀ k ≤ m, GH k ω ≤ t + (2 : ℝ) ^ p * (Fstar ω) ^ p + ZH s ω := by
      intro k hkm
      by_cases hks : k < s
      · have hGk_t : GH k ω ≤ t := (Set.mem_iInter₂.mp hωs.2) k (Finset.mem_range.mpr hks)
        have hnn_term : 0 ≤ (2 : ℝ) ^ p * (Fstar ω) ^ p + ZH s ω :=
          add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg hFs_nn p))
            (hZH_nn s)
        linarith
      · push Not at hks
        have hGk_sub : GH k ω ≤ GH s ω + ZH s ω := by
          dsimp only [GH, avgTransRpow, ZH, gH]
          calc c * ∑ i : ι, |gH i k ω| ^ p
              ≤ c * ∑ i : ι, (|gH i s ω| ^ p + |gH i k ω - gH i s ω| ^ p) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun i _ ↦ abs_rpow_le_add_abs_sub_rpow hp0 hp1.le) hc_nn
            _ ≤ c * ∑ i : ι, (|gH i s ω| ^ p +
                  (partialSups (fun l ω' ↦ |gH i (s + l) ω' - gH i s ω'|) (m - s) ω) ^ p) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hc_nn
                have hle_sup : |gH i k ω - gH i s ω| ≤
                    partialSups (fun l ω' ↦ |gH i (s + l) ω' - gH i s ω'|) (m - s) ω := by
                  rw [partialSups_pi_apply, show k = s + (k - s) by omega]
                  exact le_partialSups_of_le (fun l ↦ |gH i (s + l) ω - gH i s ω|) (by omega)
                gcongr
            _ = c * ∑ i : ι, |gH i s ω| ^ p +
                  c * ∑ i : ι,
                    (partialSups (fun l ω' ↦ |gH i (s + l) ω' - gH i s ω'|) (m - s) ω) ^ p := by
                rw [Finset.sum_add_distrib, mul_add]
        linarith
    have hGHstar_le : partialSups GH m ω ≤ t + (2 : ℝ) ^ p * (Fstar ω) ^ p + ZH s ω := by
      rw [partialSups_pi_apply]; exact partialSups_le (fun k ↦ GH k ω) m _ hGk_all
    exact max_le (by linarith)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg hFs_nn p))
        (hZH_nn s))
  · rw [biUnion_firstPassageSlice_eq GH t m, Set.mem_ofPred_eq, not_lt] at hmem
    rw [max_eq_right (by linarith : partialSups GH m ω - t ≤ 0)]
    exact hrhs_nn

variable [IsFiniteMeasure μ]

/-- Under finite measure `μ`, the running maximum `partialSups (avgTransRpow μ ℱ H p f) m` is
integrable for `0 < p < 1` and predictable multipliers `H` bounded almost everywhere by `1`. -/
lemma integrable_partialSups_avgTransRpow {ι : Type*} [Fintype ι]
    {H : ℕ → Ω → ℝ} (hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ι → Ω → ℝ) (m : ℕ) :
    Integrable (partialSups (avgTransRpow μ ℱ H p f) m) μ := by
  have hGH_int : ∀ k, Integrable (avgTransRpow μ ℱ H p f k) μ := fun k ↦ by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
    have hg_int := integrable_condExpMartingaleTransform
      (fun j _ ↦ hH_meas j) (fun j _ ↦ hH_bdd j) (f i) (m := k)
    have hg_meas := ((Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable
      (stronglyMeasurable_condExpMartingaleTransform μ ℱ
        (fun j _ ↦ hH_meas j) (f i)).norm).mono (ℱ.le k)
    refine ((integrable_const 1).add hg_int.abs).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact rpow_le_one_add_of_zero_lt_lt_one (abs_nonneg _) hp0 hp1
  have hmeas := ((stronglyAdapted_partialSups_of_adapted
    (stronglyAdapted_avgTransRpow μ hH_meas hp0 f)) m).mono (ℱ.le m)
  refine (integrable_finsetSum (Finset.range (m + 1)) fun k _ ↦ hGH_int k).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (partialSups_avgTransRpow_nonneg μ ℱ H p f m ω),
    partialSups_pi_apply]
  exact partialSups_le (fun k ↦ avgTransRpow μ ℱ H p f k ω) m _ fun k hk ↦
    Finset.single_le_sum (s := Finset.range (m + 1)) (f := fun j ↦ avgTransRpow μ ℱ H p f j ω)
      (fun j _ ↦ avgTransRpow_nonneg μ ℱ H p f j ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

private lemma integrable_partialSups_condExp_rpow {F : Ω → ℝ} (hF_nn : ∀ ω, 0 ≤ F ω)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Integrable (fun ω ↦ (partialSups (fun k ↦ μ[F | ℱ k]) m ω) ^ p) μ := by
  let Fseq : ℕ → Ω → ℝ := fun k ↦ μ[F | ℱ k]
  let Fstar : Ω → ℝ := partialSups Fseq m
  have hFstar_meas : StronglyMeasurable Fstar :=
    ((stronglyAdapted_partialSups_of_adapted (fun _ ↦ stronglyMeasurable_condExp)) m).mono (ℱ.le m)
  have hFstar_nn : ∀ᵐ ω ∂μ, 0 ≤ Fstar ω := by
    filter_upwards [condExp_nonneg (ae_of_all _ hF_nn) (m := ℱ 0)] with ω hω
    dsimp only [Fstar]; rw [partialSups_pi_apply]
    exact le_trans hω (le_partialSups_of_le (fun k ↦ Fseq k ω) (Nat.zero_le m))
  have hFstar_int : Integrable Fstar μ := by
    refine (integrable_finsetSum (Finset.range (m + 1)) fun k _ ↦
        (integrable_condExp : Integrable (Fseq k) μ).abs).mono'
      hFstar_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hub : Fstar ω ≤ ∑ j ∈ Finset.range (m + 1), |Fseq j ω| := by
      dsimp only [Fstar]; rw [partialSups_pi_apply]
      refine partialSups_le (fun k ↦ Fseq k ω) m _ fun k hk ↦ (le_abs_self _).trans ?_
      exact Finset.single_le_sum (s := Finset.range (m + 1)) (f := fun j ↦ |Fseq j ω|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hlb : -(∑ j ∈ Finset.range (m + 1), |Fseq j ω|) ≤ Fstar ω := by
      have h0 : -(∑ j ∈ Finset.range (m + 1), |Fseq j ω|) ≤ Fseq 0 ω := by
        have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
        linarith [neg_le_abs (Fseq 0 ω),
          Finset.single_le_sum (s := Finset.range (m + 1)) (f := fun j ↦ |Fseq j ω|)
            (fun _ _ ↦ abs_nonneg _) hmem]
      dsimp only [Fstar]; rw [partialSups_pi_apply]
      exact h0.trans (le_partialSups_of_le (fun k ↦ Fseq k ω) (Nat.zero_le m))
    exact abs_le.mpr ⟨hlb, hub⟩
  have hmax_meas : StronglyMeasurable (fun ω ↦ (max (Fstar ω) 0) ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable
      ((continuous_fst.max continuous_snd).comp_stronglyMeasurable
        (hFstar_meas.prodMk stronglyMeasurable_const))
  have hmax_int : Integrable (fun ω ↦ (max (Fstar ω) 0) ^ p) μ := by
    refine ((integrable_const 1).add hFstar_int.abs).mono' hmax_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ max (Fstar ω) 0 := le_max_right _ _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
    linarith [rpow_le_one_add_of_zero_lt_lt_one hnn hp0 hp1,
      max_le (le_abs_self (Fstar ω)) (abs_nonneg (Fstar ω))]
  exact hmax_int.congr (hFstar_nn.mono fun _ hω ↦ by dsimp only; rw [max_eq_left hω])

/-- **Post-time-$s$ conditional estimate** for the vector-valued fractional running maximum:
for $0 < p < 1$, $s \le m$, predictable multipliers $a_{k+1}$ bounded by $1$ almost everywhere
for $k < m$, and integrable functions $(f_i)_{i \in \iota}$ on a nonempty finite index type,
$\mathbb{E}_\mu[Z_s \mid \mathcal{F}_s] \le 2^p K_p F_s^p$ almost everywhere. -/
theorem condExp_mean_partialSups_sub_condExpMartingaleTransform_rpow_le
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ℕ → Ω → ℝ} {s m : ℕ} (hsm : s ≤ m)
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    μ[fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
        (partialSups (fun l ω ↦
          |condExpMartingaleTransform μ ℱ a (s + l) (f i) ω -
            condExpMartingaleTransform μ ℱ a s (f i) ω|) (m - s) ω) ^ p | ℱ s] ≤ᵐ[μ]
      fun ω ↦ 2 ^ p * burkholderWeakMomentConst p *
        (μ[fun ω' ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω'| | ℱ s] ω) ^ p := by
  let H := clampTruncMultiplier m a
  have hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) :=
    stronglyMeasurable_clampTruncMultiplier ha_meas
  have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1 :=
    fun k ↦ ae_of_all _ (abs_clampTruncMultiplier_le_one m a k)
  let c : ℝ := 1 / (Fintype.card ι : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg zero_le_one (Nat.cast_nonneg _)
  let W : ι → Ω → ℝ := fun i ω ↦
    (partialSups (fun l ω' ↦
      |martingaleTransform H (fun n ↦ μ[f i | ℱ n]) (s + l) ω' -
        martingaleTransform H (fun n ↦ μ[f i | ℱ n]) s ω'|) (m - s) ω) ^ p
  have hZ_eq : (fun ω ↦ c * ∑ i : ι,
        (partialSups (fun l ω' ↦
          |condExpMartingaleTransform μ ℱ a (s + l) (f i) ω' -
            condExpMartingaleTransform μ ℱ a s (f i) ω'|) (m - s) ω) ^ p) =ᵐ[μ]
      c • ∑ i : ι, W i := by
    filter_upwards [condExpMartingaleTransform_clampTruncMultiplier_ae_eq_all ℱ ha_bdd f]
      with ω hω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [partialSups_pi_apply, partialSups_pi_apply]
    refine partialSups_congr_upto (m - s) fun l hl ↦ ?_
    rw [← hω i (s + l) (by omega), ← hω i s hsm,
      condExpMartingaleTransform_sub_eq_martingaleTransform_sub]
  have hW_int : ∀ i : ι, Integrable (W i) μ := fun i ↦
    (martingale_condExp (f i) ℱ μ).integrable_partialSups_sub_martingaleTransform_rpow
      hH_meas hH_bdd hp0 hp1 s m
  have hBp_nn : 0 ≤ 2 ^ p * burkholderWeakMomentConst p :=
    mul_nonneg (Real.rpow_nonneg zero_le_two p) (burkholderWeakMomentConst_pos hp1).le
  have hW_bound : ∀ i : ι, μ[W i | ℱ s] ≤ᵐ[μ]
      fun ω ↦ 2 ^ p * burkholderWeakMomentConst p * (μ[fun ω' ↦ |f i ω'| | ℱ s] ω) ^ p :=
    fun i ↦ by
      have hX := (martingale_condExp (f i) ℱ μ)
        |>.condExp_partialSups_sub_martingaleTransform_rpow_le_two_mul hH_meas hH_bdd hp0 hp1 hsm
      have habs : (fun ω' ↦ |μ[f i | ℱ m] ω'|) ≤ᵐ[μ] μ[fun ω'' ↦ |f i ω''| | ℱ m] :=
        abs_condExp_ae_le_condExp_abs (f i)
      have hmono : μ[fun ω' ↦ |μ[f i | ℱ m] ω'| | ℱ s] ≤ᵐ[μ]
          μ[μ[fun ω'' ↦ |f i ω''| | ℱ m] | ℱ s] :=
        condExp_mono integrable_condExp.abs integrable_condExp habs
      have htower : μ[μ[fun ω'' ↦ |f i ω''| | ℱ m] | ℱ s] =ᵐ[μ] μ[fun ω'' ↦ |f i ω''| | ℱ s] :=
        condExp_condExp_of_le (ℱ.mono hsm) (ℱ.le m)
      have hnn1 : 0 ≤ᵐ[μ] μ[fun ω' ↦ |μ[f i | ℱ m] ω'| | ℱ s] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      filter_upwards [hX, hmono, htower, hnn1] with ω hXω hmonoω htowerω hnnω
      exact hXω.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hnnω (hmonoω.trans_eq htowerω) hp0.le) hBp_nn)
  have hce_Z : μ[fun ω ↦ c * ∑ i : ι,
        (partialSups (fun l ω' ↦
          |condExpMartingaleTransform μ ℱ a (s + l) (f i) ω' -
            condExpMartingaleTransform μ ℱ a s (f i) ω'|) (m - s) ω) ^ p | ℱ s] =ᵐ[μ]
      fun ω ↦ c * ∑ i : ι, μ[W i | ℱ s] ω := by
    refine (condExp_congr_ae hZ_eq).trans ((condExp_smul c (∑ i : ι, W i) (ℱ s)).trans ?_)
    filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hW_int i) (ℱ s)] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hω ⊢; rw [hω]
  have hce_F : (fun ω ↦ c * ∑ i : ι, μ[fun ω' ↦ |f i ω'| | ℱ s] ω) =ᵐ[μ]
      μ[fun ω' ↦ c * ∑ i : ι, |f i ω'| | ℱ s] := by
    have hsum := (condExp_finsetSum (s := Finset.univ) (fun i _ ↦ (hf i).abs) (ℱ s)).symm
    have hsmul_eq : c • (∑ i : ι, fun ω' ↦ |f i ω'|) = fun ω' ↦ c * ∑ i : ι, |f i ω'| := by
      ext ω'; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hsmul := (condExp_smul (μ := μ) c (∑ i : ι, fun ω' ↦ |f i ω'|) (ℱ s)).symm
    rw [hsmul_eq] at hsmul
    filter_upwards [hsum, hsmul] with ω hsumω hsmulω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsumω hsmulω ⊢
    rw [hsumω]; exact hsmulω
  have hnn_fi : ∀ i : ι, 0 ≤ᵐ[μ] μ[fun ω' ↦ |f i ω'| | ℱ s] :=
    fun _ ↦ condExp_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
  filter_upwards [hce_Z, hce_F, ae_all_iff.mpr hW_bound, ae_all_iff.mpr hnn_fi]
    with ω hceZω hceFω hWbω hnnω
  rw [hceZω, ← hceFω]
  calc c * ∑ i : ι, μ[W i | ℱ s] ω
      ≤ c * ∑ i : ι, (2 ^ p * burkholderWeakMomentConst p *
          (μ[fun ω' ↦ |f i ω'| | ℱ s] ω) ^ p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hWbω i) hc_nn
    _ = 2 ^ p * burkholderWeakMomentConst p *
          (c * ∑ i : ι, (μ[fun ω' ↦ |f i ω'| | ℱ s] ω) ^ p) := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 ^ p * burkholderWeakMomentConst p *
          (c * ∑ i : ι, μ[fun ω' ↦ |f i ω'| | ℱ s] ω) ^ p :=
        mul_le_mul_of_nonneg_left (mean_rpow_le_rpow_mean hnnω hp0 hp1) hBp_nn

/-- **Stopping-time threshold excess inequality** for the running maximum $G^*$ of the
averaged fractional transforms: for every threshold $t > 0$, $0 < p < 1$, predictable multipliers
$a_{k+1}$ bounded by $1$ almost everywhere for $k < m$, and integrable inputs $(f_i)_{i \in \iota}$,
$\int_\Omega \max(G^*(\omega) - t, 0) \, d\mu \le
2^p (1 + K_p) \int_{\{G^* > t\}} (F^*(\omega))^p \, d\mu$. -/
theorem integral_posPart_partialSups_condExpMartingaleTransform_le
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, max (partialSups (fun k ω ↦
          (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
            |condExpMartingaleTransform μ ℱ a k (f i) ω| ^ p) m ω - t) 0 ∂μ ≤
      ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)) *
        ∫ ω in {ω | t < partialSups (fun k ω ↦
            (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
              |condExpMartingaleTransform μ ℱ a k (f i) ω| ^ p) m ω},
          (partialSups
            (fun k ↦ μ[fun ω' ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω'| | ℱ k])
            m ω) ^ p ∂μ := by
  let H := clampTruncMultiplier m a
  have hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) :=
    stronglyMeasurable_clampTruncMultiplier ha_meas
  have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1 :=
    fun k ↦ ae_of_all _ (abs_clampTruncMultiplier_le_one m a k)
  let c : ℝ := 1 / (Fintype.card ι : ℝ)
  let F : Ω → ℝ := fun ω ↦ c * ∑ i : ι, |f i ω|
  have hF_nn : ∀ ω, 0 ≤ F ω := fun _ ↦
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let Fstar : Ω → ℝ := partialSups (fun k ↦ μ[F | ℱ k]) m
  let GH := avgTransRpow μ ℱ H p f
  let Gastar : Ω → ℝ := partialSups (avgTransRpow μ ℱ a p f) m
  let ZH : ℕ → Ω → ℝ := fun s ω ↦ c * ∑ i : ι,
    (partialSups (fun l ω' ↦
      |condExpMartingaleTransform μ ℱ H (s + l) (f i) ω' -
        condExpMartingaleTransform μ ℱ H s (f i) ω'|) (m - s) ω) ^ p
  have hGa_ae : partialSups GH m =ᵐ[μ] Gastar := by
    filter_upwards [condExpMartingaleTransform_clampTruncMultiplier_ae_eq_all ℱ ha_bdd f]
      with ω hω
    change partialSups (avgTransRpow μ ℱ H p f) m ω = partialSups (avgTransRpow μ ℱ a p f) m ω
    rw [partialSups_pi_apply, partialSups_pi_apply]
    refine partialSups_congr_upto m fun k hkm ↦ ?_
    simp only [avgTransRpow, H]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i k hkm]
  have hGHstar_int := integrable_partialSups_avgTransRpow hH_meas hH_bdd hp0 hp1 f m
  have hFstar_rpow_int := integrable_partialSups_condExp_rpow (μ := μ) (ℱ := ℱ) hF_nn hp0 hp1 m
  have hZH_int : ∀ s ≤ m, Integrable (ZH s) μ := fun s _ ↦ by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) c
    simpa only [condExpMartingaleTransform_sub_eq_martingaleTransform_sub] using
      (martingale_condExp (f i) ℱ μ).integrable_partialSups_sub_martingaleTransform_rpow
        hH_meas hH_bdd hp0 hp1 s m
  let S : ℕ → Set Ω := firstPassageSlice GH t
  have hS_Fs : ∀ s, MeasurableSet[ℱ s] (S s) :=
    measurableSet_firstPassageSlice (stronglyAdapted_avgTransRpow μ hH_meas hp0 f) t
  have hS_meas : ∀ s, MeasurableSet (S s) := fun s ↦ ℱ.le s _ (hS_Fs s)
  have hpos_int : Integrable (fun ω ↦ max (partialSups GH m ω - t) 0) μ :=
    (hGHstar_int.sub (integrable_const t)).pos_part
  have hslice_int : ∀ s ∈ Finset.range (m + 1),
      Integrable ((S s).indicator (fun ω' ↦ (2 : ℝ) ^ p * (Fstar ω') ^ p + ZH s ω')) μ :=
    fun s hs ↦ ((hFstar_rpow_int.const_mul _).add
      (hZH_int s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))).indicator (hS_meas s)
  have hint_step := integral_mono_ae hpos_int (integrable_finsetSum _ hslice_int)
    (ae_posPart_le_sum_firstPassageSlice hp0 hp1 hf ht)
  rw [integral_finsetSum _ hslice_int] at hint_step
  have hBp_nn : 0 ≤ (2 : ℝ) ^ p * burkholderWeakMomentConst p :=
    mul_nonneg (Real.rpow_nonneg zero_le_two p) (burkholderWeakMomentConst_pos hp1).le
  have hslice_bound : ∀ s ∈ Finset.range (m + 1),
      ∫ ω, (S s).indicator (fun ω' ↦ (2 : ℝ) ^ p * (Fstar ω') ^ p + ZH s ω') ω ∂μ ≤
        ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)) * ∫ ω in S s, (Fstar ω) ^ p ∂μ := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [integral_indicator (hS_meas s),
      integral_add (hFstar_rpow_int.const_mul _).integrableOn (hZH_int s hsm).integrableOn,
      integral_const_mul, ← setIntegral_condExp (ℱ.le s) (hZH_int s hsm) (hS_Fs s)]
    have hcond := condExp_mean_partialSups_sub_condExpMartingaleTransform_rpow_le
      hp0 hp1 hsm (fun k _ ↦ hH_meas k) (fun k _ ↦ hH_bdd k) hf
    have hFs_le_Fstar : ∀ᵐ ω ∂μ, μ[ZH s | ℱ s] ω ≤
        (2 : ℝ) ^ p * burkholderWeakMomentConst p * (Fstar ω) ^ p := by
      filter_upwards [hcond, condExp_avgAbs_ae_all (ℱ := ℱ) hf m] with ω hcondω hFω
      have hFs_le : μ[F | ℱ s] ω ≤ Fstar ω := by
        dsimp only [Fstar]; rw [partialSups_pi_apply]
        exact le_partialSups_of_le (fun k ↦ μ[F | ℱ k] ω) hsm
      exact hcondω.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hFω s hsm).1 hFs_le hp0.le) hBp_nn)
    have hZ_set : ∫ ω in S s, μ[ZH s | ℱ s] ω ∂μ ≤
        (2 : ℝ) ^ p * burkholderWeakMomentConst p * ∫ ω in S s, (Fstar ω) ^ p ∂μ :=
      (setIntegral_mono_ae integrable_condExp.integrableOn
        (hFstar_rpow_int.const_mul _).integrableOn hFs_le_Fstar).trans_eq (integral_const_mul _ _)
    linarith
  have hsum_bound : ∑ s ∈ Finset.range (m + 1),
        ∫ ω, (S s).indicator (fun ω' ↦ (2 : ℝ) ^ p * (Fstar ω') ^ p + ZH s ω') ω ∂μ ≤
      ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)) *
        ∫ ω in {ω | t < partialSups GH m ω}, (Fstar ω) ^ p ∂μ :=
    (Finset.sum_le_sum hslice_bound).trans_eq <| by
      rw [← Finset.mul_sum, ← integral_biUnion_finset (Finset.range (m + 1)) (fun s _ ↦ hS_meas s)
        (fun _ _ _ _ hne ↦ disjoint_firstPassageSlice GH t hne)
        (fun _ _ ↦ hFstar_rpow_int.integrableOn), biUnion_firstPassageSlice_eq GH t m]
  have hlhs_eq : ∫ ω, max (Gastar ω - t) 0 ∂μ = ∫ ω, max (partialSups GH m ω - t) 0 ∂μ :=
    integral_congr_ae (hGa_ae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
  have hrhs_eq : ∫ ω in {ω | t < partialSups GH m ω}, (Fstar ω) ^ p ∂μ =
      ∫ ω in {ω | t < Gastar ω}, (Fstar ω) ^ p ∂μ :=
    setIntegral_congr_set (hGa_ae.mono fun _ hω ↦ by simp only [Set.mem_ofPred_eq, hω])
  change ∫ ω, max (Gastar ω - t) 0 ∂μ ≤
    ((2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)) * ∫ ω in {ω | t < Gastar ω}, (Fstar ω) ^ p ∂μ
  rw [hlhs_eq, ← hrhs_eq]
  exact hint_step.trans hsum_bound

end ConditionalAndExcess

end Papers.arxiv_2609_31542
