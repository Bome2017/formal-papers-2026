module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subcritical Iteration Blow-Up Lemma (Lemma 3.1)

Iteration blow-up upper bound for the subcritical nonlinear double integral inequality arising in
the functional method for 1D semilinear wave equations with spatial-derivative nonlinearity.

## Main declarations

- `lem1Const`: subcritical blow-up constant $D(D_2, p, a)$.
- `lem1_subcritical_blowup`, `lem1_subcritical_blowup_of_gt`: subcritical iteration blow-up upper
  bounds on the existence interval $[E, T)$.

## Source correspondence

- `arXiv:2605.07310`, Section 3, Lemma 3.1 (`\label{lem1}`, `LRST_arXiv.tex:429-533`):
  `lem1Const`, `lem1_subcritical_blowup`, `lem1_subcritical_blowup_of_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_07310

open Filter MeasureTheory Set intervalIntegral
open scoped Interval

/-! ### Private recurrence helpers -/

private lemma log_seq_lower {u : ℕ → ℝ} {p α β : ℝ} (hp : 1 < p)
    (hrec : ∀ n, u (n + 1) ≥ p * u n - (n + 1 : ℝ) * α + β) (n : ℕ) :
    u n ≥ p ^ n * (u 0 - (p * α / (p - 1) ^ 2 - β / (p - 1))) +
      n * (α / (p - 1)) + (p * α / (p - 1) ^ 2 - β / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  set c₁ := α / (p - 1)
  set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hshift : ∀ k, u k - (k * c₁ + c₀) ≥ p ^ k * (u 0 - c₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hrec k
      have hp0 : 0 ≤ p := by linarith
      have hmul : p * (u k - (k * c₁ + c₀)) ≥ p * (p ^ k * (u 0 - c₀)) :=
        mul_le_mul_of_nonneg_left ih hp0
      have hid : ((k + 1 : ℕ) : ℝ) * c₁ + c₀ =
          p * (k * c₁ + c₀) - (k + 1 : ℝ) * α + β := by
        simp only [Nat.cast_add, Nat.cast_one, c₁, c₀]
        field_simp [hp1]
        ring
      rw [pow_succ']
      linarith
  linarith [hshift n]

private lemma blowup_contradiction_of_log_bound {p γ c₁ c₀ Hval : ℝ} (hp : 1 < p)
    (hγ : 0 < γ) (hc₁ : 0 ≤ c₁)
    (hbd : ∀ n : ℕ, 1 ≤ n → Real.exp (p ^ n * γ + n * c₁ + c₀) ≤ Hval) : False := by
  have htend : Tendsto (fun n : ℕ ↦ p ^ n * γ + c₀) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const hγ).atTop_add tendsto_const_nhds
  obtain ⟨N, hN⟩ := (Real.tendsto_exp_atTop.comp htend).eventually_gt_atTop Hval
    |>.exists_forall_of_atTop
  have hle := hbd (max N 1) (le_max_right N 1)
  have hlt := hN (max N 1) (le_max_left N 1)
  have hpow_ge : p ^ (max N 1) * γ + c₀ ≤ p ^ (max N 1) * γ + (max N 1 : ℕ) * c₁ + c₀ := by
    have hnn : 0 ≤ ((max N 1 : ℕ) : ℝ) * c₁ := mul_nonneg (Nat.cast_nonneg _) hc₁
    linarith
  exact (hlt.trans_le ((Real.exp_le_exp.mpr hpow_ge).trans hle)).false

/-! ### Subcritical iteration blow-up -/

/-- Subcritical blow-up constant
$$D(D_2, p, a) = \frac{p^{\frac{2p}{(p-1)^2}} 2^{\frac{2p+1-a}{p-1}} (2p+1-a)^{\frac{2}{p-1}}}
{(D_2 (p-1)^2)^{\frac{1}{p-1}}}$$
for the subcritical double integral inequality. -/
noncomputable def lem1Const (D₂ p a : ℝ) : ℝ :=
  p ^ (2 * p / (p - 1) ^ 2) * 2 ^ ((2 * p + 1 - a) / (p - 1)) *
    (2 * p + 1 - a) ^ (2 / (p - 1)) / (D₂ * (p - 1) ^ 2) ^ (1 / (p - 1))

lemma lem1Const_def (D₂ p a : ℝ) :
    lem1Const D₂ p a =
      p ^ (2 * p / (p - 1) ^ 2) * 2 ^ ((2 * p + 1 - a) / (p - 1)) *
        (2 * p + 1 - a) ^ (2 / (p - 1)) / (D₂ * (p - 1) ^ 2) ^ (1 / (p - 1)) := by
  rfl

lemma lem1Const_pos {D₂ p a : ℝ} (ha : a < 1) (hp : 1 < p) (hD₂ : 0 < D₂) :
    0 < lem1Const D₂ p a := by
  rw [lem1Const_def]
  have h1 : 0 < p := by linarith
  have h2 : 0 < 2 * p + 1 - a := by linarith
  have h3 : 0 < D₂ * (p - 1) ^ 2 := mul_pos hD₂ (sq_pos_of_pos (by linarith))
  positivity

private noncomputable def lem1A (p a : ℝ) (n : ℕ) : ℝ :=
  (2 * p + 1 - a) / (p - 1) * p ^ n - (2 * p + 1 - a) / (p * (p - 1))

private noncomputable def lem1B (p : ℝ) (n : ℕ) : ℝ :=
  2 * p / (p - 1) * p ^ n - 2 * p / (p - 1)

private lemma lem1A_zero {p a : ℝ} (hp : 1 < p) :
    lem1A p a 0 = 2 + (1 - a) / p := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  simp only [lem1A, pow_zero, mul_one]
  field_simp [hp0, hp1]
  ring

private lemma lem1A_succ {p a : ℝ} (hp : 1 < p) (n : ℕ) :
    lem1A p a (n + 1) = p * lem1A p a n + 2 + (1 - a) / p := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  simp only [lem1A, pow_succ']
  field_simp [hp0, hp1]
  ring

private lemma lem1A_pos {p a : ℝ} (ha : a < 1) (hp : 1 < p) (n : ℕ) :
    0 < lem1A p a n := by
  induction n with
  | zero => rw [lem1A_zero hp]; positivity
  | succ n ih =>
    rw [lem1A_succ hp]
    have h1 : 0 < 2 + (1 - a) / p := by positivity
    nlinarith

private lemma lem1A_le {p a : ℝ} (ha : a < 1) (hp : 1 < p) (n : ℕ) :
    lem1A p a (n + 1) ≤ (2 * p + 1 - a) / (p - 1) * p ^ (n + 1) := by
  have hpos : 0 ≤ (2 * p + 1 - a) / (p * (p - 1)) := by
    have : 0 < p - 1 := by linarith
    have : 0 < 2 * p + 1 - a := by linarith
    positivity
  unfold lem1A
  linarith

private lemma lem1B_zero (p : ℝ) : lem1B p 0 = 0 := by
  simp [lem1B]

private lemma lem1B_succ {p : ℝ} (hp : 1 < p) (n : ℕ) :
    lem1B p (n + 1) = p * lem1B p n + 2 * p := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  simp only [lem1B, pow_succ']
  field_simp [hp1]
  ring

private lemma lem1B_nonneg {p : ℝ} (hp : 1 < p) (n : ℕ) : 0 ≤ lem1B p n := by
  induction n with
  | zero => rw [lem1B_zero]
  | succ n ih => rw [lem1B_succ hp]; nlinarith

private lemma lem1_step {a p D₂ E T C : ℝ} (ha : a < 1) (hp : 1 < p) (hD₂ : 0 < D₂)
    (hE : 0 < E) (H : ℝ → ℝ) (hH_cont : ContinuousOn H (Ico E T))
    (hH2 : ∀ t ∈ Ico E T,
      D₂ * ∫ s in E..t, ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p ≤ H t)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 < C)
    (hH_ind : ∀ t ∈ Ico E T, C * (t - E) ^ α * t ^ (-β - 1 / p) ≤ H t) :
    ∀ t ∈ Ico E T,
      (D₂ * C ^ p / (p * α + 2 + (1 - a) / p) ^ 2) *
        (t - E) ^ (p * α + 2 + (1 - a) / p) * t ^ (-(p * β + 2 * p) - 1 / p) ≤ H t := by
  intro t ht
  have htE : E ≤ t := ht.1
  have ht_pos : 0 < t := lt_of_lt_of_le hE htE
  have hp_pos : 0 < p := by linarith
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha
  set γ := p * α + (1 - a) / p
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hγ2_pos : 0 < γ + 2 := by linarith
  have hinner_int : ∀ s ∈ Icc E t,
      IntervalIntegrable (fun r ↦ r ^ (1 - 2 * p - a / p) * |H r| ^ p) volume E s := by
    intro s hs
    have hcont : ContinuousOn (fun r ↦ r ^ (1 - 2 * p - a / p) * |H r| ^ p) (Icc E s) := by
      refine (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl ?_).mul ?_
      · exact (lt_of_lt_of_le hE hr.1).ne'
      · exact (hH_cont.mono (Icc_subset_Ico_right (hs.2.trans_lt ht.2))).abs.rpow_const
          fun r _ ↦ Or.inr hp_pos.le
    rw [← uIcc_of_le hs.1] at hcont
    exact hcont.intervalIntegrable
  have hinner_bd : ∀ s ∈ Icc E t,
      C ^ p * t ^ (-2 * p - p * β - 1 / p) * ((s - E) ^ (γ + 1) / (γ + 1)) ≤
        ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p := by
    intro s hs
    have hsub_int : IntervalIntegrable
        (fun r ↦ C ^ p * t ^ (-2 * p - p * β - 1 / p) * (r - E) ^ γ) volume E s := by
      have hcont : ContinuousOn
          (fun r ↦ C ^ p * t ^ (-2 * p - p * β - 1 / p) * (r - E) ^ γ) (Icc E s) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr hγ_nonneg)
      rw [← uIcc_of_le hs.1] at hcont
      exact hcont.intervalIntegrable
    have hpt : ∀ r ∈ Icc E s,
        C ^ p * t ^ (-2 * p - p * β - 1 / p) * (r - E) ^ γ ≤
          r ^ (1 - 2 * p - a / p) * |H r| ^ p := by
      intro r hr
      have hrE_pos : 0 < r := lt_of_lt_of_le hE hr.1
      have hrt : r ≤ t := hr.2.trans hs.2
      have hr_ind : C * (r - E) ^ α * r ^ (-β - 1 / p) ≤ H r :=
        hH_ind r ⟨hr.1, hrt.trans_lt ht.2⟩
      have hH_nonneg : 0 ≤ C * (r - E) ^ α * r ^ (-β - 1 / p) :=
        mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _))
          (Real.rpow_nonneg hrE_pos.le _)
      have hHp : (C * (r - E) ^ α * r ^ (-β - 1 / p)) ^ p ≤ |H r| ^ p :=
        Real.rpow_le_rpow hH_nonneg (hr_ind.trans (le_abs_self _)) hp_pos.le
      have hHp_eq : (C * (r - E) ^ α * r ^ (-β - 1 / p)) ^ p =
          C ^ p * (r - E) ^ (p * α) * r ^ (-p * β - 1) := by
        rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _))
          (Real.rpow_nonneg hrE_pos.le _), Real.mul_rpow hC.le
          (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _),
          ← Real.rpow_mul (sub_nonneg.mpr hr.1), ← Real.rpow_mul hrE_pos.le]
        have he1 : α * p = p * α := by ring
        have he2 : (-β - 1 / p) * p = -p * β - 1 := by field_simp [hp_pos.ne']
        rw [he1, he2]
      have hr_pow_le : t ^ (-2 * p - p * β - 1 / p) ≤ r ^ (-2 * p - p * β - 1 / p) := by
        refine Real.rpow_le_rpow_of_nonpos hrE_pos hrt ?_
        have h1 : 0 ≤ p * β := mul_nonneg hp_pos.le hβ
        have h2 : 0 < 1 / p := by positivity
        linarith
      have hre_le : (r - E) ^ ((1 - a) / p) ≤ r ^ ((1 - a) / p) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hr.1) (by linarith) (by positivity)
      have hr_split : r ^ (1 - 2 * p - a / p) * r ^ (-p * β - 1) =
          r ^ (-2 * p - p * β - 1 / p) * r ^ ((1 - a) / p) := by
        rw [← Real.rpow_add hrE_pos, ← Real.rpow_add hrE_pos]
        congr 1; ring
      have hsub_split : (r - E) ^ γ = (r - E) ^ (p * α) * (r - E) ^ ((1 - a) / p) :=
        Real.rpow_add' (sub_nonneg.mpr hr.1) (by positivity)
      have hre_pow_nonneg : 0 ≤ (r - E) ^ γ := Real.rpow_nonneg (sub_nonneg.mpr hr.1) _
      have hCp_alpha_nonneg : 0 ≤ C ^ p * (r - E) ^ (p * α) :=
        mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)
      calc C ^ p * t ^ (-2 * p - p * β - 1 / p) * (r - E) ^ γ
          ≤ C ^ p * r ^ (-2 * p - p * β - 1 / p) * (r - E) ^ γ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_pow_le (Real.rpow_nonneg hC.le _)) hre_pow_nonneg
        _ = C ^ p * (r - E) ^ (p * α) *
              (r ^ (-2 * p - p * β - 1 / p) * (r - E) ^ ((1 - a) / p)) := by
            rw [hsub_split]; ring
        _ ≤ C ^ p * (r - E) ^ (p * α) *
              (r ^ (-2 * p - p * β - 1 / p) * r ^ ((1 - a) / p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hre_le (Real.rpow_nonneg hrE_pos.le _)) hCp_alpha_nonneg
        _ = r ^ (1 - 2 * p - a / p) * (C ^ p * (r - E) ^ (p * α) * r ^ (-p * β - 1)) := by
            rw [← hr_split]; ring
        _ ≤ r ^ (1 - 2 * p - a / p) * |H r| ^ p :=
            mul_le_mul_of_nonneg_left (hHp_eq ▸ hHp) (Real.rpow_nonneg hrE_pos.le _)
    have hcalc : ∫ r in E..s, (r - E) ^ γ = (s - E) ^ (γ + 1) / (γ + 1) := by
      have h1 : (∫ r in E..s, (r - E) ^ γ) = ∫ u in (0 : ℝ)..(s - E), u ^ γ := by
        simpa [sub_self] using (intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ γ) E
          (a := E) (b := s))
      rw [h1, integral_rpow (Or.inl (by linarith)), Real.zero_rpow hγ1_pos.ne', sub_zero]
    calc C ^ p * t ^ (-2 * p - p * β - 1 / p) * ((s - E) ^ (γ + 1) / (γ + 1))
        = ∫ r in E..s, C ^ p * t ^ (-2 * p - p * β - 1 / p) * (r - E) ^ γ := by
          rw [intervalIntegral.integral_const_mul, hcalc]
      _ ≤ ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p :=
          integral_mono_on hs.1 hsub_int (hinner_int s hs) hpt
  have houter_int1 : IntervalIntegrable
      (fun s ↦ C ^ p * t ^ (-2 * p - p * β - 1 / p) * ((s - E) ^ (γ + 1) / (γ + 1)))
      volume E t := by
    have hcont : ContinuousOn
        (fun s ↦ C ^ p * t ^ (-2 * p - p * β - 1 / p) * ((s - E) ^ (γ + 1) / (γ + 1)))
        (Icc E t) :=
      continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr hγ1_pos.le).div_const _)
    rw [← uIcc_of_le htE] at hcont
    exact hcont.intervalIntegrable
  have houter_int2 : IntervalIntegrable
      (fun s ↦ ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p) volume E t := by
    have hcont : ContinuousOn (fun s ↦ ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p)
        (Icc E t) := by
      have h_int : IntegrableOn (fun r ↦ r ^ (1 - 2 * p - a / p) * |H r| ^ p) [[E, t]] volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le htE eNorm_ne_top).mp
          (hinner_int t ⟨htE, le_rfl⟩) |> fun h ↦ by rwa [uIcc_of_le htE]
      simpa [uIcc_of_le htE] using continuousOn_primitive_interval h_int
    rw [← uIcc_of_le htE] at hcont
    exact hcont.intervalIntegrable
  have houter_calc : ∫ s in E..t, (s - E) ^ (γ + 1) / (γ + 1) =
      (t - E) ^ (γ + 2) / ((γ + 1) * (γ + 2)) := by
    have h1 : (∫ s in E..t, (s - E) ^ (γ + 1)) = ∫ u in (0 : ℝ)..(t - E), u ^ (γ + 1) := by
      simpa [sub_self] using (intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (γ + 1))
        E (a := E) (b := t))
    have hadd : γ + 1 + 1 = γ + 2 := by ring
    rw [intervalIntegral.integral_div, h1, integral_rpow (Or.inl (by linarith)), hadd,
      Real.zero_rpow hγ2_pos.ne', sub_zero, div_div, mul_comm (γ + 2) (γ + 1)]
  have hdenom : (γ + 1) * (γ + 2) ≤ (γ + 2) ^ 2 := by nlinarith
  have houter_mono := integral_mono_on htE houter_int1 houter_int2 hinner_bd
  rw [intervalIntegral.integral_const_mul, houter_calc] at houter_mono
  have ht_pow_eq : t ^ (-2 * p - p * β - 1 / p) = t ^ (-(p * β + 2 * p) - 1 / p) := by
    congr 1; ring
  have hexp_eq : γ + 2 = p * α + 2 + (1 - a) / p := by ring
  calc (D₂ * C ^ p / (p * α + 2 + (1 - a) / p) ^ 2) *
          (t - E) ^ (p * α + 2 + (1 - a) / p) * t ^ (-(p * β + 2 * p) - 1 / p)
      = D₂ * (C ^ p * t ^ (-2 * p - p * β - 1 / p) * ((t - E) ^ (γ + 2) / (γ + 2) ^ 2)) := by
        rw [ht_pow_eq, hexp_eq]; ring
    _ ≤ D₂ * (C ^ p * t ^ (-2 * p - p * β - 1 / p) *
          ((t - E) ^ (γ + 2) / ((γ + 1) * (γ + 2)))) := by
        gcongr
    _ ≤ D₂ * ∫ s in E..t, ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p :=
        mul_le_mul_of_nonneg_left houter_mono hD₂.le
    _ ≤ H t := hH2 t ht

/-- Subcritical blow-up upper bound: if $a < 1$, $p > 1$, $D_1, D_2, E > 0$,
and $H \in C([E, T))$ satisfies $H(t) \ge D_1 t^{2 - a/p}$ and
$H(t) \ge D_2 \int_E^t \int_E^s r^{1 - 2p - a/p} |H(r)|^p\,dr\,ds$ on $[E, T)$, then
$T \le \max\big(2E, (D(D_2, p, a) D_1^{-1})^{\frac{p-1}{1-a}}\big)$. -/
theorem lem1_subcritical_blowup {a p D₁ D₂ E T : ℝ} {H : ℝ → ℝ}
    (ha : a < 1) (hp : 1 < p) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hE : 0 < E)
    (hH_cont : ContinuousOn H (Ico E T))
    (hH1 : ∀ t ∈ Ico E T, D₁ * t ^ (2 - a / p) ≤ H t)
    (hH2 : ∀ t ∈ Ico E T,
      D₂ * ∫ s in E..t, ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p ≤ H t) :
    T ≤ max (2 * E) ((lem1Const D₂ p a * D₁⁻¹) ^ ((p - 1) / (1 - a))) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_max, ht_T⟩ := exists_between hlt
  have h2E_lt : 2 * E < t := (le_max_left _ _).trans_lt ht_max
  have hbd_lt : (lem1Const D₂ p a * D₁⁻¹) ^ ((p - 1) / (1 - a)) < t :=
    (le_max_right _ _).trans_lt ht_max
  have ht_mem : t ∈ Ico E T := ⟨by linarith, ht_T⟩
  have ht_pos : 0 < t := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have h2pa_pos : 0 < 2 * p + 1 - a := by linarith
  let C : ℕ → ℝ := Nat.rec D₁ (fun n cn ↦ D₂ * cn ^ p / (lem1A p a (n + 1)) ^ 2)
  have hC_zero : C 0 = D₁ := rfl
  have hC_succ : ∀ n, C (n + 1) = D₂ * (C n) ^ p / (lem1A p a (n + 1)) ^ 2 := fun _ ↦ rfl
  have hC_pos : ∀ n, 0 < C n := by
    intro n
    induction n with
    | zero => rw [hC_zero]; exact hD₁
    | succ n ih =>
      rw [hC_succ]
      exact div_pos (mul_pos hD₂ (Real.rpow_pos_of_pos ih _))
        (sq_pos_of_pos (lem1A_pos ha hp (n + 1)))
  have hH_iter : ∀ n, ∀ s ∈ Ico E T,
      C n * (s - E) ^ (lem1A p a n) * s ^ (-(lem1B p n) - 1 / p) ≤ H s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hsE : E ≤ s := hs.1
      have hs_pos : 0 < s := lt_of_lt_of_le hE hsE
      rw [hC_zero, lem1A_zero hp, lem1B_zero, neg_zero, zero_sub, ← neg_div, mul_assoc]
      have h1 : (s - E) ^ (2 + (1 - a) / p) ≤ s ^ (2 + (1 - a) / p) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hsE) (by linarith) (by positivity)
      have h2 : s ^ (2 + (1 - a) / p) * s ^ (-1 / p) = s ^ (2 - a / p) := by
        rw [← Real.rpow_add hs_pos]
        congr 1; ring
      calc D₁ * ((s - E) ^ (2 + (1 - a) / p) * s ^ (-1 / p))
          ≤ D₁ * (s ^ (2 + (1 - a) / p) * s ^ (-1 / p)) := by gcongr
        _ = D₁ * s ^ (2 - a / p) := by rw [h2]
        _ ≤ H s := hH1 s hs
    | succ n ih =>
      rw [hC_succ, lem1A_succ hp, lem1B_succ hp]
      exact lem1_step ha hp hD₂ hE H hH_cont hH2 (lem1A_pos ha hp n).le
        (lem1B_nonneg hp n) (hC_pos n) ih
  set D₃ := D₂ * (p - 1) ^ 2 / (2 * p + 1 - a) ^ 2
  have hD₃_pos : 0 < D₃ := by positivity
  have hlogC : ∀ n, Real.log (C (n + 1)) ≥
      p * Real.log (C n) - (n + 1 : ℝ) * (2 * Real.log p) + Real.log D₃ := by
    intro n
    have hCn_pos : 0 < C n := hC_pos n
    have hA_le : lem1A p a (n + 1) ≤ (2 * p + 1 - a) / (p - 1) * p ^ (n + 1) :=
      lem1A_le ha hp n
    have hA_sq : (lem1A p a (n + 1)) ^ 2 ≤
        ((2 * p + 1 - a) / (p - 1)) ^ 2 * (p ^ (n + 1)) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (lem1A_pos ha hp _).le hA_le 2
    have hC_ge : D₃ * (C n) ^ p / p ^ (2 * (n + 1)) ≤ C (n + 1) := by
      have hp2n : (p ^ (n + 1)) ^ 2 = p ^ (2 * (n + 1)) := by
        rw [← pow_mul, mul_comm]
      have hsub : D₃ * (C n) ^ p / p ^ (2 * (n + 1)) =
          D₂ * (C n) ^ p / (((2 * p + 1 - a) / (p - 1)) ^ 2 * (p ^ (n + 1)) ^ 2) := by
        rw [hp2n]
        simp only [D₃]
        field_simp [hp1_pos.ne', h2pa_pos.ne']
      rw [hsub, hC_succ]
      exact div_le_div_of_nonneg_left (mul_nonneg hD₂.le (Real.rpow_nonneg hCn_pos.le _))
        (sq_pos_of_pos (lem1A_pos ha hp _)) hA_sq
    have hnum_pos : 0 < D₃ * (C n) ^ p := mul_pos hD₃_pos (Real.rpow_pos_of_pos hCn_pos _)
    have hden_pos : 0 < p ^ (2 * (n + 1)) := pow_pos hp_pos _
    have hlog := Real.log_le_log (div_pos hnum_pos hden_pos) hC_ge
    rw [Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_mul hD₃_pos.ne' (Real.rpow_pos_of_pos hCn_pos _).ne',
      Real.log_rpow hCn_pos, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one] at hlog
    linarith
  have hlog_seq := log_seq_lower hp hlogC
  set α := 2 * Real.log p
  set β := Real.log D₃
  set c₁ := α / (p - 1)
  set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hc₁_nonneg : 0 ≤ c₁ := div_nonneg (mul_nonneg zero_le_two (Real.log_pos hp).le) hp1_pos.le
  set γ := (Real.log D₁ - c₀) + (1 - a) / (p - 1) * Real.log t -
    (2 * p + 1 - a) / (p - 1) * Real.log 2
  have hγ_pos : 0 < γ := by
    have hlem1_pos : 0 < lem1Const D₂ p a * D₁⁻¹ :=
      mul_pos (lem1Const_pos ha hp hD₂) (inv_pos.mpr hD₁)
    have ht_rpow : lem1Const D₂ p a * D₁⁻¹ < t ^ ((1 - a) / (p - 1)) := by
      have h1 : ((lem1Const D₂ p a * D₁⁻¹) ^ ((p - 1) / (1 - a))) ^ ((1 - a) / (p - 1)) <
          t ^ ((1 - a) / (p - 1)) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hlem1_pos.le _) hbd_lt (div_pos h1a_pos hp1_pos)
      rwa [← Real.rpow_mul hlem1_pos.le,
        div_mul_div_cancel₀ h1a_pos.ne', div_self hp1_pos.ne', Real.rpow_one] at h1
    have hlog_gt : Real.log (lem1Const D₂ p a) - Real.log D₁ <
        (1 - a) / (p - 1) * Real.log t := by
      have h := Real.log_lt_log hlem1_pos ht_rpow
      rw [Real.log_mul (lem1Const_pos ha hp hD₂).ne' (inv_ne_zero hD₁.ne'), Real.log_inv,
        Real.log_rpow ht_pos] at h
      linarith
    have hlog_lem1 : Real.log (lem1Const D₂ p a) =
        c₀ + (2 * p + 1 - a) / (p - 1) * Real.log 2 := by
      rw [lem1Const_def, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hp_pos, Real.log_rpow two_pos, Real.log_rpow h2pa_pos,
        Real.log_rpow (by positivity : 0 < D₂ * (p - 1) ^ 2)]
      have hlogD₃ : β = Real.log (D₂ * (p - 1) ^ 2) - 2 * Real.log (2 * p + 1 - a) := by
        simp only [β, D₃]
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      simp only [c₀, α, hlogD₃]
      ring
    linarith
  have ht_half : t / 2 ≤ t - E := by linarith
  have h_final : ∀ n : ℕ, 1 ≤ n →
      Real.exp (p ^ n * γ + n * c₁ + (c₀ + (2 * p + 1 - a) / (p * (p - 1)) * Real.log 2 +
        (2 * p ^ 2 - 3 * p + a) / (p * (p - 1)) * Real.log t)) ≤ H t := by
    intro n _
    have hCn := hH_iter n t ht_mem
    have hhalf_pow : (t / 2) ^ (lem1A p a n) ≤ (t - E) ^ (lem1A p a n) :=
      Real.rpow_le_rpow (by positivity) ht_half (lem1A_pos ha hp n).le
    have h1 : C n * (t / 2) ^ (lem1A p a n) * t ^ (-(lem1B p n) - 1 / p) ≤ H t := by
      calc C n * (t / 2) ^ (lem1A p a n) * t ^ (-(lem1B p n) - 1 / p)
          ≤ C n * (t - E) ^ (lem1A p a n) * t ^ (-(lem1B p n) - 1 / p) := by
            gcongr
            exact (hC_pos n).le
        _ ≤ H t := hCn
    have hlog_comb : p ^ n * γ + n * c₁ + (c₀ + (2 * p + 1 - a) / (p * (p - 1)) * Real.log 2 +
        (2 * p ^ 2 - 3 * p + a) / (p * (p - 1)) * Real.log t) ≤
        Real.log (C n) + lem1A p a n * Real.log (t / 2) +
          (-(lem1B p n) - 1 / p) * Real.log t := by
      have hCn_bd := hlog_seq n
      rw [hC_zero] at hCn_bd
      rw [Real.log_div ht_pos.ne' two_ne_zero]
      have hlin : p ^ n * γ + n * c₁ + (c₀ + (2 * p + 1 - a) / (p * (p - 1)) * Real.log 2 +
          (2 * p ^ 2 - 3 * p + a) / (p * (p - 1)) * Real.log t) =
          (p ^ n * (Real.log D₁ - c₀) + n * c₁ + c₀) +
            lem1A p a n * (Real.log t - Real.log 2) + (-(lem1B p n) - 1 / p) * Real.log t := by
        simp only [γ, lem1A, lem1B]
        field_simp [hp_pos.ne', hp1_pos.ne']
        ring
      linarith
    have hexp_eq : Real.exp (Real.log (C n) + lem1A p a n * Real.log (t / 2) +
        (-(lem1B p n) - 1 / p) * Real.log t) =
        C n * (t / 2) ^ (lem1A p a n) * t ^ (-(lem1B p n) - 1 / p) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (hC_pos n),
        Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos ht_pos]
      ring_nf
    exact (Real.exp_le_exp.mpr hlog_comb).trans (hexp_eq ▸ h1)
  exact blowup_contradiction_of_log_bound hp hγ_pos hc₁_nonneg h_final

/-- Small-data specialization of `lem1_subcritical_blowup` (`\label{lem1}`, `\eqref{estimate:T}`):
when $2E < (D(D_2, p, a) D_1^{-1})^{\frac{p-1}{1-a}}$, the existence time satisfies
$T \le (D(D_2, p, a) D_1^{-1})^{\frac{p-1}{1-a}}$. -/
theorem lem1_subcritical_blowup_of_gt {a p D₁ D₂ E T : ℝ} {H : ℝ → ℝ}
    (ha : a < 1) (hp : 1 < p) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hE : 0 < E)
    (hH_cont : ContinuousOn H (Ico E T))
    (hH1 : ∀ t ∈ Ico E T, D₁ * t ^ (2 - a / p) ≤ H t)
    (hH2 : ∀ t ∈ Ico E T,
      D₂ * ∫ s in E..t, ∫ r in E..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p ≤ H t)
    (hgt : 2 * E < (lem1Const D₂ p a * D₁⁻¹) ^ ((p - 1) / (1 - a))) :
    T ≤ (lem1Const D₂ p a * D₁⁻¹) ^ ((p - 1) / (1 - a)) :=
  (lem1_subcritical_blowup ha hp hD₁ hD₂ hE hH_cont hH1 hH2).trans_eq
    (max_eq_right hgt.le)

end Papers.arxiv_2605_07310
