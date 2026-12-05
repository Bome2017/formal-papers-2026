module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.FullSupportLogistic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bridge Non-Identifiability and `fig:diagram` Construction

Formalizes the 3-agent non-merging counterexample for Remark 3.2 and `fig:diagram`
(`main.tex:335-338`, `tikz.tex`) of Nugent, Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`):
even when $\phi > 1/8$ has full support and $2\phi(0) = 2 > 1$, two nearby clusters
connected initially only through a distant individual lose their bridge edges and fail to merge.

## Source correspondence

- `main.tex`: Remark 3.2 (lines 335–338).
- `tikz.tex`: Figure `fig:diagram`.
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

private noncomputable def figPhi (r : ℝ) : ℝ := max (1 / 4 : ℝ) (1 - (3 / 4 : ℝ) * |r|)

private noncomputable def figE (t : ℝ) : ℝ := Real.exp (-t / 2)

private noncomputable def figU (t : ℝ) : ℝ := figE t / (figE t + 99)

private noncomputable def figA (t : ℝ) : ℝ := (1 / 4 : ℝ) * (figU t / (1 + figU t))

private noncomputable def figB (t : ℝ) : ℝ := (1 / 4 : ℝ) * (figU t / (1 + 2 * figU t))

private noncomputable def figY (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4)

private noncomputable def figZ (t : ℝ) : ℝ :=
  (7 / 4 : ℝ) * ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4) *
    ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3)

private noncomputable def figMc (t : ℝ) : ℝ :=
  -(3 / 4 : ℝ) + ∫ s in (0 : ℝ)..t, figA s * figZ s

private noncomputable def figX (t : ℝ) : Fin 3 → ℝ :=
  ![figMc t - figY t, figMc t + figY t, figMc t + figZ t]

private noncomputable def figW (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
    else figU t

private lemma hasDerivAt_figE (t : ℝ) : HasDerivAt figE (-(1 / 2 : ℝ) * figE t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t :=
    ((hasDerivAt_id t).neg.div_const (2 : ℝ)).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by dsimp [figE]; ring)

private lemma figE_pos (t : ℝ) : 0 < figE t := Real.exp_pos _

private lemma hasDerivAt_figU (t : ℝ) :
    HasDerivAt figU (-(1 / 2 : ℝ) * figU t * (1 - figU t)) t := by
  have hden : figE t + 99 ≠ 0 := by linarith [figE_pos t]
  have hd := (hasDerivAt_figE t).div ((hasDerivAt_figE t).add_const 99) hden
  refine hd.congr_deriv ?_
  dsimp [figU]
  field_simp [hden]
  ring

private lemma figU_eq (t : ℝ) :
    figU t / (1 + figU t) = figE t / (2 * figE t + 99) ∧
    figU t / (1 + 2 * figU t) = figE t / (3 * figE t + 99) := by
  have h1 : figE t + 99 ≠ 0 := by linarith [figE_pos t]
  have h2 : 2 * figE t + 99 ≠ 0 := by linarith [figE_pos t]
  have h3 : 3 * figE t + 99 ≠ 0 := by linarith [figE_pos t]
  dsimp [figU]
  constructor <;> field_simp [h1, h2, h3] <;> ring

private lemma continuous_figAZ : Continuous (fun s ↦ figA s * figZ s) := by
  have hE : Continuous figE := Real.continuous_exp.comp (continuous_neg.div_const 2)
  have hU : Continuous figU := hE.div (hE.add continuous_const) fun s ↦ by linarith [figE_pos s]
  have hA : Continuous figA := continuous_const.mul
    (hU.div (continuous_const.add hU) fun s ↦ by
      have : 0 < figU s := div_pos (figE_pos s) (by linarith [figE_pos s])
      linarith)
  have hZ1 : Continuous (fun s ↦ ((2 * figE s + 99) / 101 : ℝ) ^ ((1 : ℝ) / 4)) :=
    (((continuous_const.mul hE).add continuous_const).div_const 101).rpow_const
      fun s ↦ Or.inl (show (2 * figE s + 99) / 101 ≠ 0 by linarith [figE_pos s])
  have hZ2 : Continuous (fun s ↦ ((3 * figE s + 99) / 102 : ℝ) ^ ((1 : ℝ) / 3)) :=
    (((continuous_const.mul hE).add continuous_const).div_const 102).rpow_const
      fun s ↦ Or.inl (show (3 * figE s + 99) / 102 ≠ 0 by linarith [figE_pos s])
  exact hA.mul ((continuous_const.mul hZ1).mul hZ2)

private lemma hasDerivAt_figY (t : ℝ) : HasDerivAt figY (-figA t * figY t) t := by
  have hpos : 0 < (2 * figE t + 99) / 101 := by linarith [figE_pos t]
  have hden2 : 2 * figE t + 99 ≠ 0 := by linarith [figE_pos t]
  have h1 : HasDerivAt (fun s ↦ (2 * figE s + 99) / 101) (-figE t / 101) t := by
    convert (((hasDerivAt_figE t).const_mul 2).add_const 99).div_const 101 using 1
    ring
  have hp : HasDerivAt (fun s ↦ ((2 * figE s + 99) / 101) ^ ((1 : ℝ) / 4))
      (((1 : ℝ) / 4) * ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4 - 1) * (-figE t / 101)) t :=
    (h1.rpow_const (p := (1 : ℝ) / 4) (Or.inl hpos.ne')).congr_deriv (by ring)
  have hm := hp.const_mul (1 / 8 : ℝ)
  refine hm.congr_deriv ?_
  have hrp : ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4 - 1) =
      ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4) / ((2 * figE t + 99) / 101) := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  dsimp [figY, figA]
  rw [(figU_eq t).1, hrp]
  field_simp [hden2]

private lemma hasDerivAt_figZ (t : ℝ) :
    HasDerivAt figZ (-(figA t + 2 * figB t) * figZ t) t := by
  have hp1 : 0 < (2 * figE t + 99) / 101 := by linarith [figE_pos t]
  have hp2 : 0 < (3 * figE t + 99) / 102 := by linarith [figE_pos t]
  have hd1 : 2 * figE t + 99 ≠ 0 := by linarith [figE_pos t]
  have hd2 : 3 * figE t + 99 ≠ 0 := by linarith [figE_pos t]
  have hbase1 : HasDerivAt (fun s ↦ (2 * figE s + 99) / 101) (-figE t / 101) t := by
    convert (((hasDerivAt_figE t).const_mul 2).add_const 99).div_const 101 using 1
    ring
  have hbase2 : HasDerivAt (fun s ↦ (3 * figE s + 99) / 102) (-(3 / 2 : ℝ) * figE t / 102) t := by
    convert (((hasDerivAt_figE t).const_mul 3).add_const 99).div_const 102 using 1
    ring
  have hz1 : HasDerivAt (fun s ↦ ((2 * figE s + 99) / 101) ^ ((1 : ℝ) / 4))
      (-figA t * ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4)) t := by
    refine (hbase1.rpow_const (p := (1 : ℝ) / 4) (Or.inl hp1.ne')).congr_deriv ?_
    have hrp : ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4 - 1) =
        ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4) / ((2 * figE t + 99) / 101) := by
      rw [Real.rpow_sub hp1, Real.rpow_one]
    dsimp [figA]; rw [(figU_eq t).1, hrp]; field_simp [hd1]
  have hz2 : HasDerivAt (fun s ↦ ((3 * figE s + 99) / 102) ^ ((1 : ℝ) / 3))
      (-2 * figB t * ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3)) t := by
    refine (hbase2.rpow_const (p := (1 : ℝ) / 3) (Or.inl hp2.ne')).congr_deriv ?_
    have hrp : ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3 - 1) =
        ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3) / ((3 * figE t + 99) / 102) := by
      rw [Real.rpow_sub hp2, Real.rpow_one]
    dsimp [figB]; rw [(figU_eq t).2, hrp]; field_simp [hd2]; ring
  have hmul := (hz1.const_mul (7 / 4 : ℝ)).mul hz2
  refine hmul.congr_deriv ?_
  dsimp [figZ]; ring

private lemma fig_bounds {t : ℝ} (ht : 0 ≤ t) :
    (9 / 80 : ℝ) ≤ figY t ∧ figY t ≤ 1 / 8 ∧
    (567 / 400 : ℝ) ≤ figZ t ∧ figZ t ≤ 7 / 4 ∧
    -(3 / 4 : ℝ) ≤ figMc t ∧ figMc t ≤ -(3 / 4 : ℝ) + 1 / 100 := by
  have he_pos : 0 < figE t := figE_pos t
  have he_le : figE t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h99_101 : (9 / 10 : ℝ) ^ (4 : ℕ) ≤ (2 * figE t + 99) / 101 := by norm_num; linarith
  have h101 : (2 * figE t + 99) / 101 ≤ 1 := by linarith
  have h99_102 : (9 / 10 : ℝ) ^ (3 : ℕ) ≤ (3 * figE t + 99) / 102 := by norm_num; linarith
  have h102 : (3 * figE t + 99) / 102 ≤ 1 := by linarith
  have hz1_lo : (9 / 10 : ℝ) ≤ ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4) := by
    have hpow : ((9 / 10 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 9 / 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by norm_num) h99_101 (by norm_num)
  have hz1_hi : ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4) ≤ 1 := by
    calc ((2 * figE t + 99) / 101) ^ ((1 : ℝ) / 4) ≤ (1 : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) h101 (by norm_num)
      _ = 1 := Real.one_rpow _
  have hz2_lo : (9 / 10 : ℝ) ≤ ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3) := by
    have hpow : ((9 / 10 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 9 / 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by norm_num) h99_102 (by norm_num)
  have hz2_hi : ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3) ≤ 1 := by
    calc ((3 * figE t + 99) / 102) ^ ((1 : ℝ) / 3) ≤ (1 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h102 (by norm_num)
      _ = 1 := Real.one_rpow _
  have hy_lo : (9 / 80 : ℝ) ≤ figY t := by dsimp [figY]; linarith
  have hy_hi : figY t ≤ 1 / 8 := by dsimp [figY]; linarith
  have hz_lo : (567 / 400 : ℝ) ≤ figZ t := by dsimp [figZ]; nlinarith
  have hz_hi : figZ t ≤ 7 / 4 := by dsimp [figZ]; nlinarith
  have hpt_nn : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ figA s * figZ s := fun s hs ↦ by
    have hes : 0 < figE s := figE_pos s
    have has : 0 ≤ figA s := by
      dsimp [figA]; rw [(figU_eq s).1]; positivity
    have hzs : 0 ≤ figZ s := by
      dsimp [figZ]; positivity
    exact mul_nonneg has hzs
  have hpt_ub : ∀ s ∈ Set.Icc (0 : ℝ) t, figA s * figZ s ≤ (7 / 1584 : ℝ) * figE s := fun s hs ↦ by
    have hes : 0 < figE s := figE_pos s
    have hes_le : figE s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have ha_le : figA s ≤ figE s / 396 := by
      dsimp [figA]; rw [(figU_eq s).1]
      have hden : (99 : ℝ) ≤ 2 * figE s + 99 := by linarith
      have hdiv := div_le_div_of_nonneg_left hes.le (by norm_num : (0 : ℝ) < 99) hden
      linarith
    have hz1s : ((2 * figE s + 99) / 101) ^ ((1 : ℝ) / 4) ≤ 1 := by
      calc ((2 * figE s + 99) / 101) ^ ((1 : ℝ) / 4) ≤ (1 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hz2s : ((3 * figE s + 99) / 102) ^ ((1 : ℝ) / 3) ≤ 1 := by
      calc ((3 * figE s + 99) / 102) ^ ((1 : ℝ) / 3) ≤ (1 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hzs : 0 ≤ figZ s := by dsimp [figZ]; positivity
    have hz_le : figZ s ≤ 7 / 4 := by
      calc figZ s = (7 / 4 : ℝ) * ((2 * figE s + 99) / 101) ^ ((1 : ℝ) / 4) *
            ((3 * figE s + 99) / 102) ^ ((1 : ℝ) / 3) := rfl
        _ ≤ (7 / 4 : ℝ) * 1 * 1 := by gcongr
        _ = 7 / 4 := by ring
    calc figA s * figZ s ≤ (figE s / 396) * (7 / 4) :=
          mul_le_mul ha_le hz_le hzs (by positivity)
      _ = (7 / 1584 : ℝ) * figE s := by ring
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, figA s * figZ s :=
    intervalIntegral.integral_nonneg ht hpt_nn
  have hint_ub : ∫ s in (0 : ℝ)..t, figA s * figZ s ≤ 1 / 100 := by
    have hint_rhs : IntervalIntegrable (fun s ↦ (7 / 1584 : ℝ) * figE s) volume 0 t :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_neg.div_const 2))).intervalIntegrable 0 t
    have h1 := intervalIntegral.integral_mono_on ht
      (continuous_figAZ.continuousOn.intervalIntegrable_of_Icc (μ := volume) ht)
      hint_rhs hpt_ub
    have hval : ∫ s in (0 : ℝ)..t, (7 / 1584 : ℝ) * figE s =
        (7 / 792 : ℝ) * (1 - Real.exp (-t / 2)) := by
      have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u ↦ -(7 / 792 : ℝ) * figE u) ((7 / 1584 : ℝ) * figE s) s := fun s _ ↦ by
        convert (hasDerivAt_figE s).const_mul (-(7 / 792 : ℝ)) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_rhs]
      simp [figE]; ring
    rw [hval] at h1
    have h2 : (7 / 792 : ℝ) * (1 - Real.exp (-t / 2)) ≤ 7 / 792 := by
      have := Real.exp_pos (-t / 2); nlinarith
    linarith
  exact ⟨hy_lo, hy_hi, hz_lo, hz_hi, by dsimp [figMc]; linarith, by dsimp [figMc]; linarith⟩

/-- **Remark 3.2 and `fig:diagram`** (`main.tex:335-338`, `tikz.tex`): explicit 3-agent logistic
trajectory with $2\phi(0) = 2 > 1$ and full-support $\phi > 1/8$, where clusters $\{0\}$ and
$\{1\}$ are connected initially only through distant agent $2$ at $x_2(0) = 1$, remain strictly
separated ($9/40 \le x_1(t) - x_0(t)$ for all $t \ge 0$), and lose their bridge edges
($w_{02}(t), w_{12}(t) \to 0$). -/
theorem figDiagram_non_merging :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) (w : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      StandardAssumptions 3 φ (x 0) (w 0) ∧
      IsLogisticWeightDynamics 3 φ x w ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 / 8 : ℝ) < φ r) ∧
      1 < 2 * φ 0 ∧
      (∀ t ≥ 0, (9 / 40 : ℝ) ≤ x t 1 - x t 0 ∧ w t 0 1 = 0 ∧ w t 1 0 = 0) ∧
      Tendsto (fun t ↦ w t 0 2) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ w t 1 2) atTop (𝓝 0) := by
  refine ⟨figPhi, figX, figW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _ s _
      simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
      have h1 : |figPhi r - figPhi s| ≤ |(1 - (3 / 4 : ℝ) * |r|) - (1 - (3 / 4 : ℝ) * |s|)| := by
        dsimp [figPhi]
        rw [max_comm (1 / 4 : ℝ), max_comm (1 / 4 : ℝ)]
        exact abs_max_sub_max_le_abs (1 - (3 / 4 : ℝ) * |r|) (1 - (3 / 4 : ℝ) * |s|) (1 / 4)
      have h2 : |(1 - (3 / 4 : ℝ) * |r|) - (1 - (3 / 4 : ℝ) * |s|)| ≤ |r - s| := by
        have heq : (1 - (3 / 4 : ℝ) * |r|) - (1 - (3 / 4 : ℝ) * |s|) =
            (3 / 4 : ℝ) * (|s| - |r|) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num)]
        calc (3 / 4 : ℝ) * abs (|s| - |r|) ≤ 1 * |s - r| :=
              mul_le_mul (by norm_num) (abs_abs_sub_abs_le s r) (abs_nonneg _) zero_le_one
          _ = |r - s| := by rw [one_mul, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (h1.trans h2)
    · intro r hr
      dsimp [figPhi]
      refine ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) ?_⟩
      linarith [abs_nonneg r]
    · intro r _; simp [figPhi, abs_neg]
    · simp [figPhi]
    · intro i
      have hmc0 : figMc 0 = -(3 / 4 : ℝ) := by simp [figMc]
      have hy0 : figY 0 = 1 / 8 := by dsimp [figY, figE]; norm_num
      have hz0 : figZ 0 = 7 / 4 := by dsimp [figZ, figE]; norm_num
      fin_cases i <;> dsimp [figX] <;> constructor <;> linarith
    · intro i j hij
      have hmc0 : figMc 0 = -(3 / 4 : ℝ) := by simp [figMc]
      have hy0 : figY 0 = 1 / 8 := by dsimp [figY, figE]; norm_num
      have hz0 : figZ 0 = 7 / 4 := by dsimp [figZ, figE]; norm_num
      fin_cases i <;> fin_cases j
      all_goals first | exact absurd hij (by decide) | (dsimp [figX]; linarith)
    · intro i j
      have h0 : (0 : ℝ) < figU 0 := div_pos (figE_pos 0) (by linarith [figE_pos 0])
      have h1 : figU 0 ≤ 1 := by dsimp [figU, figE]; norm_num
      simp only [figW, Matrix.of_apply, Set.mem_Icc]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    · intro i; fin_cases i <;> simp [figW]
    · intro i j
      have hposU : 0 < figU 0 := div_pos (figE_pos 0) (by linarith [figE_pos 0])
      have h02 : (figW 0).supportDigraph.Adj 0 2 := by simpa [figW] using hposU
      have h20 : (figW 0).supportDigraph.Adj 2 0 := by simpa [figW] using hposU
      have h12 : (figW 0).supportDigraph.Adj 1 2 := by simpa [figW] using hposU
      have h21 : (figW 0).supportDigraph.Adj 2 1 := by simpa [figW] using hposU
      fin_cases i <;> fin_cases j
      exacts [.refl, .tail (.single h02) h21, .single h02,
        .tail (.single h12) h20, .refl, .single h12,
        .single h20, .single h21, .refl]
  · rw [isLogisticWeightDynamics_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i
      obtain ⟨hy_lo, hy_hi, hz_lo, hz_hi, hmc_lo, hmc_hi⟩ := fig_bounds ht
      have hsum_le : figMc t + figZ t ≤ 1 := by
        have hderiv_sum : ∀ s : ℝ, HasDerivAt (fun u ↦ figMc u + figZ u)
            (-2 * figB s * figZ s) s := fun s ↦ by
          have hmc_d : HasDerivAt figMc (figA s * figZ s) s := by
            have h := intervalIntegral.integral_hasDerivAt_right
              (continuous_figAZ.intervalIntegrable 0 s)
              continuous_figAZ.aestronglyMeasurable.stronglyMeasurableAtFilter
              continuous_figAZ.continuousAt
            exact h.const_add (-(3 / 4 : ℝ))
          convert hmc_d.add (hasDerivAt_figZ s) using 1
          ring
        have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
          (V := fun u ↦ figMc u + figZ u) (V' := fun u ↦ -2 * figB u * figZ u)
          (a := 0) (lam := 0)
          (fun s _ ↦ (hderiv_sum s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_sum s).hasDerivWithinAt)
          (fun s _ ↦ by
            have hes : 0 < figE s := figE_pos s
            have hus : 0 ≤ figU s := by dsimp [figU]; positivity
            have hbs : 0 ≤ figB s := by dsimp [figB]; positivity
            have hzs : 0 ≤ figZ s := by
              dsimp [figZ]; positivity
            nlinarith)
          ht
        have hmc0 : figMc 0 = -(3 / 4 : ℝ) := by simp [figMc]
        have hz0 : figZ 0 = 7 / 4 := by dsimp [figZ, figE]; norm_num
        simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hbd
        linarith
      fin_cases i <;> dsimp [figX] <;> constructor <;> linarith
    · intro t ht i j
      have h0 : 0 < figU t := div_pos (figE_pos t) (by linarith [figE_pos t])
      have h1 : figU t ≤ 1 := by
        dsimp [figU]; rw [div_le_one (by linarith [figE_pos t])]; linarith [figE_pos t]
      simp only [figW, Matrix.of_apply, Set.mem_Icc]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    · intro t ht i; fin_cases i <;> simp [figW]
    · intro t ht i
      obtain ⟨hy_lo, hy_hi, hz_lo, hz_hi, hmc_lo, hmc_hi⟩ := fig_bounds ht
      have hmc_d : HasDerivAt figMc (figA t * figZ t) t := by
        have h := intervalIntegral.integral_hasDerivAt_right
          (continuous_figAZ.intervalIntegrable 0 t)
          continuous_figAZ.aestronglyMeasurable.stronglyMeasurableAtFilter
          continuous_figAZ.continuousAt
        exact h.const_add (-(3 / 4 : ℝ))
      have hphi20 : figPhi (figX t 2 - figX t 0) = 1 / 4 := by
        dsimp [figPhi, figX]
        have hdiff : 1 ≤ figZ t + figY t := by linarith
        rw [show (figMc t + figZ t) - (figMc t - figY t) = figZ t + figY t by ring,
          abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      have hphi21 : figPhi (figX t 2 - figX t 1) = 1 / 4 := by
        dsimp [figPhi, figX]
        have hdiff : 1 ≤ figZ t - figY t := by linarith
        rw [show (figMc t + figZ t) - (figMc t + figY t) = figZ t - figY t by ring,
          abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      have hphi02 : figPhi (figX t 0 - figX t 2) = 1 / 4 := by
        have h1 : figX t 0 - figX t 2 = -(figX t 2 - figX t 0) := by ring
        rw [h1]; dsimp [figPhi]; rw [abs_neg]; dsimp [figX]
        have hdiff : 1 ≤ figZ t + figY t := by linarith
        rw [show (figMc t + figZ t) - (figMc t - figY t) = figZ t + figY t by ring,
          abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      have hphi12 : figPhi (figX t 1 - figX t 2) = 1 / 4 := by
        have h1 : figX t 1 - figX t 2 = -(figX t 2 - figX t 1) := by ring
        rw [h1]; dsimp [figPhi]; rw [abs_neg]; dsimp [figX]
        have hdiff : 1 ≤ figZ t - figY t := by linarith
        rw [show (figMc t + figZ t) - (figMc t + figY t) = figZ t - figY t by ring,
          abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      have hd0 : HasDerivAt (fun s ↦ figX s 0)
          ((1 / degree (figW t) 0) * ∑ j ∈ Finset.univ.erase (0 : Fin 3),
            figW t 0 j * figPhi (figX t j - figX t 0) * (figX t j - figX t 0)) t := by
        have hdeg : degree (figW t) 0 = 1 + figU t := by
          rw [degree_eq_sum, Fin.sum_univ_three]; simp [figW]
        have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 3),
            figW t 0 j * figPhi (figX t j - figX t 0) * (figX t j - figX t 0) =
            figU t * (1 / 4 : ℝ) * (figZ t + figY t) := by
          have her : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
          rw [her, Finset.sum_pair (by decide), hphi20]
          dsimp [figW, figX]; simp
        convert hmc_d.sub (hasDerivAt_figY t) using 1
        · ext s; simp [figX]
        · rw [hdeg, hsum]; dsimp [figA]; ring
      have hd1 : HasDerivAt (fun s ↦ figX s 1)
          ((1 / degree (figW t) 1) * ∑ j ∈ Finset.univ.erase (1 : Fin 3),
            figW t 1 j * figPhi (figX t j - figX t 1) * (figX t j - figX t 1)) t := by
        have hdeg : degree (figW t) 1 = 1 + figU t := by
          rw [degree_eq_sum, Fin.sum_univ_three]; simp [figW]
        have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 3),
            figW t 1 j * figPhi (figX t j - figX t 1) * (figX t j - figX t 1) =
            figU t * (1 / 4 : ℝ) * (figZ t - figY t) := by
          have her : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
          rw [her, Finset.sum_pair (by decide), hphi21]
          dsimp [figW, figX]; simp
        convert hmc_d.add (hasDerivAt_figY t) using 1
        · ext s; simp [figX]
        · rw [hdeg, hsum]; dsimp [figA]; ring
      have hd2 : HasDerivAt (fun s ↦ figX s 2)
          ((1 / degree (figW t) 2) * ∑ j ∈ Finset.univ.erase (2 : Fin 3),
            figW t 2 j * figPhi (figX t j - figX t 2) * (figX t j - figX t 2)) t := by
        have hdeg : degree (figW t) 2 = 1 + 2 * figU t := by
          rw [degree_eq_sum, Fin.sum_univ_three]; simp [figW]; ring
        have hsum : ∑ j ∈ Finset.univ.erase (2 : Fin 3),
            figW t 2 j * figPhi (figX t j - figX t 2) * (figX t j - figX t 2) =
            figU t * (1 / 4 : ℝ) * (-2 * figZ t) := by
          have her : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
          rw [her, Finset.sum_pair (by decide), hphi02, hphi12]
          dsimp [figW, figX]; simp; ring
        convert hmc_d.add (hasDerivAt_figZ t) using 1
        · ext s; simp [figX]
        · rw [hdeg, hsum]; dsimp [figB]; ring
      fin_cases i
      exacts [hd0, hd1, hd2]
    · intro t ht i j hij
      obtain ⟨hy_lo, hy_hi, hz_lo, hz_hi, hmc_lo, hmc_hi⟩ := fig_bounds ht
      have hphi_val : ∀ a b : Fin 3, (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
          (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) → figPhi (figX t b - figX t a) = 1 / 4 := by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          dsimp [figPhi, figX]
        · rw [show (figMc t + figZ t) - (figMc t - figY t) = figZ t + figY t by ring,
            abs_of_nonneg (by linarith)]
          exact max_eq_left (by linarith)
        · rw [show (figMc t - figY t) - (figMc t + figZ t) = -(figZ t + figY t) by ring,
            abs_neg, abs_of_nonneg (by linarith)]
          exact max_eq_left (by linarith)
        · rw [show (figMc t + figZ t) - (figMc t + figY t) = figZ t - figY t by ring,
            abs_of_nonneg (by linarith)]
          exact max_eq_left (by linarith)
        · rw [show (figMc t + figY t) - (figMc t + figZ t) = -(figZ t - figY t) by ring,
            abs_neg, abs_of_nonneg (by linarith)]
          exact max_eq_left (by linarith)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · convert hasDerivAt_const t (0 : ℝ) using 1
        · ext s; simp [figW]
        · simp [figW, logisticF_apply]
      · convert hasDerivAt_figU t using 1
        · ext s; simp [figW]
        · simp [figW, logisticF_apply, hphi_val 0 2 (Or.inl ⟨rfl, rfl⟩)]; ring
      · convert hasDerivAt_const t (0 : ℝ) using 1
        · ext s; simp [figW]
        · simp [figW, logisticF_apply]
      · exact absurd rfl hij
      · convert hasDerivAt_figU t using 1
        · ext s; simp [figW]
        · simp [figW, logisticF_apply, hphi_val 1 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]; ring
      · convert hasDerivAt_figU t using 1
        · ext s; simp [figW]
        · simp [figW, logisticF_apply, hphi_val 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))]; ring
      · convert hasDerivAt_figU t using 1
        · ext s; simp [figW]
        · simp [figW, logisticF_apply, hphi_val 2 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]; ring
      · exact absurd rfl hij
    · intro t _ i
      convert hasDerivAt_const t (1 : ℝ) using 1
      ext s; simp [figW]
  · intro r _; dsimp [figPhi]; exact lt_max_of_lt_left (by norm_num)
  · simp [figPhi]; norm_num
  · intro t ht
    obtain ⟨hy_lo, _, _, _, _, _⟩ := fig_bounds ht
    refine ⟨?_, by simp [figW], by simp [figW]⟩
    dsimp [figX]
    linarith
  · have hU_lim : Tendsto figU atTop (𝓝 0) := by
      have hE_lim : Tendsto figE atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot :=
          (Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0) tendsto_id).congr
            (fun t ↦ by dsimp; ring)
        exact Real.tendsto_exp_atBot.comp hlin
      have hdiv : Tendsto (fun t ↦ figE t / (figE t + 99)) atTop (𝓝 (0 / (0 + 99))) :=
        hE_lim.div (hE_lim.add tendsto_const_nhds) (by norm_num)
      change Tendsto (fun t ↦ figE t / (figE t + 99)) atTop (𝓝 0)
      simpa using hdiv
    simpa [figW] using hU_lim
  · have hU_lim : Tendsto figU atTop (𝓝 0) := by
      have hE_lim : Tendsto figE atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot :=
          (Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0) tendsto_id).congr
            (fun t ↦ by dsimp; ring)
        exact Real.tendsto_exp_atBot.comp hlin
      have hdiv : Tendsto (fun t ↦ figE t / (figE t + 99)) atTop (𝓝 (0 / (0 + 99))) :=
        hE_lim.div (hE_lim.add tendsto_const_nhds) (by norm_num)
      change Tendsto (fun t ↦ figE t / (figE t + 99)) atTop (𝓝 0)
      simpa using hdiv
    simpa [figW] using hU_lim

end

end Papers.arxiv_2602_03738
