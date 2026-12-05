module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Papers.arxiv_2610_17349.GramPowerDerivatives
public import Papers.arxiv_2610_17349.UniformDistribution

import PaperLib.NumberTheory.Equidistribution.WeylCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2610_17349.UniformDistributionCriteria

/-!
# Uniform Distribution and Continuous Uniform Distribution of $t_u^n$ (Theorem 4 and Corollary 5)

This module defines the $n$-th power `gramPow n u = (gram u) ^ n` of the Gram function $t_u$ and
proves the paper's final two main results:

1. **Theorem 4** (`isUDModOne_gramPow`, and `isEquidistributedModOne_gramPow` on the shared
   `Real.IsEquidistributedModOne` carrier): for every integer $n \ge 1$, the sequence
   $\{t_k^n\}_{k=1}^\infty$ is uniformly distributed modulo one (`thm:gramunifdist`).
2. **Corollary 5** (`isCUDModOne_gramPow`): for every integer $n \ge 1$, the function
   $u \mapsto t_u^n$ is continuously uniformly distributed modulo one (`prop:gramcontunifdist`).

## Main declarations

- `Papers.arxiv_2610_17349.gramPow`, `Papers.arxiv_2610_17349.gramPow_def`.
- `Papers.arxiv_2610_17349.isUDModOne_iff_isEquidistributedModOne`.
- `Papers.arxiv_2610_17349.isUDModOne_gramPow_affine`.
- `Papers.arxiv_2610_17349.isUDModOne_gramPow` (**Theorem 4**).
- `Papers.arxiv_2610_17349.isEquidistributedModOne_gramPow` (**Theorem 4**, canonical carrier).
- `Papers.arxiv_2610_17349.isCUDModOne_gramPow` (**Corollary 5**).

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 1 (`thm:gramunifdist`, line 206; `prop:gramcontunifdist`, line 212):
  `isUDModOne_gramPow`, `isCUDModOne_gramPow`.
- Section 2 (`Proof of Theorem 4`, lines 390–426; `Proof of Corollary 5`, lines 428–430):
  application of Kuipers–Niederreiter Ch. 1, Theorems 3.5 and 9.6 to `gramPow n`.
- Section 4 (`Using AI and Lean`, lines 518–534): `gramPow`, `theorem4`, `corollary5`.
-/

open Asymptotics Filter MeasureTheory Real Set

namespace Papers.arxiv_2610_17349

public section

/-! ### Definition and measurability of $t_u^n$ -/

/-- The $n$-th power $t_u^n$ of the Gram function (`gramPow`). -/
@[expose] noncomputable def gramPow (n : ℕ) (u : ℝ) : ℝ :=
  (gram u) ^ n

@[simp]
theorem gramPow_def (n : ℕ) (u : ℝ) : gramPow n u = (gram u) ^ n := rfl

private lemma gram_eq_of_lt_threshold {u : ℝ} (hu : u < gramThreshold) :
    gram u = Classical.arbitrary ℝ := by
  rw [gram_def]
  have hnot : ((u - 1) * Real.pi) ∉ RiemannSiegel.theta '' Ici (7 : ℝ) := by
    rintro ⟨t, ht, hteq⟩
    have hmono : RiemannSiegel.theta 7 ≤ RiemannSiegel.theta t :=
      strictMonoOn_theta_Ici_seven.monotoneOn le_rfl ht ht
    have hlt : (u - 1) * Real.pi < RiemannSiegel.theta 7 := by
      rw [gramThreshold_def] at hu
      have h1 : u - 1 < RiemannSiegel.theta 7 / Real.pi := by linarith
      exact (lt_div_iff₀ Real.pi_pos).mp h1
    linarith
  unfold Function.invFunOn
  split_ifs with hex
  · exact False.elim (hnot hex)
  · rfl

private lemma measurable_gram : Measurable gram := by
  refine measurable_of_Ioi fun y ↦ ?_
  have h1 : MeasurableSet (Ioi gramThreshold ∩ gram ⁻¹' Ioi y) :=
    (contDiffOn_gram.continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi).measurableSet
  have h2 : MeasurableSet ({gramThreshold} ∩ gram ⁻¹' Ioi y) :=
    ((Set.finite_singleton gramThreshold).inter_of_left _).measurableSet
  have h3 : MeasurableSet (Iio gramThreshold ∩ gram ⁻¹' Ioi y) := by
    have heq : Iio gramThreshold ∩ gram ⁻¹' Ioi y =
        if y < Classical.arbitrary ℝ then Iio gramThreshold else ∅ := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_preimage, mem_Ioi]
      by_cases hlt : u < gramThreshold
      · rw [gram_eq_of_lt_threshold hlt]
        by_cases hy : y < Classical.arbitrary ℝ <;> simp [hlt, hy]
      · by_cases hy : y < Classical.arbitrary ℝ <;> simp [hlt, hy]
    rw [heq]
    split_ifs <;> simp
  have hunion : gram ⁻¹' Ioi y =
      (Ioi gramThreshold ∩ gram ⁻¹' Ioi y) ∪
      (({gramThreshold} ∩ gram ⁻¹' Ioi y) ∪ (Iio gramThreshold ∩ gram ⁻¹' Ioi y)) := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_singleton_iff, mem_Iio, mem_preimage, mem_union]
    rcases lt_trichotomy u gramThreshold with hlt | heq | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
  rw [hunion]
  exact h1.union (h2.union h3)

private lemma measurable_gramPow (n : ℕ) : Measurable (gramPow n) :=
  measurable_gram.pow_const n

/-! ### Bridge to `Real.IsEquidistributedModOne` -/

/-- Equivalence between `IsUDModOne` and `PaperLib`'s `Real.IsEquidistributedModOne`. -/
theorem isUDModOne_iff_isEquidistributedModOne (x : ℕ → ℝ) :
    IsUDModOne x ↔ Real.IsEquidistributedModOne x := by
  constructor
  · intro hx
    have hw := weyl_of_isUDModOne hx
    refine Real.isEquidistributedModOne_of_tendsto_stdExp fun h hh ↦ ?_
    have hne : (h : ℤ) ≠ 0 := by omega
    have hlim := hw (h : ℤ) hne
    refine hlim.congr fun N ↦ ?_
    rw [one_div, Int.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [CircleMethod.stdExp_def]
    congr 1
    push_cast
    ring
  · intro hx
    refine isUDModOne_of_weyl fun h hh ↦ ?_
    have hlim := (Real.isEquidistributedModOne_iff_tendsto_stdExp_int x).mp hx h hh
    refine hlim.congr fun N ↦ ?_
    rw [one_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [CircleMethod.stdExp_def]
    congr 1
    push_cast
    ring

/-! ### Affine rescalings of $t_u^n$ and Theorem 4 -/

private lemma iteratedDeriv_comp_const_mul_add {g : ℝ → ℝ} {b a x : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ m g (b * x + a)) :
    iteratedDeriv m (fun y : ℝ ↦ g (b * y + a)) x = b ^ m * iteratedDeriv m g (b * x + a) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : (fun y : ℝ ↦ iteratedDeriv m (fun z : ℝ ↦ g (b * z + a)) y) =ᶠ[nhds x]
        fun y : ℝ ↦ b ^ m * iteratedDeriv m g (b * y + a) := by
      obtain ⟨s, hs, hcs⟩ := hg.contDiffOn (m := m + 1) le_rfl (by simp)
      obtain ⟨u, hus, hu_open, hxu⟩ := mem_nhds_iff.mp hs
      have haff_cont : Continuous (fun y : ℝ ↦ b * y + a) :=
        (continuous_const.mul continuous_id).add continuous_const
      filter_upwards [haff_cont.continuousAt.preimage_mem_nhds (hu_open.mem_nhds hxu)] with y hy
      have hy_at : ContDiffAt ℝ (m + 1) g (b * y + a) :=
        hcs.contDiffAt (mem_nhds_iff.mpr ⟨u, hus, hu_open, hy⟩)
      exact ih (hy_at.of_le (Nat.cast_le.mpr (Nat.le_succ m)))
    have hdiff_m : DifferentiableAt ℝ (iteratedDeriv m g) (b * x + a) := by
      have hg' := hg
      rw [← contDiffWithinAt_univ] at hg'
      simpa [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
        hg'.differentiableWithinAt_iteratedDerivWithin
          (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (by simp)
    have haff_deriv : HasDerivAt (fun y : ℝ ↦ b * y + a) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).add_const a
    have hcomp : HasDerivAt (fun y : ℝ ↦ iteratedDeriv m g (b * y + a))
        (deriv (iteratedDeriv m g) (b * x + a) * b) x := by
      change HasDerivAt ((iteratedDeriv m g) ∘ (fun y : ℝ ↦ b * y + a))
        (deriv (iteratedDeriv m g) (b * x + a) * b) x
      exact hdiff_m.hasDerivAt.comp x haff_deriv
    rw [hev.deriv_eq, deriv_const_mul _ hcomp.differentiableAt, hcomp.deriv, pow_succ']
    ring

private lemma tendsto_gramPow_iteratedDeriv_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n (gramPow n)) atTop (nhds 0) := by
  have hlo := isLittleO_iteratedDeriv_gram_pow_n hn
  have hmain : Tendsto (fun u : ℝ ↦ (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n)
      atTop (nhds 0) := by
    have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hdiv : Tendsto (fun u : ℝ ↦ 2 * Real.pi / Real.log u) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog
    have hpow : Tendsto (fun u : ℝ ↦ (2 * Real.pi / Real.log u) ^ n) atTop (nhds 0) := by
      simpa [zero_pow (Nat.ne_of_gt hn)] using hdiv.pow n
    simpa using hpow.const_mul (n.factorial : ℝ)
  have hdiff : Tendsto (fun u : ℝ ↦
      iteratedDeriv n (gramPow n) u - (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n)
      atTop (nhds 0) :=
    hlo.trans_tendsto hmain
  simpa using hdiff.add hmain

private lemma tendsto_mul_abs_iteratedDeriv_gramPow_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun u : ℝ ↦ u * |iteratedDeriv n (gramPow n) u|) atTop atTop := by
  have hlo := (isLittleO_iteratedDeriv_gram_pow_n hn).def (by norm_num : (0 : ℝ) < 1 / 2)
  have hpow_log := (Real.isLittleO_pow_log_id_atTop (n := n + 1)).def zero_lt_one
  have hgrowth : Tendsto (fun u : ℝ ↦
      (1 / 2 : ℝ) * ((n.factorial : ℝ) * (2 * Real.pi) ^ n) * (u / Real.log u ^ n))
      atTop atTop := by
    have hc : 0 < (1 / 2 : ℝ) * ((n.factorial : ℝ) * (2 * Real.pi) ^ n) := by positivity
    have hlog_atTop : Tendsto (fun u : ℝ ↦
        (1 / 2 : ℝ) * ((n.factorial : ℝ) * (2 * Real.pi) ^ n) * Real.log u) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hc
    refine tendsto_atTop_mono' atTop ?_ hlog_atTop
    filter_upwards [hpow_log, eventually_gt_atTop (1 : ℝ)] with u hpl hu1
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hlog_pos : 0 < Real.log u := Real.log_pos hu1
    dsimp only [id] at hpl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hlog_pos (n + 1)),
      abs_of_pos hu_pos, one_mul] at hpl
    have hle : Real.log u ≤ u / Real.log u ^ n := by
      rw [le_div_iff₀ (pow_pos hlog_pos n)]
      calc
        Real.log u * Real.log u ^ n = Real.log u ^ (n + 1) := (pow_succ' _ _).symm
        _ ≤ u := hpl
    exact mul_le_mul_of_nonneg_left hle hc.le
  refine tendsto_atTop_mono' atTop ?_ hgrowth
  filter_upwards [hlo, eventually_gt_atTop (Real.exp 1)] with u hu he
  have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) he
  have hlog_gt1 : 1 < Real.log u := by
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log u := zero_lt_one.trans hlog_gt1
  let M : ℝ := (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n
  have hM_pos : 0 < M := by dsimp [M]; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hM_pos] at hu
  have hu' : |iteratedDeriv n (gramPow n) u - M| ≤ (1 / 2) * M := hu
  have h1 : (1 / 2) * M ≤ iteratedDeriv n (gramPow n) u := by
    have := (abs_le.mp hu').1
    linarith
  have h2 : (1 / 2) * M ≤ |iteratedDeriv n (gramPow n) u| :=
    le_trans h1 (le_abs_self _)
  calc
    (1 / 2 : ℝ) * ((n.factorial : ℝ) * (2 * Real.pi) ^ n) * (u / Real.log u ^ n)
        = u * ((1 / 2) * M) := by
          dsimp [M]
          rw [div_pow]
          ring
    _ ≤ u * |iteratedDeriv n (gramPow n) u| := by gcongr

/-- For any $n \ge 1$, $b > 0$, and $a \ge 0$, the sequence $\{t_{bk + a}^n\}_{k=1}^\infty$ is
uniformly distributed modulo one. -/
theorem isUDModOne_gramPow_affine {n : ℕ} (hn : 1 ≤ n) {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    IsUDModOne (fun k : ℕ ↦ gramPow n (b * (k : ℝ) + a)) := by
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (eventually_iteratedDeriv_gram_pow_succ_neg hn)
  let U₀ : ℝ := max (max gramThreshold 1) U₁ + 1
  have hU₀_gt_thresh : gramThreshold < U₀ := by
    dsimp [U₀]
    linarith [le_max_left gramThreshold 1, le_max_left (max gramThreshold 1) U₁]
  have hU₀_ge_U₁ : U₁ ≤ U₀ := by
    dsimp [U₀]
    linarith [le_max_right (max gramThreshold 1) U₁]
  let x₀ : ℝ := max 1 ((U₀ - a) / b + 1)
  have hx₀_ge_one : 1 ≤ x₀ := le_max_left 1 _
  have hmap : ∀ x ∈ Ici x₀, U₀ ≤ b * x + a := by
    intro x hx
    rw [mem_Ici] at hx
    have hx' : (U₀ - a) / b + 1 ≤ x := le_trans (le_max_right 1 _) hx
    have hmul : U₀ - a ≤ x * b := (div_le_iff₀ hb).mp (by linarith)
    linarith [mul_comm b x]
  let f : ℝ → ℝ := fun x ↦ gramPow n (b * x + a)
  have hgram_n : ContDiffOn ℝ n (gramPow n) (Ioi gramThreshold) :=
    (contDiffOn_gram_pow n).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgram_contAt : ∀ u : ℝ, gramThreshold < u → ContDiffAt ℝ n (gramPow n) u := fun u hu ↦
    hgram_n.contDiffAt (Ioi_mem_nhds hu)
  have hf_smooth : ContDiffOn ℝ n f (Ici x₀) := by
    have haff : ContDiff ℝ n (fun x : ℝ ↦ b * x + a) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact hgram_n.comp haff.contDiffOn fun x hx ↦
      lt_of_lt_of_le hU₀_gt_thresh (hmap x hx)
  have hanti_gramPow : AntitoneOn (iteratedDeriv n (gramPow n)) (Ici U₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici U₀) ?_ ?_ ?_
    · have hcont_ioi : ContinuousOn (iteratedDeriv n (gramPow n)) (Ioi gramThreshold) :=
        (hgram_n.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioi.uniqueDiffOn).congr
          fun u hu ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hu).symm
      exact hcont_ioi.mono fun u hu ↦ lt_of_lt_of_le hU₀_gt_thresh hu
    · intro u hu
      rw [interior_Ici] at hu
      have hcu : ContDiffAt ℝ (n + 1) (gramPow n) u :=
        ((contDiffOn_gram_pow n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (Ioi_mem_nhds (lt_trans hU₀_gt_thresh hu))
      rw [← contDiffWithinAt_univ] at hcu
      have hdiff_n : DifferentiableAt ℝ (iteratedDeriv n (gramPow n)) u := by
        simpa [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
          hcu.differentiableWithinAt_iteratedDerivWithin
            (Nat.cast_lt.mpr (Nat.lt_succ_self n)) (by simp)
      exact hdiff_n.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [← iteratedDeriv_succ]
      exact (hU₁ u (le_trans hU₀_ge_U₁ hu.le)).le
  have hf_mono : MonotoneOn (iteratedDeriv n f) (Ici x₀) ∨
      AntitoneOn (iteratedDeriv n f) (Ici x₀) := by
    refine Or.inr fun x hx y hy hxy ↦ ?_
    change iteratedDeriv n (fun z : ℝ ↦ gramPow n (b * z + a)) y ≤
      iteratedDeriv n (fun z : ℝ ↦ gramPow n (b * z + a)) x
    rw [iteratedDeriv_comp_const_mul_add
        (hgram_contAt _ (lt_of_lt_of_le hU₀_gt_thresh (hmap y hy))),
      iteratedDeriv_comp_const_mul_add
        (hgram_contAt _ (lt_of_lt_of_le hU₀_gt_thresh (hmap x hx)))]
    have hbn : 0 ≤ b ^ n := by positivity
    have hle := hanti_gramPow (hmap x hx) (hmap y hy) (by nlinarith)
    exact mul_le_mul_of_nonneg_left hle hbn
  have haff_atTop : Tendsto (fun x : ℝ ↦ b * x + a) atTop atTop :=
    (tendsto_id.const_mul_atTop hb).atTop_add tendsto_const_nhds
  have hf_tendsto : Tendsto (iteratedDeriv n f) atTop (nhds 0) := by
    have h1 : iteratedDeriv n f =ᶠ[atTop]
        fun x : ℝ ↦ b ^ n * iteratedDeriv n (gramPow n) (b * x + a) := by
      filter_upwards [eventually_ge_atTop x₀] with x hx
      change iteratedDeriv n (fun z : ℝ ↦ gramPow n (b * z + a)) x = _
      exact iteratedDeriv_comp_const_mul_add
        (hgram_contAt _ (lt_of_lt_of_le hU₀_gt_thresh (hmap x hx)))
    rw [tendsto_congr' h1]
    simpa using ((tendsto_gramPow_iteratedDeriv_zero hn).comp haff_atTop).const_mul (b ^ n)
  have hf_mul_tendsto : Tendsto (fun x : ℝ ↦ x * |iteratedDeriv n f x|) atTop atTop := by
    have hbase := (tendsto_mul_abs_iteratedDeriv_gramPow_atTop hn).comp haff_atTop
    have hscaled : Tendsto (fun x : ℝ ↦
        (b ^ n / (2 * b)) * ((b * x + a) * |iteratedDeriv n (gramPow n) (b * x + a)|))
        atTop atTop :=
      hbase.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hscaled
    filter_upwards [eventually_ge_atTop (max x₀ (a / b))] with x hx
    have hx_x₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx_ab : a / b ≤ x := le_trans (le_max_right _ _) hx
    have hx_nonneg : 0 ≤ x := le_trans (div_nonneg ha hb.le) hx_ab
    have hx_pos : 0 < x := by linarith [hx₀_ge_one, hx_x₀, hx_nonneg]
    have ha_le_bx : a ≤ b * x := by
      have hxb := (div_le_iff₀ hb).mp hx_ab
      linarith [mul_comm b x]
    have hbx_add_le : b * x + a ≤ 2 * b * x := by linarith
    have hiter : iteratedDeriv n f x = b ^ n * iteratedDeriv n (gramPow n) (b * x + a) := by
      change iteratedDeriv n (fun z : ℝ ↦ gramPow n (b * z + a)) x = _
      exact iteratedDeriv_comp_const_mul_add
        (hgram_contAt _ (lt_of_lt_of_le hU₀_gt_thresh (hmap x hx_x₀)))
    rw [hiter, abs_mul, abs_of_pos (pow_pos hb n)]
    have habs_nn : 0 ≤ |iteratedDeriv n (gramPow n) (b * x + a)| := abs_nonneg _
    calc
      (b ^ n / (2 * b)) * ((b * x + a) * |iteratedDeriv n (gramPow n) (b * x + a)|)
          ≤ (b ^ n / (2 * b)) * ((2 * b * x) * |iteratedDeriv n (gramPow n) (b * x + a)|) := by
            gcongr
      _ = x * (b ^ n * |iteratedDeriv n (gramPow n) (b * x + a)|) := by
            field_simp [hb.ne']
  have heq_seq : (fun k : ℕ ↦ gramPow n (b * (k : ℝ) + a)) = fun k : ℕ ↦ f (k : ℝ) := rfl
  rw [heq_seq]
  exact isUDModOne_of_iteratedDeriv hn hf_smooth hf_mono hf_tendsto hf_mul_tendsto

/-- **Theorem 4 (`thm:gramunifdist`)**: For every integer $n \ge 1$, the sequence
$\{t_k^n\}_{k=1}^\infty$ is uniformly distributed modulo one. -/
theorem isUDModOne_gramPow {n : ℕ} (hn : 1 ≤ n) :
    IsUDModOne (fun k : ℕ ↦ gramPow n (k : ℝ)) := by
  have h := isUDModOne_gramPow_affine hn zero_lt_one le_rfl
  simpa only [one_mul, add_zero] using h

/-- **Theorem 4 (`thm:gramunifdist`)**, stated on `PaperLib`'s canonical
`Real.IsEquidistributedModOne` predicate. -/
theorem isEquidistributedModOne_gramPow {n : ℕ} (hn : 1 ≤ n) :
    Real.IsEquidistributedModOne (fun k : ℕ ↦ gramPow n (k : ℝ)) :=
  (isUDModOne_iff_isEquidistributedModOne _).mp (isUDModOne_gramPow hn)

/-! ### Continuous uniform distribution of $t_u^n$ (Corollary 5) -/

/-- **Corollary 5 (`prop:gramcontunifdist`)**: For every integer $n \ge 1$, the function
$u \mapsto t_u^n$ is continuously uniformly distributed modulo one. -/
theorem isCUDModOne_gramPow {n : ℕ} (hn : 1 ≤ n) :
    IsCUDModOne (gramPow n) := by
  refine isCUDModOne_of_ae_shift_and_dilate (measurable_gramPow n) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have h := isUDModOne_gramPow_affine hn zero_lt_one ht.1
    simpa only [one_mul] using h
  · have hne0 : ∀ᵐ t : ℝ ∂(volume.restrict (Ico (0 : ℝ) 1)), t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ico, hne0] with t ht ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have h := isUDModOne_gramPow_affine hn ht_pos le_rfl
    simpa only [mul_comm, add_zero] using h

end

end Papers.arxiv_2610_17349
