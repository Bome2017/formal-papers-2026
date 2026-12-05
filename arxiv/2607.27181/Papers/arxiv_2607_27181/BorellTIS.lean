module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_27181.GaussianLSI

/-!
# Borell–TIS Inequality for Maxima of i.i.d. Gaussians (`arXiv:2607.27181`)

This module proves the Borell–TIS lower-tail concentration inequality for the maximum of `m`
i.i.d. centered Gaussian random variables (Supplementary Lemma 1 of
Mazzoncini–Defienne–Alléaume–Gigan, `arXiv:2607.27181`), strictly under standard Lean axioms,
by combining the Herbst bound from `Papers/arxiv_2607_27181/GaussianLSI.lean` with LogSumExp
smoothing and algebraic clipping.

## Main results

* `borell_tis_max_gaussian` (Supplementary Lemma 1, `supp:lemma:Borel-Tis`,
  `main.tex:1014-1021`): for `m ≥ 1`, `σ > 0`, i.i.d. `X_i ~ N(0, σ²)`, and `t > 0`,
  `P(max_i X_i - E[max_i X_i] < -t) ≤ exp (-t² / (2 σ²))`.
-/

public section

namespace Papers.arxiv_2607_27181

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

/-! ### Smooth approximation of `max_i x_i` via LogSumExp and algebraic clipping -/

private lemma continuous_finset_sup'_apply {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) :
    Continuous (fun x : Fin m → ℝ ↦ s.sup' hs x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a t ha ht ih =>
    have h : (fun x : Fin m → ℝ ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) x) =
        fun x ↦ max (x a) (t.sup' ht x) := by
      ext x; exact Finset.sup'_cons ht x
    rw [h]
    exact (continuous_apply a).max ih

/-- Smooth algebraic clip `clip R u = u / √(1 + (u / R)²)`. -/
private noncomputable def smoothClip (R u : ℝ) : ℝ :=
  u / Real.sqrt (1 + (u / R) ^ 2)

/-- LogSumExp smooth approximation of `max_i x_i`. -/
private noncomputable def logSumExp {m : ℕ} (β : ℝ) (x : Fin m → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ i : Fin m, Real.exp (β * x i))

private lemma hasDerivAt_smoothClip {R : ℝ} (hR : 0 < R) (u : ℝ) :
    HasDerivAt (smoothClip R)
      (1 / ((1 + (u / R) ^ 2) * Real.sqrt (1 + (u / R) ^ 2))) u := by
  have h1pos : 0 < 1 + (u / R) ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + (u / R) ^ 2) := Real.sqrt_pos.mpr h1pos
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + (s / R) ^ 2) (2 * u / R ^ 2) u := by
    have hd : HasDerivAt (fun s : ℝ ↦ s / R) (1 / R) u := (hasDerivAt_id' u).div_const R
    have hpow : HasDerivAt (fun s : ℝ ↦ (s / R) ^ 2) (2 * (u / R) * (1 / R)) u := by
      convert hd.pow 2 using 1
      norm_num
    refine ((hasDerivAt_const u (1 : ℝ)).add hpow).congr_deriv ?_
    field_simp [hR.ne']
    ring
  have hden : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + (s / R) ^ 2))
      ((2 * u / R ^ 2) / (2 * Real.sqrt (1 + (u / R) ^ 2))) u := by
    have hrpow : HasDerivAt ((fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) ∘ fun s : ℝ ↦ 1 + (s / R) ^ 2)
        ((1 / 2 : ℝ) * (1 + (u / R) ^ 2) ^ ((1 / 2 : ℝ) - 1) * (2 * u / R ^ 2)) u :=
      (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1pos.ne')).comp u hinner
    have heq : (fun s : ℝ ↦ Real.sqrt (1 + (s / R) ^ 2)) =
        (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) ∘ fun s : ℝ ↦ 1 + (s / R) ^ 2 := by
      ext s; exact Real.sqrt_eq_rpow _
    rw [heq]
    refine hrpow.congr_deriv ?_
    have hneg : (1 + (u / R) ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 + (u / R) ^ 2))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hneg]
    field_simp [hR.ne', hsq_pos.ne']
  have hq := (hasDerivAt_id' u).div hden hsq_pos.ne'
  have hfun : smoothClip R = (fun s : ℝ ↦ s) / fun s : ℝ ↦ Real.sqrt (1 + (s / R) ^ 2) := rfl
  rw [hfun]
  refine hq.congr_deriv ?_
  field_simp [hR.ne', h1pos.ne', hsq_pos.ne']
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (R ^ 2 + u ^ 2) / R ^ 2)]
  field_simp [hR.ne']
  ring

private lemma contDiff_smoothClip {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (smoothClip R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_smoothClip hR u).differentiableAt, ?_⟩
  have hder : deriv (smoothClip R) =
      fun u ↦ 1 / ((1 + (u / R) ^ 2) * Real.sqrt (1 + (u / R) ^ 2)) :=
    funext fun u ↦ (hasDerivAt_smoothClip hR u).deriv
  rw [hder]
  have hpos : ∀ u : ℝ, (1 + (u / R) ^ 2) * Real.sqrt (1 + (u / R) ^ 2) ≠ 0 := fun u ↦
    mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  exact continuous_const.div (by fun_prop) hpos

private lemma abs_smoothClip_le_radius {R : ℝ} (hR : 0 < R) (u : ℝ) :
    |smoothClip R u| ≤ R := by
  have h1pos : 0 < 1 + (u / R) ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + (u / R) ^ 2) := Real.sqrt_pos.mpr h1pos
  rw [smoothClip, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
  have hsq : |u| ^ 2 ≤ (R * Real.sqrt (1 + (u / R) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1pos.le, sq_abs]
    have : R ^ 2 * (1 + (u / R) ^ 2) = R ^ 2 + u ^ 2 := by field_simp [hR.ne']
    nlinarith [sq_nonneg R]
  nlinarith [abs_nonneg u, mul_nonneg hR.le hsq_pos.le]

private lemma abs_smoothClip_le_abs {R : ℝ} (u : ℝ) : |smoothClip R u| ≤ |u| := by
  have h1ge : 1 ≤ Real.sqrt (1 + (u / R) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (u / R)])
  rw [smoothClip, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one h1ge)]
  exact div_le_self (abs_nonneg u) h1ge

private lemma maxFin_bounds_lse {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (x : Fin m → ℝ) :
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x ≤ logSumExp β x ∧
      logSumExp β x ≤
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x + Real.log (m : ℝ) / β := by
  set M := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
  set S := ∑ i : Fin m, Real.exp (β * x i)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
  have hlow : Real.exp (β * M) ≤ S := by
    change Real.exp (β * Finset.univ.sup' _ x) ≤ S
    rw [hi0]
    exact Finset.single_le_sum (f := fun i : Fin m ↦ Real.exp (β * x i))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hhigh : S ≤ (m : ℝ) * Real.exp (β * M) := by
    calc S ≤ ∑ _i : Fin m, Real.exp (β * M) :=
          Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) hβ.le)
         _ = (m : ℝ) * Real.exp (β * M) := by
           simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · have hlog := Real.log_le_log (Real.exp_pos _) hlow
    rw [Real.log_exp] at hlog
    dsimp only [logSumExp]
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rw [one_div]
    have : β⁻¹ * (β * M) = M := by field_simp [hβ.ne']
    linarith
  · have hlog := Real.log_le_log hS_pos hhigh
    rw [Real.log_mul hm_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [logSumExp]
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rw [one_div]
    have : β⁻¹ * (Real.log (m : ℝ) + β * M) = M + Real.log (m : ℝ) / β := by
      field_simp [hβ.ne']; ring
    linarith

private lemma contDiff_logSumExp {m : ℕ} (hm : 0 < m) (β : ℝ) :
    ContDiff ℝ 1 (logSumExp (m := m) β) := by
  have hsum : ContDiff ℝ 1 (fun x : Fin m → ℝ ↦ ∑ i : Fin m, Real.exp (β * x i)) :=
    ContDiff.sum fun i _ ↦
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i))
  have hpos : ∀ x : Fin m → ℝ, ∑ i : Fin m, Real.exp (β * x i) ≠ 0 := fun x ↦
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
  exact contDiff_const.mul (hsum.log hpos)

private lemma partDeriv_logSumExp {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (i : Fin m) (x : Fin m → ℝ) :
    partDeriv (logSumExp β) i x =
      Real.exp (β * x i) / ∑ j : Fin m, Real.exp (β * x j) := by
  have hS_pos : 0 < ∑ j : Fin m, Real.exp (β * x j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hcomp : HasDerivAt (fun s : ℝ ↦ logSumExp β (Function.update x i s))
      (partDeriv (logSumExp β) i x) (x i) := by
    have hupd := hasDerivAt_update x i (x i)
    have hd : HasFDerivAt (logSumExp β) (fderiv ℝ (logSumExp β) x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact ((contDiff_logSumExp hm β).differentiable one_ne_zero x).hasFDerivAt
    exact hd.comp_hasDerivAt (x i) hupd
  have hdirect : HasDerivAt (fun s : ℝ ↦ logSumExp β (Function.update x i s))
      (Real.exp (β * x i) / ∑ j : Fin m, Real.exp (β * x j)) (x i) := by
    have hterm : ∀ j : Fin m, HasDerivAt (fun s : ℝ ↦ Real.exp (β * Function.update x i s j))
        (if j = i then β * Real.exp (β * x i) else 0) (x i) := by
      intro j
      by_cases hj : j = i
      · subst hj
        have hfn : (fun s : ℝ ↦ Real.exp (β * Function.update x j s j)) =
            fun s ↦ Real.exp (β * s) := by ext s; simp
        rw [hfn, ite_eq_left rfl]
        convert ((hasDerivAt_id' (x j)).const_mul β).exp using 1; ring
      · have hfn : (fun s : ℝ ↦ Real.exp (β * Function.update x i s j)) =
            fun _ ↦ Real.exp (β * x j) := by ext s; simp [hj]
        rw [hfn, ite_eq_right hj]
        exact hasDerivAt_const (x i) _
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    have hsum_val : (∑ j : Fin m, if j = i then β * Real.exp (β * x i) else 0) =
        β * Real.exp (β * x i) := by simp
    rw [hsum_val] at hsum
    have hlog := hsum.log (by simpa only [Function.update_eq_self] using hS_pos.ne')
    have hmul := hlog.const_mul (1 / β)
    refine hmul.congr_deriv ?_
    have hupd_self : (∑ j : Fin m, Real.exp (β * Function.update x i (x i) j)) =
        ∑ j : Fin m, Real.exp (β * x j) := by simp
    rw [hupd_self]
    field_simp [hβ.ne', hS_pos.ne']
  exact hcomp.unique hdirect

/-- The centered maximum of `m` i.i.d. standard Gaussians has sub-Gaussian MGF with parameter
`1`. -/
private lemma hasSubgaussianMGF_max_stdPi {m : ℕ} (hm : 0 < m) :
    let M : (Fin m → ℝ) → ℝ := fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
    HasSubgaussianMGF (fun x ↦ M x - ∫ y, M y ∂(stdPi m)) 1 (stdPi m) := by
  intro M
  have hM_cont : Continuous M :=
    continuous_finset_sup'_apply Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hM_abs : ∀ x : Fin m → ℝ, |M x| ≤ ‖x‖ := fun x ↦ by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
    change |Finset.univ.sup' _ x| ≤ ‖x‖
    rw [hi0]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x i0
  have hM_exp_int : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (M x - ∫ y, M y ∂(stdPi m))))
      (stdPi m) := fun t ↦ by
    refine ((integrable_exp_mul_norm_stdPi m |t|).const_mul
      (Real.exp (|t| * |∫ y, M y ∂(stdPi m)|))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : |M x - ∫ y, M y ∂(stdPi m)| ≤ ‖x‖ + |∫ y, M y ∂(stdPi m)| :=
      le_trans (abs_sub _ _) (by linarith [hM_abs x])
    calc t * (M x - ∫ y, M y ∂(stdPi m)) ≤ |t * (M x - ∫ y, M y ∂(stdPi m))| := le_abs_self _
         _ = |t| * |M x - ∫ y, M y ∂(stdPi m)| := abs_mul _ _
         _ ≤ |t| * (‖x‖ + |∫ y, M y ∂(stdPi m)|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
         _ = |t| * |∫ y, M y ∂(stdPi m)| + |t| * ‖x‖ := by ring
  refine ⟨hM_exp_int, ?_⟩
  intro t
  simp only [mgf, NNReal.coe_one, one_mul]
  -- Step 1: For fixed `β > 0`, send clip radius `R = k + 1 → ∞`.
  have hlse_mgf : ∀ {β : ℝ} (hβ : 0 < β),
      (∫ x, Real.exp (t * (logSumExp β x - ∫ y, logSumExp β y ∂(stdPi m))) ∂(stdPi m)) ≤
        Real.exp (t ^ 2 / 2) := by
    intro β hβ
    have hlse_cd : ContDiff ℝ 1 (logSumExp (m := m) β) := contDiff_logSumExp hm β
    have hlse_abs : ∀ x : Fin m → ℝ, |logSumExp β x| ≤ ‖x‖ + Real.log (m : ℝ) / β := fun x ↦ by
      have hb := maxFin_bounds_lse hm hβ x
      have hlog_nn : 0 ≤ Real.log (m : ℝ) / β :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) hβ.le
      rw [abs_le]
      exact ⟨by linarith [neg_le_of_abs_le (hM_abs x), hb.1],
        by linarith [le_of_abs_le (hM_abs x), hb.2]⟩
    let g_seq : ℕ → (Fin m → ℝ) → ℝ := fun k x ↦ smoothClip ((k : ℝ) + 1) (logSumExp β x)
    have hg_pt : ∀ x, Tendsto (fun k : ℕ ↦ g_seq k x) atTop (𝓝 (logSumExp β x)) := fun x ↦ by
      dsimp only [g_seq, smoothClip]
      have hzero : Tendsto (fun k : ℕ ↦ logSumExp β x / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (logSumExp β x)).comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp [Nat.cast_add]
      have hden : Tendsto (fun k : ℕ ↦ Real.sqrt (1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2))
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (hzero.pow 2)
        have h2 : Tendsto (Real.sqrt ∘ fun k : ℕ ↦ 1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2)
            atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp h1
        rw [Real.sqrt_one] at h2
        exact h2
      have hdiv := (tendsto_const_nhds (x := logSumExp β x)).div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hmean_tend :
        Tendsto (fun k : ℕ ↦ ∫ y, g_seq k y ∂(stdPi m)) atTop
          (𝓝 (∫ y, logSumExp β y ∂(stdPi m))) :=
      tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ ‖y‖ + Real.log (m : ℝ) / β)
        (fun k ↦ ((contDiff_smoothClip (by positivity : (0 : ℝ) < (k : ℝ) + 1)).continuous.comp
          hlse_cd.continuous).aestronglyMeasurable)
        ((integrable_norm_stdPi m).add (integrable_const _))
        (fun k ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact le_trans (abs_smoothClip_le_abs _) (hlse_abs y))
        (ae_of_all _ hg_pt)
    set K := ∫ y, (‖y‖ + Real.log (m : ℝ) / β) ∂(stdPi m)
    have hK : ∀ k : ℕ, |∫ y, g_seq k y ∂(stdPi m)| ≤ K := fun k ↦
      le_trans abs_integral_le_integral_abs
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((integrable_norm_stdPi m).add (integrable_const _))
          (ae_of_all _ fun y ↦ le_trans (abs_smoothClip_le_abs _) (hlse_abs y)))
    have hmgf_k : ∀ k : ℕ,
        (∫ x, Real.exp (t * (g_seq k x - ∫ y, g_seq k y ∂(stdPi m))) ∂(stdPi m)) ≤
          Real.exp (t ^ 2 / 2) := by
      intro k
      have hR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcd : ContDiff ℝ 1 (g_seq k) := (contDiff_smoothClip hR).comp hlse_cd
      have hgrad_k : ∀ x, ∑ i : Fin m, (partDeriv (g_seq k) i x) ^ 2 ≤ 1 := by
        intro x
        set c' := 1 / ((1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2) *
          Real.sqrt (1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2))
        have hpd : ∀ i : Fin m, partDeriv (g_seq k) i x = c' * partDeriv (logSumExp β) i x :=
          fun i ↦ partDeriv_comp_hasDerivAt (hasDerivAt_smoothClip hR (logSumExp β x))
            (hlse_cd.differentiable one_ne_zero x) i
        have hc'_le : c' ^ 2 ≤ 1 := by
          have h1ge : 1 ≤ 1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2 := by
            linarith [sq_nonneg (logSumExp β x / ((k : ℝ) + 1))]
          have hsqge : 1 ≤ Real.sqrt (1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2) :=
            Real.one_le_sqrt.mpr h1ge
          have hdenge : 1 ≤ (1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2) *
              Real.sqrt (1 + (logSumExp β x / ((k : ℝ) + 1)) ^ 2) := by nlinarith
          have hc'0 : 0 ≤ c' := by positivity
          have hc'1 : c' ≤ 1 := div_le_one_of_le₀ hdenge (by positivity)
          nlinarith
        have hsum_lse : ∑ i : Fin m, (partDeriv (logSumExp β) i x) ^ 2 ≤ 1 := by
          have hS_pos : 0 < ∑ j : Fin m, Real.exp (β * x j) :=
            Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          calc ∑ i : Fin m, (partDeriv (logSumExp β) i x) ^ 2
                ≤ ∑ i : Fin m, partDeriv (logSumExp β) i x := Finset.sum_le_sum fun i _ ↦ by
                  rw [partDeriv_logSumExp hm hβ i x]
                  have hw0 : 0 ≤ Real.exp (β * x i) / ∑ j : Fin m, Real.exp (β * x j) := by
                    positivity
                  have hw1 : Real.exp (β * x i) / ∑ j : Fin m, Real.exp (β * x j) ≤ 1 :=
                    (div_le_one hS_pos).mpr
                      (Finset.single_le_sum (f := fun j : Fin m ↦ Real.exp (β * x j))
                        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))
                  nlinarith
               _ = (∑ i : Fin m, Real.exp (β * x i)) / ∑ j : Fin m, Real.exp (β * x j) := by
                  simp_rw [partDeriv_logSumExp hm hβ]; rw [Finset.sum_div]
               _ = 1 := div_self hS_pos.ne'
        calc ∑ i : Fin m, (partDeriv (g_seq k) i x) ^ 2
              = c' ^ 2 * ∑ i : Fin m, (partDeriv (logSumExp β) i x) ^ 2 := by
                simp_rw [hpd, mul_pow, ← Finset.mul_sum]
             _ ≤ 1 * 1 := mul_le_mul hc'_le hsum_lse
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
             _ = 1 := one_mul 1
      exact herbst_mgf_le hcd hR.le (fun x ↦ abs_smoothClip_le_radius hR _) hgrad_k t
    have hexp_tend :
        Tendsto (fun k : ℕ ↦
          ∫ x, Real.exp (t * (g_seq k x - ∫ y, g_seq k y ∂(stdPi m))) ∂(stdPi m))
          atTop
          (𝓝 (∫ x, Real.exp (t * (logSumExp β x - ∫ y, logSumExp β y ∂(stdPi m))) ∂(stdPi m))) :=
      tendsto_integral_of_dominated_convergence
        (bound := fun x ↦ Real.exp (|t| * (Real.log (m : ℝ) / β + K)) * Real.exp (|t| * ‖x‖))
        (fun k ↦ by
          have hc : Continuous (g_seq k) :=
            (contDiff_smoothClip (by positivity : (0 : ℝ) < (k : ℝ) + 1)).continuous.comp
              hlse_cd.continuous
          fun_prop)
        ((integrable_exp_mul_norm_stdPi m |t|).const_mul _)
        (fun k ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : |g_seq k x - ∫ y, g_seq k y ∂(stdPi m)| ≤
              ‖x‖ + Real.log (m : ℝ) / β + K := by
            have := abs_sub (g_seq k x) (∫ y, g_seq k y ∂(stdPi m))
            linarith [abs_smoothClip_le_abs (R := (k : ℝ) + 1) (logSumExp β x), hlse_abs x, hK k]
          calc t * (g_seq k x - ∫ y, g_seq k y ∂(stdPi m))
                ≤ |t * (g_seq k x - ∫ y, g_seq k y ∂(stdPi m))| := le_abs_self _
               _ = |t| * |g_seq k x - ∫ y, g_seq k y ∂(stdPi m)| := abs_mul _ _
               _ ≤ |t| * (‖x‖ + Real.log (m : ℝ) / β + K) :=
                 mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
               _ = |t| * (Real.log (m : ℝ) / β + K) + |t| * ‖x‖ := by ring)
        (ae_of_all _ fun x ↦
          Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul ((hg_pt x).sub hmean_tend)))
    exact le_of_tendsto hexp_tend (Eventually.of_forall hmgf_k)
  -- Step 2: Send `β = k + 1 → ∞` to pass from `logSumExp β` to `M`.
  have hβ_pt : ∀ x, Tendsto (fun k : ℕ ↦ logSumExp ((k : ℝ) + 1) x) atTop (𝓝 (M x)) := fun x ↦ by
    have hzero : Tendsto (fun k : ℕ ↦ Real.log (m : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (Real.log (m : ℝ))).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp [Nat.cast_add]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hzero)
      (fun k ↦ (maxFin_bounds_lse hm (by positivity : (0 : ℝ) < (k : ℝ) + 1) x).1)
      (fun k ↦ (maxFin_bounds_lse hm (by positivity : (0 : ℝ) < (k : ℝ) + 1) x).2)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlse_abs_unif : ∀ (k : ℕ) (x : Fin m → ℝ),
      |logSumExp ((k : ℝ) + 1) x| ≤ ‖x‖ + Real.log (m : ℝ) := fun k x ↦ by
    have hb := maxFin_bounds_lse hm (by positivity : (0 : ℝ) < (k : ℝ) + 1) x
    have hdiv : Real.log (m : ℝ) / ((k : ℝ) + 1) ≤ Real.log (m : ℝ) :=
      div_le_self hlogm_nn (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [abs_le]
    exact ⟨by linarith [neg_le_of_abs_le (hM_abs x), hb.1],
      by linarith [le_of_abs_le (hM_abs x), hb.2]⟩
  have hmean_tend2 :
      Tendsto (fun k : ℕ ↦ ∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m)) atTop
        (𝓝 (∫ y, M y ∂(stdPi m))) :=
    tendsto_integral_of_dominated_convergence
      (bound := fun y ↦ ‖y‖ + Real.log (m : ℝ))
      (fun k ↦ (contDiff_logSumExp hm ((k : ℝ) + 1)).continuous.aestronglyMeasurable)
      ((integrable_norm_stdPi m).add (integrable_const _))
      (fun k ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hlse_abs_unif k y)
      (ae_of_all _ hβ_pt)
  set K2 := ∫ y, (‖y‖ + Real.log (m : ℝ)) ∂(stdPi m)
  have hK2 : ∀ k : ℕ, |∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m)| ≤ K2 := fun k ↦
    le_trans abs_integral_le_integral_abs
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_norm_stdPi m).add (integrable_const _))
        (ae_of_all _ fun y ↦ hlse_abs_unif k y))
  have hexp_tend2 :
      Tendsto (fun k : ℕ ↦
        ∫ x, Real.exp (t * (logSumExp ((k : ℝ) + 1) x -
          ∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m))) ∂(stdPi m))
        atTop
        (𝓝 (∫ x, Real.exp (t * (M x - ∫ y, M y ∂(stdPi m))) ∂(stdPi m))) :=
    tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ Real.exp (|t| * (Real.log (m : ℝ) + K2)) * Real.exp (|t| * ‖x‖))
      (fun k ↦ by
        have hc : Continuous (logSumExp (m := m) ((k : ℝ) + 1)) :=
          (contDiff_logSumExp hm ((k : ℝ) + 1)).continuous
        fun_prop)
      ((integrable_exp_mul_norm_stdPi m |t|).const_mul _)
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : |logSumExp ((k : ℝ) + 1) x - ∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m)| ≤
            ‖x‖ + Real.log (m : ℝ) + K2 := by
          have := abs_sub (logSumExp ((k : ℝ) + 1) x) (∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m))
          linarith [hlse_abs_unif k x, hK2 k]
        calc t * (logSumExp ((k : ℝ) + 1) x - ∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m))
              ≤ |t * (logSumExp ((k : ℝ) + 1) x -
                ∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m))| := le_abs_self _
             _ = |t| * |logSumExp ((k : ℝ) + 1) x -
                ∫ y, logSumExp ((k : ℝ) + 1) y ∂(stdPi m)| := abs_mul _ _
             _ ≤ |t| * (‖x‖ + Real.log (m : ℝ) + K2) :=
               mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
             _ = |t| * (Real.log (m : ℝ) + K2) + |t| * ‖x‖ := by ring)
      (ae_of_all _ fun x ↦
        Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ((hβ_pt x).sub hmean_tend2)))
  exact le_of_tendsto hexp_tend2
    (Eventually.of_forall fun k ↦ hlse_mgf (by positivity : (0 : ℝ) < (k : ℝ) + 1))

/-! ### Supplementary Lemma 1: Borell–TIS inequality -/

/-- **Borell–TIS inequality** for the maximum of `m` i.i.d. centered Gaussian random variables
(Supplementary Lemma 1, `supp:lemma:Borel-Tis`, `main.tex:1014-1021`).

For `m ≥ 1`, `σ > 0`, and i.i.d. random variables `X : Fin m → Ω → ℝ` with
`X i ~ N(0, σ²)` on a probability space `(Ω, P)`, setting `Y ω = max_i X i ω`, every `t > 0`
satisfies `P(Y - E[Y] < -t) ≤ exp (-t² / (2 σ²))`. -/
theorem borell_tis_max_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {t : ℝ} (ht : 0 < t) :
    let Y : Ω → ℝ := fun ω ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω)
    P.real {ω | Y ω - ∫ ω', Y ω' ∂P < -t} ≤ Real.exp (-(t ^ 2) / (2 * σ ^ 2)) := by
  intro Y
  set M : (Fin m → ℝ) → ℝ := fun x ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
  have hM_cont : Continuous M :=
    continuous_finset_sup'_apply Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hX_map : P.map (fun ω i ↦ X i ω) = (stdPi m).map (fun x : Fin m → ℝ ↦ σ • x) := by
    have hpi : P.map (fun ω i ↦ X i ω) =
        Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)).mp hindep]
      congr 1
      funext i
      exact (hlaw i).map_eq
    rw [hpi]
    have hscale : (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) =
        (gaussianReal 0 1).map (fun r : ℝ ↦ σ * r) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply Subtype.ext; simp
    have hpi_map : (stdPi m).map (fun (x : Fin m → ℝ) (i : Fin m) ↦ σ * x i) =
        Measure.pi (fun _ : Fin m ↦ (gaussianReal 0 1).map (fun r : ℝ ↦ σ * r)) :=
      stdPi_map_pi (f := fun _ r ↦ σ * r) fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
    rw [show (fun x : Fin m → ℝ ↦ σ • x) = fun x i ↦ σ * x i from rfl, hpi_map, hscale]
  have hM_scale : ∀ x : Fin m → ℝ, M (σ • x) = σ * M x := fun x ↦ by
    change Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ σ * x i) =
      σ * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) hσ.le
    · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
      rw [hi0]
      exact Finset.le_sup' (fun i ↦ σ * x i) (Finset.mem_univ i0)
  have hX_aemeas : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have hEY : (∫ ω', Y ω' ∂P) = σ * ∫ x, M x ∂(stdPi m) := by
    have h1 : (∫ ω', Y ω' ∂P) = ∫ x, M x ∂(P.map (fun ω i ↦ X i ω)) :=
      (integral_map hX_aemeas hM_cont.aestronglyMeasurable).symm
    rw [h1, hX_map, integral_map (by fun_prop) hM_cont.aestronglyMeasurable]
    simp_rw [hM_scale]
    rw [integral_const_mul]
  have hmeas_set : MeasurableSet {x : Fin m → ℝ | M x - ∫ ω', Y ω' ∂P < -t} :=
    measurableSet_lt (hM_cont.measurable.sub measurable_const) measurable_const
  have hprob_eq : P.real {ω | Y ω - ∫ ω', Y ω' ∂P < -t} =
      (stdPi m).real {x | M x - ∫ y, M y ∂(stdPi m) < -(t / σ)} := by
    have hpre1 : P.real {ω | Y ω - ∫ ω', Y ω' ∂P < -t} =
        (P.map (fun ω i ↦ X i ω)).real {x | M x - ∫ ω', Y ω' ∂P < -t} := by
      rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hX_aemeas hmeas_set]
      rfl
    rw [hpre1, hX_map, Measure.real, Measure.real, Measure.map_apply (by fun_prop) hmeas_set]
    congr 2
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hM_scale, hEY]
    constructor
    · intro h
      have h1 : σ * (M x - ∫ y, M y ∂(stdPi m)) < -t := by linarith
      have h2 := (lt_div_iff₀' hσ).mpr h1
      linarith [neg_div σ t]
    · intro h
      have h1 : M x - ∫ y, M y ∂(stdPi m) < (-t) / σ := by linarith [neg_div σ t]
      have h2 := (lt_div_iff₀' hσ).mp h1
      linarith
  have hsubg := (hasSubgaussianMGF_max_stdPi hm).neg
  have htail := hsubg.measure_ge_le (ε := t / σ) (div_nonneg ht.le hσ.le)
  have hmono : (stdPi m).real {x | M x - ∫ y, M y ∂(stdPi m) < -(t / σ)} ≤
      (stdPi m).real {x | t / σ ≤ -(M x - ∫ y, M y ∂(stdPi m))} := by
    refine measureReal_mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  rw [hprob_eq]
  refine le_trans hmono ?_
  convert htail using 1
  congr 1
  simp only [NNReal.coe_one]
  field_simp [hσ.ne']

end Papers.arxiv_2607_27181
