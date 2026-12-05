module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26970.AutonomousSystem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Singular Meridian Asymptotics, Regularity, and ODE Identities

This module establishes the asymptotic, $C^1$ regularity, $C^{0,\frac{1}{2n-1}}$ slope
Hölder regularity, and reparametrized ODE identity for the unperturbed singular meridian
$r(t) = R(s(t))$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_26970.odeTimeBound`, `Papers.arxiv_2607_26970.odePhaseInv`,
  `Papers.arxiv_2607_26970.odeGamma`: the inverse slope function $s(t)$ on $(-T, T)$ and the
  explicit leading constant $\gamma = (a^{-1} \lambda 2^{n-1} (2n - 1))^{1/(2n - 1)}$.
* `Papers.arxiv_2607_26970.odeTime_asymp`, `Papers.arxiv_2607_26970.odePhaseInv_asymp`,
  `Papers.arxiv_2607_26970.exists_holder_odePhaseInv`: the fractional-power asymptotics
  $t(s) = a \lambda^{-1} 2^{-(n-1)} (2n-1)^{-1} s^{2n-1} + o(s^{2n-1})$, inverse asymptotic
  $s(t) = \gamma \mathrm{sgn}(t) |t|^{1/(2n-1)} + o(|t|^{1/(2n-1)})$, and global
  $C^{0,1/(2n-1)}$ Hölder regularity of $s$ on $[-\eta, \eta]$.
* `Papers.arxiv_2607_26970.singularMeridian`, `Papers.arxiv_2607_26970.singularFactorA`,
  `Papers.arxiv_2607_26970.singularMapB`, `Papers.arxiv_2607_26970.odeScriptB`:
  the unperturbed $C^1$ meridian $r(t) = R(s(t))$, its transport coefficients $A(t), B(t)$,
  and the ODE identity $\mathcal{A}(s)^{n-1} \mathcal{B}'(s) = \lambda t'(s)$.

## Source correspondence

* Section 3.2: `odeTime_asymp`, `odePhaseInv_asymp`.
* Section 3.3: `hasDerivAt_singularMeridian`,
  `contDiffOn_singularMeridian`, `le_singularMeridian`, `singularFactorA_mem_Ico`.
* Section 3.4:
  `odeScriptA_pow_mul_deriv_odeScriptB`, `exists_holder_odePhaseInv`.
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace Papers.arxiv_2607_26970

/-! ### Singular inverse phase `s(t)` and fractional-power asymptotics -/

/-- Radius `T > 0` of the symmetric time interval `(-T, T)` on which `odeTime` admits a continuous
inverse `s(t)`. -/
def odeTimeBound (n : ℕ) (a lam : ℝ) : ℝ :=
  min (-odeTime n a lam (-odeDelta n a lam / 2)) (odeTime n a lam (odeDelta n a lam / 2))

/-- Positivity of `odeTimeBound` for `2 ≤ n`, `0 < a`, and `0 < lam`. -/
theorem odeTimeBound_pos {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    0 < odeTimeBound n a lam := by
  set δ := odeDelta n a lam
  have hδ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hsm := strictMonoOn_odeTime hn ha hlam
  have hlt1 : odeTime n a lam (-δ / 2) < odeTime n a lam 0 :=
    hsm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hlt2 : odeTime n a lam 0 < odeTime n a lam (δ / 2) :=
    hsm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [hsol.t_zero] at hlt1 hlt2
  exact lt_min (by linarith) hlt2

/-- Inverse slope function `s(t)` inverting `odeTime n a lam` on `[-odeTimeBound, odeTimeBound]`. -/
def odePhaseInv (n : ℕ) (a lam : ℝ) : ℝ → ℝ :=
  iccInv (odeTime n a lam) (-odeDelta n a lam / 2) (odeDelta n a lam / 2)

/-- Leading constant `γ = (a⁻¹ * lam * 2^(n - 1) * (2n - 1))^(1 / (2n - 1))` in the singular
slope asymptotic. -/
def odeGamma (n : ℕ) (a lam : ℝ) : ℝ :=
  (a⁻¹ * lam * (2 : ℝ) ^ (n - 1) * ((2 * n - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ))

/-- Positivity of `odeGamma` for `2 ≤ n`, `0 < a`, and `0 < lam`. -/
theorem odeGamma_pos {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    0 < odeGamma n a lam := by
  have hn' : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - 1)
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem odeTime_strictMonoOn_half (n : ℕ) (a lam : ℝ)
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    StrictMonoOn (odeTime n a lam) (Set.Icc (-odeDelta n a lam / 2) (odeDelta n a lam / 2)) := by
  have hδ := odeDelta_pos hn ha hlam
  exact (strictMonoOn_odeTime hn ha hlam).mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem odeTime_continuousOn_half (n : ℕ) (a lam : ℝ)
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    ContinuousOn (odeTime n a lam) (Set.Icc (-odeDelta n a lam / 2) (odeDelta n a lam / 2)) := by
  have hδ := odeDelta_pos hn ha hlam
  exact (isODESystemSolution_odeTime_odeRadius hn ha hlam).contDiffOn_t.continuousOn.mono
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem odeTime_mem_half_Ioo {n : ℕ} {a lam t : ℝ}
    (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    t ∈ Set.Ioo (odeTime n a lam (-odeDelta n a lam / 2))
      (odeTime n a lam (odeDelta n a lam / 2)) :=
  ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1 |>.trans_eq' (neg_neg _),
    ht.2.trans_le (min_le_right _ _)⟩

/-- `odePhaseInv n a lam 0 = 0`. -/
@[simp]
theorem odePhaseInv_zero {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    odePhaseInv n a lam 0 = 0 := by
  have hδ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hmem : (0 : ℝ) ∈ Set.Icc (-odeDelta n a lam / 2) (odeDelta n a lam / 2) :=
    ⟨by linarith, by linarith⟩
  have h := iccInv_apply (by linarith : -odeDelta n a lam / 2 < odeDelta n a lam / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)
    hmem
  simpa [odePhaseInv, hsol.t_zero] using h

/-- `odeTime (odePhaseInv t) = t` on `[-odeTimeBound, odeTimeBound]`. -/
theorem odeTime_odePhaseInv {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Icc (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    odeTime n a lam (odePhaseInv n a lam t) = t := by
  have hδ := odeDelta_pos hn ha hlam
  exact apply_iccInv (by linarith : -odeDelta n a lam / 2 < odeDelta n a lam / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)
    ⟨(neg_le_neg (min_le_left _ _)).trans ht.1 |>.trans_eq' (neg_neg _),
      ht.2.trans (min_le_right _ _)⟩

/-- `odePhaseInv (odeTime s) = s` on `[-odeDelta / 2, odeDelta / 2]`. -/
theorem odePhaseInv_odeTime {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Icc (-odeDelta n a lam / 2) (odeDelta n a lam / 2)) :
    odePhaseInv n a lam (odeTime n a lam s) = s := by
  have hδ := odeDelta_pos hn ha hlam
  exact iccInv_apply (by linarith : -odeDelta n a lam / 2 < odeDelta n a lam / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)
    hs

/-- `odePhaseInv` maps `(-odeTimeBound, odeTimeBound)` into `(-odeDelta / 2, odeDelta / 2)`. -/
theorem odePhaseInv_mem_Ioo {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    odePhaseInv n a lam t ∈ Set.Ioo (-odeDelta n a lam / 2) (odeDelta n a lam / 2) := by
  have hδ := odeDelta_pos hn ha hlam
  exact iccInv_mem_Ioo (by linarith : -odeDelta n a lam / 2 < odeDelta n a lam / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)
    (odeTime_mem_half_Ioo ht)

/-- Global continuity of `odePhaseInv`. -/
theorem continuous_odePhaseInv {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    Continuous (odePhaseInv n a lam) := by
  have hδ := odeDelta_pos hn ha hlam
  exact continuous_iccInv (by linarith : -odeDelta n a lam / 2 < odeDelta n a lam / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)

/-- Strict monotonicity of `odePhaseInv` on `(-odeTimeBound, odeTimeBound)`. -/
theorem strictMonoOn_odePhaseInv {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    StrictMonoOn (odePhaseInv n a lam)
      (Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) := by
  have hδ := odeDelta_pos hn ha hlam
  exact (strictMonoOn_iccInv_Icc (by linarith : -odeDelta n a lam / 2 < odeDelta n a lam / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam)
    (odeTime_strictMonoOn_half n a lam hn ha hlam)).mono
    fun t ht ↦ Set.Ioo_subset_Icc_self (odeTime_mem_half_Ioo ht)

/-- `odePhaseInv` is `C^∞` on `(-odeTimeBound, odeTimeBound) \ {0}` with derivative
`1 / deriv (odeTime n a lam) (odePhaseInv t)`. -/
theorem contDiffAt_odePhaseInv_of_ne_zero {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam))
    (ht0 : t ≠ 0) :
    ContDiffAt ℝ ∞ (odePhaseInv n a lam) t ∧
      HasDerivAt (odePhaseInv n a lam) (deriv (odeTime n a lam) (odePhaseInv n a lam t))⁻¹ t := by
  set δ := odeDelta n a lam
  have hδ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hs_mem := odePhaseInv_mem_Ioo hn ha hlam ht
  have hs_full : odePhaseInv n a lam t ∈ Set.Ioo (-δ) δ :=
    ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
  have hs0 : odePhaseInv n a lam t ≠ 0 := by
    intro h0
    have heq := odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self ht)
    rw [h0, hsol.t_zero] at heq
    exact ht0 heq.symm
  have hd_t := hsol.hasDerivAt_t (odePhaseInv n a lam t) hs_full
  have hpos := odeTime_deriv_pos_of_ne_zero hn ha hlam hs_full hs0
  have hd_t' : HasDerivAt (odeTime n a lam)
      (deriv (odeTime n a lam) (odePhaseInv n a lam t)) (odePhaseInv n a lam t) := by
    rw [hd_t.deriv]; exact hd_t
  have hcd_t := hsol.contDiffOn_t.contDiffAt (isOpen_Ioo.mem_nhds hs_full)
  have hy := odeTime_mem_half_Ioo ht
  refine ⟨contDiffAt_iccInv (by linarith : -δ / 2 < δ / 2)
      (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)
      hy hd_t' hpos.ne' hcd_t, ?_⟩
  exact hasDerivAt_iccInv (by linarith : -δ / 2 < δ / 2)
    (odeTime_continuousOn_half n a lam hn ha hlam) (odeTime_strictMonoOn_half n a lam hn ha hlam)
    hy hd_t' hpos.ne'

private theorem tendsto_odeTime_deriv_ratio (n : ℕ) (a lam : ℝ)
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    Filter.Tendsto
      (fun s ↦ odeTimeRHS n a lam s (odeRadius n a lam s) /
        (a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) * s ^ (2 * (n - 1))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hA := odeScriptA_isLittleO_sq hn ha hlam
  have hA_div : Filter.Tendsto (fun s : ℝ ↦ odeScriptA n a lam s / (s ^ 2 / 2))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h1 := hA.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun s : ℝ ↦ 2 * ((odeScriptA n a lam s - s ^ 2 / 2) / s ^ 2) + 1)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * 0 + 1)) :=
      (tendsto_const_nhds.mul (h1.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
    have h2' : Filter.Tendsto (fun s : ℝ ↦ 2 * ((odeScriptA n a lam s - s ^ 2 / 2) / s ^ 2) + 1)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by simpa using h2
    refine h2'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    field_simp; ring
  have hA_tend : Filter.Tendsto (fun s ↦ odeScriptA n a lam s) (nhds 0) (nhds 0) := by
    have := hA.bound (show (0 : ℝ) < 1 by norm_num)
    have h0 : Filter.Tendsto (fun s : ℝ ↦ odeScriptA n a lam s - s ^ 2 / 2) (nhds 0) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [this, Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.2 hε)] with s hs1 hs2
      have hs_lt : |s| < √ε := by simpa [Real.dist_eq] using hs2
      have hsq_lt : s ^ 2 < ε := by
        calc
          s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          _ < (√ε) ^ 2 := pow_lt_pow_left₀ hs_lt (abs_nonneg s) (by norm_num)
          _ = ε := Real.sq_sqrt hε.le
      calc
        dist (odeScriptA n a lam s - s ^ 2 / 2) 0
          = ‖odeScriptA n a lam s - s ^ 2 / 2‖ := by rw [Real.dist_eq, sub_zero, Real.norm_eq_abs]
        _ ≤ 1 * ‖s ^ 2‖ := hs1
        _ = s ^ 2 := by rw [one_mul, Real.norm_of_nonneg (sq_nonneg s)]
        _ < ε := hsq_lt
    simpa using h0.add (((continuous_pow 2).div_const 2).tendsto 0)
  have hden : Filter.Tendsto
      (fun s : ℝ ↦ lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hsub : Filter.Tendsto (fun s : ℝ ↦ lam - odeScriptA n a lam s ^ (n - 1))
        (nhds 0) (nhds (lam - (0 : ℝ) ^ (n - 1))) :=
      tendsto_const_nhds.sub (hA_tend.pow (n - 1))
    have hsub' : Filter.Tendsto (fun s : ℝ ↦ lam - odeScriptA n a lam s ^ (n - 1))
        (nhds 0) (nhds lam) := by simpa [zero_pow (by omega : n - 1 ≠ 0)] using hsub
    have hrpow : Filter.Tendsto (fun s : ℝ ↦ (1 + s ^ 2) ^ ((3 : ℝ) / 2)) (nhds 0) (nhds 1) := by
      have hc : Continuous (fun s : ℝ ↦ (1 + s ^ 2) ^ ((3 : ℝ) / 2)) :=
        (continuous_const.add (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)
      simpa using hc.tendsto 0
    have hmul : Filter.Tendsto
        (fun s : ℝ ↦ (lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))
        (nhds 0) (nhds (lam * 1)) := hsub'.mul hrpow
    have hdiv : Filter.Tendsto
        (fun s : ℝ ↦ lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2)))
        (nhds 0) (nhds (lam / (lam * 1))) :=
      tendsto_const_nhds.div hmul (by simpa using hlam.ne')
    have hdiv1 : Filter.Tendsto
        (fun s : ℝ ↦ lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2)))
        (nhds 0) (nhds 1) := by simpa [div_self hlam.ne'] using hdiv
    exact hdiv1.mono_left nhdsWithin_le_nhds
  have hprod : Filter.Tendsto
      (fun s : ℝ ↦ (odeScriptA n a lam s / (s ^ 2 / 2)) ^ (n - 1) *
        (lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 : ℝ) ^ (n - 1) * 1)) :=
    (hA_div.pow (n - 1)).mul hden
  have hprod1 : Filter.Tendsto
      (fun s : ℝ ↦ (odeScriptA n a lam s / (s ^ 2 / 2)) ^ (n - 1) *
        (lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by simpa using hprod
  refine hprod1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have hAeq : radialFactorOfRadius a s (odeRadius n a lam s) = odeScriptA n a lam s :=
    (odeScriptA_def n a lam s).symm
  rw [odeTimeRHS_def, hAeq, div_pow]
  have ha_ne := ha.ne'; have hlam_ne := hlam.ne'
  calc
    odeScriptA n a lam s ^ (n - 1) / (s ^ 2 / 2) ^ (n - 1) *
        (lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2)))
      = odeScriptA n a lam s ^ (n - 1) / (s ^ (2 * (n - 1)) * (2 : ℝ)⁻¹ ^ (n - 1)) *
          (lam / ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))) := by
        rw [div_eq_mul_inv (s ^ 2) 2, mul_pow, pow_mul]
    _ = a * odeScriptA n a lam s ^ (n - 1) /
          ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2)) /
          (a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) * s ^ (2 * (n - 1))) := by
        field_simp

/-- Sharp derivative asymptotic `t'(s) = a * lam⁻¹ * 2^(-(n - 1)) * s^(2(n - 1)) + o(s^(2(n - 1)))`
as `s → 0`. -/
theorem odeTime_deriv_asymp {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    (fun s ↦ deriv (odeTime n a lam) s - a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) * s ^ (2 * (n - 1)))
      =o[nhds 0] (fun s ↦ s ^ (2 * (n - 1))) := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hδ := odeDelta_pos hn ha hlam
  set c : ℝ := a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1)
  have hratio := tendsto_odeTime_deriv_ratio n a lam hn ha hlam
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev_ratio : ∀ᶠ s in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      |odeTimeRHS n a lam s (odeRadius n a lam s) / (c * s ^ (2 * (n - 1))) - 1| ≤
        ε / max c 1 := by
    have hmem := Metric.closedBall_mem_nhds (1 : ℝ)
      (div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right c 1)))
    filter_upwards [hratio hmem] with s hs
    have hs' : dist (odeTimeRHS n a lam s (odeRadius n a lam s) /
        (c * s ^ (2 * (n - 1)))) 1 ≤ ε / max c 1 := by
      simpa [c, inv_pow] using hs
    simpa [Real.dist_eq] using hs'
  rw [eventually_nhdsWithin_iff] at hev_ratio
  have h0I : (0 : ℝ) ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam) := ⟨neg_lt_zero.2 hδ, hδ⟩
  filter_upwards [hev_ratio, isOpen_Ioo.mem_nhds h0I] with s hs_ev hsI
  rw [(hsol.hasDerivAt_t s hsI).deriv]
  rcases eq_or_ne s 0 with rfl | hs0
  · have hA0 := odeScriptA_zero hn ha hlam
    have hpow0 : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by omega)
    have hpow2 : (0 : ℝ) ^ (2 * (n - 1)) = 0 := zero_pow (by omega)
    have hAeq0 : radialFactorOfRadius a 0 (odeRadius n a lam 0) = 0 := by
      rw [← odeScriptA_def, hA0]
    rw [odeTimeRHS_def, hAeq0, hpow0, hpow2]
    simp
  · have hc_pos : 0 < c := by positivity
    have hs_pow_pos : 0 < s ^ (2 * (n - 1)) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hs0) (n - 1)
    have hden_ne : c * s ^ (2 * (n - 1)) ≠ 0 := (mul_pos hc_pos hs_pow_pos).ne'
    have hbd := hs_ev (Set.mem_compl_singleton_iff.2 hs0)
    have hsub : odeTimeRHS n a lam s (odeRadius n a lam s) - c * s ^ (2 * (n - 1)) =
        (odeTimeRHS n a lam s (odeRadius n a lam s) / (c * s ^ (2 * (n - 1))) - 1) *
          (c * s ^ (2 * (n - 1))) := by field_simp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_mul,
      abs_of_nonneg (mul_pos hc_pos hs_pow_pos).le, abs_of_nonneg hs_pow_pos.le]
    calc
      |odeTimeRHS n a lam s (odeRadius n a lam s) / (c * s ^ (2 * (n - 1))) - 1| *
          (c * s ^ (2 * (n - 1)))
        ≤ (ε / max c 1) * (c * s ^ (2 * (n - 1))) := mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = ε * (c / max c 1) * s ^ (2 * (n - 1)) := by ring
      _ ≤ ε * 1 * s ^ (2 * (n - 1)) := by
        gcongr
        exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right c 1))).2 (le_max_left c 1)
      _ = ε * s ^ (2 * (n - 1)) := by ring

/-- Integrated time asymptotic `t(s) = a * lam⁻¹ * 2^(-(n - 1)) * (2n - 1)⁻¹ * s^(2n - 1) +
o(s^(2n - 1))` as `s → 0`. -/
theorem odeTime_asymp {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    (fun s ↦ odeTime n a lam s -
      a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) * ((2 * n - 1 : ℕ) : ℝ)⁻¹ * s ^ (2 * n - 1))
      =o[nhds 0] (fun s ↦ s ^ (2 * n - 1)) := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hδ := odeDelta_pos hn ha hlam
  set m : ℕ := 2 * (n - 1)
  have hm1 : m + 1 = 2 * n - 1 := by omega
  set c : ℝ := a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1)
  set f : ℝ → ℝ := fun s ↦ odeTime n a lam s - c * ((m + 1 : ℕ) : ℝ)⁻¹ * s ^ (m + 1)
  have hfd : ∀ s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam),
      HasDerivAt f (deriv (odeTime n a lam) s - c * s ^ m) s := by
    intro s hs
    have hd1 := hsol.hasDerivAt_t s hs
    rw [← hd1.deriv] at hd1
    have hd2 : HasDerivAt (fun τ : ℝ ↦ c * ((m + 1 : ℕ) : ℝ)⁻¹ * τ ^ (m + 1)) (c * s ^ m) s := by
      have := (hasDerivAt_pow (m + 1) s).const_mul (c * ((m + 1 : ℕ) : ℝ)⁻¹)
      convert this using 1
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]; field_simp
    exact hd1.sub hd2
  have hderiv_o := odeTime_deriv_asymp hn ha hlam
  rw [Asymptotics.isLittleO_iff] at hderiv_o ⊢
  intro ε hε
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (hderiv_o hε)
  set ρ := min r (odeDelta n a lam)
  have hρ_pos : 0 < ρ := lt_min hr_pos hδ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with s hs_ball
  have hs_abs : |s| < ρ := by simpa [Real.dist_eq] using hs_ball
  rw [← hm1]
  change ‖f s‖ ≤ ε * ‖s ^ (m + 1)‖
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [f, hsol.t_zero, zero_pow (by omega : m + 1 ≠ 0)]
  · have hs_lt_r : |s| < r := hs_abs.trans_le (min_le_left _ _)
    have hs_lt_δ : |s| < odeDelta n a lam := hs_abs.trans_le (min_le_right _ _)
    have hs_neg_δ : -odeDelta n a lam < s := (neg_lt.mpr (lt_of_le_of_lt (neg_le_abs s) hs_lt_δ))
    have hs_pos_δ : s < odeDelta n a lam := (le_abs_self s).trans_lt hs_lt_δ
    have hs_lo_δ : -odeDelta n a lam < min 0 s :=
      lt_min (neg_lt_zero.2 hδ) (by linarith [abs_lt.1 hs_lt_δ])
    have hs_hi_δ : max 0 s < odeDelta n a lam := max_lt hδ (by linarith [abs_lt.1 hs_lt_δ])
    have h_sub_Ioo : Set.Icc (min 0 s) (max 0 s) ⊆ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam) :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le hs_lo_δ hτ.1, lt_of_le_of_lt hτ.2 hs_hi_δ⟩
    have hmin_lo : -|s| ≤ min 0 s := le_min (neg_nonpos.2 (abs_nonneg s)) (neg_abs_le s)
    have hmax_hi : max 0 s ≤ |s| := max_le (abs_nonneg s) (le_abs_self s)
    have hcont_f : ContinuousOn f (Set.Icc (min 0 s) (max 0 s)) := fun τ hτ ↦
      (hfd τ (h_sub_Ioo hτ)).continuousAt.continuousWithinAt
    have hbound : ∀ τ ∈ Set.Icc (min 0 s) (max 0 s), ‖deriv f τ‖ ≤ ε * |s| ^ m := by
      intro τ hτ
      have hτ_le_s : |τ| ≤ |s| := abs_le.2 ⟨hmin_lo.trans hτ.1, hτ.2.trans hmax_hi⟩
      have hτ_ball : τ ∈ Metric.ball (0 : ℝ) r := by
        simpa [Real.dist_eq] using hτ_le_s.trans_lt hs_lt_r
      have hτ_o : ‖deriv (odeTime n a lam) τ - c * τ ^ m‖ ≤ ε * ‖τ ^ m‖ := hr_ball hτ_ball
      have hτ_deriv : deriv f τ = deriv (odeTime n a lam) τ - c * τ ^ m :=
        (hfd τ (h_sub_Ioo hτ)).deriv
      rw [hτ_deriv]
      refine hτ_o.trans ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg τ) hτ_le_s m) hε.le
    have hf0 : f 0 = 0 := by simp [f, hsol.t_zero, zero_pow (by omega : m + 1 ≠ 0)]
    have hderiv_f : ∀ τ ∈ Set.Icc (min 0 s) (max 0 s),
        HasDerivWithinAt f (deriv f τ) (Set.Icc (min 0 s) (max 0 s)) τ := fun τ hτ ↦ by
      rw [(hfd τ (h_sub_Ioo hτ)).deriv]
      exact (hfd τ (h_sub_Ioo hτ)).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (f' := deriv f) (s := Set.Icc (min 0 s) (max 0 s))
      hderiv_f hbound (convex_Icc _ _)
      (⟨min_le_left 0 s, le_max_left 0 s⟩ : (0 : ℝ) ∈ Set.Icc (min 0 s) (max 0 s))
      (⟨min_le_right 0 s, le_max_right 0 s⟩ : s ∈ Set.Icc (min 0 s) (max 0 s))
    have hnorm_s : ‖s - 0‖ = |s| := by simp [Real.norm_eq_abs]
    have hnorm_f : ‖f s - f 0‖ = ‖f s‖ := by rw [hf0, sub_zero]
    rw [hnorm_f, hnorm_s] at hmvt
    simpa [Real.norm_eq_abs, abs_pow, pow_succ, mul_assoc] using hmvt

/-- Inverse slope asymptotic `s(t) = γ * sgn(t) * |t|^(1 / (2n - 1)) + o(|t|^(1 / (2n - 1)))`
as `t → 0`. -/
theorem odePhaseInv_asymp {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    (fun t ↦ odePhaseInv n a lam t -
      odeGamma n a lam * Real.sign t * |t| ^ ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)))
      =o[nhds 0] (fun t ↦ |t| ^ ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ))) := by
  set m : ℕ := 2 * n - 1
  set α : ℝ := (1 : ℝ) / (m : ℝ)
  have hm_pos : 0 < m := by omega
  have hm_odd : Odd m := ⟨n - 1, by omega⟩
  have hα_pos : 0 < α := by positivity
  set κ : ℝ := a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) * (m : ℝ)⁻¹
  have hκ_pos : 0 < κ := by positivity
  have hγ_pow : (odeGamma n a lam) ^ m = κ⁻¹ := by
    have hbase : 0 ≤ a⁻¹ * lam * (2 : ℝ) ^ (n - 1) * (m : ℝ) := by positivity
    rw [odeGamma, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
    have hmul : ((1 : ℝ) / (m : ℝ)) * (m : ℝ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
    simp only [κ, mul_inv_rev, inv_inv, inv_pow]
    ring
  have ht_o := odeTime_asymp hn ha hlam
  have ht_ratio : Filter.Tendsto (fun s ↦ odeTime n a lam s / (κ * s ^ m))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h1 := ht_o.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun s : ℝ ↦ κ⁻¹ * ((odeTime n a lam s - κ * s ^ m) / s ^ m) + 1)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (κ⁻¹ * 0 + 1)) :=
      (tendsto_const_nhds.mul (h1.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
    have h2' : Filter.Tendsto (fun s : ℝ ↦ κ⁻¹ * ((odeTime n a lam s - κ * s ^ m) / s ^ m) + 1)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by simpa using h2
    refine h2'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hsm_ne : s ^ m ≠ 0 := pow_ne_zero m hs
    have hκ_ne : κ ≠ 0 := hκ_pos.ne'
    simp only [κ]
    field_simp [hsm_ne, hκ_ne]
    ring
  have hs_tend0 : Filter.Tendsto (odePhaseInv n a lam) (nhds 0) (nhds 0) := by
    simpa [odePhaseInv_zero hn ha hlam] using (continuous_odePhaseInv hn ha hlam).tendsto 0
  have hT := odeTimeBound_pos hn ha hlam
  have h0T : (0 : ℝ) ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam) :=
    ⟨neg_lt_zero.2 hT, hT⟩
  have hs_within : Filter.Tendsto (odePhaseInv n a lam)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hs_tend0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0T))
      self_mem_nhdsWithin] with t ht
    intro h0
    have heq := odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self ht.1)
    rw [h0, (isODESystemSolution_odeTime_odeRadius hn ha hlam).t_zero] at heq
    exact ht.2 heq.symm
  have hcomp_ratio := ht_ratio.comp hs_within
  have ht_over_s : Filter.Tendsto (fun t ↦ t / (κ * odePhaseInv n a lam t ^ m))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    refine hcomp_ratio.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0T)] with t htI
    dsimp only [Function.comp_apply]
    rw [odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self htI)]
  have hs_pow_ratio : Filter.Tendsto (fun t ↦ odePhaseInv n a lam t ^ m / (κ⁻¹ * t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hinv : Filter.Tendsto (fun t ↦ (t / (κ * odePhaseInv n a lam t ^ m))⁻¹)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa using ht_over_s.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0T))
      self_mem_nhdsWithin] with t ht
    have hst : odePhaseInv n a lam t ≠ 0 := by
      intro h0
      have heq := odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self ht.1)
      rw [h0, (isODESystemSolution_odeTime_odeRadius hn ha hlam).t_zero] at heq
      exact ht.2 heq.symm
    have ht0 : t ≠ 0 := ht.2
    field_simp
  have h_abs_pow : Filter.Tendsto
      (fun t ↦ (|odePhaseInv n a lam t| / (odeGamma n a lam * |t| ^ α)) ^ m)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have habs : Filter.Tendsto (fun t ↦ |odePhaseInv n a lam t ^ m / (κ⁻¹ * t)|)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds |1|) := hs_pow_ratio.abs
    have habs1 : Filter.Tendsto (fun t ↦ |odePhaseInv n a lam t ^ m / (κ⁻¹ * t)|)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by simpa using habs
    refine habs1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    have hγ_pos := odeGamma_pos hn ha hlam
    have ht_abs_pos : 0 < |t| := abs_pos.2 ht0
    have hrpow_m : (|t| ^ α) ^ m = |t| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_abs_pos.le]
      have hmul : α * (m : ℝ) = 1 := by simp only [α]; field_simp
      rw [hmul, Real.rpow_one]
    rw [div_pow, mul_pow, hγ_pow, hrpow_m, abs_div, abs_pow, abs_mul,
      abs_of_pos (inv_pos.2 hκ_pos)]
  have h_abs_ratio : Filter.Tendsto
      (fun t ↦ |odePhaseInv n a lam t| / (odeGamma n a lam * |t| ^ α))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hr := h_abs_pow.rpow_const (Or.inr (by positivity : (0 : ℝ) < α).le)
    have hr1 : Filter.Tendsto
        (fun t ↦ ((|odePhaseInv n a lam t| / (odeGamma n a lam * |t| ^ α)) ^ m) ^ α)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by simpa using hr
    refine hr1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    have hγ_pos := odeGamma_pos hn ha hlam
    have hnonneg : 0 ≤ |odePhaseInv n a lam t| / (odeGamma n a lam * |t| ^ α) :=
      div_nonneg (abs_nonneg _) (mul_nonneg hγ_pos.le (Real.rpow_nonneg (abs_nonneg _) _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have hmul : (m : ℝ) * α = 1 := by simp only [α]; field_simp [hm_ne]
    rw [hmul, Real.rpow_one]
  have h_signed_ratio : Filter.Tendsto
      (fun t ↦ odePhaseInv n a lam t / (odeGamma n a lam * Real.sign t * |t| ^ α))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    refine h_abs_ratio.congr' ?_
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0T))
      self_mem_nhdsWithin] with t ht
    have hsm := strictMonoOn_odePhaseInv hn ha hlam
    rcases lt_or_gt_of_ne ht.2 with ht_neg | ht_pos
    · have hs_neg : odePhaseInv n a lam t < 0 := by
        simpa [odePhaseInv_zero hn ha hlam] using hsm ht.1 h0T ht_neg
      rw [abs_of_neg hs_neg, Real.sign_of_neg ht_neg]
      ring
    · have hs_pos : 0 < odePhaseInv n a lam t := by
        simpa [odePhaseInv_zero hn ha hlam] using hsm h0T ht.1 ht_pos
      rw [abs_of_pos hs_pos, Real.sign_of_pos ht_pos]
      ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hmem := Metric.closedBall_mem_nhds (1 : ℝ) (div_pos hε (odeGamma_pos hn ha hlam))
  have hev := (eventually_nhdsWithin_iff.1 (h_signed_ratio hmem))
  filter_upwards [hev] with t ht_ev
  rcases eq_or_ne t 0 with rfl | ht0
  · have hα_ne : α ≠ 0 := hα_pos.ne'
    simp [odePhaseInv_zero hn ha hlam, Real.zero_rpow hα_ne]
  · have hbd : |odePhaseInv n a lam t / (odeGamma n a lam * Real.sign t * |t| ^ α) - 1| ≤
        ε / odeGamma n a lam := by
      simpa [Real.dist_eq] using ht_ev (Set.mem_compl_singleton_iff.2 ht0)
    have hγ_pos := odeGamma_pos hn ha hlam
    have hsgn_abs : |Real.sign t| = 1 := by
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · simp [Real.sign_of_neg ht_neg]
      · simp [Real.sign_of_pos ht_pos]
    have hden_ne : odeGamma n a lam * Real.sign t * |t| ^ α ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hγ_pos.ne' ?_) (Real.rpow_pos_of_pos (abs_pos.2 ht0) _).ne'
      rcases lt_or_gt_of_ne ht0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    have hsub : odePhaseInv n a lam t - odeGamma n a lam * Real.sign t * |t| ^ α =
        (odePhaseInv n a lam t / (odeGamma n a lam * Real.sign t * |t| ^ α) - 1) *
          (odeGamma n a lam * Real.sign t * |t| ^ α) := by
      rw [div_sub_one hden_ne, div_mul_cancel₀ _ hden_ne]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_mul, abs_mul, abs_mul,
      abs_of_pos hγ_pos, hsgn_abs, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    calc
      |odePhaseInv n a lam t / (odeGamma n a lam * Real.sign t * |t| ^ α) - 1| *
          (odeGamma n a lam * |t| ^ α)
        ≤ (ε / odeGamma n a lam) * (odeGamma n a lam * |t| ^ α) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = ε * |t| ^ α := by field_simp

/-! ### Singular meridian `r(t) = R(s(t))`, ODE identity, and global Hölder regularity -/

/-- Unperturbed $C^1$ singular meridian `r(t) = odeRadius n a lam (odePhaseInv n a lam t)`. -/
def singularMeridian (n : ℕ) (a lam : ℝ) (t : ℝ) : ℝ :=
  odeRadius n a lam (odePhaseInv n a lam t)

theorem singularMeridian_def (n : ℕ) (a lam t : ℝ) :
    singularMeridian n a lam t = odeRadius n a lam (odePhaseInv n a lam t) := by rfl

/-- Axial transport map `ℬ(s) = t(s) + a * s / √(1 + s^2)` in the slope variable `s`. -/
def odeScriptB (n : ℕ) (a lam s : ℝ) : ℝ :=
  odeTime n a lam s + a * s / √(1 + s ^ 2)

theorem odeScriptB_def (n : ℕ) (a lam s : ℝ) :
    odeScriptB n a lam s = odeTime n a lam s + a * s / √(1 + s ^ 2) := by rfl

/-- Singular radial factor `A(t)` evaluated along `singularMeridian n a lam`. -/
def singularFactorA (n : ℕ) (a lam t : ℝ) : ℝ :=
  meridianFactorA a (singularMeridian n a lam t) (deriv (singularMeridian n a lam) t)

theorem singularFactorA_def (n : ℕ) (a lam t : ℝ) :
    singularFactorA n a lam t =
      meridianFactorA a (singularMeridian n a lam t) (deriv (singularMeridian n a lam) t) := by rfl

/-- Singular axial map `B(t)` evaluated along `singularMeridian n a lam`. -/
def singularMapB (n : ℕ) (a lam t : ℝ) : ℝ :=
  meridianMapB a t (deriv (singularMeridian n a lam) t)

theorem singularMapB_def (n : ℕ) (a lam t : ℝ) :
    singularMapB n a lam t = meridianMapB a t (deriv (singularMeridian n a lam) t) := by rfl

@[simp]
theorem singularMeridian_zero {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    singularMeridian n a lam 0 = a := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  rw [singularMeridian, odePhaseInv_zero hn ha hlam, hsol.R_zero]

/-- Monotonicity lower bound `R(s) ≥ a` for all `s ∈ (-odeDelta n a lam, odeDelta n a lam)`. -/
theorem le_odeRadius {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) :
    a ≤ odeRadius n a lam s := by
  set δ := odeDelta n a lam
  have hδ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have h0I : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hsub : Set.Icc s 0 ⊆ Set.Ioo (-δ) δ :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 hδ⟩
    have hcont : ContinuousOn (odeRadius n a lam) (Set.Icc s 0) :=
      hsol.contDiffOn_R.continuousOn.mono hsub
    have hderiv_nonpos : ∀ τ ∈ Set.Ioo s 0, deriv (odeRadius n a lam) τ ≤ 0 := by
      intro τ hτ
      have hτI := hsub (Set.Ioo_subset_Icc_self hτ)
      rw [(hsol.hasDerivAt_R τ hτI).deriv]
      have ht_nn : 0 ≤ odeTimeRHS n a lam τ (odeRadius n a lam τ) := by
        simpa [(hsol.hasDerivAt_t τ hτI).deriv] using odeTime_deriv_nonneg hn ha hlam hτI
      exact mul_nonpos_of_nonpos_of_nonneg hτ.2.le ht_nn
    have hanti : AntitoneOn (odeRadius n a lam) (Set.Icc s 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s 0) hcont
        (hsol.contDiffOn_R.differentiableOn (by simp) |>.mono (hsub.trans' interior_subset))
        fun τ hτ ↦ hderiv_nonpos τ (by simpa [interior_Icc] using hτ)
    simpa [hsol.R_zero] using hanti ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
  · simp [hsol.R_zero]
  · have hsub : Set.Icc 0 s ⊆ Set.Ioo (-δ) δ :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le (neg_lt_zero.2 hδ) hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
    have hcont : ContinuousOn (odeRadius n a lam) (Set.Icc 0 s) :=
      hsol.contDiffOn_R.continuousOn.mono hsub
    have hderiv_nonneg : ∀ τ ∈ Set.Ioo 0 s, 0 ≤ deriv (odeRadius n a lam) τ := by
      intro τ hτ
      have hτI := hsub (Set.Ioo_subset_Icc_self hτ)
      rw [(hsol.hasDerivAt_R τ hτI).deriv]
      have ht_nn : 0 ≤ odeTimeRHS n a lam τ (odeRadius n a lam τ) := by
        simpa [(hsol.hasDerivAt_t τ hτI).deriv] using odeTime_deriv_nonneg hn ha hlam hτI
      exact mul_nonneg hτ.1.le ht_nn
    have hmono : MonotoneOn (odeRadius n a lam) (Set.Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont
        (hsol.contDiffOn_R.differentiableOn (by simp) |>.mono (hsub.trans' interior_subset))
        fun τ hτ ↦ hderiv_nonneg τ (by simpa [interior_Icc] using hτ)
    simpa [hsol.R_zero] using hmono ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le

theorem hasDerivAt_singularMeridian {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    HasDerivAt (singularMeridian n a lam) (odePhaseInv n a lam t) t := by
  set δ := odeDelta n a lam
  have hδ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  rcases ne_or_eq t 0 with ht0 | rfl
  · have hs_mem := odePhaseInv_mem_Ioo hn ha hlam ht
    have hs_full : odePhaseInv n a lam t ∈ Set.Ioo (-δ) δ :=
      ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hs0 : odePhaseInv n a lam t ≠ 0 := by
      intro h0
      have heq := odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self ht)
      rw [h0, hsol.t_zero] at heq
      exact ht0 heq.symm
    have hdt_pos : 0 < deriv (odeTime n a lam) (odePhaseInv n a lam t) :=
      odeTime_deriv_pos_of_ne_zero hn ha hlam hs_full hs0
    have hd_R := hsol.hasDerivAt_R (odePhaseInv n a lam t) hs_full
    have hd_s := (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam ht ht0).2
    have hcomp : HasDerivAt (singularMeridian n a lam)
        (odePhaseInv n a lam t * odeTimeRHS n a lam (odePhaseInv n a lam t)
          (odeRadius n a lam (odePhaseInv n a lam t)) *
          (deriv (odeTime n a lam) (odePhaseInv n a lam t))⁻¹) t :=
      hd_R.comp t hd_s
    have hrhs_ne : odeTimeRHS n a lam (odePhaseInv n a lam t)
        (odeRadius n a lam (odePhaseInv n a lam t)) ≠ 0 := by
      rw [← (hsol.hasDerivAt_t (odePhaseInv n a lam t) hs_full).deriv]
      exact hdt_pos.ne'
    convert hcomp using 1
    rw [(hsol.hasDerivAt_t (odePhaseInv n a lam t) hs_full).deriv]
    field_simp [hrhs_ne]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [singularMeridian_zero hn ha hlam, odePhaseInv_zero hn ha hlam]
    have hT := odeTimeBound_pos hn ha hlam
    have h0T : (0 : ℝ) ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam) :=
      ⟨neg_lt_zero.2 hT, hT⟩
    have hslope_bound : ∀ τ ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam),
        τ ≠ 0 → |(singularMeridian n a lam τ - a) / τ| ≤ |odePhaseInv n a lam τ| := by
      intro τ hτ hτ0
      set s := odePhaseInv n a lam τ
      have hs_mem := odePhaseInv_mem_Ioo hn ha hlam hτ
      have hs_full : s ∈ Set.Ioo (-δ) δ := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      have hR_tau : singularMeridian n a lam τ = odeRadius n a lam s := rfl
      have hτ_eq : τ = odeTime n a lam s :=
        (odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self hτ)).symm
      have heq_quot : (singularMeridian n a lam τ - a) / τ =
          (odeRadius n a lam s - odeRadius n a lam 0) /
            (odeTime n a lam s - odeTime n a lam 0) := by
        rw [hR_tau, hτ_eq, hsol.R_zero, hsol.t_zero, sub_zero]
      rw [heq_quot]
      rcases lt_or_gt_of_ne hτ0 with hτ_neg | hτ_pos
      · have hs_neg : s < 0 := by
          simpa [odePhaseInv_zero hn ha hlam] using
            strictMonoOn_odePhaseInv hn ha hlam hτ h0T hτ_neg
        have hsub : Set.Icc s 0 ⊆ Set.Ioo (-δ) δ :=
          fun u hu ↦ ⟨lt_of_lt_of_le hs_full.1 hu.1, lt_of_le_of_lt hu.2 hδ⟩
        have hR_cont : ContinuousOn (odeRadius n a lam) (Set.Icc s 0) :=
          hsol.contDiffOn_R.continuousOn.mono hsub
        have ht_cont : ContinuousOn (odeTime n a lam) (Set.Icc s 0) :=
          hsol.contDiffOn_t.continuousOn.mono hsub
        have hR_diff : ∀ u ∈ Set.Ioo s 0, HasDerivAt (odeRadius n a lam)
            (u * odeTimeRHS n a lam u (odeRadius n a lam u)) u :=
          fun u hu ↦ hsol.hasDerivAt_R u (hsub (Set.Ioo_subset_Icc_self hu))
        have ht_diff : ∀ u ∈ Set.Ioo s 0, HasDerivAt (odeTime n a lam)
            (odeTimeRHS n a lam u (odeRadius n a lam u)) u :=
          fun u hu ↦ hsol.hasDerivAt_t u (hsub (Set.Ioo_subset_Icc_self hu))
        have ht_diff_ne : ∀ u ∈ Set.Ioo s 0, odeTimeRHS n a lam u (odeRadius n a lam u) ≠ 0 := by
          intro u hu
          have huI := hsub (Set.Ioo_subset_Icc_self hu)
          rw [← (hsol.hasDerivAt_t u huI).deriv]
          exact (odeTime_deriv_pos_of_ne_zero hn ha hlam huI hu.2.ne).ne'
        obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (odeRadius n a lam) _
          hs_neg hR_cont hR_diff (odeTime n a lam) _ ht_cont ht_diff
        have hc_rhs_ne : odeTimeRHS n a lam c (odeRadius n a lam c) ≠ 0 := ht_diff_ne c hc
        have ht_diff0 : odeTime n a lam 0 - odeTime n a lam s ≠ 0 := by
          have := (strictMonoOn_odeTime hn ha hlam) hs_full ⟨neg_lt_zero.2 hδ, hδ⟩ hs_neg
          linarith
        have hslope_eq : (odeRadius n a lam s - odeRadius n a lam 0) /
            (odeTime n a lam s - odeTime n a lam 0) = c := by
          have hr1 : (odeRadius n a lam 0 - odeRadius n a lam s) /
              (odeTime n a lam 0 - odeTime n a lam s) = c := by
            have h1 := congrArg (· / ((odeTime n a lam 0 - odeTime n a lam s) *
              odeTimeRHS n a lam c (odeRadius n a lam c))) hratio
            field_simp [hc_rhs_ne, ht_diff0] at h1 ⊢
            linarith
          have hneg : (odeRadius n a lam s - odeRadius n a lam 0) /
              (odeTime n a lam s - odeTime n a lam 0) =
              (odeRadius n a lam 0 - odeRadius n a lam s) /
                (odeTime n a lam 0 - odeTime n a lam s) := by
            rw [← neg_sub (odeRadius n a lam 0), ← neg_sub (odeTime n a lam 0), neg_div_neg_eq]
          exact hneg.trans hr1
        rw [hslope_eq, abs_of_neg hc.2, abs_of_neg hs_neg]
        linarith [hc.1]
      · have hs_pos : 0 < s := by
          simpa [odePhaseInv_zero hn ha hlam] using
            strictMonoOn_odePhaseInv hn ha hlam h0T hτ hτ_pos
        have hsub : Set.Icc 0 s ⊆ Set.Ioo (-δ) δ :=
          fun u hu ↦ ⟨lt_of_lt_of_le (neg_lt_zero.2 hδ) hu.1, lt_of_le_of_lt hu.2 hs_full.2⟩
        have hR_cont : ContinuousOn (odeRadius n a lam) (Set.Icc 0 s) :=
          hsol.contDiffOn_R.continuousOn.mono hsub
        have ht_cont : ContinuousOn (odeTime n a lam) (Set.Icc 0 s) :=
          hsol.contDiffOn_t.continuousOn.mono hsub
        have hR_diff : ∀ u ∈ Set.Ioo 0 s, HasDerivAt (odeRadius n a lam)
            (u * odeTimeRHS n a lam u (odeRadius n a lam u)) u :=
          fun u hu ↦ hsol.hasDerivAt_R u (hsub (Set.Ioo_subset_Icc_self hu))
        have ht_diff : ∀ u ∈ Set.Ioo 0 s, HasDerivAt (odeTime n a lam)
            (odeTimeRHS n a lam u (odeRadius n a lam u)) u :=
          fun u hu ↦ hsol.hasDerivAt_t u (hsub (Set.Ioo_subset_Icc_self hu))
        have ht_diff_ne : ∀ u ∈ Set.Ioo 0 s, odeTimeRHS n a lam u (odeRadius n a lam u) ≠ 0 := by
          intro u hu
          have huI := hsub (Set.Ioo_subset_Icc_self hu)
          rw [← (hsol.hasDerivAt_t u huI).deriv]
          exact (odeTime_deriv_pos_of_ne_zero hn ha hlam huI hu.1.ne').ne'
        obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (odeRadius n a lam) _
          hs_pos hR_cont hR_diff (odeTime n a lam) _ ht_cont ht_diff
        have hc_rhs_ne : odeTimeRHS n a lam c (odeRadius n a lam c) ≠ 0 := ht_diff_ne c hc
        have ht_diff0 : odeTime n a lam s - odeTime n a lam 0 ≠ 0 := by
          have := (strictMonoOn_odeTime hn ha hlam) ⟨neg_lt_zero.2 hδ, hδ⟩ hs_full hs_pos
          linarith
        have hslope_eq : (odeRadius n a lam s - odeRadius n a lam 0) /
            (odeTime n a lam s - odeTime n a lam 0) = c := by
          have h1 := congrArg (· / ((odeTime n a lam s - odeTime n a lam 0) *
            odeTimeRHS n a lam c (odeRadius n a lam c))) hratio
          field_simp [hc_rhs_ne, ht_diff0] at h1 ⊢
          linarith
        rw [hslope_eq, abs_of_pos hc.1, abs_of_pos hs_pos]
        exact hc.2.le
    have hs_tend0 : Filter.Tendsto (fun τ ↦ |odePhaseInv n a lam τ|) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds 0) := by
      have hc : Filter.Tendsto (odePhaseInv n a lam) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        simpa [odePhaseInv_zero hn ha hlam] using
          ((continuous_odePhaseInv hn ha hlam).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hc.abs
    refine squeeze_zero_norm' ?_ hs_tend0
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0T), self_mem_nhdsWithin] with
      τ hτI (hτ0 : τ ≠ 0)
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, inv_mul_eq_div]
    exact hslope_bound τ hτI hτ0

/-- Exact `deriv (singularMeridian n a lam) t = odePhaseInv n a lam t` on `(-T, T)`. -/
theorem deriv_singularMeridian {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    deriv (singularMeridian n a lam) t = odePhaseInv n a lam t :=
  (hasDerivAt_singularMeridian hn ha hlam ht).deriv

/-- `singularMeridian n a lam` is `C^1` on `(-odeTimeBound n a lam, odeTimeBound n a lam)`. -/
theorem contDiffOn_singularMeridian {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) :
    ContDiffOn ℝ 1 (singularMeridian n a lam)
      (Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦
      (hasDerivAt_singularMeridian hn ha hlam ht).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuous_odePhaseInv hn ha hlam).continuousOn.congr fun t ht ↦
    deriv_singularMeridian hn ha hlam ht

/-- Lemma `lem:Ra`: `a ≤ singularMeridian n a lam t` on `(-T, T)`. -/
theorem le_singularMeridian {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    a ≤ singularMeridian n a lam t := by
  have hδ := odeDelta_pos hn ha hlam
  have hs := odePhaseInv_mem_Ioo hn ha hlam ht
  exact le_odeRadius hn ha hlam ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Lemma `lem:Ra`: `singularFactorA n a lam t ∈ [0, 1)` on `(-T, T)`. -/
theorem singularFactorA_mem_Ico {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    0 ≤ singularFactorA n a lam t ∧ singularFactorA n a lam t < 1 := by
  have hr := le_singularMeridian hn ha hlam ht
  have hr_pos : 0 < singularMeridian n a lam t := ha.trans_le hr
  have hq : 1 ≤ √(1 + deriv (singularMeridian n a lam) t ^ 2) :=
    Real.one_le_sqrt.2 (by linarith [sq_nonneg (deriv (singularMeridian n a lam) t)])
  have hden_ge : a ≤
      singularMeridian n a lam t * √(1 + deriv (singularMeridian n a lam) t ^ 2) := by
    nlinarith
  have hden_pos : 0 <
      singularMeridian n a lam t * √(1 + deriv (singularMeridian n a lam) t ^ 2) := by
    positivity
  rw [singularFactorA_def, meridianFactorA_def]
  exact ⟨by linarith [(div_le_one hden_pos).2 hden_ge],
    by linarith [div_pos ha hden_pos]⟩

/-- Identity `singularFactorA (t(s)) = odeScriptA s` for `s ∈ (-odeDelta / 2, odeDelta / 2)`. -/
theorem singularFactorA_odeTime {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam / 2) (odeDelta n a lam / 2))
    (ht : odeTime n a lam s ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam)) :
    singularFactorA n a lam (odeTime n a lam s) = odeScriptA n a lam s := by
  rw [singularFactorA_def, meridianFactorA_def, deriv_singularMeridian hn ha hlam ht,
    singularMeridian_def, odePhaseInv_odeTime hn ha hlam (Set.Ioo_subset_Icc_self hs),
    odeScriptA_def, radialFactorOfRadius_def]

/-- Derivative formula `ℬ'(s) = t'(s) + a / (1 + s^2)^(3/2)` for `s ∈ (-odeDelta, odeDelta)`. -/
theorem hasDerivAt_odeScriptB {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) :
    HasDerivAt (odeScriptB n a lam)
      (deriv (odeTime n a lam) s + a / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) s := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have ht_d := hsol.hasDerivAt_t s hs
  rw [← ht_d.deriv] at ht_d
  have hq_pos : 0 < 1 + s ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 hq_pos
  have hsq : HasDerivAt (fun τ : ℝ ↦ 1 + τ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have hsqrt : HasDerivAt (fun τ : ℝ ↦ √(1 + τ ^ 2)) (s / √(1 + s ^ 2)) s := by
    convert hsq.sqrt hq_pos.ne' using 1
    field_simp [hsqrt_pos.ne']
  have hdiv : HasDerivAt (fun τ : ℝ ↦ a * τ / √(1 + τ ^ 2))
      (a / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) s := by
    have hnum : HasDerivAt (fun τ : ℝ ↦ a * τ) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    convert hnum.div hsqrt hsqrt_pos.ne' using 1
    rw [rpow_three_halves_eq _ hq_pos.le]
    have hsq_r : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hq_pos.le
    have hq_ne := hq_pos.ne'; have hs_ne := hsqrt_pos.ne'
    field_simp; rw [hsq_r]; ring
  exact ht_d.add hdiv

/-- `odeScriptB` is `C^∞` on `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem contDiffOn_odeScriptB {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    ContDiffOn ℝ ∞ (odeScriptB n a lam) (Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hsqrt : ContDiff ℝ ∞ (fun s : ℝ ↦ √(1 + s ^ 2)) :=
    contDiff_iff_contDiffAt.2 fun s ↦
      (contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt (by positivity)
  exact hsol.contDiffOn_t.add ((contDiff_const.mul contDiff_id).contDiffOn.div hsqrt.contDiffOn
    fun s _ ↦ (Real.sqrt_pos.2 (by positivity)).ne')

/-- Strict monotonicity of `odeScriptB` on `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem strictMonoOn_odeScriptB {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    StrictMonoOn (odeScriptB n a lam) (Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (contDiffOn_odeScriptB hn ha hlam).continuousOn
  intro s hs
  rw [interior_Ioo] at hs
  rw [(hasDerivAt_odeScriptB hn ha hlam hs).deriv]
  have ht_nn := odeTime_deriv_nonneg hn ha hlam hs
  have h2 : 0 < a / (1 + s ^ 2) ^ ((3 : ℝ) / 2) :=
    div_pos ha (Real.rpow_pos_of_pos (by positivity) _)
  linarith

/-- Equation `eq:ode-id`: `𝒜(s)^(n - 1) * ℬ'(s) = lam * t'(s)` across `(-odeDelta, odeDelta)`. -/
theorem odeScriptA_pow_mul_deriv_odeScriptB {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) :
    odeScriptA n a lam s ^ (n - 1) * deriv (odeScriptB n a lam) s =
      lam * deriv (odeTime n a lam) s := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  rw [(hasDerivAt_odeScriptB hn ha hlam hs).deriv, (hsol.hasDerivAt_t s hs).deriv,
    odeTimeRHS_def, ← odeScriptA_def]
  set A := odeScriptA n a lam s
  have hA_den : 0 < lam - A ^ (n - 1) := by
    change 0 < lam - odeScriptA n a lam s ^ (n - 1)
    rw [odeScriptA_eq_genScriptA hn ha hlam]
    exact (genScriptA_deriv_pos hn hlam).1
  have hq : 0 < (1 + s ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  field_simp [hA_den.ne', hq.ne']
  ring

/-- Equation `eq:s-holder`: for every compact subinterval `[-\eta, \eta] ⊂ (-T, T)`, `odePhaseInv`
is globally `1 / (2n - 1)`-Hölder continuous on `[-\eta, \eta]`. -/
theorem exists_holder_odePhaseInv {n : ℕ} {a lam η : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < odeTimeBound n a lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Set.Icc (-η) η, ∀ t₂ ∈ Set.Icc (-η) η,
      |odePhaseInv n a lam t₁ - odePhaseInv n a lam t₂| ≤
        C * |t₁ - t₂| ^ ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)) := by
  set m : ℕ := 2 * (n - 1)
  set α : ℝ := (1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)
  have hn_pos : 0 < (2 * n - 1 : ℕ) := by omega
  have hα_pos : 0 < α := one_div_pos.2 (Nat.cast_pos.2 hn_pos)
  have hα_lt_one : α < 1 := by
    have hn1 : (1 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n - 1)
    exact (div_lt_one (by linarith)).2 hn1
  have hm_eq : (m : ℝ) * α = 1 - α := by
    have hsum : ((m : ℝ) + 1) * α = 1 := by
      have hm1 : ((m : ℝ) + 1) = ((2 * n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 = 2 * n - 1)
      rw [hm1, show α = (1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ) by rfl]
      field_simp [(Nat.cast_pos.2 hn_pos).ne']
    linarith
  have hγ_pos := odeGamma_pos hn ha hlam
  set T := odeTimeBound n a lam
  have hT_pos := odeTimeBound_pos hn ha hlam
  have h0T : (0 : ℝ) ∈ Set.Ioo (-T) T := ⟨neg_lt_zero.2 hT_pos, hT_pos⟩
  have hs_asymp :=
    Asymptotics.isLittleO_iff.1 (odePhaseInv_asymp hn ha hlam) (half_pos hγ_pos)
  set c_t : ℝ := a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1)
  have hc_t_pos : 0 < c_t := by positivity
  have ht_deriv_o :=
    Asymptotics.isLittleO_iff.1 (odeTime_deriv_asymp hn ha hlam) (half_pos hc_t_pos)
  obtain ⟨r_s, hr_s_pos, hr_s_ball⟩ := Metric.mem_nhds_iff.1 hs_asymp
  obtain ⟨ρ_t, hρ_t_pos, hρ_t_ball⟩ := Metric.mem_nhds_iff.1 ht_deriv_o
  have hs_cont0 : ContinuousAt (odePhaseInv n a lam) 0 :=
    (continuous_odePhaseInv hn ha hlam).continuousAt
  obtain ⟨r_cont, hr_cont_pos, hr_cont_ball⟩ :=
    Metric.continuousAt_iff.1 hs_cont0 ρ_t hρ_t_pos
  set r₁ : ℝ := min (min (r_s / 2) (r_cont / 2)) (η / 2)
  have hr₁_pos : 0 < r₁ :=
    lt_min (lt_min (half_pos hr_s_pos) (half_pos hr_cont_pos)) (half_pos hη_pos)
  have hr₁_le_eta : r₁ ≤ η / 2 := min_le_right _ _
  have hr₁_lt_rs : r₁ < r_s :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_s_pos)
  have hr₁_lt_rc : r₁ < r_cont :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_cont_pos)
  set K₁ : ℝ := ((c_t / 2) * (odeGamma n a lam / 2) ^ m)⁻¹
  have hK₁_pos : 0 < K₁ := by positivity
  have hderiv_growth : ∀ t ∈ Set.Icc (-r₁) r₁, t ≠ 0 →
      0 ≤ deriv (odePhaseInv n a lam) t ∧
        deriv (odePhaseInv n a lam) t ≤ K₁ * |t| ^ (α - 1) := by
    intro t ht ht0
    have ht_Ioo : t ∈ Set.Ioo (-T) T :=
      ⟨by linarith [ht.1, hr₁_le_eta], by linarith [ht.2, hr₁_le_eta]⟩
    have hcd := contDiffAt_odePhaseInv_of_ne_zero hn ha hlam ht_Ioo ht0
    have hs_mem := odePhaseInv_mem_Ioo hn ha hlam ht_Ioo
    have hδ := odeDelta_pos hn ha hlam
    have hs_full : odePhaseInv n a lam t ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam) :=
      ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hs0 : odePhaseInv n a lam t ≠ 0 := by
      intro h0
      have heq := odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self ht_Ioo)
      rw [h0, (isODESystemSolution_odeTime_odeRadius hn ha hlam).t_zero] at heq
      exact ht0 heq.symm
    have hdt_pos : 0 < deriv (odeTime n a lam) (odePhaseInv n a lam t) :=
      odeTime_deriv_pos_of_ne_zero hn ha hlam hs_full hs0
    have hds_eq :
        deriv (odePhaseInv n a lam) t = (deriv (odeTime n a lam) (odePhaseInv n a lam t))⁻¹ :=
      hcd.2.deriv
    refine ⟨by rw [hds_eq]; positivity, ?_⟩
    have ht_rs : t ∈ Metric.ball (0 : ℝ) r_s := by
      simpa [Real.dist_eq] using (abs_le.2 ht).trans_lt hr₁_lt_rs
    have hbd_s : ‖odePhaseInv n a lam t - odeGamma n a lam * Real.sign t * |t| ^ α‖ ≤
        odeGamma n a lam / 2 * ‖|t| ^ α‖ := hr_s_ball ht_rs
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)] at hbd_s
    have hs_lower : (odeGamma n a lam / 2) * |t| ^ α ≤ |odePhaseInv n a lam t| := by
      have hsgn_abs :
          |odeGamma n a lam * Real.sign t * |t| ^ α| = odeGamma n a lam * |t| ^ α := by
        rw [abs_mul, abs_mul, abs_of_pos hγ_pos,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)]
        have hsgn1 : |Real.sign t| = 1 := by
          rcases lt_or_gt_of_ne ht0 with h | h <;>
            simp [Real.sign_of_neg, Real.sign_of_pos, h]
        rw [hsgn1, mul_one]
      have htri := abs_sub_abs_le_abs_sub
        (odeGamma n a lam * Real.sign t * |t| ^ α) (odePhaseInv n a lam t)
      rw [abs_sub_comm, hsgn_abs] at htri
      linarith
    have ht_rc : t ∈ Metric.ball (0 : ℝ) r_cont := by
      simpa [Real.dist_eq] using (abs_le.2 ht).trans_lt hr₁_lt_rc
    have hs_ball : odePhaseInv n a lam t ∈ Metric.ball (0 : ℝ) ρ_t := by
      simpa [odePhaseInv_zero hn ha hlam] using hr_cont_ball ht_rc
    have hbd_t : ‖deriv (odeTime n a lam) (odePhaseInv n a lam t) -
        a * lam⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) * odePhaseInv n a lam t ^ (2 * (n - 1))‖ ≤
        c_t / 2 * ‖odePhaseInv n a lam t ^ (2 * (n - 1))‖ := hρ_t_ball hs_ball
    have hs_m_eq : |odePhaseInv n a lam t| ^ m = odePhaseInv n a lam t ^ m := by
      rw [← abs_pow, abs_of_nonneg
        (by change 0 ≤ odePhaseInv n a lam t ^ (2 * (n - 1)); rw [pow_mul]; positivity)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbd_t
    have hbd_t' : |deriv (odeTime n a lam) (odePhaseInv n a lam t) -
        c_t * |odePhaseInv n a lam t| ^ m| ≤ c_t / 2 * |odePhaseInv n a lam t| ^ m := by
      change |deriv (odeTime n a lam) (odePhaseInv n a lam t) -
          c_t * odePhaseInv n a lam t ^ m| ≤ c_t / 2 * |odePhaseInv n a lam t ^ m| at hbd_t
      have hpow_nn : 0 ≤ odePhaseInv n a lam t ^ (2 * (n - 1)) := by rw [pow_mul]; positivity
      rw [hs_m_eq]
      rwa [abs_of_nonneg hpow_nn] at hbd_t
    have hdt_lower :
        (c_t / 2) * |odePhaseInv n a lam t| ^ m ≤
          deriv (odeTime n a lam) (odePhaseInv n a lam t) := by
      linarith [(abs_le.1 hbd_t').1]
    have h_m_lower :
        (odeGamma n a lam / 2) ^ m * |t| ^ (1 - α) ≤ |odePhaseInv n a lam t| ^ m := by
      calc
        (odeGamma n a lam / 2) ^ m * |t| ^ (1 - α)
          = (odeGamma n a lam / 2) ^ m * (|t| ^ α) ^ m := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t), mul_comm, hm_eq]
        _ = ((odeGamma n a lam / 2) * |t| ^ α) ^ m := by rw [mul_pow]
        _ ≤ |odePhaseInv n a lam t| ^ m := pow_le_pow_left₀ (by positivity) hs_lower m
    have hdt_lower2 : ((c_t / 2) * (odeGamma n a lam / 2) ^ m) * |t| ^ (1 - α) ≤
        deriv (odeTime n a lam) (odePhaseInv n a lam t) := by
      calc
        ((c_t / 2) * (odeGamma n a lam / 2) ^ m) * |t| ^ (1 - α)
          = (c_t / 2) * ((odeGamma n a lam / 2) ^ m * |t| ^ (1 - α)) := by ring
        _ ≤ (c_t / 2) * |odePhaseInv n a lam t| ^ m := by gcongr
        _ ≤ deriv (odeTime n a lam) (odePhaseInv n a lam t) := hdt_lower
    have ht_abs_pos : 0 < |t| := abs_pos.2 ht0
    have hpos_lhs :
        0 < ((c_t / 2) * (odeGamma n a lam / 2) ^ m) * |t| ^ (1 - α) := by positivity
    rw [hds_eq]
    calc
      (deriv (odeTime n a lam) (odePhaseInv n a lam t))⁻¹
        ≤ (((c_t / 2) * (odeGamma n a lam / 2) ^ m) * |t| ^ (1 - α))⁻¹ :=
          inv_anti₀ hpos_lhs hdt_lower2
      _ = K₁ * (|t| ^ (1 - α))⁻¹ := by rw [mul_inv]
      _ = K₁ * |t| ^ (α - 1) := by
          rw [← Real.rpow_neg ht_abs_pos.le, show -(1 - α) = α - 1 by ring]
  set K₂ : ℝ := K₁ / α
  have hK₂_pos : 0 < K₂ := div_pos hK₁_pos hα_pos
  have hconc_le : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ^ α - x ^ α ≤ (y - x) ^ α := by
    intro x y hx0 hxy
    have hadd : y ^ α ≤ x ^ α + (y - x) ^ α := by
      calc
        y ^ α = (x + (y - x)) ^ α := by ring_nf
        _ ≤ x ^ α + (y - x) ^ α :=
          Real.rpow_add_le_add_rpow hx0 (sub_nonneg.2 hxy) hα_pos.le hα_lt_one.le
    linarith
  have h_pos_holder : ∀ u ∈ Set.Icc 0 r₁, ∀ v ∈ Set.Icc 0 r₁,
      |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ K₂ * |u - v| ^ α := by
    have hordered : ∀ u v : ℝ, u ∈ Set.Icc 0 r₁ → v ∈ Set.Icc 0 r₁ → u ≤ v →
        |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ K₂ * |u - v| ^ α := by
      intro u v hu hv huv
      rcases huv.eq_or_lt with rfl | huv_lt
      · simp [mul_nonneg hK₂_pos.le (Real.rpow_nonneg le_rfl α)]
      have hsub_pos : ∀ c : ℝ, 0 < c → c < v →
          |odePhaseInv n a lam c - odePhaseInv n a lam v| ≤ K₂ * |c - v| ^ α := by
        intro c hc_pos hcv
        let g : ℝ → ℝ := fun τ ↦ K₂ * τ ^ α - odePhaseInv n a lam τ
        have hg_mono : MonotoneOn g (Set.Icc c v) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc c v)
          · exact ((continuousOn_const.mul (continuous_id.continuousOn.rpow_const
              fun τ hτ ↦ Or.inl (hc_pos.trans_le (Set.mem_Icc.1 hτ).1).ne')).sub
              ((continuous_odePhaseInv hn ha hlam).continuousOn))
          · intro τ hτ
            have hτ' : τ ∈ Set.Ioo c v := by simpa [interior_Icc] using hτ
            have hτ_pos : 0 < τ := hc_pos.trans hτ'.1
            have hτ_Ioo : τ ∈ Set.Ioo (-T) T :=
              ⟨by linarith, (hτ'.2.le.trans hv.2).trans_lt (by linarith [hr₁_le_eta])⟩
            have hd_pow :
                DifferentiableWithinAt ℝ (fun x : ℝ ↦ K₂ * x ^ α) (interior (Set.Icc c v)) τ :=
              (((Real.hasDerivAt_rpow_const (Or.inl hτ_pos.ne')).const_mul
                K₂).differentiableAt).differentiableWithinAt
            exact hd_pow.sub (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam hτ_Ioo
              hτ_pos.ne').2.differentiableAt.differentiableWithinAt
          · intro τ hτ
            have hτ' : τ ∈ Set.Ioo c v := by simpa [interior_Icc] using hτ
            have hτ_pos : 0 < τ := hc_pos.trans hτ'.1
            have hτ_Icc : τ ∈ Set.Icc (-r₁) r₁ := ⟨by linarith, hτ'.2.le.trans hv.2⟩
            have hτ_Ioo : τ ∈ Set.Ioo (-T) T :=
              ⟨by linarith, (hτ'.2.le.trans hv.2).trans_lt (by linarith [hr₁_le_eta])⟩
            have hd1 : HasDerivAt (fun x : ℝ ↦ K₂ * x ^ α) (K₁ * τ ^ (α - 1)) τ := by
              have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hτ_pos.ne')).const_mul K₂
              convert hd using 1
              simp only [K₂]; field_simp [hα_pos.ne']
            have hd2 := (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam hτ_Ioo hτ_pos.ne').2
            rw [← hd2.deriv] at hd2
            have hdg :
                HasDerivAt g (K₁ * τ ^ (α - 1) - deriv (odePhaseInv n a lam) τ) τ := hd1.sub hd2
            rw [hdg.deriv]
            have hgrow := (hderiv_growth τ hτ_Icc hτ_pos.ne').2
            rw [abs_of_pos hτ_pos] at hgrow
            linarith
        have hgc : g c ≤ g v := hg_mono ⟨le_rfl, hcv.le⟩ ⟨hcv.le, le_rfl⟩ hcv.le
        have hsm_le : odePhaseInv n a lam c ≤ odePhaseInv n a lam v := by
          have hcI : c ∈ Set.Ioo (-T) T :=
            ⟨by linarith, hcv.le.trans hv.2 |>.trans_lt (by linarith [hr₁_le_eta])⟩
          have hvI : v ∈ Set.Ioo (-T) T :=
            ⟨by linarith, hv.2.trans_lt (by linarith [hr₁_le_eta])⟩
          exact (strictMonoOn_odePhaseInv hn ha hlam).monotoneOn hcI hvI hcv.le
        have hdiff_le :
            odePhaseInv n a lam v - odePhaseInv n a lam c ≤ K₂ * (v ^ α - c ^ α) := by
          dsimp only [g] at hgc; linarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsm_le), abs_sub_comm c v,
          abs_of_nonneg (sub_nonneg.2 hcv.le)]
        calc
          odePhaseInv n a lam v - odePhaseInv n a lam c
            ≤ K₂ * (v ^ α - c ^ α) := hdiff_le
          _ ≤ K₂ * (v - c) ^ α :=
            mul_le_mul_of_nonneg_left (hconc_le c v hc_pos.le hcv.le) hK₂_pos.le
      rcases hu.1.eq_or_lt with rfl | hu_pos
      · have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 v)).NeBot := by
          rw [nhdsWithin_neBot]
          intro U hU
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 hU
          refine ⟨min (δ / 2) (v / 2), ?_, ?_⟩
          · exact hδ (by simpa [Real.dist_eq, abs_of_pos (lt_min (half_pos hδ_pos)
              (half_pos huv_lt))] using lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
          · exact ⟨lt_min (half_pos hδ_pos) (half_pos huv_lt),
              (min_le_right _ _).trans_lt (half_lt_self huv_lt)⟩
        have htend : Filter.Tendsto (fun c ↦ |odePhaseInv n a lam c - odePhaseInv n a lam v|)
            (nhdsWithin 0 (Set.Ioo 0 v)) (nhds |odePhaseInv n a lam 0 - odePhaseInv n a lam v|) :=
          (((continuous_odePhaseInv hn ha hlam).continuousAt.sub
            continuousAt_const).abs).continuousWithinAt
        have htend_rhs : Filter.Tendsto (fun c ↦ K₂ * |c - v| ^ α) (nhdsWithin 0 (Set.Ioo 0 v))
            (nhds (K₂ * |(0 : ℝ) - v| ^ α)) := by
          have hc : Continuous (fun c : ℝ ↦ K₂ * |c - v| ^ α) :=
            continuous_const.mul (((continuous_id.sub continuous_const).abs).rpow_const
              fun _ ↦ Or.inr hα_pos.le)
          exact hc.continuousWithinAt
        exact le_of_tendsto_of_tendsto (hb := hnebot) htend htend_rhs
          (eventually_nhdsWithin_of_forall fun c hc_mem ↦ hsub_pos c hc_mem.1 hc_mem.2)
      · exact hsub_pos u hu_pos huv_lt
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact hordered u v hu hv huv
    · simpa [abs_sub_comm] using hordered v u hv hu hvu
  have h_neg_holder : ∀ u ∈ Set.Icc (-r₁) 0, ∀ v ∈ Set.Icc (-r₁) 0,
      |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ K₂ * |u - v| ^ α := by
    have hordered : ∀ u v : ℝ, u ∈ Set.Icc (-r₁) 0 → v ∈ Set.Icc (-r₁) 0 → u ≤ v →
        |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ K₂ * |u - v| ^ α := by
      intro u v hu hv huv
      rcases huv.eq_or_lt with rfl | huv_lt
      · simp [mul_nonneg hK₂_pos.le (Real.rpow_nonneg le_rfl α)]
      have hsub_neg : ∀ b : ℝ, u < b → b < 0 →
          |odePhaseInv n a lam u - odePhaseInv n a lam b| ≤ K₂ * |u - b| ^ α := by
        intro b hub hb_neg
        let g : ℝ → ℝ := fun τ ↦ -K₂ * (-τ) ^ α - odePhaseInv n a lam τ
        have hg_mono : MonotoneOn g (Set.Icc u b) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc u b)
          · exact ((continuousOn_const.mul ((continuous_neg.continuousOn).rpow_const
              fun τ hτ ↦ Or.inl (neg_pos.2 ((Set.mem_Icc.1 hτ).2.trans_lt hb_neg)).ne')).sub
              ((continuous_odePhaseInv hn ha hlam).continuousOn))
          · intro τ hτ
            have hτ' : τ ∈ Set.Ioo u b := by simpa [interior_Icc] using hτ
            have hτ_neg : τ < 0 := hτ'.2.trans hb_neg
            have hτ_Ioo : τ ∈ Set.Ioo (-T) T :=
              ⟨(by linarith [hu.1, hr₁_le_eta] : -T < u).trans hτ'.1, by linarith⟩
            have hd_pow :
                DifferentiableWithinAt ℝ (fun x : ℝ ↦ -K₂ * (-x) ^ α)
                  (interior (Set.Icc u b)) τ := by
              have h1 : DifferentiableAt ℝ (fun x : ℝ ↦ (-x) ^ α) τ :=
                ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.2 hτ_neg).ne')).comp τ
                  (hasDerivAt_neg τ)).differentiableAt
              exact (h1.const_mul (-K₂)).differentiableWithinAt
            exact hd_pow.sub (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam hτ_Ioo
              hτ_neg.ne).2.differentiableAt.differentiableWithinAt
          · intro τ hτ
            have hτ' : τ ∈ Set.Ioo u b := by simpa [interior_Icc] using hτ
            have hτ_neg : τ < 0 := hτ'.2.trans hb_neg
            have hτ_Icc : τ ∈ Set.Icc (-r₁) r₁ := ⟨hu.1.trans hτ'.1.le, by linarith⟩
            have hτ_Ioo : τ ∈ Set.Ioo (-T) T :=
              ⟨(by linarith [hu.1, hr₁_le_eta] : -T < u).trans hτ'.1, by linarith⟩
            have hd1 : HasDerivAt (fun x : ℝ ↦ -K₂ * (-x) ^ α) (K₁ * (-τ) ^ (α - 1)) τ := by
              have hd_in : HasDerivAt (fun x : ℝ ↦ (-x) ^ α) (-(α * (-τ) ^ (α - 1))) τ := by
                have hcomp := (Real.hasDerivAt_rpow_const
                  (p := α) (Or.inl (neg_pos.2 hτ_neg).ne')).comp τ (hasDerivAt_neg τ)
                simpa [Function.comp_def] using hcomp
              have hd_mul := hd_in.const_mul (-K₂)
              convert hd_mul using 1
              simp only [K₂]; field_simp [hα_pos.ne']
            have hd2 := (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam hτ_Ioo hτ_neg.ne).2
            rw [← hd2.deriv] at hd2
            have hdg :
                HasDerivAt g (K₁ * (-τ) ^ (α - 1) - deriv (odePhaseInv n a lam) τ) τ :=
              hd1.sub hd2
            rw [hdg.deriv]
            have hgrow := (hderiv_growth τ hτ_Icc hτ_neg.ne).2
            rw [abs_of_neg hτ_neg] at hgrow
            linarith
        have hgu : g u ≤ g b := hg_mono ⟨le_rfl, hub.le⟩ ⟨hub.le, le_rfl⟩ hub.le
        have hsm_le : odePhaseInv n a lam u ≤ odePhaseInv n a lam b := by
          have huI : u ∈ Set.Ioo (-T) T := ⟨by linarith [hu.1, hr₁_le_eta], by linarith⟩
          have hbI : b ∈ Set.Ioo (-T) T :=
            ⟨(by linarith [hu.1, hr₁_le_eta] : -T < u).trans hub, by linarith⟩
          exact (strictMonoOn_odePhaseInv hn ha hlam).monotoneOn huI hbI hub.le
        have hdiff_le :
            odePhaseInv n a lam b - odePhaseInv n a lam u ≤ K₂ * ((-u) ^ α - (-b) ^ α) := by
          dsimp only [g] at hgu; linarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsm_le), abs_sub_comm u b,
          abs_of_nonneg (sub_nonneg.2 hub.le)]
        calc
          odePhaseInv n a lam b - odePhaseInv n a lam u
            ≤ K₂ * ((-u) ^ α - (-b) ^ α) := hdiff_le
          _ ≤ K₂ * (-u - (-b)) ^ α :=
            mul_le_mul_of_nonneg_left
              (hconc_le (-b) (-u) (neg_pos.2 hb_neg).le (by linarith)) hK₂_pos.le
          _ = K₂ * (b - u) ^ α := by ring_nf
      rcases hv.2.eq_or_lt with rfl | hv_neg
      · have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioo u 0)).NeBot := by
          rw [nhdsWithin_neBot]
          intro U hU
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 hU
          refine ⟨-min (δ / 2) (-u / 2), ?_, ?_⟩
          · exact hδ (by
              have hm : 0 < min (δ / 2) (-u / 2) :=
                lt_min (half_pos hδ_pos) (half_pos (neg_pos.2 huv_lt))
              simpa [Real.dist_eq, abs_neg, abs_of_pos hm] using
                lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
          · exact ⟨by linarith [min_le_right (δ / 2) (-u / 2)],
              neg_lt_zero.2 (lt_min (half_pos hδ_pos) (half_pos (neg_pos.2 huv_lt)))⟩
        have htend : Filter.Tendsto (fun b ↦ |odePhaseInv n a lam u - odePhaseInv n a lam b|)
            (nhdsWithin 0 (Set.Ioo u 0)) (nhds |odePhaseInv n a lam u - odePhaseInv n a lam 0|) :=
          ((continuousAt_const.sub
            (continuous_odePhaseInv hn ha hlam).continuousAt).abs).continuousWithinAt
        have htend_rhs : Filter.Tendsto (fun b ↦ K₂ * |u - b| ^ α) (nhdsWithin 0 (Set.Ioo u 0))
            (nhds (K₂ * |u - 0| ^ α)) := by
          have hc : Continuous (fun b : ℝ ↦ K₂ * |u - b| ^ α) :=
            continuous_const.mul (((continuous_const.sub continuous_id).abs).rpow_const
              fun _ ↦ Or.inr hα_pos.le)
          exact hc.continuousWithinAt
        exact le_of_tendsto_of_tendsto (hb := hnebot) htend htend_rhs
          (eventually_nhdsWithin_of_forall fun b hb_mem ↦ hsub_neg b hb_mem.1 hb_mem.2)
      · exact hsub_neg v huv_lt hv_neg
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact hordered u v hu hv huv
    · simpa [abs_sub_comm] using hordered v u hv hu hvu
  have haway_cd : ∀ t ∈ Set.Ioo (-T) T, t ≠ 0 →
      ContinuousAt (fun τ ↦ deriv (odePhaseInv n a lam) τ) t := by
    intro t htI ht0
    have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
    have hs_mem := odePhaseInv_mem_Ioo hn ha hlam htI
    have hδ := odeDelta_pos hn ha hlam
    have hs_full : odePhaseInv n a lam t ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam) :=
      ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hs0 : odePhaseInv n a lam t ≠ 0 := by
      intro h0
      have heq := odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self htI)
      rw [h0, hsol.t_zero] at heq
      exact ht0 heq.symm
    have hdt_pos : 0 < deriv (odeTime n a lam) (odePhaseInv n a lam t) :=
      odeTime_deriv_pos_of_ne_zero hn ha hlam hs_full hs0
    have hderiv_ev : (fun τ ↦ deriv (odePhaseInv n a lam) τ) =ᶠ[𝓝 t]
        fun τ ↦ (deriv (odeTime n a lam) (odePhaseInv n a lam τ))⁻¹ := by
      filter_upwards [isOpen_Ioo.mem_nhds htI, isOpen_compl_singleton.mem_nhds ht0] with τ hτI hτ0
      exact (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam hτI hτ0).2.deriv
    have hdt_cont : ContinuousAt (fun τ ↦ deriv (odeTime n a lam) (odePhaseInv n a lam τ)) t := by
      have hev_t : (fun τ ↦ deriv (odeTime n a lam) (odePhaseInv n a lam τ)) =ᶠ[𝓝 t]
          fun τ ↦ odeTimeRHS n a lam (odePhaseInv n a lam τ)
            (odeRadius n a lam (odePhaseInv n a lam τ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds htI] with τ hτI
        have hs_m := odePhaseInv_mem_Ioo hn ha hlam hτI
        exact (hsol.hasDerivAt_t _ ⟨by linarith [hs_m.1], by linarith [hs_m.2]⟩).deriv
      have hcrhs : ContinuousAt (fun τ ↦ odeTimeRHS n a lam (odePhaseInv n a lam τ)
          (odeRadius n a lam (odePhaseInv n a lam τ))) t := by
        have hb := firstIntegralBound_pos hn hlam
        have hrhs_on := (contDiffOn_genRHS hn ha hlam le_rfl (by positivity)).continuousOn
        have hs_sub :
            odePhaseInv n a lam t ∈ Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam) :=
          ⟨by linarith [hs_full.1], by linarith [hs_full.2]⟩
        have hrhs_at : ContinuousAt (fun s ↦ odeTimeRHS n a lam s (odeRadius n a lam s))
            (odePhaseInv n a lam t) := by
          have hrhs_at' := hrhs_on.continuousAt (isOpen_Ioo.mem_nhds hs_sub)
          have heq_fn : (fun s ↦ odeTimeRHS n a lam s (genRadius n a lam 0 s)) =
              fun s ↦ odeTimeRHS n a lam s (odeRadius n a lam s) := by
            ext s; rw [odeRadius_def]
          rwa [heq_fn] at hrhs_at'
        exact hrhs_at.comp (continuous_odePhaseInv hn ha hlam).continuousAt
      exact hcrhs.congr hev_t.symm
    exact (hdt_cont.inv₀ hdt_pos.ne').congr hderiv_ev.symm
  have hpos_cd : ContinuousOn (fun t ↦ deriv (odePhaseInv n a lam) t) (Set.Icc r₁ η) :=
    fun t ht ↦ (haway_cd t ⟨by linarith [ht.1], ht.2.trans_lt hη_lt⟩
      (hr₁_pos.trans_le ht.1).ne').continuousWithinAt
  have hneg_cd : ContinuousOn (fun t ↦ deriv (odePhaseInv n a lam) t) (Set.Icc (-η) (-r₁)) :=
    fun t ht ↦ (haway_cd t ⟨(neg_lt_neg hη_lt).trans_le ht.1, by linarith [ht.2]⟩
      (ht.2.trans_lt (neg_lt_zero.2 hr₁_pos)).ne).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hpos_cd
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hneg_cd
  let L : ℝ := max (max M₁ M₂) 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hrpow_lip : ∀ d : ℝ, 0 ≤ d → d ≤ 2 * η → d ≤ (2 * η) ^ (1 - α) * d ^ α := by
    intro d hd0 hdM
    rcases hd0.eq_or_lt with rfl | hd_pos
    · simp [hα_pos.ne']
    · calc
        d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ = d ^ ((1 - α) + α) := by ring_nf
        _ = d ^ (1 - α) * d ^ α := Real.rpow_add hd_pos _ _
        _ ≤ (2 * η) ^ (1 - α) * d ^ α := by gcongr
  let C_piece : ℝ := max K₂ (L * (2 * η) ^ (1 - α))
  have hC_piece_nn : 0 ≤ C_piece := le_trans hK₂_pos.le (le_max_left _ _)
  have hpos_lip : ∀ u ∈ Set.Icc r₁ η, ∀ v ∈ Set.Icc r₁ η,
      |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ C_piece * |u - v| ^ α := by
    intro u hu v hv
    have hsub : Set.Icc r₁ η ⊆ Set.Ioo (-T) T :=
      fun τ hτ ↦ ⟨by linarith [hτ.1], hτ.2.trans_lt hη_lt⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := odePhaseInv n a lam) (f' := deriv (odePhaseInv n a lam)) (s := Set.Icc r₁ η)
      (fun τ hτ ↦ ((contDiffAt_odePhaseInv_of_ne_zero hn ha hlam (hsub hτ)
        (hr₁_pos.trans_le hτ.1).ne').2.hasDerivWithinAt.congr_deriv
        (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam (hsub hτ)
          (hr₁_pos.trans_le hτ.1).ne').2.deriv.symm))
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact (by simpa [Real.norm_eq_abs] using hM₁ τ hτ : |deriv (odePhaseInv n a lam) τ| ≤ M₁
          ).trans ((le_max_left M₁ M₂).trans (le_max_left (max M₁ M₂) 0)))
      (convex_Icc r₁ η) hv hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hdist : |u - v| ≤ 2 * η := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    calc
      |odePhaseInv n a lam u - odePhaseInv n a lam v|
        ≤ L * |u - v| := hmv
      _ ≤ L * ((2 * η) ^ (1 - α) * |u - v| ^ α) :=
          mul_le_mul_of_nonneg_left (hrpow_lip |u - v| (abs_nonneg _) hdist) hL_nn
      _ = (L * (2 * η) ^ (1 - α)) * |u - v| ^ α := by ring
      _ ≤ C_piece * |u - v| ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hneg_lip : ∀ u ∈ Set.Icc (-η) (-r₁), ∀ v ∈ Set.Icc (-η) (-r₁),
      |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ C_piece * |u - v| ^ α := by
    intro u hu v hv
    have hsub : Set.Icc (-η) (-r₁) ⊆ Set.Ioo (-T) T :=
      fun τ hτ ↦ ⟨(neg_lt_neg hη_lt).trans_le hτ.1, by linarith [hτ.2]⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := odePhaseInv n a lam) (f' := deriv (odePhaseInv n a lam)) (s := Set.Icc (-η) (-r₁))
      (fun τ hτ ↦ ((contDiffAt_odePhaseInv_of_ne_zero hn ha hlam (hsub hτ)
        (hτ.2.trans_lt (neg_lt_zero.2 hr₁_pos)).ne).2.hasDerivWithinAt.congr_deriv
        (contDiffAt_odePhaseInv_of_ne_zero hn ha hlam (hsub hτ)
          (hτ.2.trans_lt (neg_lt_zero.2 hr₁_pos)).ne).2.deriv.symm))
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact (by simpa [Real.norm_eq_abs] using hM₂ τ hτ : |deriv (odePhaseInv n a lam) τ| ≤ M₂
          ).trans ((le_max_right M₁ M₂).trans (le_max_left (max M₁ M₂) 0)))
      (convex_Icc (-η) (-r₁)) hv hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hdist : |u - v| ≤ 2 * η := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    calc
      |odePhaseInv n a lam u - odePhaseInv n a lam v|
        ≤ L * |u - v| := hmv
      _ ≤ L * ((2 * η) ^ (1 - α) * |u - v| ^ α) :=
          mul_le_mul_of_nonneg_left (hrpow_lip |u - v| (abs_nonneg _) hdist) hL_nn
      _ = (L * (2 * η) ^ (1 - α)) * |u - v| ^ α := by ring
      _ ≤ C_piece * |u - v| ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hstitch : ∀ (A B D : ℝ), A ≤ B → B ≤ D →
      (∀ u ∈ Set.Icc A B, ∀ v ∈ Set.Icc A B,
        |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ C_piece * |u - v| ^ α) →
      (∀ u ∈ Set.Icc B D, ∀ v ∈ Set.Icc B D,
        |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ C_piece * |u - v| ^ α) →
      ∀ u ∈ Set.Icc A D, ∀ v ∈ Set.Icc A D,
        |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ (2 * C_piece) * |u - v| ^ α := by
    intro A B D hAB_le hBD_le hAB hBD
    have hordered : ∀ u v : ℝ, u ∈ Set.Icc A D → v ∈ Set.Icc A D → u ≤ v →
        |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ (2 * C_piece) * |u - v| ^ α := by
      intro u v hu hv huv
      rcases le_or_gt v B with hvB | hvB
      · exact (hAB u ⟨hu.1, huv.trans hvB⟩ v ⟨hu.1.trans huv, hvB⟩).trans
          (by nlinarith [Real.rpow_nonneg (abs_nonneg (u - v)) α])
      · rcases le_or_gt B u with hBu | hBu
        · exact (hBD u ⟨hBu, hu.2⟩ v ⟨hBu.trans huv, hv.2⟩).trans
            (by nlinarith [Real.rpow_nonneg (abs_nonneg (u - v)) α])
        · have h1 := hAB u ⟨hu.1, hBu.le⟩ B ⟨hu.1.trans hBu.le, le_rfl⟩
          have h2 := hBD B ⟨le_rfl, hBD_le⟩ v ⟨hvB.le, hv.2⟩
          have hr1 : |u - B| ≤ |u - v| := by
            rw [abs_sub_comm u B, abs_of_pos (sub_pos.2 hBu), abs_sub_comm u v,
              abs_of_nonneg (sub_nonneg.2 huv)]
            linarith [hvB]
          have hr2 : |B - v| ≤ |u - v| := by
            rw [abs_sub_comm B v, abs_of_pos (sub_pos.2 hvB), abs_sub_comm u v,
              abs_of_nonneg (sub_nonneg.2 huv)]
            linarith [hBu]
          have hrpow1 : |u - B| ^ α ≤ |u - v| ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) hr1 hα_pos.le
          have hrpow2 : |B - v| ^ α ≤ |u - v| ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) hr2 hα_pos.le
          calc
            |odePhaseInv n a lam u - odePhaseInv n a lam v|
              ≤ |odePhaseInv n a lam u - odePhaseInv n a lam B| +
                  |odePhaseInv n a lam B - odePhaseInv n a lam v| := abs_sub_le _ _ _
            _ ≤ C_piece * |u - B| ^ α + C_piece * |B - v| ^ α := add_le_add h1 h2
            _ ≤ C_piece * |u - v| ^ α + C_piece * |u - v| ^ α := by gcongr
            _ = (2 * C_piece) * |u - v| ^ α := by ring
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact hordered u v hu hv huv
    · simpa [abs_sub_comm] using hordered v u hv hu hvu
  have hneg_all : ∀ u ∈ Set.Icc (-η) 0, ∀ v ∈ Set.Icc (-η) 0,
      |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ (2 * C_piece) * |u - v| ^ α :=
    hstitch (-η) (-r₁) 0 (by linarith [hr₁_le_eta, hη_pos]) (by linarith [hr₁_pos]) hneg_lip
      (fun u hu v hv ↦ (h_neg_holder u hu v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₂ _) (by positivity)))
  have hpos_all : ∀ u ∈ Set.Icc 0 η, ∀ v ∈ Set.Icc 0 η,
      |odePhaseInv n a lam u - odePhaseInv n a lam v| ≤ (2 * C_piece) * |u - v| ^ α :=
    hstitch 0 r₁ η hr₁_pos.le (by linarith [hr₁_le_eta, hη_pos])
      (fun u hu v hv ↦ (h_pos_holder u hu v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₂ _) (by positivity)))
      hpos_lip
  have hordered_all : ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc (-η) η → t₂ ∈ Set.Icc (-η) η → t₁ ≤ t₂ →
      |odePhaseInv n a lam t₁ - odePhaseInv n a lam t₂| ≤ (4 * C_piece) * |t₁ - t₂| ^ α := by
    intro t₁ t₂ ht₁ ht₂ ht12
    rcases le_or_gt t₂ 0 with ht₂_le | ht₂_pos
    · exact (hneg_all t₁ ⟨ht₁.1, ht12.trans ht₂_le⟩ t₂ ⟨ht₁.1.trans ht12, ht₂_le⟩).trans
        (by nlinarith [Real.rpow_nonneg (abs_nonneg (t₁ - t₂)) α])
    · rcases le_or_gt 0 t₁ with ht₁_ge | ht₁_neg
      · exact (hpos_all t₁ ⟨ht₁_ge, ht₁.2⟩ t₂ ⟨ht₁_ge.trans ht12, ht₂.2⟩).trans
          (by nlinarith [Real.rpow_nonneg (abs_nonneg (t₁ - t₂)) α])
      · have h1 := hneg_all t₁ ⟨ht₁.1, ht₁_neg.le⟩ 0 ⟨by linarith, le_rfl⟩
        have h2 := hpos_all 0 ⟨le_rfl, hη_pos.le⟩ t₂ ⟨ht₂_pos.le, ht₂.2⟩
        have hr1 : |t₁ - 0| ≤ |t₁ - t₂| := by
          rw [abs_sub_comm t₁ 0, abs_of_pos (sub_pos.2 ht₁_neg), abs_sub_comm t₁ t₂,
            abs_of_nonneg (sub_nonneg.2 ht12)]
          linarith [ht₂_pos]
        have hr2 : |0 - t₂| ≤ |t₁ - t₂| := by
          rw [abs_sub_comm 0 t₂, abs_of_pos (sub_pos.2 ht₂_pos), abs_sub_comm t₁ t₂,
            abs_of_nonneg (sub_nonneg.2 ht12)]
          linarith [ht₁_neg]
        have hrpow1 : |t₁ - 0| ^ α ≤ |t₁ - t₂| ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hr1 hα_pos.le
        have hrpow2 : |0 - t₂| ^ α ≤ |t₁ - t₂| ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hr2 hα_pos.le
        calc
          |odePhaseInv n a lam t₁ - odePhaseInv n a lam t₂|
            ≤ |odePhaseInv n a lam t₁ - odePhaseInv n a lam 0| +
                |odePhaseInv n a lam 0 - odePhaseInv n a lam t₂| := abs_sub_le _ _ _
          _ ≤ (2 * C_piece) * |t₁ - 0| ^ α + (2 * C_piece) * |0 - t₂| ^ α := add_le_add h1 h2
          _ ≤ (2 * C_piece) * |t₁ - t₂| ^ α + (2 * C_piece) * |t₁ - t₂| ^ α := by gcongr
          _ = (4 * C_piece) * |t₁ - t₂| ^ α := by ring
  refine ⟨4 * C_piece, by positivity, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with ht12 | ht21
  · exact hordered_all t₁ t₂ ht₁ ht₂ ht12
  · simpa [abs_sub_comm] using hordered_all t₂ t₁ ht₂ ht₁ ht21

end Papers.arxiv_2607_26970

