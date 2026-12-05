module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.Defs
public import Papers.arxiv_2609_06881.SEDProcess
public import Papers.arxiv_2609_06881.SystemSpace

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.StoppedValue

/-!
# Exponential Supermartingale and Hitting Probability Bounds

Establishes the embedded discrete-time jump kernel and drift identity, the stopped exponential
Lyapunov supermartingale, and the pre-compact overflow hitting probability bound under
parameterized $\mathrm{SED}(r)$ routing for `arXiv:2609.06881v1`, verified under standard Lean
axioms.

## Main declarations

`sedEmbeddedKernel`, `instIsMarkovKernelSedEmbeddedKernel`, `sedEmbeddedKernel_apply_singleton`,
`sedEmbeddedKernel_real_singleton`, `tsum_sedEmbeddedKernel_sub_eq`,
`tsum_sedEmbeddedKernel_real_mul`, `expLyapunovW`, `expLyapunovW_def`, `expLyapunovW_apply`,
`expLyapunovW_pos`, `exp_mul_le_quad_abs`, `tsum_sedEmbeddedKernel_expLyapunovW_le`,
`tsum_sedUniformizedKernel_expLyapunovW_le`, `sedStoppedW`, `sedStoppedW_def`, `sedStoppedW_apply`,
`lem_martingale`, `sedEmbeddedStoppedW`, `lem_martingale_embedded`,
`measurableSet_sedEpochEntrance_ne_top_and_mem`, `measurableSet_stoppedShiftSample_event`,
`lem_hitting_probability_epoch`, `lem_hitting_probability`.

## Source correspondence

* `\label{eq:Q_discrete_drift_op}` (`SEDPolicy.tex`): `sedEmbeddedKernel`,
  `tsum_sedEmbeddedKernel_sub_eq`, `tsum_sedEmbeddedKernel_real_mul`.
* `\label{eq:def_W_martingale}`, `\label{lem:martingale}`
  (`SEDPolicy.tex`, `Appendix.tex`): `expLyapunovW`, `exp_mul_le_quad_abs`,
  `tsum_sedEmbeddedKernel_expLyapunovW_le`, `tsum_sedUniformizedKernel_expLyapunovW_le`,
  `sedStoppedW`, `lem_martingale`, `sedEmbeddedStoppedW`, `lem_martingale_embedded`.
* `\label{lem:hitting_probability}` (`SEDPolicy.tex`, `Appendix.tex`):
  `lem_hitting_probability_epoch`, `lem_hitting_probability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Embedded jump kernel and discrete-drift identity -/

private lemma sedJumpRate_pos {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (q : ℕ × ℕ) : 0 < sedJumpRate lam μ₁ μ₂ q :=
  hlam.trans_le (le_sedJumpRate hμ₁.le hμ₂.le q)

private lemma sedEmbeddedWeight_eq_div (lam μ₁ μ₂ r : ℝ) (q q' : ℕ × ℕ) :
    (if q' = q then 0 else sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q) =
      sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q := by
  split_ifs with h
  · subst h; simp [sedRateKernel_diag]
  · rfl

private lemma sedEmbeddedWeight_nonneg {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q q' : ℕ × ℕ) :
    0 ≤ (if q' = q then 0 else sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q) := by
  rw [sedEmbeddedWeight_eq_div]
  exact div_nonneg (sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r q q')
    (sedJumpRate_pos hlam hμ₁ hμ₂ q).le

private lemma hasSum_sedEmbeddedWeight {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q : ℕ × ℕ) :
    HasSum (fun q' ↦ if q' = q then 0
      else sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q) 1 := by
  have hs := ((summable_sedRateKernel lam μ₁ μ₂ r q).hasSum.div_const
    (sedJumpRate lam μ₁ μ₂ q)).congr_fun fun q' ↦ sedEmbeddedWeight_eq_div lam μ₁ μ₂ r q q'
  rwa [tsum_sedRateKernel, div_self (sedJumpRate_pos hlam hμ₁ hμ₂ q).ne'] at hs

private noncomputable def sedEmbeddedPMF {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  ⟨fun q' ↦ ENNReal.ofReal
    (if q' = q then 0 else sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q),
    CompleteLattice.summable.hasSum_iff.mpr (by
      have hs := hasSum_sedEmbeddedWeight hlam hμ₁ hμ₂ r q
      rw [← ENNReal.ofReal_tsum_of_nonneg (sedEmbeddedWeight_nonneg hlam hμ₁ hμ₂ r q) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one])⟩

/-- Embedded discrete-time jump Markov kernel of $Q_r^{\mathrm{SED}}$ at jump epochs under
$\lambda, \mu_1, \mu_2 > 0$, with fallback `Kernel.id` otherwise. -/
noncomputable def sedEmbeddedKernel (lam μ₁ μ₂ r : ℝ) : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  let := Classical.propDecidable (0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂)
  if h : 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ then
    Kernel.ofPMF (sedEmbeddedPMF h.1 h.2.1 h.2.2 r)
  else Kernel.id

/-- `sedEmbeddedKernel lam μ₁ μ₂ r` is a Markov transition kernel for all real parameters. -/
instance instIsMarkovKernelSedEmbeddedKernel (lam μ₁ μ₂ r : ℝ) :
    IsMarkovKernel (sedEmbeddedKernel lam μ₁ μ₂ r) := by
  dsimp only [sedEmbeddedKernel]; split_ifs with h
  · exact ⟨fun _ ↦ by rw [Kernel.ofPMF_apply]; infer_instance⟩
  · infer_instance

lemma sedEmbeddedKernel_apply_singleton {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q q' : ℕ × ℕ) :
    sedEmbeddedKernel lam μ₁ μ₂ r q {q'} = ENNReal.ofReal
      (if q' = q then 0 else sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q) := by
  have hpos : 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ := ⟨hlam, hμ₁, hμ₂⟩
  simp only [sedEmbeddedKernel, hpos, and_self, ↓reduceDIte]
  exact Kernel.ofPMF_apply_singleton _ q q'

/-- Real singleton transition probabilities of `sedEmbeddedKernel` under positive rates. -/
@[simp, grind =] theorem sedEmbeddedKernel_real_singleton {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (r : ℝ) (q q' : ℕ × ℕ) :
    (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} =
      if q' = q then 0 else sedRateKernel lam μ₁ μ₂ r q q' / sedJumpRate lam μ₁ μ₂ q := by
  rw [measureReal_def, sedEmbeddedKernel_apply_singleton hlam hμ₁ hμ₂ r q q',
    ENNReal.toReal_ofReal (sedEmbeddedWeight_nonneg hlam hμ₁ hμ₂ r q q')]

/-- One-step discrete drift identity relating `sedEmbeddedKernel` to `sedGenerator` divided by
`sedJumpRate`. -/
theorem tsum_sedEmbeddedKernel_sub_eq {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (ψ : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    Summable (fun q' ↦ (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * (ψ q' - ψ q)) ∧
      (∑' q', (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * (ψ q' - ψ q)) =
        sedGenerator lam μ₁ μ₂ r ψ q / sedJumpRate lam μ₁ μ₂ q := by
  have hs : HasSum (fun q' ↦ (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * (ψ q' - ψ q))
      ((∑' q', sedRateKernel lam μ₁ μ₂ r q q' * (ψ q' - ψ q)) / sedJumpRate lam μ₁ μ₂ q) := by
    refine ((summable_sedRateKernel_mul lam μ₁ μ₂ r (fun q' ↦ ψ q' - ψ q) q).hasSum.div_const
      (sedJumpRate lam μ₁ μ₂ q)).congr_fun fun q' ↦ ?_
    rw [sedEmbeddedKernel_real_singleton hlam hμ₁ hμ₂, sedEmbeddedWeight_eq_div,
      div_mul_eq_mul_div]
  exact ⟨hs.summable, hs.tsum_eq.trans (by rw [sedGenerator_eq_tsum])⟩

/-- One-step expectation of any function against `sedEmbeddedKernel` equals its current value plus
`sedGenerator` divided by `sedJumpRate`. -/
theorem tsum_sedEmbeddedKernel_real_mul {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (ψ : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    Summable (fun q' ↦ (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * ψ q') ∧
      (∑' q', (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * ψ q') =
        ψ q + sedGenerator lam μ₁ μ₂ r ψ q / sedJumpRate lam μ₁ μ₂ q := by
  have hs : HasSum (fun q' ↦ (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * ψ q')
      ((∑' q', sedRateKernel lam μ₁ μ₂ r q q' * ψ q') / sedJumpRate lam μ₁ μ₂ q) := by
    refine ((summable_sedRateKernel_mul lam μ₁ μ₂ r ψ q).hasSum.div_const
      (sedJumpRate lam μ₁ μ₂ q)).congr_fun fun q' ↦ ?_
    rw [sedEmbeddedKernel_real_singleton hlam hμ₁ hμ₂, sedEmbeddedWeight_eq_div,
      div_mul_eq_mul_div]
  refine ⟨hs.summable, ?_⟩
  have hsub := (tsum_sedEmbeddedKernel_sub_eq hlam hμ₁ hμ₂ r ψ q).2
  have hs1 := hasSum_sedEmbeddedWeight hlam hμ₁ hμ₂ r q
  have hker := sedEmbeddedKernel_real_singleton hlam hμ₁ hμ₂ r q
  have hsplit := hs.summable.tsum_sub
    ((hs1.summable.mul_right (ψ q)).congr fun q' ↦ by rw [← hker])
  simp_rw [← mul_sub] at hsplit
  have hconst_eq : (∑' q', (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * ψ q) = ψ q := by
    rw [tsum_mul_right, show (∑' q', (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'}) = 1 by
      simpa only [hker] using hs1.tsum_eq, one_mul]
  linarith

/-! ### 2. Exponential Lyapunov function and one-step supermartingale drift -/

/-- Exponential Lyapunov function $W_r(q) = \exp(\theta_r \sqrt{\phi_r(q)})$. -/
noncomputable def expLyapunovW (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) : ℝ :=
  Real.exp (thetaExp lam μ₁ μ₂ r * Real.sqrt (lyapunovPhi r q))

lemma expLyapunovW_def : expLyapunovW =
    fun lam μ₁ μ₂ r q ↦ Real.exp (thetaExp lam μ₁ μ₂ r * Real.sqrt (lyapunovPhi r q)) := by rfl

@[simp, grind =] lemma expLyapunovW_apply (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    expLyapunovW lam μ₁ μ₂ r q =
      Real.exp (thetaExp lam μ₁ μ₂ r * Real.sqrt (lyapunovPhi r q)) := by rfl

lemma expLyapunovW_pos (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) : 0 < expLyapunovW lam μ₁ μ₂ r q :=
  Real.exp_pos _

/-- Quadratic-exponential upper bound $\exp(\theta y) \le 1 + \theta y + \frac{1}{2}\theta^2
\exp(\theta |y|) y^2$ for $\theta \ge 0$ and $y \in \mathbb{R}$. -/
theorem exp_mul_le_quad_abs {θ : ℝ} (hθ : 0 ≤ θ) (y : ℝ) :
    Real.exp (θ * y) ≤ 1 + θ * y + (1 / 2) * θ ^ 2 * Real.exp (θ * |y|) * y ^ 2 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; set x := θ * y
    let g : ℝ → ℝ := fun t ↦ 1 + t + (1 / 2) * t ^ 2 * Real.exp t - Real.exp t
    have hg : ∀ t, HasDerivAt g (1 + (t + (1 / 2) * t ^ 2) * Real.exp t - Real.exp t) t :=
      fun t ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
          convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
        dsimp only [g]
        convert (((hasDerivAt_id t).const_add 1).add
          (hd.mul (Real.hasDerivAt_exp t))).sub (Real.hasDerivAt_exp t) using 1
        · ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
        · ring
    have hm : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivWithinAt)
      fun t _ ↦ by
        have h1 : (1 - t) * Real.exp t ≤ 1 := by
          have hle := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero,
            show -t + 1 = 1 - t by ring] at hle
        linarith [show 0 ≤ (1 / 2) * t ^ 2 * Real.exp t by positivity]
    have h0 := hm (le_rfl : (0 : ℝ) ≤ 0) (mul_nonneg hθ hy) (mul_nonneg hθ hy)
    dsimp only [g] at h0; norm_num [Real.exp_zero] at h0
    have hrew : (1 / 2) * x ^ 2 * Real.exp x = (1 / 2) * θ ^ 2 * Real.exp x * y ^ 2 := by
      dsimp only [x]; ring
    linarith
  · rw [abs_of_nonpos hy]; set u := -(θ * y)
    let h : ℝ → ℝ := fun t ↦ 1 - t + (1 / 2) * t ^ 2 - Real.exp (-t)
    have hh : ∀ t, HasDerivAt h (-1 + t + Real.exp (-t)) t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
        convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        convert (hasDerivAt_id t).neg.exp using 1
        · ext s; simp
        · simp
      dsimp only [h]
      convert (((hasDerivAt_id t).const_sub 1).add hd).sub he using 1
      · ext s; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      · ring
    have hm : MonotoneOn h (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hh t).continuousAt.continuousWithinAt) (fun t _ ↦ (hh t).hasDerivWithinAt)
      fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]
    have hu : 0 ≤ u := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hy)
    have h0 := hm (le_rfl : (0 : ℝ) ≤ 0) hu hu
    dsimp only [h] at h0; norm_num [Real.exp_zero] at h0
    have hq := le_mul_of_one_le_right (by positivity : 0 ≤ (1 / 2) * u ^ 2) (Real.one_le_exp hu)
    have hrew : (1 / 2) * u ^ 2 * Real.exp u = (1 / 2) * θ ^ 2 * Real.exp (θ * -y) * y ^ 2 := by
      dsimp only [u]; rw [show θ * -y = -(θ * y) by ring]; ring
    rw [show θ * y = -u by dsimp only [u]; ring]; linarith

private lemma sedGenerator_expLyapunovW_nonpos {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {q : ℕ × ℕ}
    (hq : q ∉ compactSetC lam μ₁ μ₂ r) :
    sedGenerator lam μ₁ μ₂ r (expLyapunovW lam μ₁ μ₂ r) q ≤ 0 := by
  set θ := thetaExp lam μ₁ μ₂ r
  have hθ : 0 < θ := thetaExp_pos hlam hμ₁ hμ₂ hstab hr
  let Δ : ℕ × ℕ → ℝ := fun q' ↦ Real.sqrt (lyapunovPhi r q') - Real.sqrt (lyapunovPhi r q)
  have hM : 0 < max r 1 := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hsqrtM : 0 < Real.sqrt (2 * max r 1) := Real.sqrt_pos.mpr (by positivity)
  have hquad : ∀ q', sedRateKernel lam μ₁ μ₂ r q q' ≠ 0 →
      Real.exp (θ * |Δ q'|) * (Δ q') ^ 2 ≤ 4 * max r 1 := fun q' hne ↦ by
    have habs : |Δ q'| ≤ Real.sqrt (2 * max r 1) :=
      abs_sqrt_lyapunovPhi_sub_le hr.le (stepDist_le_one_of_sedRateKernel_ne_zero hne)
    have hexp : Real.exp (θ * |Δ q'|) ≤ 2 := by
      calc Real.exp (θ * |Δ q'|) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr <| by
            calc θ * |Δ q'| ≤ θ * Real.sqrt (2 * max r 1) := mul_le_mul_of_nonneg_left habs hθ.le
              _ ≤ (Real.log 2 / Real.sqrt (2 * max r 1)) * Real.sqrt (2 * max r 1) :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrtM.le
              _ = Real.log 2 := div_mul_cancel₀ _ hsqrtM.ne'
        _ = 2 := Real.exp_log (by norm_num)
    have hsq : (Δ q') ^ 2 ≤ 2 * max r 1 := by
      have h1 := sq_le_sq.mpr (by rwa [abs_of_pos hsqrtM] : |Δ q'| ≤ |Real.sqrt (2 * max r 1)|)
      rwa [Real.sq_sqrt (by positivity)] at h1
    nlinarith [sq_nonneg (Δ q')]
  have hterm : ∀ q', sedRateKernel lam μ₁ μ₂ r q q' *
      (expLyapunovW lam μ₁ μ₂ r q' - expLyapunovW lam μ₁ μ₂ r q) ≤
      expLyapunovW lam μ₁ μ₂ r q * (θ * (sedRateKernel lam μ₁ μ₂ r q q' * Δ q') +
        2 * θ ^ 2 * max r 1 * sedRateKernel lam μ₁ μ₂ r q q') := fun q' ↦ by
    by_cases hne : sedRateKernel lam μ₁ μ₂ r q q' = 0
    · simp [hne]
    · have hw : expLyapunovW lam μ₁ μ₂ r q' - expLyapunovW lam μ₁ μ₂ r q =
          expLyapunovW lam μ₁ μ₂ r q * (Real.exp (θ * Δ q') - 1) := by
        simp only [expLyapunovW_apply, Δ]; rw [mul_sub_one, ← Real.exp_add]; congr 1
        dsimp only [θ]; ring
      rw [hw, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (expLyapunovW_pos lam μ₁ μ₂ r q).le
      have hq4 := hquad q' hne
      have hbound : Real.exp (θ * Δ q') - 1 ≤ θ * Δ q' + 2 * θ ^ 2 * max r 1 := by
        nlinarith [exp_mul_le_quad_abs hθ.le (Δ q'),
          mul_le_mul_of_nonneg_left hq4 (show 0 ≤ (1 / 2) * θ ^ 2 by positivity)]
      nlinarith [sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r q q']
  have hs1 := (summable_sedRateKernel_mul lam μ₁ μ₂ r Δ q).mul_left θ
  have hs2 := (summable_sedRateKernel lam μ₁ μ₂ r q).mul_left (2 * θ ^ 2 * max r 1)
  rw [sedGenerator_eq_tsum]
  refine ((summable_sedRateKernel_mul lam μ₁ μ₂ r _ q).tsum_le_tsum hterm
    ((hs1.add hs2).mul_left _)).trans ?_
  rw [tsum_mul_left, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_sedRateKernel]
  refine mul_nonpos_of_nonneg_of_nonpos (expLyapunovW_pos lam μ₁ μ₂ r q).le ?_
  have hgenV : (∑' q', sedRateKernel lam μ₁ μ₂ r q q' * Δ q') ≤ -driftConstA lam μ₁ μ₂ r / 2 := by
    rw [← sedGenerator_eq_tsum]; exact sedGenerator_sqrt_lyapunovPhi_le hlam hμ₁ hμ₂ hstab hr hq
  have hν_le := sedJumpRate_le (lam := lam) hμ₁.le hμ₂.le q
  have hθ_mul : 2 * θ * max r 1 * (lam + μ₁ + μ₂) ≤ driftConstA lam μ₁ μ₂ r / 2 := by
    have hle : θ * (4 * max r 1 * (lam + μ₁ + μ₂)) ≤ driftConstA lam μ₁ μ₂ r :=
      (le_div_iff₀ (by positivity : 0 < 4 * max r 1 * (lam + μ₁ + μ₂))).mp (min_le_right _ _)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hgenV hθ.le,
    mul_le_mul_of_nonneg_left hν_le (show 0 ≤ 2 * θ ^ 2 * max r 1 by positivity),
    mul_le_mul_of_nonneg_left hθ_mul hθ.le]

/-- Outside $\mathcal{C}_r$, one step of `sedEmbeddedKernel` decreases or preserves
`expLyapunovW`. -/
theorem tsum_sedEmbeddedKernel_expLyapunovW_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {q : ℕ × ℕ}
    (hq : q ∉ compactSetC lam μ₁ μ₂ r) :
    (∑' q', (sedEmbeddedKernel lam μ₁ μ₂ r q).real {q'} * expLyapunovW lam μ₁ μ₂ r q') ≤
      expLyapunovW lam μ₁ μ₂ r q := by
  rw [(tsum_sedEmbeddedKernel_real_mul hlam hμ₁ hμ₂ r (expLyapunovW lam μ₁ μ₂ r) q).2]
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sedGenerator_expLyapunovW_nonpos hlam hμ₁ hμ₂ hstab hr hq)
    (sedJumpRate_pos hlam hμ₁ hμ₂ q).le]

/-- Outside $\mathcal{C}_r$, one step of `sedUniformizedKernel` decreases or preserves
`expLyapunovW`. -/
theorem tsum_sedUniformizedKernel_expLyapunovW_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {q : ℕ × ℕ}
    (hq : q ∉ compactSetC lam μ₁ μ₂ r) :
    (∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * expLyapunovW lam μ₁ μ₂ r q') ≤
      expLyapunovW lam μ₁ μ₂ r q := by
  rw [(tsum_sedUniformizedKernel_real_mul hlam hμ₁ hμ₂ r (expLyapunovW lam μ₁ μ₂ r) q).2]
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sedGenerator_expLyapunovW_nonpos hlam hμ₁ hμ₂ hstab hr hq) (totalRate_pos hlam hμ₁ hμ₂).le]

/-! ### 3. Stopped exponential supermartingale (`lem:martingale`) -/

/-- Stopped exponential Lyapunov process $W_r^{n \wedge T_{\mathcal{C}_r \cup \mathcal{M}_m}}$
along the discrete-epoch chain `sedEpochChain`. -/
noncomputable def sedStoppedW (lam μ₁ μ₂ r : ℝ) (q₀ : ℕ × ℕ) (m : ℕ) :
    ℕ → SystemSample → ℝ :=
  stoppedProcess (fun n ω ↦ expLyapunovW lam μ₁ μ₂ r (sedEpochChain r q₀ n ω))
    (sedEpochEntrance r q₀ (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m))

lemma sedStoppedW_def (lam μ₁ μ₂ r : ℝ) (q₀ : ℕ × ℕ) (m : ℕ) :
    sedStoppedW lam μ₁ μ₂ r q₀ m =
      stoppedProcess (fun n ω ↦ expLyapunovW lam μ₁ μ₂ r (sedEpochChain r q₀ n ω))
        (sedEpochEntrance r q₀ (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m)) := by rfl

@[simp, grind =] lemma sedStoppedW_apply (lam μ₁ μ₂ r : ℝ) (q₀ : ℕ × ℕ) (m n : ℕ)
    (ω : SystemSample) :
    sedStoppedW lam μ₁ μ₂ r q₀ m n ω =
      stoppedProcess (fun k ω' ↦ expLyapunovW lam μ₁ μ₂ r (sedEpochChain r q₀ k ω'))
        (sedEpochEntrance r q₀ (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m)) n ω := by rfl

private lemma expLyapunovW_le_of_sum_le {lam μ₁ μ₂ r : ℝ} (hr : 0 ≤ r) {q : ℕ × ℕ} {M : ℕ}
    (hsum : q.1 + q.2 ≤ M) :
    expLyapunovW lam μ₁ μ₂ r q ≤
      Real.exp (max (thetaExp lam μ₁ μ₂ r) 0 * Real.sqrt (lyapunovPhi r (M, M))) := by
  have hphi : lyapunovPhi r q ≤ lyapunovPhi r (M, M) :=
    lyapunovPhi_mono hr (by omega) (by omega)
  rw [expLyapunovW_apply]
  exact Real.exp_le_exp.mpr (mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt hphi)
    (Real.sqrt_nonneg _) (le_max_right _ _))

private lemma stoppedProcess_succ_sub_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ)
    (n : ℕ) (ω : Ω) :
    stoppedProcess X τ (n + 1) ω - stoppedProcess X τ n ω =
      if WithTop.some n < τ ω then X (n + 1) ω - X n ω else 0 := by
  rcases lt_or_ge (WithTop.some n) (τ ω) with hlt | hge
  · have hsucc : WithTop.some (n + 1) ≤ τ ω := by
      cases hτ : τ ω with
      | top => exact le_top
      | coe k => rw [hτ, WithTop.coe_lt_coe] at hlt; exact WithTop.coe_le_coe.mpr hlt
    rw [stoppedProcess_eq_of_le hsucc, stoppedProcess_eq_of_le hlt.le,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · rw [stoppedProcess_eq_of_ge (hge.trans (WithTop.coe_le_coe.mpr (Nat.le_succ n))),
      stoppedProcess_eq_of_ge hge, sub_self,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge)]

/-- **Lemma 4 (`lem:martingale`, epoch-chain supermartingale)**: under positive rates and
$\lambda < \mu_1 + \mu_2$, the stopped exponential process `sedStoppedW` is an
`epochFiltration`-supermartingale on `(SystemSample, systemMeasure lam μ₁ μ₂)` and satisfies the
one-step conditional-expectation inequality. -/
theorem lem_martingale {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q₀ : ℕ × ℕ) (m : ℕ) :
    Supermartingale (sedStoppedW lam μ₁ μ₂ r q₀ m) epochFiltration (systemMeasure lam μ₁ μ₂) ∧
      ∀ n : ℕ, (systemMeasure lam μ₁ μ₂)[sedStoppedW lam μ₁ μ₂ r q₀ m (n + 1) |
        epochFiltration n] ≤ᵐ[systemMeasure lam μ₁ μ₂] sedStoppedW lam μ₁ μ₂ r q₀ m n := by
  let P := systemMeasure lam μ₁ μ₂
  let A := compactSetC lam μ₁ μ₂ r ∪ overflowSetM m
  let τ := sedEpochEntrance r q₀ A
  have hτ : IsStoppingTime epochFiltration τ := isStoppingTime_sedEpochEntrance r q₀ A
  have hadp0 : StronglyAdapted epochFiltration
      (fun k ω ↦ expLyapunovW lam μ₁ μ₂ r (sedEpochChain r q₀ k ω)) := fun k ↦
    ((measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).comp
      (measurable_sedEpochChain_epochFiltration r q₀ k)).stronglyMeasurable
  have hadp : StronglyAdapted epochFiltration (sedStoppedW lam μ₁ μ₂ r q₀ m) :=
    hadp0.stoppedProcess_of_countable_range hτ (Set.to_countable _)
  have hint : ∀ n, Integrable (sedStoppedW lam μ₁ μ₂ r q₀ m n) P := fun n ↦ by
    let C : ℝ := Real.exp (max (thetaExp lam μ₁ μ₂ r) 0 *
      Real.sqrt (lyapunovPhi r (q₀.1 + q₀.2 + n, q₀.1 + q₀.2 + n)))
    refine Integrable.of_bound ((hadp n).mono (epochFiltration.le n)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, sedStoppedW_apply]
    rcases le_total (WithTop.some n) (τ ω) with hle | hlt
    · rw [stoppedProcess_eq_of_le hle, abs_of_pos (expLyapunovW_pos _ _ _ _ _)]
      exact expLyapunovW_le_of_sum_le hr.le (sum_sedEpochChain_le r q₀ n ω)
    · rw [stoppedProcess_eq_of_ge hlt, abs_of_pos (expLyapunovW_pos _ _ _ _ _)]
      have hle_n : (τ ω).untopA ≤ n := by
        cases h : τ ω with
        | top => rw [h] at hlt; exact absurd hlt (not_le_of_gt (WithTop.coe_lt_top n))
        | coe k =>
          rw [h] at hlt
          rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top : (WithTop.some k : WithTop ℕ) ≠ ⊤),
            WithTop.untop_coe]
          exact WithTop.coe_le_coe.mp hlt
      exact expLyapunovW_le_of_sum_le hr.le
        ((sum_sedEpochChain_le r q₀ _ ω).trans (Nat.add_le_add_left hle_n _))
  have hce : ∀ n, P[sedStoppedW lam μ₁ μ₂ r q₀ m (n + 1) | epochFiltration n] ≤ᵐ[P]
      sedStoppedW lam μ₁ μ₂ r q₀ m n := fun n ↦ by
    let F : ((ℕ × ℕ) × Bool) × SystemSample → ℝ := fun p ↦
      if p.1.2 then expLyapunovW lam μ₁ μ₂ r (sedMarkStep r p.1.1 (epochMark 0 p.2)) -
        expLyapunovW lam μ₁ μ₂ r p.1.1
      else 0
    let Z : SystemSample → (ℕ × ℕ) × Bool := fun ω ↦
      (sedEpochChain r q₀ n ω, decide (WithTop.some n < τ ω))
    have hZ_m : Measurable[epochFiltration n] Z := by
      have hlt_m : MeasurableSet[epochFiltration n] {ω | WithTop.some n < τ ω} := by
        convert (hτ.measurableSet_le n).compl using 1; ext ω; simp [not_le]
      have hdec_m : Measurable[epochFiltration n] (fun ω ↦ decide (WithTop.some n < τ ω)) := by
        have h1 : (fun ω ↦ decide (WithTop.some n < τ ω)) =
            fun ω ↦ if WithTop.some n < τ ω then true else false := by
          ext ω; split_ifs with hc <;> [exact decide_eq_true hc; exact decide_eq_false hc]
        rw [h1]
        exact Measurable.ite hlt_m measurable_const measurable_const
      exact (measurable_sedEpochChain_epochFiltration r q₀ n).prodMk hdec_m
    have hF_m : Measurable F := by
      let step : ((ℕ × ℕ) × Bool) × EventMark → ℝ := fun p ↦
        if p.1.2 then expLyapunovW lam μ₁ μ₂ r (sedMarkStep r p.1.1 p.2) -
          expLyapunovW lam μ₁ μ₂ r p.1.1
        else 0
      exact (measurable_of_countable step).comp
        (measurable_fst.prodMk ((measurable_epochMark 0).comp measurable_snd))
    have hinc_eq : (fun ω ↦ sedStoppedW lam μ₁ μ₂ r q₀ m (n + 1) ω -
        sedStoppedW lam μ₁ μ₂ r q₀ m n ω) = fun ω ↦ F (Z ω, shiftSample n ω) := by
      ext ω
      rw [sedStoppedW_apply, sedStoppedW_apply, stoppedProcess_succ_sub_eq]
      dsimp only [F, Z, τ, A]
      rw [epochMark_shiftSample, add_zero, sedEpochChain_succ]
      by_cases hlt : WithTop.some n <
          sedEpochEntrance r q₀ (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) ω
      · simp only [hlt, decide_true, ↓reduceIte]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hce_inc := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (epochFiltration.le n) hZ_m (measurable_shiftSample n)
      (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ n).symm hF_m.stronglyMeasurable
      (hinc_eq ▸ (hint (n + 1)).sub (hint n))
    rw [(measurePreserving_shiftSample hlam hμ₁ hμ₂ n).map_eq] at hce_inc
    have hnonpos : ∀ ω, ∫ ω', F (Z ω, ω') ∂P ≤ 0 := fun ω ↦ by
      dsimp only [F, Z]
      by_cases hlt : WithTop.some n < τ ω
      · have hnotC : sedEpochChain r q₀ n ω ∉ compactSetC lam μ₁ μ₂ r := fun hC ↦
          notMem_of_lt_hittingAfter (by simpa only [τ, sedEpochEntrance_apply] using hlt)
            (Nat.zero_le n) (Or.inl hC)
        simp only [hlt, decide_true, ↓reduceIte]
        let q := sedEpochChain r q₀ n ω
        let g : ℕ × ℕ → ℝ := fun q' ↦
          expLyapunovW lam μ₁ μ₂ r q' - expLyapunovW lam μ₁ μ₂ r q
        have hlaw_step : HasLaw (sedMarkStep r q ∘ epochMark 0)
            (sedUniformizedKernel lam μ₁ μ₂ r q) P := by
          refine ⟨((measurable_of_countable _).comp (measurable_epochMark 0)).aemeasurable, ?_⟩
          rw [← Measure.map_map (measurable_of_countable _) (measurable_epochMark 0),
            (hasLaw_epochMark hlam hμ₁ hμ₂ 0).map_eq, map_sedMarkStep_eventMarkMeasure hlam hμ₁ hμ₂]
        have hint_g : Integrable (fun ω' ↦ g (sedMarkStep r q (epochMark 0 ω'))) P :=
          Integrable.of_bound ((measurable_of_countable (g ∘ sedMarkStep r q)).comp
            (measurable_epochMark 0)).aestronglyMeasurable
            (|g (q.1 + 1, q.2)| + |g (q.1, q.2 + 1)| + |g (q.1 - 1, q.2)| + |g (q.1, q.2 - 1)|)
            (Filter.Eventually.of_forall fun ω' ↦ by
              rw [Real.norm_eq_abs]
              cases epochMark 0 ω' <;> simp only [sedMarkStep_arrival, sedMarkStep_serviceOne,
                sedMarkStep_serviceTwo] <;> (try split_ifs) <;>
                linarith [abs_nonneg (g (q.1 + 1, q.2)), abs_nonneg (g (q.1, q.2 + 1)),
                  abs_nonneg (g (q.1 - 1, q.2)), abs_nonneg (g (q.1, q.2 - 1))])
        have hint_q : Integrable g (sedUniformizedKernel lam μ₁ μ₂ r q) := by
          rw [← hlaw_step.map_eq]
          exact (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
            hlaw_step.aemeasurable).mpr hint_g
        have hint_map : ∫ ω', g (sedMarkStep r q (epochMark 0 ω')) ∂P =
            ∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * g q' := by
          change ∫ ω', g ((sedMarkStep r q ∘ epochMark 0) ω') ∂P = _
          rw [← integral_map hlaw_step.aemeasurable
            (measurable_of_countable g).aestronglyMeasurable, hlaw_step.map_eq]
          simpa only [smul_eq_mul] using integral_countable hint_q
        have hsum_step := (tsum_sedUniformizedKernel_real_mul hlam hμ₁ hμ₂ r
          (expLyapunovW lam μ₁ μ₂ r) q).1
        have hsum_id := (tsum_sedUniformizedKernel_real_mul hlam hμ₁ hμ₂ r (fun _ ↦ 1) q).1
        have hprob1 : (∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} *
            expLyapunovW lam μ₁ μ₂ r q) = expLyapunovW lam μ₁ μ₂ r q := by
          have h1 := (tsum_sedUniformizedKernel_real_mul hlam hμ₁ hμ₂ r (fun _ ↦ 1) q).2
          have hgen1 : sedGenerator lam μ₁ μ₂ r (fun _ ↦ (1 : ℝ)) q = 0 := by
            rw [sedGenerator_eq_tsum]; simp
          rw [hgen1, zero_div, add_zero] at h1
          simp_rw [mul_one] at h1; rw [tsum_mul_right, h1, one_mul]
        have htsum_eq : (∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * g q') =
            (∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} *
              expLyapunovW lam μ₁ μ₂ r q') - expLyapunovW lam μ₁ μ₂ r q := by
          have hs := hsum_step.tsum_sub
            ((by simpa using hsum_id : Summable fun q' ↦
              (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'}).mul_right
                (expLyapunovW lam μ₁ μ₂ r q))
          rw [hprob1] at hs
          rwa [show (fun q' ↦ (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * g q') =
            fun q' ↦ (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} *
              expLyapunovW lam μ₁ μ₂ r q' - (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} *
                expLyapunovW lam μ₁ μ₂ r q from funext fun q' ↦ by dsimp only [g]; ring]
        change ∫ ω', g (sedMarkStep r q (epochMark 0 ω')) ∂P ≤ 0
        rw [hint_map, htsum_eq]
        linarith [tsum_sedUniformizedKernel_expLyapunovW_le hlam hμ₁ hμ₂ hstab hr hnotC]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, integral_zero, le_rfl]
    have hce_inc_le : P[sedStoppedW lam μ₁ μ₂ r q₀ m (n + 1) -
        sedStoppedW lam μ₁ μ₂ r q₀ m n | epochFiltration n] ≤ᵐ[P] 0 :=
      (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hinc_eq ω)).trans hce_inc
        |>.trans_le (Filter.Eventually.of_forall hnonpos)
    have hce_n := Filter.EventuallyEq.of_eq (l := ae P)
      (condExp_of_stronglyMeasurable (epochFiltration.le n) (hadp n) (hint n))
    filter_upwards [condExp_sub (hint (n + 1)) (hint n) (epochFiltration n), hce_n, hce_inc_le]
      with ω h1 h2 h3
    change P[sedStoppedW lam μ₁ μ₂ r q₀ m (n + 1) -
      sedStoppedW lam μ₁ μ₂ r q₀ m n | epochFiltration n] ω ≤ 0 at h3
    rw [h1, Pi.sub_apply, h2] at h3; linarith
  exact ⟨supermartingale_nat hadp hint hce, hce⟩

private lemma ae_sum_succ_le_markovChainLaw {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (ν : Measure (ℕ × ℕ)) (k : ℕ) :
    ∀ᵐ x ∂TauCeti.Probability.markovChainLaw ν (sedEmbeddedKernel lam μ₁ μ₂ r),
      (x (k + 1)).1 + (x (k + 1)).2 ≤ (x k).1 + (x k).2 + 1 := by
  let κ := sedEmbeddedKernel lam μ₁ μ₂ r
  rw [ae_iff]; let bad : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {p | ¬ (p.2.1 + p.2.2 ≤ p.1.1 + p.1.2 + 1)}
  rw [show {x : ℕ → ℕ × ℕ | ¬ ((x (k + 1)).1 + (x (k + 1)).2 ≤ (x k).1 + (x k).2 + 1)} =
      (fun x : ℕ → ℕ × ℕ ↦ (x k, x (k + 1))) ⁻¹' bad from rfl,
    ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))) .of_discrete,
    TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply .of_discrete]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
  change κ z (Prod.mk z ⁻¹' bad) = 0
  rw [show Prod.mk z ⁻¹' bad = {z' | ¬ (z'.1 + z'.2 ≤ z.1 + z.2 + 1)} from rfl,
    ← Measure.sum_smul_dirac (κ z), Measure.sum_apply _ .of_discrete]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
    Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
  refine tsum_eq_zero_iff.mpr fun z' ↦ ?_
  by_cases hz' : z'.1 + z'.2 ≤ z.1 + z.2 + 1
  · simp [hz']
  · have h0 : κ z {z'} = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (κ z) {z'}), ← measureReal_def]
      have hreal0 : (κ z).real {z'} = 0 := by
        by_contra hne
        rw [sedEmbeddedKernel_real_singleton hlam hμ₁ hμ₂] at hne
        split_ifs at hne with heq
        · exact absurd rfl hne
        · have hstep := stepDist_le_one_of_sedRateKernel_ne_zero (lam := lam) (μ₁ := μ₁)
            (μ₂ := μ₂) (r := r) (q := z) (q' := z') fun h ↦ hne (by simp [h])
          exact hz' (by omega)
      simp [hreal0]
    simp [hz', h0]

/-- Stopped exponential Lyapunov process along the canonical embedded Markov chain on `ℕ → ℕ × ℕ`
for `sedEmbeddedKernel`. -/
noncomputable def sedEmbeddedStoppedW (lam μ₁ μ₂ r : ℝ) (m : ℕ) :
    ℕ → (ℕ → ℕ × ℕ) → ℝ :=
  stoppedProcess (fun n x ↦ expLyapunovW lam μ₁ μ₂ r (x n))
    (hittingAfter (fun n x ↦ x n) (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) 0)

/-- **Lemma 4 (`lem:martingale`, embedded Markov chain)**: along the embedded jump chain with law
`markovChainLaw (Measure.dirac q₀) (sedEmbeddedKernel lam μ₁ μ₂ r)`, the stopped exponential
process `sedEmbeddedStoppedW` is a `Filtration.piLE`-supermartingale and satisfies the one-step
conditional expectation inequality. -/
theorem lem_martingale_embedded {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q₀ : ℕ × ℕ) (m : ℕ) :
    Supermartingale (sedEmbeddedStoppedW lam μ₁ μ₂ r m) Filtration.piLE
        (TauCeti.Probability.markovChainLaw (Measure.dirac q₀)
          (sedEmbeddedKernel lam μ₁ μ₂ r)) ∧
      ∀ n : ℕ, (TauCeti.Probability.markovChainLaw (Measure.dirac q₀)
          (sedEmbeddedKernel lam μ₁ μ₂ r))[sedEmbeddedStoppedW lam μ₁ μ₂ r m (n + 1) |
            Filtration.piLE n] ≤ᵐ[TauCeti.Probability.markovChainLaw (Measure.dirac q₀)
              (sedEmbeddedKernel lam μ₁ μ₂ r)]
          sedEmbeddedStoppedW lam μ₁ μ₂ r m n := by
  let κ := sedEmbeddedKernel lam μ₁ μ₂ r
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac q₀) κ
  let τ : (ℕ → ℕ × ℕ) → WithTop ℕ :=
    hittingAfter (fun n x ↦ x n) (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) 0
  have hτ : IsStoppingTime Filtration.piLE τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter .of_discrete
  have hadp0 : StronglyAdapted Filtration.piLE (fun k (x : ℕ → ℕ × ℕ) ↦
      expLyapunovW lam μ₁ μ₂ r (x k)) := fun k ↦
    ((measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).comp
      (Filtration.adapted_piLE k)).stronglyMeasurable
  have hadp : StronglyAdapted Filtration.piLE (sedEmbeddedStoppedW lam μ₁ μ₂ r m) :=
    hadp0.stoppedProcess_of_countable_range hτ (Set.to_countable _)
  have int_eval_of : ∀ (q : ℕ × ℕ) (k : ℕ),
      Integrable (fun x : ℕ → ℕ × ℕ ↦ expLyapunovW lam μ₁ μ₂ r (x k))
        (TauCeti.Probability.markovChainLaw (Measure.dirac q) κ) := fun q k ↦ by
    let Q := TauCeti.Probability.markovChainLaw (Measure.dirac q) κ
    have hae : ∀ᵐ x ∂Q, (x k).1 + (x k).2 ≤ q.1 + q.2 + k := by
      induction k with
      | zero =>
        filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) q] with
          x hx using by rw [hx]; simp
      | succ k ih =>
        filter_upwards [ih, ae_sum_succ_le_markovChainLaw hlam hμ₁ hμ₂ (Measure.dirac q) k] with
          x h1 h2 using by omega
    refine Integrable.of_bound ((measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).comp
      (measurable_pi_apply k)).aestronglyMeasurable
      (Real.exp (max (thetaExp lam μ₁ μ₂ r) 0 *
        Real.sqrt (lyapunovPhi r (q.1 + q.2 + k, q.1 + q.2 + k))))
      (hae.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (expLyapunovW_pos _ _ _ _ _)]
        exact expLyapunovW_le_of_sum_le hr.le hx)
  have hint_eval : ∀ k, Integrable (fun x ↦ expLyapunovW lam μ₁ μ₂ r (x k)) P := int_eval_of q₀
  have hint : ∀ n, Integrable (sedEmbeddedStoppedW lam μ₁ μ₂ r m n) P := fun n ↦
    integrable_stoppedProcess hτ hint_eval n
  have hce : ∀ n, P[sedEmbeddedStoppedW lam μ₁ μ₂ r m (n + 1) | Filtration.piLE n] ≤ᵐ[P]
      sedEmbeddedStoppedW lam μ₁ μ₂ r m n := fun n ↦ by
    let g : (ℕ → ℕ × ℕ) → ℝ := fun y ↦ expLyapunovW lam μ₁ μ₂ r (y 1) -
      expLyapunovW lam μ₁ μ₂ r (y 0)
    let sh := TauCeti.Probability.shift (ℕ × ℕ)
    have hsucc_eq : ∀ x : ℕ → ℕ × ℕ,
        sedEmbeddedStoppedW lam μ₁ μ₂ r m (n + 1) x - sedEmbeddedStoppedW lam μ₁ μ₂ r m n x =
          {x | WithTop.some n < τ x}.indicator (fun x ↦ g (sh^[n] x)) x := fun x ↦ by
      simp only [sedEmbeddedStoppedW, g, sh, stoppedProcess_succ_sub_eq]
      dsimp only [τ]
      by_cases hlt : WithTop.some n <
          hittingAfter (fun n x ↦ x n) (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) 0 x
      · rw [Set.indicator_of_mem hlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          TauCeti.Probability.shift_iterate_apply, TauCeti.Probability.shift_iterate_apply,
          zero_add, Nat.add_comm 1 n]
      · rw [Set.indicator_of_notMem hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    have hg_sm : StronglyMeasurable g :=
      (((measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).comp (measurable_pi_apply 1)).sub
        ((measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).comp
          (measurable_pi_apply 0))).stronglyMeasurable
    have hg_shift_int : Integrable (fun x ↦ g (sh^[n] x)) P := by
      rw [show (fun x ↦ g (sh^[n] x)) = fun x ↦
          expLyapunovW lam μ₁ μ₂ r (x (n + 1)) - expLyapunovW lam μ₁ μ₂ r (x n) by
        ext x; simp [g, sh, TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 n]]
      exact (hint_eval (n + 1)).sub (hint_eval n)
    have hg_int : Integrable g
        (TauCeti.Probability.markovChainLaw ((κ ^ n : Kernel (ℕ × ℕ) (ℕ × ℕ)) ∘ₘ Measure.dirac q₀)
          κ) := by
      rw [← Measure.markovChainLaw_map_shift_iterate (Measure.dirac q₀) κ n]
      exact (integrable_map_measure hg_sm.aestronglyMeasurable
        (TauCeti.Probability.measurable_shift_iterate n).aemeasurable).mpr hg_shift_int
    have hce_shift := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac q₀) κ n hg_int
    have hlt_m : MeasurableSet[Filtration.piLE n] {x | WithTop.some n < τ x} := by
      convert (hτ.measurableSet_le n).compl using 1; ext x; simp [not_le]
    have heq_cond : P[sedEmbeddedStoppedW lam μ₁ μ₂ r m (n + 1) -
        sedEmbeddedStoppedW lam μ₁ μ₂ r m n | Filtration.piLE n] =ᵐ[P]
        {x | WithTop.some n < τ x}.indicator
          (fun x ↦ ∫ y, g y ∂TauCeti.Probability.markovChainLaw (Measure.dirac (x n)) κ) := by
      refine (condExp_congr_ae (Filter.Eventually.of_forall hsucc_eq)).trans
        ((condExp_indicator hg_shift_int hlt_m).trans ?_)
      filter_upwards [hce_shift] with x hx
      simp only [Set.indicator_apply]; split_ifs <;> [exact hx; rfl]
    have hstep_le : ∀ x, WithTop.some n < τ x →
        (∫ y, g y ∂TauCeti.Probability.markovChainLaw (Measure.dirac (x n)) κ) ≤ 0 :=
      fun x hlt ↦ by
        let Q := TauCeti.Probability.markovChainLaw (Measure.dirac (x n)) κ
        have hae_y0 : ∀ᵐ y ∂Q, y 0 = x n :=
          TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) (x n)
        have hlaw_y1 : HasLaw (fun y : ℕ → ℕ × ℕ ↦ y 1) (κ (x n)) Q := by
          have hev := (⟨measurable_id.aemeasurable, Measure.map_id⟩ :
            HasLaw (fun y k ↦ y k) Q Q).eval_markovChainLaw (κ := κ) (ν := Measure.dirac (x n)) 1
          rwa [pow_one, Measure.dirac_bind (Kernel.measurable κ) (x n)] at hev
        have hint_y1 := int_eval_of (x n) 1
        have hint_y0 := int_eval_of (x n) 0
        have hy0_int : ∫ y, expLyapunovW lam μ₁ μ₂ r (y 0) ∂Q =
            expLyapunovW lam μ₁ μ₂ r (x n) := by
          rw [integral_congr_ae (hae_y0.mono fun y hy0 ↦ by rw [hy0]), integral_const,
            smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        rw [integral_sub hint_y1 hint_y0, hy0_int]
        have hint_map : Integrable (expLyapunovW lam μ₁ μ₂ r) (κ (x n)) := by
          rw [← hlaw_y1.map_eq]
          exact (integrable_map_measure
            (measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).aestronglyMeasurable
            (measurable_pi_apply 1).aemeasurable).mpr hint_y1
        have h1_eq : ∫ y, expLyapunovW lam μ₁ μ₂ r (y 1) ∂Q =
            ∑' q', (κ (x n)).real {q'} * expLyapunovW lam μ₁ μ₂ r q' := by
          rw [← integral_map (measurable_pi_apply 1).aemeasurable
            (measurable_of_countable (expLyapunovW lam μ₁ μ₂ r)).aestronglyMeasurable,
            hlaw_y1.map_eq]
          simpa only [smul_eq_mul] using integral_countable hint_map
        rw [h1_eq]
        have hxC : x n ∉ compactSetC lam μ₁ μ₂ r :=
          fun hC ↦ notMem_of_lt_hittingAfter hlt (Nat.zero_le n) (Or.inl hC)
        linarith [tsum_sedEmbeddedKernel_expLyapunovW_le hlam hμ₁ hμ₂ hstab hr hxC]
    have hce_inc_le : P[sedEmbeddedStoppedW lam μ₁ μ₂ r m (n + 1) -
        sedEmbeddedStoppedW lam μ₁ μ₂ r m n | Filtration.piLE n] ≤ᵐ[P] 0 :=
      heq_cond.trans_le (Filter.Eventually.of_forall fun x ↦ by
        by_cases hlt : WithTop.some n < τ x
        · rw [Set.indicator_of_mem hlt]; exact hstep_le x hlt
        · rw [Set.indicator_of_notMem hlt]; exact le_rfl)
    have hce_n := Filter.EventuallyEq.of_eq (l := ae P)
      (condExp_of_stronglyMeasurable (Filtration.le Filtration.piLE n) (hadp n) (hint n))
    filter_upwards [condExp_sub (hint (n + 1)) (hint n) (Filtration.piLE n), hce_n, hce_inc_le]
      with x h1 h2 h3
    change P[sedEmbeddedStoppedW lam μ₁ μ₂ r m (n + 1) -
      sedEmbeddedStoppedW lam μ₁ μ₂ r m n | Filtration.piLE n] x ≤ 0 at h3
    rw [h1, Pi.sub_apply, h2] at h3; linarith
  exact ⟨supermartingale_nat hadp hint hce, hce⟩

/-! ### 4. Pre-compact overflow hitting probability (`lem:hitting_probability`) -/

/-- Measurability of the event that `sedEpochEntrance r x A` is finite and lands in `B`. -/
lemma measurableSet_sedEpochEntrance_ne_top_and_mem (r : ℝ) (x : ℕ × ℕ) (A B : Set (ℕ × ℕ)) :
    MeasurableSet {ω | sedEpochEntrance r x A ω ≠ ⊤ ∧
      sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω ∈ B} := by
  have hUnion : {ω | sedEpochEntrance r x A ω ≠ ⊤ ∧
      sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω ∈ B} =
      ⋃ k : ℕ, {ω | sedEpochEntrance r x A ω = WithTop.some k} ∩ sedEpochChain r x k ⁻¹' B := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hne, hmem⟩ ↦ ?_, fun ⟨k, hk, hmem⟩ ↦ ⟨hk ▸ WithTop.coe_ne_top, ?_⟩⟩
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      exact ⟨k, hk.symm, by rwa [← hk, WithTop.untopD_coe] at hmem⟩
    · rwa [hk, WithTop.untopD_coe]
  exact hUnion ▸ MeasurableSet.iUnion fun k ↦ (epochFiltration.le k _
    ((isStoppingTime_sedEpochEntrance r x A).measurableSet_eq_of_countable k)).inter
    ((measurable_sedEpochChain r x k) .of_discrete)

/-- Stopped-$\sigma$-algebra measurability of hitting-location events for `sedEpochEntrance`. -/
lemma measurableSet_stoppedShiftSample_event {r : ℝ} {x : ℕ × ℕ} {A S : Set (ℕ × ℕ)} :
    MeasurableSet[(isStoppingTime_sedEpochEntrance r x A).measurableSpace]
      {ω | sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω ∈ S} := by
  let τ := sedEpochEntrance r x A
  have hτ := isStoppingTime_sedEpochEntrance r x A
  refine (hτ.measurableSet _).mpr ⟨?_, fun i ↦ ?_⟩
  · have htop : MeasurableSet[⨆ t, epochFiltration t] {ω | τ ω = ⊤} := by
      have hmk : ∀ k : ℕ, MeasurableSet[⨆ t, epochFiltration t] {ω | τ ω = WithTop.some k} :=
        fun k ↦ le_iSup epochFiltration k _ (hτ.measurableSet_eq_of_countable k)
      rw [show {ω | τ ω = ⊤} = (⋃ k : ℕ, {ω | τ ω = WithTop.some k})ᶜ by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
        exact ⟨fun h k hk ↦ WithTop.coe_ne_top (hk.symm.trans h), fun h ↦
          Classical.byContradiction fun hne ↦
            let ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne; h k hk.symm⟩]
      exact (MeasurableSet.iUnion hmk).compl
    have hU : {ω | sedEpochChain r x ((τ ω).untopD 0) ω ∈ S} =
        (⋃ k : ℕ, {ω | τ ω = WithTop.some k} ∩ sedEpochChain r x k ⁻¹' S) ∪
          ({ω | τ ω = ⊤} ∩ sedEpochChain r x 0 ⁻¹' S) := by
      ext ω; simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_preimage]
      cases h : τ ω with
      | top => simp
      | coe k =>
        simp only [WithTop.untopD_coe, WithTop.coe_inj, WithTop.coe_ne_top, false_and, or_false]
        exact ⟨fun hs ↦ ⟨k, rfl, hs⟩, fun ⟨_, heq, hs⟩ ↦ heq ▸ hs⟩
    rw [hU]
    exact (MeasurableSet.iUnion fun k ↦
      (le_iSup epochFiltration k _ (hτ.measurableSet_eq_of_countable k)).inter
        (le_iSup epochFiltration k _
          ((measurable_sedEpochChain_epochFiltration r x k) .of_discrete))).union
      (htop.inter (le_iSup epochFiltration 0 _
        ((measurable_sedEpochChain_epochFiltration r x 0) .of_discrete)))
  · have hU : {ω | sedEpochChain r x ((τ ω).untopD 0) ω ∈ S} ∩ {ω | τ ω ≤ WithTop.some i} =
        ⋃ j ∈ Finset.Iic i, {ω | τ ω = WithTop.some j} ∩ sedEpochChain r x j ⁻¹' S := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_Iic, mem_preimage]
      refine ⟨fun ⟨hS, hle⟩ ↦ ?_, fun ⟨j, hj, heq, hS⟩ ↦ ⟨?_, heq ▸ WithTop.coe_le_coe.mpr hj⟩⟩
      · cases h : τ ω with
        | top => rw [h] at hle; exact absurd hle (WithTop.not_top_le_coe i)
        | coe j =>
          rw [h] at hle hS; rw [WithTop.untopD_coe] at hS
          exact ⟨j, WithTop.coe_le_coe.mp hle, rfl, hS⟩
      · rwa [heq, WithTop.untopD_coe]
    rw [hU]
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
      (epochFiltration.mono (Finset.mem_Iic.mp hj) _ (hτ.measurableSet_eq_of_countable j)).inter
        (epochFiltration.mono (Finset.mem_Iic.mp hj) _
          ((measurable_sedEpochChain_epochFiltration r x j) .of_discrete))

/-- **Lemma 5 (`lem:hitting_probability`, discrete epoch chain)**: for any $m \in \mathbb{N}$
and starting state $y \in \mathbb{N}^2$, the probability that `sedEpochChain` hits
$\mathcal{M}_m$ before $\mathcal{C}_r$ is at most
$\exp(-\theta_r (m \sqrt{(r \wedge 1)/2} - \sqrt{\phi_r(y)}))$. -/
theorem lem_hitting_probability_epoch {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (m : ℕ) (y : ℕ × ℕ) :
    (systemMeasure lam μ₁ μ₂).real
        {ω | sedEpochEntrance r y (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) ω ≠ ⊤ ∧
          sedEpochChain r y
            ((sedEpochEntrance r y (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) ω).untopD 0) ω ∈
              overflowSetM m} ≤
      Real.exp (-thetaExp lam μ₁ μ₂ r *
        ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (lyapunovPhi r y))) := by
  let P := systemMeasure lam μ₁ μ₂
  let A := compactSetC lam μ₁ μ₂ r ∪ overflowSetM m
  let τ := sedEpochEntrance r y A
  have hsup := (lem_martingale hlam hμ₁ hμ₂ hstab hr y m).1
  let B : ℝ := Real.exp (thetaExp lam μ₁ μ₂ r * ((m : ℝ) * Real.sqrt (min r 1 / 2)))
  have hB : 0 < B := Real.exp_pos _
  have hθ : 0 < thetaExp lam μ₁ μ₂ r := thetaExp_pos hlam hμ₁ hμ₂ hstab hr
  let E : ℕ → Set SystemSample := fun N ↦
    {ω | τ ω ≤ WithTop.some N ∧ sedEpochChain r y ((τ ω).untopD 0) ω ∈ overflowSetM m}
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N ↦
    (epochFiltration.le N _ ((isStoppingTime_sedEpochEntrance r y A).measurableSet_le N)).inter
      ((isStoppingTime_sedEpochEntrance r y A).measurableSpace_le _
        (measurableSet_stoppedShiftSample_event (r := r) (x := y) (A := A) (S := overflowSetM m)))
  have hE_bound : ∀ N : ℕ, P.real (E N) ≤ Real.exp (-thetaExp lam μ₁ μ₂ r *
      ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (lyapunovPhi r y))) := fun N ↦ by
    have hW_0 : ∫ ω, sedStoppedW lam μ₁ μ₂ r y m 0 ω ∂P = expLyapunovW lam μ₁ μ₂ r y := by
      have h0 : ∀ ω, sedStoppedW lam μ₁ μ₂ r y m 0 ω = expLyapunovW lam μ₁ μ₂ r y := fun ω ↦ by
        rw [sedStoppedW_apply, stoppedProcess_eq_of_le (i := 0) bot_le]
        simp
      simp_rw [h0, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    have hW_le : ∫ ω, sedStoppedW lam μ₁ μ₂ r y m N ω ∂P ≤ expLyapunovW lam μ₁ μ₂ r y := by
      have h := hsup.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
      rwa [setIntegral_univ, setIntegral_univ, hW_0] at h
    have hlow : ∀ ω ∈ E N, B ≤ sedStoppedW lam μ₁ μ₂ r y m N ω := fun ω hω ↦ by
      have hstopped : sedStoppedW lam μ₁ μ₂ r y m N ω =
          expLyapunovW lam μ₁ μ₂ r (sedEpochChain r y ((τ ω).untopD 0) ω) := by
        rw [sedStoppedW_apply, stoppedProcess_eq_of_ge hω.1]
        congr 2
        cases hτ_eq : τ ω with
        | top =>
          change τ ω ≤ WithTop.some N ∧ _ at hω; rw [hτ_eq] at hω
          exact absurd hω.1 (not_le_of_gt (WithTop.coe_lt_top N))
        | coe k =>
          rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top : (WithTop.some k : WithTop ℕ) ≠ ⊤),
            WithTop.untop_coe, WithTop.untopD_coe]
      rw [hstopped, expLyapunovW_apply]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sqrt_lyapunovPhi_ge_of_mem_overflowSetM hr hω.2) hθ.le)
    have hset_le : B * P.real (E N) ≤ ∫ ω in E N, sedStoppedW lam μ₁ μ₂ r y m N ω ∂P := by
      have h1 := setIntegral_mono_on (integrableOn_const (C := B) (hs := measure_ne_top P (E N)))
        (hsup.integrable N).integrableOn (hE_meas N) hlow
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
    have hset_int_le : ∫ ω in E N, sedStoppedW lam μ₁ μ₂ r y m N ω ∂P ≤
        ∫ ω, sedStoppedW lam μ₁ μ₂ r y m N ω ∂P :=
      setIntegral_le_integral (hsup.integrable N) (Filter.Eventually.of_forall fun ω ↦ by
        rw [sedStoppedW_apply]; dsimp only [stoppedProcess]; exact (expLyapunovW_pos _ _ _ _ _).le)
    refine ((le_div_iff₀' hB).mpr (hset_le.trans (hset_int_le.trans hW_le))).trans_eq ?_
    rw [expLyapunovW_apply, ← Real.exp_sub]; congr 1; ring
  have hUnion : {ω | τ ω ≠ ⊤ ∧ sedEpochChain r y ((τ ω).untopD 0) ω ∈ overflowSetM m} =
      ⋃ N : ℕ, E N := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, E]
    refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun ⟨N, hN, hm⟩ ↦ ⟨ne_top_of_le_ne_top WithTop.coe_ne_top hN, hm⟩⟩
    obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hne; exact ⟨N, by rw [← hN], hm⟩
  rw [hUnion]
  have htend := tendsto_measure_iUnion_atTop (μ := P)
    (fun _ _ hN _ hω ↦ ⟨hω.1.trans (WithTop.coe_le_coe.mpr hN), hω.2⟩ : Monotone E)
  have htend_real : Tendsto (fun N ↦ P.real (E N)) atTop (𝓝 (P.real (⋃ N, E N))) := by
    simpa only [measureReal_def, Function.comp_def] using
      ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto).comp htend
  exact le_of_tendsto htend_real (Filter.Eventually.of_forall hE_bound)

/-- **Lemma 5 (`lem:hitting_probability`)**: under positive rates, $\lambda < \mu_1 + \mu_2$,
$r > 0$, $m \in \mathbb{N}$, and $y \notin \mathcal{C}_r \cup \mathcal{M}_m$, the probability that
$Q_r^{\mathrm{SED}}(t)$ enters $\mathcal{M}_m$ before $\mathcal{C}_r$ is at most
$\exp(-\theta_r (m \sqrt{(r \wedge 1)/2} - \sqrt{\phi_r(y)}))$. -/
theorem lem_hitting_probability {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {m : ℕ} {y : ℕ × ℕ}
    (hy : y ∉ compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) :
    (systemMeasure lam μ₁ μ₂).real
        {ω | sedQueueProcess r y
          ((sedEntranceTime r y (compactSetC lam μ₁ μ₂ r ∪ overflowSetM m) ω).untopD 0) ω ∈
            overflowSetM m} ≤
      Real.exp (-thetaExp lam μ₁ μ₂ r *
        ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (lyapunovPhi r y))) := by
  let P := systemMeasure lam μ₁ μ₂
  let A := compactSetC lam μ₁ μ₂ r ∪ overflowSetM m
  have hae : {ω | sedQueueProcess r y ((sedEntranceTime r y A ω).untopD 0) ω ∈ overflowSetM m}
      =ᵐ[P] {ω | sedEpochEntrance r y A ω ≠ ⊤ ∧
        sedEpochChain r y ((sedEpochEntrance r y A ω).untopD 0) ω ∈ overflowSetM m} := by
    filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂] with ω ⟨hpos, hω⟩
    refine ⟨fun hmem ↦ ?_, fun ⟨hne, hmem⟩ ↦ ?_⟩
    · have hfin : sedEntranceTime r y A ω ≠ ⊤ := fun htop ↦ by
        rw [htop, WithTop.untopD_top, sedQueueProcess_zero_of_pos r y (hpos 0)] at hmem
        exact hy (Or.inr hmem)
      have hne_ep := (sedEntranceTime_ne_top_iff_sedEpochEntrance_ne_top r y A hpos hω).mp hfin
      obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hne_ep
      have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r y A hpos hω hN.symm).2
      exact ⟨hne_ep, by rwa [← hN, WithTop.untopD_coe, ← heq]⟩
    · obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hne
      have heq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r y A hpos hω hN.symm).2
      rw [← hN, WithTop.untopD_coe] at hmem; rwa [heq]
  rw [measureReal_congr hae]
  exact lem_hitting_probability_epoch hlam hμ₁ hμ₂ hstab hr m y

end Papers.arxiv_2609_06881

end
