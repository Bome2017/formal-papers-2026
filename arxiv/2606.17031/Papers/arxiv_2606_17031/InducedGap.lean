module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ConditionalShift
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountableShift
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2606_17031.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Pressure-Gap Estimate on the Induced Renewal Shift

Formalization of Section 4 (`\label{sec:induced-gap}`) of Farhod Haydarov, Shirali Kadyrov,
Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type
potentials on $S$-gap shifts* (`arXiv:2606.17031`).

## Main declarations

- `inducedDefect`: the induced pressure defect
  $\Delta_Y(\nu) = P \int \tau\,d\nu - \bigl(h_\nu(\sigma) + \int \psi(y_0)\,d\nu\bigr)$
  (`\eqref{eq:induced-defect}`).
- `inducedDefect_nonneg`: nonnegativity $\Delta_Y(\nu) \ge 0$ for shift-invariant probability
  measures with finite mean return time and integrable one-coordinate potential.
- `tv_le_sqrt_half_klDiv`: discrete Pinsker inequality
  $\mathrm{TV}(q, p) \le \sqrt{\tfrac{1}{2} D(q \Vert p)}$ on discrete measurable spaces.
- `induced_pressure_gap_of_integrable`: quantitative expectation-gap estimate
  $\bigl|\int H\,d\nu - \int H\,d\nu_p\bigr| \le
  \frac{|H|_\theta}{\sqrt{2}(1-\theta)} \sqrt{\Delta_Y(\nu)}$ for $H \in C^\theta(Y_S)$
  assuming integrable $\psi(y_0)$ (`\label{thm:induced-gap}`; the `ϕ`-parameterized version
  `induced_pressure_gap` without an integrability hypothesis on $\psi(y_0)$ is proved in
  `EffectiveTransfer.lean`).

## Source correspondence

- `\eqref{eq:induced-defect}`: `inducedDefect`, `inducedDefect_def`, `inducedDefect_nonneg`.
- Section 4 Pinsker inequality: `tv_le_sqrt_half_klDiv`.
- `\label{thm:induced-gap}`: `induced_pressure_gap_of_integrable` (specialized to
  `induced_pressure_gap` in `EffectiveTransfer.lean`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Induced pressure defect `\eqref{eq:induced-defect}` -/

/-- The induced pressure defect
$\Delta_Y(\nu) = P \int \tau\,d\nu - \bigl(h_\nu(\sigma) + \int \psi(y_0)\,d\nu\bigr)$
on the induced renewal shift $Y_S$ (`\eqref{eq:induced-defect}`). -/
@[expose] def inducedDefect {S : Set ℕ} (P : ℝ) (ψ : ↥S → ℝ)
    (ν : Measure (RenewalSpace S)) : ℝ :=
  P * (∫ y, (returnTime S y : ℝ) ∂ν) -
    ((kolmogorovSinaiEntropy (renewalShift S) ν).toReal + ∫ y, ψ (y 0) ∂ν)

/-- Definitional unfolding of `inducedDefect`. -/
lemma inducedDefect_def {S : Set ℕ} (P : ℝ) (ψ : ↥S → ℝ)
    (ν : Measure (RenewalSpace S)) :
    inducedDefect P ψ ν =
      P * (∫ y, (returnTime S y : ℝ) ∂ν) -
        ((kolmogorovSinaiEntropy (renewalShift S) ν).toReal + ∫ y, ψ (y 0) ∂ν) := rfl

private lemma pmf_ne_zero_and_neg_log_eq {S : Set ℕ} {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) (n : ↥S) :
    p n ≠ 0 ∧ 0 ≤ P * ((n : ℕ) + 1 : ℝ) - ψ n ∧
      (-ENNReal.log (p n)).toENNReal = ENNReal.ofReal (P * ((n : ℕ) + 1 : ℝ) - ψ n) := by
  have hpos : 0 < (p n).toReal := by rw [hp n]; exact Real.exp_pos _
  have hne : p n ≠ 0 := fun h0 => by simp [h0] at hpos
  have hle1 : (p n).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one n)
  have hnn : 0 ≤ P * ((n : ℕ) + 1 : ℝ) - ψ n := by
    rw [hp n, Real.exp_le_one_iff] at hle1
    linarith
  have hlog : (-ENNReal.log (p n)).toENNReal = ENNReal.ofReal (P * ((n : ℕ) + 1 : ℝ) - ψ n) := by
    rw [ENNReal.log_pos_real hne (p.apply_ne_top n), hp n, Real.log_exp, ← EReal.coe_neg,
      EReal.real_coe_toENNReal]
    congr 1
    ring
  exact ⟨hne, hnn, hlog⟩

private lemma pmfCrossEntropy_marginal_eq {S : Set ℕ} {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)))
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) :
    pmfCrossEntropy (ν.map (· 0)).toPMF p =
      ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) ∧
      0 ≤ P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν := by
  let g : ↥S → ℝ := fun n => P * ((n : ℕ) + 1 : ℝ) - ψ n
  have hg_nn : ∀ n : ↥S, 0 ≤ g n := fun n => (pmf_ne_zero_and_neg_log_eq hp n).2.1
  have hcomp_eq : (fun y : RenewalSpace S => g (y 0)) =
      fun y => P * (returnTime S y : ℝ) - ψ (y 0) := by
    funext y; simp [g, returnTime_def]
  have hint_g : Integrable (fun y : RenewalSpace S => g (y 0)) ν :=
    hcomp_eq ▸ (hm.const_mul P).sub hψ
  have hint_val : ∫ y, g (y 0) ∂ν = P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν := by
    rw [hcomp_eq, integral_sub (hm.const_mul P) hψ, integral_const_mul]
  have hval_nn : 0 ≤ P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν :=
    hint_val ▸ integral_nonneg fun y => hg_nn (y 0)
  have hce : pmfCrossEntropy (ν.map (· 0)).toPMF p =
      ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) := by
    rw [pmfCrossEntropy_def]
    calc
      ∑' n : ↥S, (ν.map (· 0)).toPMF n * (-ENNReal.log (p n)).toENNReal
        = ∑' n : ↥S, ENNReal.ofReal (g n) * (ν.map (· 0)) {n} :=
            tsum_congr fun n => by
              rw [Measure.toPMF_apply, (pmf_ne_zero_and_neg_log_eq hp n).2.2, mul_comm]
      _ = ∫⁻ n : ↥S, ENNReal.ofReal (g n) ∂(ν.map (· 0)) := (lintegral_countable' _).symm
      _ = ∫⁻ y : RenewalSpace S, ENNReal.ofReal (g (y 0)) ∂ν :=
            lintegral_map Measurable.of_discrete (measurable_pi_apply 0)
      _ = ENNReal.ofReal (∫ y, g (y 0) ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun y => hg_nn (y 0))).symm
      _ = ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) := by
            rw [hint_val]
  exact ⟨hce, hval_nn⟩

private lemma shannonEntropy_marginal_lt_top {S : Set ℕ} {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)))
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) :
    shannonEntropy (ν.map (· 0)) < ⊤ := by
  have hsh : shannonEntropy (ν.map (· 0)) = pmfShannonEntropy (ν.map (· 0)).toPMF := by
    rw [← shannonEntropy_toMeasure, Measure.toPMF_toMeasure]
  have hle : shannonEntropy (ν.map (· 0)) ≤ pmfCrossEntropy (ν.map (· 0)).toPMF p :=
    hsh.le.trans (pmfShannonEntropy_le_pmfCrossEntropy _ p)
  rw [(pmfCrossEntropy_marginal_eq hp hm hψ).1] at hle
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- **Nonnegativity of the induced pressure defect (`\eqref{eq:induced-defect}`)**:
for any shift-invariant probability measure $\nu$ on $Y_S$ with finite mean return time and
integrable one-coordinate potential $\psi(y_0)$, $\Delta_Y(\nu) \ge 0$. -/
theorem inducedDefect_nonneg {S : Set ℕ} (hS : S.Nonempty) {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)))
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) :
    0 ≤ inducedDefect P ψ ν := by
  have _ : Nonempty ↥S := hS.to_subtype
  obtain ⟨hce, hval_nn⟩ := pmfCrossEntropy_marginal_eq hp hm hψ
  have hsh : shannonEntropy (ν.map (· 0)) = pmfShannonEntropy (ν.map (· 0)).toPMF := by
    rw [← shannonEntropy_toMeasure, Measure.toPMF_toMeasure]
  have hks_le : kolmogorovSinaiEntropy (renewalShift S) ν ≤
      ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) :=
    calc
      kolmogorovSinaiEntropy (renewalShift S) ν
        ≤ shannonEntropy (ν.map (· 0)) := kolmogorovSinaiEntropy_shift_le_shannonEntropy ν hν
      _ = pmfShannonEntropy (ν.map (· 0)).toPMF := hsh
      _ ≤ pmfCrossEntropy (ν.map (· 0)).toPMF p := pmfShannonEntropy_le_pmfCrossEntropy _ p
      _ = ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) := hce
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hks_le
  rw [ENNReal.toReal_ofReal hval_nn] at htoReal
  rw [inducedDefect_def]
  linarith

/-! ### Discrete Pinsker inequality -/

private lemma pmf_summable_toReal {A : Type*} (r : PMF A) :
    Summable (fun a : A => (r a).toReal) :=
  ENNReal.summable_toReal (by simp [r.tsum_coe])

private lemma pmf_tsum_toReal {A : Type*} (r : PMF A) :
    ∑' a : A, (r a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => r.apply_ne_top a), r.tsum_coe, ENNReal.toReal_one]

private lemma pmf_measureReal_eq_tsum_indicator {A : Type*} [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (r : PMF A) (s : Set A) :
    r.toMeasure.real s = ∑' a : A, s.indicator (fun a => (r a).toReal) a := by
  rw [Measure.real, r.toMeasure_apply MeasurableSet.of_discrete,
    ENNReal.tsum_toReal_eq (fun a => by
      by_cases ha : a ∈ s <;> simp [ha, r.apply_ne_top a])]
  exact tsum_congr fun a => by by_cases ha : a ∈ s <;> simp [ha]

/-- **Discrete Pinsker inequality**: for probability mass functions $q, p$ on a discrete measurable
space with finite relative entropy $D(q \Vert p) < \infty$,
$\tfrac{1}{2} \sum_{a} |q(a) - p(a)| \le \sqrt{\tfrac{1}{2} D(q \Vert p)}$. -/
theorem tv_le_sqrt_half_klDiv {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (q p : PMF A) (hkl : klDiv q.toMeasure p.toMeasure ≠ ⊤) :
    (1 / 2 : ℝ) * ∑' a : A, |(q a).toReal - (p a).toReal| ≤
      Real.sqrt ((1 / 2 : ℝ) * (klDiv q.toMeasure p.toMeasure).toReal) := by
  let s : Set A := {a : A | (p a).toReal ≤ (q a).toReal}
  let f : A → ℝ := fun a => (q a).toReal - (p a).toReal
  have hq_sum : Summable (fun a : A => (q a).toReal) := pmf_summable_toReal q
  have hp_sum : Summable (fun a : A => (p a).toReal) := pmf_summable_toReal p
  have hf_tsum : ∑' a : A, f a = 0 := by
    rw [hq_sum.tsum_sub hp_sum, pmf_tsum_toReal q, pmf_tsum_toReal p, sub_self]
  have hf_abs_sum : Summable (fun a : A => |f a|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun a => (abs_sub _ _).trans (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
      (hq_sum.add hp_sum)
  have hpos_sum : Summable (s.indicator f) :=
    Summable.of_norm_bounded hf_abs_sum fun a => by by_cases ha : a ∈ s <;> simp [ha]
  have hneg_sum : Summable (sᶜ.indicator f) :=
    Summable.of_norm_bounded hf_abs_sum fun a => by by_cases ha : a ∈ s <;> simp [ha]
  have hadd_pt : ∀ a : A, s.indicator f a + sᶜ.indicator f a = f a := fun a => by
    by_cases ha : a ∈ s <;> simp [ha]
  have hadd_tsum : (∑' a, s.indicator f a) + (∑' a, sᶜ.indicator f a) = 0 := by
    rw [← hpos_sum.tsum_add hneg_sum, tsum_congr hadd_pt, hf_tsum]
  have hsub_tsum : (∑' a, s.indicator f a) - (∑' a, sᶜ.indicator f a) = ∑' a, |f a| := by
    rw [← hpos_sum.tsum_sub hneg_sum]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ s
    · have ha' : (p a).toReal ≤ (q a).toReal := ha
      simp [ha, f, abs_of_nonneg (sub_nonneg.mpr ha')]
    · have ha' : (q a).toReal ≤ (p a).toReal := le_of_not_ge ha
      simp [ha, f, abs_of_nonpos (sub_nonpos.mpr ha')]
  have htv_eq : q.toMeasure.real s - p.toMeasure.real s = (1 / 2 : ℝ) * ∑' a : A, |f a| := by
    have hq_ind : Summable (s.indicator fun a : A => (q a).toReal) :=
      Summable.of_nonneg_of_le
        (fun a => indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) a)
        (fun a => indicator_le_self' (fun _ _ => ENNReal.toReal_nonneg) a) hq_sum
    have hp_ind : Summable (s.indicator fun a : A => (p a).toReal) :=
      Summable.of_nonneg_of_le
        (fun a => indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) a)
        (fun a => indicator_le_self' (fun _ _ => ENNReal.toReal_nonneg) a) hp_sum
    rw [pmf_measureReal_eq_tsum_indicator q s, pmf_measureReal_eq_tsum_indicator p s,
      ← hq_ind.tsum_sub hp_ind]
    have hcongr : (∑' a : A, (s.indicator (fun a => (q a).toReal) a -
          s.indicator (fun a => (p a).toReal) a)) = ∑' a : A, s.indicator f a :=
      tsum_congr fun a => by by_cases ha : a ∈ s <;> simp [ha, f]
    rw [hcongr]
    linarith
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := q.toMeasure) (ν := p.toMeasure) (s := s) MeasurableSet.of_discrete
  have hreal := ENNReal.toReal_mono hkl hpinsker
  rw [ENNReal.toReal_ofReal (by positivity), htv_eq] at hreal
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-! ### Prefix splicing, conditional expectations, and Hölder bounds -/

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have h : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hle : ∫ x, ‖f x‖ ∂μ ≤ ∫ _ : α, C ∂μ :=
    integral_mono hf.norm (integrable_const C) fun x => by rw [Real.norm_eq_abs]; exact hC x
  simpa using hle

private lemma isRenewalHolder_continuous {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) : Continuous H := by
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  exact continuousOn_univ.mp hH.continuousOn

private lemma isRenewalHolder_abs_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (y : RenewalSpace S) :
    |H y| ≤ renewalSupNorm S H :=
  Dynamics.abs_apply_le_metricSupNormOn hH.2.2.1 (Set.mem_univ y)

private lemma renewalHolderSeminorm_nonneg {S : Set ℕ} (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (H : RenewalSpace S → ℝ) : 0 ≤ renewalHolderSeminorm S θ hθ H := by
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  exact Dynamics.metricHolderSeminormOn_nonneg 1 Set.univ H

private lemma isRenewalHolder_abs_sub_le_pow {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) {n : ℕ}
    {y z : RenewalSpace S} (heq : ∀ i < n, y i = z i) :
    |H y - H z| ≤ renewalHolderSeminorm S θ hθ H * θ ^ n := by
  let _ : MetricSpace (RenewalSpace S) := renewalMetricSpace S θ hθ
  have hlip := Dynamics.abs_sub_le_metricHolderSeminormOn_mul hH (Set.mem_univ y) (Set.mem_univ z)
  rw [Real.rpow_one, renewalMetricSpace_dist] at hlip
  have hdist : thetaDist θ y z ≤ θ ^ n :=
    (mem_cylinder_iff_thetaDist_le hθ).mp (PiNat.mem_cylinder_iff.mpr heq)
  exact hlip.trans (mul_le_mul_of_nonneg_left hdist (renewalHolderSeminorm_nonneg θ hθ H))

private def splicePrefix {A : Type*} (n : ℕ) (a : Fin n → A) (z : ℕ → A) (k : ℕ) : A :=
  if h : k < n then a ⟨k, h⟩ else z (k - n)

private lemma splicePrefix_zero {A : Type*} (a : Fin 0 → A) (z : ℕ → A) :
    splicePrefix 0 a z = z := by
  funext k; simp [splicePrefix]

private def consSeq {A : Type*} (b : A) (z : ℕ → A) : ℕ → A
  | 0 => b
  | k + 1 => z k

private lemma splicePrefix_snoc {A : Type*} (n : ℕ) (a : Fin n → A) (b : A) (z : ℕ → A) :
    splicePrefix (n + 1) (Fin.snoc a b) z = splicePrefix n a (consSeq b z) := by
  funext k
  dsimp only [splicePrefix]
  by_cases hkn : k < n
  · have hkn1 : k < n + 1 := Nat.lt_succ_of_lt hkn
    rw [dite_eq_left hkn1, dite_eq_left hkn]
    have hfin : (⟨k, hkn1⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).castSucc := rfl
    rw [hfin, Fin.snoc_castSucc]
  · by_cases hkeq : k = n
    · subst hkeq
      rw [dite_eq_left (Nat.lt_succ_self k), dite_eq_right hkn, Nat.sub_self]
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, Fin.snoc_last]; rfl
    · have hnot1 : ¬ k < n + 1 := by omega
      rw [dite_eq_right hnot1, dite_eq_right hkn]
      have hsub : k - n = (k - (n + 1)) + 1 := by omega
      rw [hsub]; rfl

private lemma prefixProj_succ_eq_snoc {A : Type*} (n : ℕ) (y : ℕ → A) :
    prefixProj A (n + 1) y = Fin.snoc (prefixProj A n y) (y n) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [prefixProj_apply, Fin.snoc_last]
  · intro j; simp [prefixProj_apply, Fin.snoc_castSucc]

private lemma measurable_splicePrefix {A : Type*} [MeasurableSpace A] (n : ℕ) (a : Fin n → A) :
    Measurable (fun z : ℕ → A => splicePrefix n a z) := by
  refine measurable_pi_iff.mpr fun k => ?_
  dsimp only [splicePrefix]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply (k - n)

private lemma measurable_consSeq {A : Type*} [MeasurableSpace A] :
    Measurable (fun q : A × (ℕ → A) => consSeq q.1 q.2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma map_consSeq_prod_infinitePi {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ => μ)).map (fun q => consSeq q.1 q.2) =
      Measure.infinitePi fun _ : ℕ => μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_consSeq
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s' : Finset ℕ := s.preimage (fun j => j + 1) (fun _ _ _ _ h => Nat.succ.inj h)
  have hs' : ∀ j : ℕ, j ∈ s' ↔ j + 1 ∈ s := fun _ => Finset.mem_preimage
  let t0 : Set A := if 0 ∈ s then t 0 else Set.univ
  have hpre : (fun q : A × (ℕ → A) => consSeq q.1 q.2) ⁻¹' (Set.pi (s : Set ℕ) t) =
      t0 ×ˢ Set.pi (s' : Set ℕ) (fun j => t (j + 1)) := by
    ext ⟨b, w⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, hs', t0]
    constructor
    · intro h
      refine ⟨?_, fun j hj => h (j + 1) hj⟩
      split_ifs with h0
      · exact h 0 h0
      · exact Set.mem_univ b
    · rintro ⟨hb, hw⟩ i hi
      cases i with
      | zero => rwa [ite_eq_left hi] at hb
      | succ j => exact hw j hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht (j + 1)]
  have hprod_s' : ∏ j ∈ s', μ (t (j + 1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    refine Finset.prod_bij (fun j _ => j + 1)
      (fun j hj => Finset.mem_erase.mpr ⟨Nat.succ_ne_zero j, (hs' j).mp hj⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun i hi => by
        rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
        cases i with
        | zero => exact absurd rfl hi0
        | succ j => exact ⟨j, (hs' j).mpr his, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_s']
  by_cases h0 : 0 ∈ s
  · simp only [t0, ite_eq_left h0]
    exact Finset.mul_prod_erase s (fun i => μ (t i)) h0
  · simp only [t0, ite_eq_right h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

private def truncOp {S : Set ℕ} (p : PMF ↥S) (H : RenewalSpace S → ℝ) (n : ℕ)
    (y : RenewalSpace S) : ℝ :=
  ∫ z, H (splicePrefix n (prefixProj (↥S) n y) z) ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure)

private def phiBlock {S : Set ℕ} (p : PMF ↥S) (H : RenewalSpace S → ℝ) (n : ℕ)
    (a : Fin n → ↥S) (b : ↥S) : ℝ :=
  ∫ z, H (splicePrefix (n + 1) (Fin.snoc a b) z) ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure)

private lemma truncOp_zero {S : Set ℕ} (p : PMF ↥S) (H : RenewalSpace S → ℝ)
    (y : RenewalSpace S) :
    truncOp p H 0 y = ∫ z, H z ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure) := by
  simp [truncOp, splicePrefix_zero]

private lemma truncOp_succ {S : Set ℕ} (p : PMF ↥S) (H : RenewalSpace S → ℝ) (n : ℕ)
    (y : RenewalSpace S) :
    truncOp p H (n + 1) y = phiBlock p H n (prefixProj (↥S) n y) (y n) := by
  simp [truncOp, phiBlock, prefixProj_succ_eq_snoc]

private lemma integrable_H_splice {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (p : PMF ↥S) (n : ℕ)
    (a : Fin n → ↥S) :
    Integrable (fun z => H (splicePrefix n a z)) (Measure.infinitePi fun _ : ℕ => p.toMeasure) :=
  Integrable.of_bound
    ((isRenewalHolder_continuous hH).measurable.comp
      (measurable_splicePrefix n a)).aestronglyMeasurable
    (renewalSupNorm S H) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact isRenewalHolder_abs_le hH _)

private lemma truncOp_eq_integral_phiBlock {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (p : PMF ↥S) (n : ℕ)
    (y : RenewalSpace S) :
    truncOp p H n y = ∫ b, phiBlock p H n (prefixProj (↥S) n y) b ∂p.toMeasure := by
  let νBern : Measure (RenewalSpace S) := Measure.infinitePi fun _ : ℕ => p.toMeasure
  let a : Fin n → ↥S := prefixProj (↥S) n y
  have hmeas_comp : Measurable (fun q : ↥S × RenewalSpace S =>
      H (splicePrefix n a (consSeq q.1 q.2))) :=
    (isRenewalHolder_continuous hH).measurable.comp
      ((measurable_splicePrefix n a).comp measurable_consSeq)
  have hint_prod : Integrable (fun q : ↥S × RenewalSpace S =>
      H (splicePrefix n a (consSeq q.1 q.2))) (p.toMeasure.prod νBern) :=
    Integrable.of_bound hmeas_comp.aestronglyMeasurable (renewalSupNorm S H)
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact isRenewalHolder_abs_le hH _)
  calc
    truncOp p H n y
      = ∫ z, H (splicePrefix n a z) ∂((p.toMeasure.prod νBern).map fun q => consSeq q.1 q.2) := by
          rw [map_consSeq_prod_infinitePi p.toMeasure]; rfl
    _ = ∫ q, H (splicePrefix n a (consSeq q.1 q.2)) ∂(p.toMeasure.prod νBern) :=
          integral_map measurable_consSeq.aemeasurable
            ((isRenewalHolder_continuous hH).measurable.comp
              (measurable_splicePrefix n a)).aestronglyMeasurable
    _ = ∫ b, ∫ z, H (splicePrefix n a (consSeq b z)) ∂νBern ∂p.toMeasure :=
          integral_prod _ hint_prod
    _ = ∫ b, phiBlock p H n a b ∂p.toMeasure :=
          integral_congr_ae (ae_of_all _ fun b => by simp only [phiBlock, splicePrefix_snoc, νBern])

private lemma integrable_truncOp {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (p : PMF ↥S) (n : ℕ)
    (ν : Measure (RenewalSpace S)) [IsProbabilityMeasure ν] :
    Integrable (truncOp p H n) ν := by
  have hmeas : Measurable (truncOp p H n) :=
    (Measurable.of_discrete (f := fun a : Fin n → ↥S =>
      ∫ z, H (splicePrefix n a z) ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure))).comp
      (measurable_prefixProj n)
  exact Integrable.of_bound hmeas.aestronglyMeasurable (renewalSupNorm S H)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_abs_le (integrable_H_splice hH p n _)
        (fun _ => isRenewalHolder_abs_le hH _))

private lemma tendsto_integral_truncOp {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (p : PMF ↥S)
    (ν : Measure (RenewalSpace S)) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ => ∫ y, truncOp p H n y ∂ν) atTop (𝓝 (∫ y, H y ∂ν)) := by
  have hH_int : Integrable H ν :=
    Integrable.of_bound (isRenewalHolder_continuous hH).measurable.aestronglyMeasurable
      (renewalSupNorm S H) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact isRenewalHolder_abs_le hH y)
  have hpt : ∀ n y, |truncOp p H n y - H y| ≤ renewalHolderSeminorm S θ hθ H * θ ^ n := by
    intro n y
    have hsub : truncOp p H n y - H y =
        ∫ z, (H (splicePrefix n (prefixProj (↥S) n y) z) - H y)
          ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure) := by
      rw [integral_sub (integrable_H_splice hH p n _) (integrable_const _)]
      simp [truncOp]
    rw [hsub]
    exact abs_integral_le_of_abs_le ((integrable_H_splice hH p n _).sub (integrable_const _))
      fun z => isRenewalHolder_abs_sub_le_pow hH fun i hi => by
        simp [splicePrefix, hi, prefixProj_apply]
  have hbound : ∀ n : ℕ,
      ‖(∫ y, truncOp p H n y ∂ν) - ∫ y, H y ∂ν‖ ≤ renewalHolderSeminorm S θ hθ H * θ ^ n := by
    intro n
    rw [← integral_sub (integrable_truncOp hH p n ν) hH_int, Real.norm_eq_abs]
    exact abs_integral_le_of_abs_le ((integrable_truncOp hH p n ν).sub hH_int) (hpt n)
  have ht0 : Tendsto (fun n : ℕ => renewalHolderSeminorm S θ hθ H * θ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul
      (renewalHolderSeminorm S θ hθ H)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound ht0

private lemma abs_phiBlock_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (p : PMF ↥S) (n : ℕ)
    (a : Fin n → ↥S) (b : ↥S) :
    |phiBlock p H n a b| ≤ renewalSupNorm S H :=
  abs_integral_le_of_abs_le (integrable_H_splice hH p (n + 1) _)
    (fun _ => isRenewalHolder_abs_le hH _)

private lemma abs_phiBlock_sub_le {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H) (p : PMF ↥S) (n : ℕ)
    (a : Fin n → ↥S) (b₁ b₂ : ↥S) :
    |phiBlock p H n a b₁ - phiBlock p H n a b₂| ≤ renewalHolderSeminorm S θ hθ H * θ ^ n := by
  have hsub : phiBlock p H n a b₁ - phiBlock p H n a b₂ =
      ∫ z, (H (splicePrefix (n + 1) (Fin.snoc a b₁) z) -
        H (splicePrefix (n + 1) (Fin.snoc a b₂) z))
        ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure) :=
    (integral_sub (integrable_H_splice hH p (n + 1) _) (integrable_H_splice hH p (n + 1) _)).symm
  rw [hsub]
  refine abs_integral_le_of_abs_le
    ((integrable_H_splice hH p (n + 1) _).sub (integrable_H_splice hH p (n + 1) _)) fun z => ?_
  refine isRenewalHolder_abs_sub_le_pow hH fun i hi => ?_
  have hi1 : i < n + 1 := Nat.lt_succ_of_lt hi
  dsimp only [splicePrefix]
  rw [dite_eq_left hi1, dite_eq_left hi1]
  have h1 : (⟨i, hi1⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
  rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-! ### Oscillation–TV bound and Cauchy–Schwarz for `Real.sqrt` -/

private lemma abs_integral_sub_le_osc_mul_tv {A : Type*} [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    (q p : PMF A) {f : A → ℝ} {B osc : ℝ}
    (hfB : ∀ a : A, |f a| ≤ B) (hfosc : ∀ a b : A, |f a - f b| ≤ osc) :
    |∫ a, f a ∂q.toMeasure - ∫ a, f a ∂p.toMeasure| ≤
      osc * ((1 / 2 : ℝ) * ∑' a : A, |(q a).toReal - (p a).toReal|) := by
  let L : ℝ := sInf (Set.range f)
  let U : ℝ := sSup (Set.range f)
  let c : ℝ := (L + U) / 2
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hbdd_above : BddAbove (Set.range f) :=
    ⟨B, by rintro _ ⟨a, rfl⟩; exact le_trans (le_abs_self _) (hfB a)⟩
  have hbdd_below : BddBelow (Set.range f) :=
    ⟨-B, by rintro _ ⟨a, rfl⟩; linarith [neg_abs_le (f a), hfB a]⟩
  have hL_le : ∀ a : A, L ≤ f a := fun a => csInf_le hbdd_below ⟨a, rfl⟩
  have hle_U : ∀ a : A, f a ≤ U := fun a => le_csSup hbdd_above ⟨a, rfl⟩
  have hUL : U - L ≤ osc := by
    have hU_le : ∀ b : A, U ≤ f b + osc := fun b =>
      csSup_le hne (by rintro _ ⟨a, rfl⟩; linarith [le_abs_self (f a - f b), hfosc a b])
    have hL_ge : U - osc ≤ L := le_csInf hne (by rintro _ ⟨b, rfl⟩; linarith [hU_le b])
    linarith
  have hc_bound : ∀ a : A, |f a - c| ≤ osc / 2 := fun a => by
    dsimp only [c]
    rw [abs_le]
    constructor <;> linarith [hL_le a, hle_U a, hUL]
  have hint_r : ∀ (r : PMF A) (g : A → ℝ) (M : ℝ), (∀ a, |g a| ≤ M) → Integrable g r.toMeasure :=
    fun r g M hM => Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hM a)
  have hshift : ∫ a, f a ∂q.toMeasure - ∫ a, f a ∂p.toMeasure =
      ∫ a, (f a - c) ∂q.toMeasure - ∫ a, (f a - c) ∂p.toMeasure := by
    rw [integral_sub (hint_r q f B hfB) (integrable_const c),
      integral_sub (hint_r p f B hfB) (integrable_const c)]
    simp
  rw [hshift, integral_countable (hint_r q (fun a => f a - c) (osc / 2) hc_bound),
    integral_countable (hint_r p (fun a => f a - c) (osc / 2) hc_bound)]
  have hq_real : ∀ a : A, q.toMeasure.real {a} = (q a).toReal := fun a => by
    rw [Measure.real, q.toMeasure_apply_singleton a (measurableSet_singleton a)]
  have hp_real : ∀ a : A, p.toMeasure.real {a} = (p a).toReal := fun a => by
    rw [Measure.real, p.toMeasure_apply_singleton a (measurableSet_singleton a)]
  simp_rw [smul_eq_mul, hq_real, hp_real]
  have hq_sum : Summable (fun a : A => (q a).toReal * (f a - c)) :=
    Summable.of_norm_bounded ((pmf_summable_toReal q).mul_right (osc / 2)) fun a => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hc_bound a) ENNReal.toReal_nonneg
  have hp_sum : Summable (fun a : A => (p a).toReal * (f a - c)) :=
    Summable.of_norm_bounded ((pmf_summable_toReal p).mul_right (osc / 2)) fun a => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hc_bound a) ENNReal.toReal_nonneg
  have habs_diff_sum : Summable (fun a : A => |(q a).toReal - (p a).toReal|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun a => (abs_sub _ _).trans (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
      ((pmf_summable_toReal q).add (pmf_summable_toReal p))
  have hprod_abs_sum : Summable (fun a : A => |((q a).toReal - (p a).toReal) * (f a - c)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun a => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc_bound a) (abs_nonneg _))
      (habs_diff_sum.mul_right (osc / 2))
  have hprod_norm_sum : Summable (fun a : A => ‖((q a).toReal - (p a).toReal) * (f a - c)‖) :=
    hprod_abs_sum.congr fun a => (Real.norm_eq_abs _).symm
  rw [← hq_sum.tsum_sub hp_sum,
    tsum_congr (fun a => (sub_mul ((q a).toReal) ((p a).toReal) (f a - c)).symm)]
  have hnorm_le : |∑' a : A, ((q a).toReal - (p a).toReal) * (f a - c)| ≤
      ∑' a : A, |((q a).toReal - (p a).toReal) * (f a - c)| := by
    have h := norm_tsum_le_tsum_norm hprod_norm_sum
    simpa only [Real.norm_eq_abs] using h
  calc
    |∑' a : A, ((q a).toReal - (p a).toReal) * (f a - c)|
      ≤ ∑' a : A, |((q a).toReal - (p a).toReal) * (f a - c)| := hnorm_le
    _ ≤ ∑' a : A, |(q a).toReal - (p a).toReal| * (osc / 2) :=
          hprod_abs_sum.tsum_le_tsum
            (fun a => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc_bound a) (abs_nonneg _))
            (habs_diff_sum.mul_right (osc / 2))
    _ = (∑' a : A, |(q a).toReal - (p a).toReal|) * (osc / 2) := tsum_mul_right
    _ = osc * ((1 / 2 : ℝ) * ∑' a : A, |(q a).toReal - (p a).toReal|) := by ring

private lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ a, 0 ≤ f a) :
    Integrable (fun a => Real.sqrt (f a)) μ ∧
      ∫ a, Real.sqrt (f a) ∂μ ≤ Real.sqrt (∫ a, f a ∂μ) := by
  have hmeas : AEStronglyMeasurable (fun a => Real.sqrt (f a)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  set s : ℝ := Real.sqrt (∫ a, f a ∂μ)
  have hint_nn : 0 ≤ ∫ a, f a ∂μ := integral_nonneg hf0
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hzero_int : ∫ a, f a ∂μ = 0 := by
      have hsq : s ^ 2 = ∫ a, f a ∂μ := Real.sq_sqrt hint_nn
      rw [← hs0, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    have hfa : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf0 hf).mp hzero_int
    have hsq_ae : (fun a => Real.sqrt (f a)) =ᵐ[μ] fun _ => (0 : ℝ) :=
      hfa.mono fun a ha => by simp [ha]
    refine ⟨(integrable_zero α ℝ μ).congr hsq_ae.symm, ?_⟩
    rw [integral_congr_ae hsq_ae, integral_zero, ← hs0]
  · have hamgm : ∀ a : α, Real.sqrt (f a) ≤ (f a + s ^ 2) / (2 * s) := fun a => by
      have hsq : 0 ≤ (Real.sqrt (f a) - s) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (f a) ^ 2 = f a := Real.sq_sqrt (hf0 a)
      have hmul : 2 * s * Real.sqrt (f a) ≤ f a + s ^ 2 := by nlinarith
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hdom_int : Integrable (fun a => (f a + s ^ 2) / (2 * s)) μ :=
      (hf.add (integrable_const (s ^ 2))).div_const (2 * s)
    have hsqrt_int : Integrable (fun a => Real.sqrt (f a)) μ :=
      Integrable.mono' hdom_int hmeas (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hamgm a)
    refine ⟨hsqrt_int, ?_⟩
    have hmono := integral_mono hsqrt_int hdom_int hamgm
    rw [integral_div, integral_add hf (integrable_const (s ^ 2)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, (Real.sq_sqrt hint_nn).symm] at hmono
    have hsimp : (s ^ 2 + s ^ 2) / (2 * s) = s := by field_simp [hs_pos.ne']; ring
    rwa [hsimp] at hmono

/-! ### Conditional KL bound and induced pressure-gap theorem `\label{thm:induced-gap}` -/

private lemma integral_klDiv_condCoordLaw_le_inducedDefect {S : Set ℕ} [Nonempty ↥S]
    {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)))
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) (n : ℕ) :
    let μn := ν.map (prefixProj (↥S) n)
    (∀ᵐ a ∂μn, klDiv (condCoordLaw ν n a) p.toMeasure ≠ ⊤) ∧
      Integrable (fun a => (klDiv (condCoordLaw ν n a) p.toMeasure).toReal) μn ∧
      ∫ a, (klDiv (condCoordLaw ν n a) p.toMeasure).toReal ∂μn ≤ inducedDefect P ψ ν := by
  dsimp only
  let μn : Measure (Fin n → ↥S) := ν.map (prefixProj (↥S) n)
  have hid := lintegral_klDiv_condCoordLaw_add_condShiftEntropy hν n p.toMeasure
  rw [PMF.toMeasure_toPMF] at hid
  obtain ⟨hce, hval_nn⟩ := pmfCrossEntropy_marginal_eq hp hm hψ
  rw [hce] at hid
  have hfin_sh : shannonEntropy (ν.map (· 0)) < ⊤ := shannonEntropy_marginal_lt_top hp hm hψ
  have hks_le_cond : kolmogorovSinaiEntropy (renewalShift S) ν ≤ condShiftEntropy ν n :=
    kolmogorovSinaiEntropy_shift_le_condShiftEntropy hν hfin_sh n
  have hsum_le : kolmogorovSinaiEntropy (renewalShift S) ν +
      ∫⁻ a : Fin n → ↥S, klDiv (condCoordLaw ν n a) p.toMeasure ∂μn ≤
      ENNReal.ofReal (P * (∫ y, (returnTime S y : ℝ) ∂ν) - ∫ y, ψ (y 0) ∂ν) :=
    (add_le_add_left hks_le_cond _).trans_eq hid
  have hlint_ne_top :
      ∫⁻ a : Fin n → ↥S, klDiv (condCoordLaw ν n a) p.toMeasure ∂μn ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hsum_le)
  have hks_ne_top : kolmogorovSinaiEntropy (renewalShift S) ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsum_le)
  have hae_lt : ∀ᵐ a ∂μn, klDiv (condCoordLaw ν n a) p.toMeasure < ⊤ :=
    ae_lt_top Measurable.of_discrete hlint_ne_top
  have hae_ne : ∀ᵐ a ∂μn, klDiv (condCoordLaw ν n a) p.toMeasure ≠ ⊤ :=
    hae_lt.mono fun _ h => h.ne
  have hint_kl : Integrable (fun a => (klDiv (condCoordLaw ν n a) p.toMeasure).toReal) μn :=
    integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable hlint_ne_top
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
  rw [ENNReal.toReal_add hks_ne_top hlint_ne_top, ENNReal.toReal_ofReal hval_nn,
    ← integral_toReal Measurable.of_discrete.aemeasurable hae_lt] at htoReal
  refine ⟨hae_ne, hint_kl, ?_⟩
  rw [inducedDefect_def]
  linarith

private lemma abs_integral_truncOp_step_le {S : Set ℕ} (hS : S.Nonempty)
    {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)))
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) (n : ℕ) :
    |(∫ y, truncOp p H (n + 1) y ∂ν) - ∫ y, truncOp p H n y ∂ν| ≤
      (renewalHolderSeminorm S θ hθ H * θ ^ n / Real.sqrt 2) *
        Real.sqrt (inducedDefect P ψ ν) := by
  have _ : Nonempty ↥S := hS.to_subtype
  let μn : Measure (Fin n → ↥S) := ν.map (prefixProj (↥S) n)
  have hfst : (ν.map (prefixNextMap (↥S) n)).fst = μn := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_prefixNextMap (↥S) n)]; rfl
  have hdis : μn ⊗ₘ condCoordLaw ν n = ν.map (prefixNextMap (↥S) n) := by
    rw [← hfst, condCoordLaw_def]
    exact (ν.map (prefixNextMap (↥S) n)).disintegrate _
  have hnext_int : Integrable (fun x : (Fin n → ↥S) × ↥S => phiBlock p H n x.1 x.2)
      (μn ⊗ₘ condCoordLaw ν n) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (renewalSupNorm S H)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_phiBlock_le hH p n x.1 x.2)
  have hT_succ : ∫ y, truncOp p H (n + 1) y ∂ν =
      ∫ a, ∫ b, phiBlock p H n a b ∂(condCoordLaw ν n a) ∂μn := by
    calc
      ∫ y, truncOp p H (n + 1) y ∂ν
        = ∫ y, phiBlock p H n (prefixProj (↥S) n y) (y n) ∂ν :=
            integral_congr_ae (ae_of_all _ fun y => truncOp_succ p H n y)
      _ = ∫ x, phiBlock p H n x.1 x.2 ∂(ν.map (prefixNextMap (↥S) n)) :=
            (integral_map (f := fun x : (Fin n → ↥S) × ↥S => phiBlock p H n x.1 x.2)
              (measurable_prefixNextMap (↥S) n).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable).symm
      _ = ∫ x, phiBlock p H n x.1 x.2 ∂(μn ⊗ₘ condCoordLaw ν n) := by rw [hdis]
      _ = ∫ a, ∫ b, phiBlock p H n a b ∂(condCoordLaw ν n a) ∂μn :=
            Measure.integral_compProd hnext_int
  have hT_curr : ∫ y, truncOp p H n y ∂ν =
      ∫ a, ∫ b, phiBlock p H n a b ∂p.toMeasure ∂μn := by
    calc
      ∫ y, truncOp p H n y ∂ν
        = ∫ y, ∫ b, phiBlock p H n (prefixProj (↥S) n y) b ∂p.toMeasure ∂ν :=
            integral_congr_ae (ae_of_all _ fun y => truncOp_eq_integral_phiBlock hH p n y)
      _ = ∫ a, ∫ b, phiBlock p H n a b ∂p.toMeasure ∂μn :=
            (integral_map (f := fun a : Fin n → ↥S => ∫ b, phiBlock p H n a b ∂p.toMeasure)
              (measurable_prefixProj n).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable).symm
  let g1 : (Fin n → ↥S) → ℝ := fun a => ∫ b, phiBlock p H n a b ∂(condCoordLaw ν n a)
  let g2 : (Fin n → ↥S) → ℝ := fun a => ∫ b, phiBlock p H n a b ∂p.toMeasure
  have hg_bdd : ∀ (ρ : Measure ↥S) [IsProbabilityMeasure ρ] (a : Fin n → ↥S),
      |∫ b, phiBlock p H n a b ∂ρ| ≤ renewalSupNorm S H := fun ρ _ a =>
    abs_integral_le_of_abs_le
      (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (renewalSupNorm S H)
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact abs_phiBlock_le hH p n a b))
      (fun b => abs_phiBlock_le hH p n a b)
  have hg1_int : Integrable g1 μn :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (renewalSupNorm S H)
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hg_bdd _ a)
  have hg2_int : Integrable g2 μn :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (renewalSupNorm S H)
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hg_bdd _ a)
  obtain ⟨hae_ne, hint_kl, hkl_le⟩ :=
    integral_klDiv_condCoordLaw_le_inducedDefect hp hν hm hψ n
  obtain ⟨hsqrt_int, hsqrt_le⟩ :=
    integral_sqrt_le_sqrt_integral hint_kl (fun _ => ENNReal.toReal_nonneg)
  let C : ℝ := renewalHolderSeminorm S θ hθ H * θ ^ n / Real.sqrt 2
  have hC_nn : 0 ≤ C := by
    have hsemi := renewalHolderSeminorm_nonneg θ hθ H
    have hpow : 0 ≤ θ ^ n := pow_nonneg hθ.1.le n
    positivity
  have hae_bound : ∀ᵐ a ∂μn,
      |g1 a - g2 a| ≤ C * Real.sqrt (klDiv (condCoordLaw ν n a) p.toMeasure).toReal := by
    refine hae_ne.mono fun a ha => ?_
    let qa : PMF ↥S := (condCoordLaw ν n a).toPMF
    have hqa : qa.toMeasure = condCoordLaw ν n a := Measure.toPMF_toMeasure _
    have hosc := abs_integral_sub_le_osc_mul_tv qa p
      (f := phiBlock p H n a) (B := renewalSupNorm S H)
      (osc := renewalHolderSeminorm S θ hθ H * θ ^ n)
      (fun b => abs_phiBlock_le hH p n a b)
      (fun b₁ b₂ => abs_phiBlock_sub_le hH p n a b₁ b₂)
    rw [hqa] at hosc
    have hpinsk := tv_le_sqrt_half_klDiv qa p (by rwa [hqa])
    rw [hqa] at hpinsk
    have hsemi_pow : 0 ≤ renewalHolderSeminorm S θ hθ H * θ ^ n :=
      mul_nonneg (renewalHolderSeminorm_nonneg θ hθ H) (pow_nonneg hθ.1.le n)
    have h1 := hosc.trans (mul_le_mul_of_nonneg_left hpinsk hsemi_pow)
    have hsqrt_half : Real.sqrt ((1 / 2 : ℝ) * (klDiv (condCoordLaw ν n a) p.toMeasure).toReal) =
        Real.sqrt (klDiv (condCoordLaw ν n a) p.toMeasure).toReal / Real.sqrt 2 := by
      rw [one_div, inv_mul_eq_div, Real.sqrt_div (by norm_num)]
    rw [hsqrt_half] at h1
    calc
      |g1 a - g2 a|
        ≤ renewalHolderSeminorm S θ hθ H * θ ^ n *
            (Real.sqrt (klDiv (condCoordLaw ν n a) p.toMeasure).toReal / Real.sqrt 2) := h1
      _ = C * Real.sqrt (klDiv (condCoordLaw ν n a) p.toMeasure).toReal := by
            dsimp only [C]; ring
  calc
    |(∫ y, truncOp p H (n + 1) y ∂ν) - ∫ y, truncOp p H n y ∂ν|
      = |∫ a, (g1 a - g2 a) ∂μn| := by
          rw [hT_succ, hT_curr, ← integral_sub hg1_int hg2_int]
    _ ≤ ∫ a, |g1 a - g2 a| ∂μn := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun a => g1 a - g2 a)
    _ ≤ ∫ a, C * Real.sqrt (klDiv (condCoordLaw ν n a) p.toMeasure).toReal ∂μn :=
          integral_mono_ae (hg1_int.sub hg2_int).abs (hsqrt_int.const_mul C) hae_bound
    _ = C * ∫ a, Real.sqrt (klDiv (condCoordLaw ν n a) p.toMeasure).toReal ∂μn :=
          integral_const_mul C _
    _ ≤ C * Real.sqrt (∫ a, (klDiv (condCoordLaw ν n a) p.toMeasure).toReal ∂μn) :=
          mul_le_mul_of_nonneg_left hsqrt_le hC_nn
    _ ≤ C * Real.sqrt (inducedDefect P ψ ν) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkl_le) hC_nn

/-- **Pressure-gap estimate on the induced renewal shift (general integrable-potential form)**:
for every $H \in C^\theta(Y_S)$ and every shift-invariant probability measure $\nu$ on $Y_S$
with finite mean return time and integrable one-coordinate potential $\psi(y_0)$,
$$
  \left|\int H\,d\nu - \int H\,d\nu_p\right|
  \le \frac{|H|_\theta}{\sqrt{2}(1-\theta)} \sqrt{\Delta_Y(\nu)},
$$
where $\nu_p = \bigotimes_{n=0}^\infty p$ is the Bernoulli product measure with
$p_n = e^{\psi(n) - P(n+1)}$. -/
theorem induced_pressure_gap_of_integrable {S : Set ℕ} (hS : S.Nonempty)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {P : ℝ} {ψ : ↥S → ℝ} {p : PMF ↥S}
    (hp : ∀ n : ↥S, (p n).toReal = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)))
    {H : RenewalSpace S → ℝ} (hH : IsRenewalHolder S θ hθ H)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    (hψ : Integrable (fun y => ψ (y 0)) ν) :
    |∫ y, H y ∂ν - ∫ y, H y ∂(Measure.infinitePi fun _ : ℕ => p.toMeasure)| ≤
      (renewalHolderSeminorm S θ hθ H / (Real.sqrt 2 * (1 - θ))) *
        Real.sqrt (inducedDefect P ψ ν) := by
  let νBern : Measure (RenewalSpace S) := Measure.infinitePi fun _ : ℕ => p.toMeasure
  let A : ℝ := (renewalHolderSeminorm S θ hθ H / Real.sqrt 2) * Real.sqrt (inducedDefect P ψ ν)
  have hA_nn : 0 ≤ A := by
    have hsemi := renewalHolderSeminorm_nonneg θ hθ H
    positivity
  have hT0 : ∫ y, truncOp p H 0 y ∂ν = ∫ z, H z ∂νBern := by
    simp [truncOp_zero, νBern]
  have hgeom := hasSum_geometric_of_lt_one hθ.1.le hθ.2
  have hpartial : ∀ N : ℕ,
      |(∫ y, truncOp p H N y ∂ν) - ∫ z, H z ∂νBern| ≤
        (renewalHolderSeminorm S θ hθ H / (Real.sqrt 2 * (1 - θ))) *
          Real.sqrt (inducedDefect P ψ ν) := by
    intro N
    have htel : (∫ y, truncOp p H N y ∂ν) - ∫ z, H z ∂νBern =
        ∑ n ∈ Finset.range N, ((∫ y, truncOp p H (n + 1) y ∂ν) - ∫ y, truncOp p H n y ∂ν) := by
      rw [← hT0, Finset.sum_range_sub (fun n => ∫ y, truncOp p H n y ∂ν) N]
    rw [htel]
    calc
      |∑ n ∈ Finset.range N, ((∫ y, truncOp p H (n + 1) y ∂ν) - ∫ y, truncOp p H n y ∂ν)|
        ≤ ∑ n ∈ Finset.range N, |(∫ y, truncOp p H (n + 1) y ∂ν) - ∫ y, truncOp p H n y ∂ν| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, A * θ ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hstep := abs_integral_truncOp_step_le hS hp hH hν hm hψ n
            refine hstep.trans_eq ?_
            dsimp only [A]
            ring
      _ = A * ∑ n ∈ Finset.range N, θ ^ n := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (1 - θ)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hA_nn
            rw [← hgeom.tsum_eq]
            exact hgeom.summable.sum_le_tsum (Finset.range N) fun k _ => pow_nonneg hθ.1.le k
      _ = (renewalHolderSeminorm S θ hθ H / (Real.sqrt 2 * (1 - θ))) *
            Real.sqrt (inducedDefect P ψ ν) := by
            dsimp only [A]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
  have htend : Tendsto (fun N : ℕ => |(∫ y, truncOp p H N y ∂ν) - ∫ z, H z ∂νBern|) atTop
      (𝓝 |(∫ y, H y ∂ν) - ∫ z, H z ∂νBern|) :=
    ((tendsto_integral_truncOp hH p ν).sub tendsto_const_nhds).abs
  exact le_of_tendsto htend (Eventually.of_forall hpartial)

end Papers.arxiv_2606_17031

end
