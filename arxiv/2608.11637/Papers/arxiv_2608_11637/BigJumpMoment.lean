module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.MarginalLaws

import PaperLib.Probability.Martingale.VonBahrEsseen
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Condition 1.1(1) Moment Equivalence and Big-Jump $L^\alpha$ Bound

Proves the one-sided $\alpha$-moment equivalence
$\mathbf{E}[(X_1^+)^\alpha] < \infty \iff \int_1^\infty x^\alpha\,\nu(dx) < \infty$
(`integrable_posPart_rpow_iff`, Condition 1.1(1) of `arXiv:2608.11637`, lines 228–231) and the
linear-in-$t$ $L^\alpha$ growth bound $\mathbf{E}[|Z_t|^\alpha] \le C t$ for the compensated
big-jump process (`integral_abs_rpow_bigJumpLaw_le`, lines 1090–1101) via von Bahr–Esseen's
inequality without external axioms.

## Main declarations

- `Papers.«arxiv-2608.11637».integrable_abs_rpow_bigJumpLaw`
- `Papers.«arxiv-2608.11637».integral_abs_rpow_bigJumpLaw_le`
- `Papers.«arxiv-2608.11637».integrable_posPart_rpow_iff`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Condition 1.1(1) (lines 228–231) and
  Section 3.1 (lines 1090–1101).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics

private lemma abs_add_rpow_le (a b : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    |a + b| ^ α ≤ (2 : ℝ) ^ α * (|a| ^ α + |b| ^ α) := by
  calc |a + b| ^ α ≤ (2 * max |a| |b|) ^ α := Real.rpow_le_rpow (abs_nonneg _)
          ((abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])) hα
    _ = (2 : ℝ) ^ α * (max |a| |b|) ^ α :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg a))
    _ ≤ (2 : ℝ) ^ α * (|a| ^ α + |b| ^ α) := by
        gcongr; rcases max_cases |a| |b| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.rpow_nonneg (abs_nonneg b) α]
        · linarith [Real.rpow_nonneg (abs_nonneg a) α]

private lemma integrable_id_of_abs_rpow {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ}
    (hα : 1 ≤ α) (h : Integrable (fun y : ℝ ↦ |y| ^ α) μ) : Integrable (fun y : ℝ ↦ y) μ :=
  (h.add (integrable_const (1 : ℝ))).mono' measurable_id.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      change ‖y‖ ≤ |y| ^ α + 1; rw [Real.norm_eq_abs]
      by_cases hy : |y| ≤ 1
      · linarith [Real.rpow_nonneg (abs_nonneg y) α]
      · linarith [Real.self_le_rpow_of_one_le (not_le.mp hy).le hα])

private lemma lintegral_abs_rpow_bigJumpLaw_le_aux {ν : Measure ℝ} (hfin : ν (Ioi 1) < ∞)
    {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) (hν_mom : IntegrableOn (fun x : ℝ ↦ x ^ α) (Ioi 1) ν) :
    ∃ C > 0, ∀ t ≥ 0, ∫⁻ z, ENNReal.ofReal (|z| ^ α) ∂(bigJumpLaw ν t) ≤
      ENNReal.ofReal (C * t) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1.le
  have hcont : Continuous (fun x : ℝ ↦ |x| ^ α) := continuous_abs.rpow_const fun _ ↦ Or.inr hα0
  set ρ := ν.restrict (Ioi 1)
  let : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  by_cases hρ : ρ Set.univ = 0
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [bigJumpLaw_of_nonneg hfin ht]
    change ∫⁻ z, _ ∂(Measure.dirac (-(t * ∫ y, y ∂ρ)) ∗ compoundPoissonSemigroup ρ t.toNNReal) ≤ _
    simp [Measure.measure_univ_eq_zero.mp hρ, Real.zero_rpow (zero_lt_one.trans hα.1).ne']
  set q := ProbabilityTheory.cond ρ Set.univ
  let : IsProbabilityMeasure q := cond_isProbabilityMeasure hρ
  have hq_mom : Integrable (fun y : ℝ ↦ |y| ^ α) q := by
    dsimp only [q]; unfold ProbabilityTheory.cond; rw [Measure.restrict_univ]
    exact (hν_mom.congr_fun (fun x (hx : 1 < x) ↦
      by rw [abs_of_pos (zero_lt_one.trans hx)]) measurableSet_Ioi).smul_measure
      (ENNReal.inv_ne_top.mpr hρ)
  set m := ∫ y, y ∂q; set qc := q.map (fun y ↦ y - m)
  have hm_sub : Measurable (fun y : ℝ ↦ y - m) := by fun_prop
  let : IsProbabilityMeasure qc :=
    (Measure.isProbabilityMeasure_map_iff hm_sub.aemeasurable).mpr inferInstance
  have hqc_mean : ∫ w, w ∂qc = 0 := by
    rw [integral_map hm_sub.aemeasurable (by fun_prop),
      integral_sub (integrable_id_of_abs_rpow hα.1.le hq_mom) (integrable_const m),
      integral_const, probReal_univ]; simp [m]
  have hqc_int : Integrable (fun w : ℝ ↦ |w| ^ α) qc := by
    rw [integrable_map_measure hcont.aestronglyMeasurable hm_sub.aemeasurable]
    exact ((hq_mom.add (integrable_const (|m| ^ α))).const_mul ((2 : ℝ) ^ α)).mono'
      (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        dsimp only [Function.comp_def, Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), sub_eq_add_neg]
        simpa [abs_neg] using abs_add_rpow_le y (-m) hα0)
  have hshift : ∀ n : ℕ, (q.convolutionPower n).map (fun s ↦ s - (n : ℝ) * m) =
      qc.convolutionPower n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm_n : Measurable (fun s : ℝ ↦ s - (n : ℝ) * m) := by fun_prop
      have hm_n1 : Measurable (fun s : ℝ ↦ s - ((n + 1 : ℕ) : ℝ) * m) := by fun_prop
      rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, ← ih, Measure.conv,
        Measure.conv, Measure.map_map hm_n1 measurable_add]
      dsimp only [qc]; rw [Measure.map_prod_map (q.convolutionPower n) q hm_n hm_sub,
        Measure.map_map measurable_add (hm_n.prodMap hm_sub)]
      congr 1; ext ⟨x, y⟩; dsimp only [Function.comp_def, Prod.map_apply]; push_cast; ring
  set Ac : ℝ := ∫ w, |w| ^ α ∂qc; set B : ℝ := (2 : ℝ) ^ (2 - α) * Ac
  have hAc_nn : 0 ≤ Ac := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB_nn : 0 ≤ B := by positivity
  have hqc_pow : ∀ n : ℕ, Integrable (fun z : ℝ ↦ |z| ^ α) (qc.convolutionPower n) ∧
      ∫ z, |z| ^ α ∂(qc.convolutionPower n) ≤ (n : ℝ) * B := fun n ↦ by
    induction n with
    | zero =>
      rw [Measure.convolutionPower_zero]
      exact ⟨integrable_dirac eNorm_lt_top, by simp [Real.zero_rpow (zero_lt_one.trans hα.1).ne']⟩
    | succ n ih =>
      let μn := qc.convolutionPower n
      have hmsign : Measurable Real.sign :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_const measurable_id)
            measurable_const measurable_const)
      have hsign : Integrable (fun a : ℝ ↦ α * Real.sign a * |a| ^ (α - 1)) μn := by
        have hm_pow : Measurable (fun a : ℝ ↦ |a| ^ (α - 1)) :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.1.le)).measurable
        refine ((ih.1.add (integrable_const 1)).const_mul α).mono'
          ((measurable_const.mul hmsign).mul hm_pow).aestronglyMeasurable
          (ae_of_all _ fun a ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hα.1),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
        have hs : |Real.sign a| ≤ 1 := by
          rcases lt_trichotomy a 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
        have hr : |a| ^ (α - 1) ≤ |a| ^ α + 1 := by
          by_cases ha : |a| ≤ 1
          · linarith [Real.rpow_le_one (abs_nonneg a) ha (sub_nonneg.mpr hα.1.le),
              Real.rpow_nonneg (abs_nonneg a) α]
          · linarith [Real.rpow_le_rpow_of_exponent_le (not_le.mp ha).le (by linarith : α - 1 ≤ α)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hα.1.le)) hr
          (Real.rpow_nonneg (abs_nonneg a) _) (by positivity)).trans_eq (by ring)
      have hprod : Integrable (fun p : ℝ × ℝ ↦ |p.1 + p.2| ^ α) (μn.prod qc) :=
        (((ih.1.comp_fst qc).add (hqc_int.comp_snd μn)).const_mul ((2 : ℝ) ^ α)).mono'
          (hcont.comp continuous_add).aestronglyMeasurable (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact abs_add_rpow_le p.1 p.2 hα0)
      refine ⟨by rw [Measure.convolutionPower_succ, Measure.conv]
                 exact (integrable_map_measure hcont.aestronglyMeasurable
                   measurable_add.aemeasurable).mpr hprod, ?_⟩
      rw [Measure.convolutionPower_succ, Measure.conv,
        integral_map measurable_add.aemeasurable hcont.aestronglyMeasurable]
      have hi12 : Integrable (fun p : ℝ × ℝ ↦
          |p.1| ^ α + α * Real.sign p.1 * |p.1| ^ (α - 1) * p.2) (μn.prod qc) :=
        (ih.1.comp_fst qc).add (hsign.mul_prod (integrable_id_of_abs_rpow hα.1.le hqc_int))
      have hi3 : Integrable (fun p : ℝ × ℝ ↦ (2 : ℝ) ^ (2 - α) * |p.2| ^ α) (μn.prod qc) :=
        (hqc_int.const_mul _).comp_snd μn
      have hp1 : ∫ p : ℝ × ℝ, |p.1| ^ α ∂(μn.prod qc) = ∫ a, |a| ^ α ∂μn := by
        simpa [probReal_univ] using
          integral_prod_mul (μ := μn) (ν := qc) (fun a : ℝ ↦ |a| ^ α) (fun _ : ℝ ↦ (1 : ℝ))
      have hp2 : ∫ p : ℝ × ℝ, |p.2| ^ α ∂(μn.prod qc) = Ac := by
        simpa [Ac, probReal_univ] using
          integral_prod_mul (μ := μn) (ν := qc) (fun _ : ℝ ↦ (1 : ℝ)) (fun b : ℝ ↦ |b| ^ α)
      calc ∫ p, |p.1 + p.2| ^ α ∂(μn.prod qc)
          ≤ ∫ p, (|p.1| ^ α + α * Real.sign p.1 * |p.1| ^ (α - 1) * p.2 +
              (2 : ℝ) ^ (2 - α) * |p.2| ^ α) ∂(μn.prod qc) :=
            integral_mono hprod (hi12.add hi3) fun p ↦
              Real.abs_add_rpow_le_of_one_lt_le_two p.1 p.2 hα.1 hα.2
        _ ≤ (((n + 1 : ℕ) : ℝ)) * B := by
            rw [integral_add hi12 hi3, integral_add (ih.1.comp_fst qc)
              (hsign.mul_prod (integrable_id_of_abs_rpow hα.1.le hqc_int)), integral_const_mul,
              hp1, hp2, integral_prod_mul (f := fun a : ℝ ↦ α * a.sign * |a| ^ (α - 1))
                (g := fun b : ℝ ↦ b), hqc_mean, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
            dsimp [B]; linarith [ih.2]
  have hB : ∀ n : ℕ, ∫⁻ s, ENNReal.ofReal (|s - (n : ℝ) * m| ^ α) ∂(q.convolutionPower n) ≤
      ENNReal.ofReal ((n : ℝ) * B) := fun n ↦ by
    rw [← lintegral_map (by fun_prop : Measurable fun z : ℝ ↦ ENNReal.ofReal (|z| ^ α))
      (by fun_prop : Measurable fun s : ℝ ↦ s - (n : ℝ) * m), hshift n,
      ← ofReal_integral_eq_lintegral_ofReal (hqc_pow n).1
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hqc_pow n).2
  have hpois : ∀ r : ℝ≥0,
      ∫⁻ n : ℕ, ENNReal.ofReal (|(n : ℝ) - (r : ℝ)| ^ α) ∂(poissonMeasure r) ≤
        ENNReal.ofReal (3 * (r : ℝ)) := fun r ↦ by
    have hsq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
      simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure r (p := 2) zero_le_two
    have hsq_val : ∫ n : ℕ, (n : ℝ) ^ 2 ∂(poissonMeasure r) = (r : ℝ) ^ 2 + (r : ℝ) := by
      have h := integral_sq_map_cast_poissonMeasure r
      rwa [integral_map (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ))).aemeasurable
        (by fun_prop)] at h
    rcases le_or_gt (r : ℝ) 1 with hr1 | hr1
    · have hpt : ∀ n : ℕ, |(n : ℝ) - (r : ℝ)| ^ α ≤ (r : ℝ) + (n : ℝ) ^ 2 := fun n ↦ by
        cases n with
        | zero =>
          simpa using (Real.rpow_le_rpow_of_exponent_ge' r.coe_nonneg hr1 zero_le_one
            hα.1.le).trans_eq (Real.rpow_one _)
        | succ k =>
          have h1 : |((k + 1 : ℕ) : ℝ) - (r : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) := by
            rw [abs_le]; push_cast
            constructor <;> linarith [r.coe_nonneg, Nat.cast_nonneg (α := ℝ) k]
          exact ((Real.rpow_le_rpow (abs_nonneg _) h1 hα0).trans
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) hα.2)).trans
            (by rw [Real.rpow_two]; linarith [r.coe_nonneg])
      have hdom : Integrable (fun n : ℕ ↦ (r : ℝ) + (n : ℝ) ^ 2) (poissonMeasure r) :=
        (integrable_const (r : ℝ)).add hsq
      refine (lintegral_mono fun n ↦ ENNReal.ofReal_le_ofReal (hpt n)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hdom
        (ae_of_all _ fun _ ↦ add_nonneg r.coe_nonneg (sq_nonneg _)),
        show ∫ n : ℕ, ((r : ℝ) + (n : ℝ) ^ 2) ∂(poissonMeasure r) =
            (∫ _ : ℕ, (r : ℝ) ∂(poissonMeasure r)) + ∫ n : ℕ, (n : ℝ) ^ 2 ∂(poissonMeasure r)
          from integral_add (integrable_const _) hsq,
        integral_const, probReal_univ, smul_eq_mul, one_mul, hsq_val]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [r.coe_nonneg])
    · have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans hr1
      have hpt : ∀ n : ℕ, |(n : ℝ) - (r : ℝ)| ^ α ≤
          (r : ℝ) ^ (α / 2) * (1 + ((n : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ)) := fun n ↦ by
        set u : ℝ := ((n : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ)
        have hu_nn : 0 ≤ u := div_nonneg (sq_nonneg _) hr_pos.le
        have hconc : u ^ (α / 2) ≤ 1 + u := by
          rcases le_total u 1 with hu1 | hu1
          · linarith [Real.rpow_le_one hu_nn hu1 (by linarith [hα.1] : 0 ≤ α / 2)]
          · have hle := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hα.2] : α / 2 ≤ 1)
            rw [Real.rpow_one] at hle; linarith
        rw [show |(n : ℝ) - (r : ℝ)| ^ α = (r : ℝ) ^ (α / 2) * u ^ (α / 2) by
          rw [← Real.mul_rpow hr_pos.le hu_nn, show (r : ℝ) * u = |(n : ℝ) - (r : ℝ)| ^ (2 : ℝ) by
            rw [Real.rpow_two, sq_abs]; dsimp [u]; field_simp [hr_pos.ne'],
            ← Real.rpow_mul (abs_nonneg _)]; ring_nf]
        exact mul_le_mul_of_nonneg_left hconc (Real.rpow_nonneg hr_pos.le _)
      have h1 := integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
      simp only [Real.rpow_one] at h1
      have hsub_sq : Integrable (fun n : ℕ ↦ ((n : ℝ) - (r : ℝ)) ^ 2) (poissonMeasure r) :=
        ((hsq.sub (h1.const_mul (2 * (r : ℝ)))).add (integrable_const ((r : ℝ) ^ 2))).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hvar : ∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ^ 2 ∂(poissonMeasure r) = (r : ℝ) := by
        have hv := variance_natCast_poissonMeasure r
        rwa [variance_eq_integral (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ))).aemeasurable,
          integral_natCast_poissonMeasure] at hv
      have hdom : Integrable (fun n : ℕ ↦
          (r : ℝ) ^ (α / 2) * (1 + ((n : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ))) (poissonMeasure r) :=
        ((integrable_const (1 : ℝ)).add (hsub_sq.div_const (r : ℝ))).const_mul ((r : ℝ) ^ (α / 2))
      refine (lintegral_mono fun n ↦ ENNReal.ofReal_le_ofReal (hpt n)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hdom
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hr_pos.le _)
          (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hr_pos.le))),
        integral_const_mul, show ∫ n : ℕ, (1 + ((n : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ))
            ∂(poissonMeasure r) = (∫ _ : ℕ, (1 : ℝ) ∂(poissonMeasure r)) +
              ∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ^ 2 / (r : ℝ) ∂(poissonMeasure r)
          from integral_add (integrable_const _) (hsub_sq.div_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, hvar,
        div_self hr_pos.ne']
      have hrp := Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith [hα.2] : α / 2 ≤ 1)
      rw [Real.rpow_one] at hrp; exact ENNReal.ofReal_le_ofReal (by linarith)
  set r₀ : ℝ≥0 := (ρ Set.univ).toNNReal
  refine ⟨(2 : ℝ) ^ α * (B + 3 * |m| ^ α) * (r₀ : ℝ) + 1, by positivity, fun t ht ↦ ?_⟩
  have hmass : ρ.real Set.univ ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hρ, measure_ne_top ρ Set.univ⟩
  set lam : ℝ≥0 := r₀ * t.toNNReal
  have hlam_coe : (lam : ℝ) = ρ.real Set.univ * t := by
    simp [lam, r₀, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal t ht,
      measureReal_def]
  have hshift_m : t * ∫ y in Ioi (1 : ℝ), y ∂ν = (lam : ℝ) * m := by
    rw [hlam_coe, show m = (ρ.real Set.univ)⁻¹ * ∫ y, y ∂ρ by
      simp [m, q, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
        ← measureReal_def]]; change t * ∫ y, y ∂ρ = _; field_simp [hmass]
  rw [bigJumpLaw_of_nonneg hfin ht, hshift_m,
    Measure.lintegral_conv (by fun_prop : Measurable fun z : ℝ ↦ ENNReal.ofReal (|z| ^ α)),
    lintegral_dirac, compoundPoissonSemigroup_def,
    TauCeti.Probability.lintegral_compoundPoissonMeasure]
  change ∫⁻ n, ∫⁻ s, ENNReal.ofReal (|-((lam : ℝ) * m) + s| ^ α) ∂(q.convolutionPower n)
    ∂(poissonMeasure lam) ≤ _
  have hinner : ∀ n : ℕ, ∫⁻ s, ENNReal.ofReal (|-((lam : ℝ) * m) + s| ^ α) ∂(q.convolutionPower n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ α) * (ENNReal.ofReal ((n : ℝ) * B) +
        ENNReal.ofReal (|m| ^ α) * ENNReal.ofReal (|(n : ℝ) - (lam : ℝ)| ^ α)) := fun n ↦ by
    have hpt : ∀ s : ℝ, |-((lam : ℝ) * m) + s| ^ α ≤
        (2 : ℝ) ^ α * (|s - (n : ℝ) * m| ^ α + |m| ^ α * |(n : ℝ) - (lam : ℝ)| ^ α) := fun s ↦ by
      rw [show -((lam : ℝ) * m) + s = (s - (n : ℝ) * m) + m * ((n : ℝ) - (lam : ℝ)) by ring]
      exact (abs_add_rpow_le _ _ hα0).trans_eq
        (by rw [abs_mul, Real.mul_rpow (abs_nonneg m) (abs_nonneg _)])
    refine (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hpt s)).trans ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ α),
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg m) _) (Real.rpow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg m) _)]
    rw [lintegral_const_mul _ (by fun_prop : Measurable fun s : ℝ ↦ _),
      lintegral_add_right _ measurable_const, lintegral_const,
      (Measure.isProbabilityMeasure_convolutionPower q n).measure_univ, mul_one]
    gcongr; exact hB n
  have h1 := integrable_natCast_rpow_poissonMeasure lam (p := 1) zero_le_one
  simp only [Real.rpow_one] at h1
  have hn_int : ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) * B) ∂(poissonMeasure lam) =
      ENNReal.ofReal ((lam : ℝ) * B) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.mul_const B)
      (ae_of_all _ fun n ↦ mul_nonneg (Nat.cast_nonneg n) hB_nn),
      integral_mul_const, integral_natCast_poissonMeasure]
  calc ∫⁻ n, ∫⁻ s, ENNReal.ofReal (|-((lam : ℝ) * m) + s| ^ α) ∂(q.convolutionPower n)
        ∂(poissonMeasure lam)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ α) * (ENNReal.ofReal ((lam : ℝ) * B) +
          ENNReal.ofReal (|m| ^ α) *
            ∫⁻ n, ENNReal.ofReal (|(n : ℝ) - (lam : ℝ)| ^ α) ∂(poissonMeasure lam)) := by
        refine (lintegral_mono hinner).trans_eq ?_
        rw [lintegral_const_mul _ measurable_from_nat, lintegral_add_left measurable_from_nat,
          lintegral_const_mul _ measurable_from_nat, hn_int]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α) * (ENNReal.ofReal ((lam : ℝ) * B) +
          ENNReal.ofReal (|m| ^ α) * ENNReal.ofReal (3 * (lam : ℝ))) := by gcongr; exact hpois lam
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ α * (B + 3 * |m| ^ α) * (r₀ : ℝ) + 1) * t) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg m) _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr0 : (r₀ : ℝ) = ρ.real Set.univ := by
          simp [r₀, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
        rw [hlam_coe, ← hr0]; nlinarith [lam.coe_nonneg]

/-- Integrability of $|z|^\alpha$ under `bigJumpLaw ν t` when
$\int_1^\infty x^\alpha\,\nu(dx) < \infty$. -/
theorem integrable_abs_rpow_bigJumpLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hν_mom : IntegrableOn (fun x : ℝ ↦ x ^ α) (Ioi 1) ν) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun z : ℝ ↦ |z| ^ α) (bigJumpLaw ν t) := by
  obtain ⟨C, _, hC⟩ := lintegral_abs_rpow_bigJumpLaw_le_aux (hX.measure_Ioi_lt_top zero_lt_one)
    hα hν_mom
  refine ⟨(continuous_abs.rpow_const fun _ ↦
    Or.inr (zero_le_one.trans hα.1.le)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact (lintegral_congr fun z ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg z) _)]).trans_lt
    ((hC t ht).trans_lt ENNReal.ofReal_lt_top)

/-- **Linear-in-$t$ $L^\alpha$ bound for `bigJumpLaw`** (L1090–1101). -/
theorem integral_abs_rpow_bigJumpLaw_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hν_mom : IntegrableOn (fun x : ℝ ↦ x ^ α) (Ioi 1) ν) :
    ∃ C > 0, ∀ t ≥ 0, ∫ z, |z| ^ α ∂(bigJumpLaw ν t) ≤ C * t := by
  obtain ⟨C, hC_pos, hC⟩ := lintegral_abs_rpow_bigJumpLaw_le_aux
    (hX.measure_Ioi_lt_top zero_lt_one) hα hν_mom
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hl := hC t ht
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_bigJumpLaw hX hα hν_mom ht)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le ht)).mp hl

/-- **Condition 1.1(1) one-sided moment equivalence** (L228–231). -/
theorem integrable_posPart_rpow_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) :
    Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P ↔
      IntegrableOn (fun x : ℝ ↦ x ^ α) (Ioi 1) ν := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1.le
  have hcont : Continuous (fun x : ℝ ↦ (max x 0) ^ α) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα0
  have hm := hX.isLevyProcess.measurable_eval zero_le_one
  rw [show Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P ↔
      Integrable (fun w : ℝ ↦ (max w 0) ^ α) (smallJumpLaw σ ν 1 ∗ bigJumpLaw ν 1) by
    rw [← map_eq_smallJumpLaw_conv_bigJumpLaw hX zero_le_one,
      integrable_map_measure hcont.aestronglyMeasurable hm.aemeasurable]; rfl]
  constructor
  · intro hint
    have hf_meas : Measurable (fun w : ℝ ↦ ENNReal.ofReal ((max w 0) ^ α)) :=
      ENNReal.measurable_ofReal.comp hcont.measurable
    have hlint : ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((max (y + z) 0) ^ α) ∂(bigJumpLaw ν 1)
        ∂(smallJumpLaw σ ν 1) < ∞ := by
      rw [← Measure.lintegral_conv (f := fun w ↦ ENNReal.ofReal ((max w 0) ^ α)) hf_meas]
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)).symm.trans_lt
        ENNReal.ofReal_lt_top
    obtain ⟨y₀, hy₀⟩ := (ae_lt_top ((hf_meas.comp measurable_add).lintegral_prod_right')
      hlint.ne).exists
    have hfin := hX.measure_Ioi_lt_top zero_lt_one; set ρ := ν.restrict (Ioi 1)
    let : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    by_cases hρ : ρ Set.univ = 0
    · change Integrable _ ρ; rw [Measure.measure_univ_eq_zero.mp hρ]; exact integrable_zero_measure
    set c : ℝ := y₀ - ∫ y in Ioi (1 : ℝ), y ∂ν
    have hn1_fin : ∫⁻ x, ENNReal.ofReal ((max (c + x) 0) ^ α) ∂ρ < ∞ := by
      dsimp only [Function.comp_def] at hy₀
      rw [bigJumpLaw_of_nonneg hfin zero_le_one] at hy₀
      have hfm0 : Measurable (fun z : ℝ ↦ ENNReal.ofReal ((max (y₀ + z) 0) ^ α)) :=
        hf_meas.comp (measurable_const.add measurable_id)
      rw [Measure.lintegral_conv (f := fun z : ℝ ↦ ENNReal.ofReal ((max (y₀ + z) 0) ^ α)) hfm0,
        lintegral_dirac, compoundPoissonSemigroup_def,
        TauCeti.Probability.lintegral_compoundPoissonMeasure] at hy₀
      simp only [Real.toNNReal_one, mul_one] at hy₀
      set r1 : ℝ≥0 := (ρ Set.univ).toNNReal
      have hp1 : poissonMeasure r1 {1} ≠ 0 :=
        (poissonMeasure_singleton_ne_zero_iff r1 1).mpr
          (Or.inl (ENNReal.toNNReal_ne_zero.mpr ⟨hρ, measure_ne_top ρ Set.univ⟩))
      let g : ℕ → ℝ≥0∞ := fun n ↦
        ∫⁻ z, ENNReal.ofReal ((max (y₀ + (-(1 * ∫ y in Ioi (1 : ℝ), y ∂ν) + z)) 0) ^ α)
          ∂(ProbabilityTheory.cond ρ Set.univ).convolutionPower n
      have hg1_eq : g 1 * poissonMeasure r1 {1} =
          ∫⁻ n in ({1} : Set ℕ), g n ∂(poissonMeasure r1) := by
        rw [MeasureTheory.lintegral_singleton (μ := poissonMeasure r1) g 1, mul_comm]
      have hg1 : g 1 * poissonMeasure r1 {1} < ∞ :=
        (hg1_eq.trans_le (setLIntegral_le_lintegral _ _)).trans_lt hy₀
      have hg1_fin : g 1 < ∞ := by
        rcases ENNReal.mul_lt_top_iff.mp hg1 with ⟨h1, _⟩ | h0 | h0
        · exact h1
        · simp [h0]
        · exact absurd h0 hp1
      dsimp only [g] at hg1_fin
      rw [Measure.convolutionPower_one, ProbabilityTheory.cond, Measure.restrict_univ,
        lintegral_smul_measure] at hg1_fin
      have hlt : ∫⁻ x, ENNReal.ofReal ((max (y₀ + (-(1 * ∫ y in Ioi (1 : ℝ), y ∂ν) + x)) 0) ^ α)
          ∂ρ < ∞ := by
        rcases ENNReal.mul_lt_top_iff.mp hg1_fin with ⟨_, h2⟩ | h0 | h0
        · exact h2
        · exact absurd h0 (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ Set.univ))
        · rw [h0]; exact ENNReal.zero_lt_top
      exact (lintegral_congr fun x ↦ by dsimp [c]; ring_nf).trans_lt hlt
    set R : ℝ := max 1 (2 * |c|)
    rw [show Ioi (1 : ℝ) = Ioc 1 R ∪ Ioi R from (Ioc_union_Ioi_eq_Ioi (le_max_left _ _)).symm]
    refine IntegrableOn.union ?_ ?_
    · let : IsFiniteMeasure (ν.restrict (Ioc 1 R)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono Ioc_subset_Ioi_self).trans_lt hfin⟩
      exact Integrable.of_bound
        ((continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr hα0).aestronglyMeasurable
          measurableSet_Ioc) (R ^ α) (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx.1).le _)]
          exact Real.rpow_le_rpow (zero_lt_one.trans hx.1).le hx.2 hα0)
    · refine ⟨(continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr hα0).aestronglyMeasurable
        measurableSet_Ioi, ?_⟩
      rw [HasFiniteIntegral]
      have hdom : ∫⁻ x in Ioi R, ‖x ^ α‖ₑ ∂ν ≤
          ENNReal.ofReal ((2 : ℝ) ^ α) * ∫⁻ x, ENNReal.ofReal ((max (c + x) 0) ^ α) ∂ρ := by
        calc ∫⁻ x in Ioi R, ‖x ^ α‖ₑ ∂ν
            ≤ ∫⁻ x in Ioi R, ENNReal.ofReal ((2 : ℝ) ^ α * (max (c + x) 0) ^ α) ∂ν := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
              have hx_pos : 0 < x := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hx
              have hhalf : x / 2 ≤ max (c + x) 0 := le_trans (by
                linarith [(le_max_right 1 (2 * |c|)).trans_lt hx, neg_abs_le c]) (le_max_left _ _)
              rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx_pos.le _)]
              refine ENNReal.ofReal_le_ofReal ?_
              conv_lhs =>
                rw [show x = 2 * (x / 2) by ring, Real.mul_rpow zero_le_two (by positivity)]
              gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ α) *
                ∫⁻ x in Ioi R, ENNReal.ofReal ((max (c + x) 0) ^ α) ∂ν := by
              simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ α)]
              exact lintegral_const_mul _ (hf_meas.comp (measurable_const.add measurable_id))
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α) * ∫⁻ x, ENNReal.ofReal ((max (c + x) 0) ^ α) ∂ρ := by
              gcongr; exact Measure.restrict_mono (Ioi_subset_Ioi (le_max_left 1 _)) le_rfl
      exact hdom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn1_fin)
  · intro hν_mom
    have hM : Integrable (fun y : ℝ ↦ (max y 0) ^ α) (smallJumpLaw σ ν 1) := by
      refine ((integrable_exp_mul_smallJumpLaw hX zero_le_one zero_le_one).const_mul 4).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _), one_mul]
      rcases le_or_gt y 0 with hy | hy
      · rw [max_eq_right hy, Real.zero_rpow (zero_lt_one.trans hα.1).ne']; positivity
      · rw [max_eq_left hy.le]
        by_cases hy1 : y ≤ 1
        · linarith [Real.rpow_le_one hy.le hy1 hα0, Real.one_le_exp hy.le]
        · have h1 := Real.add_one_le_exp (y / 2)
          have hexp : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [← Real.exp_nat_mul]; ring_nf
          have h2 : y ^ α ≤ y ^ 2 := by
            rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (not_le.mp hy1).le hα.2
          nlinarith [Real.exp_pos (y / 2)]
    rw [Measure.conv, integrable_map_measure hcont.aestronglyMeasurable measurable_add.aemeasurable]
    exact (((hM.comp_fst (bigJumpLaw ν 1)).add
      ((integrable_abs_rpow_bigJumpLaw hX hα hν_mom zero_le_one).comp_snd
        (smallJumpLaw σ ν 1))).const_mul ((2 : ℝ) ^ α)).mono'
      (hcont.comp continuous_add).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        dsimp only [Function.comp_def, Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
        have hle : max (p.1 + p.2) 0 ≤ max p.1 0 + |p.2| :=
          max_le (add_le_add (le_max_left _ _) (le_abs_self _))
            (add_nonneg (le_max_right _ _) (abs_nonneg _))
        refine (Real.rpow_le_rpow (le_max_right _ _) hle hα0).trans ?_
        have hsum := abs_add_rpow_le (max p.1 0) |p.2| hα0
        rwa [abs_of_nonneg (add_nonneg (le_max_right p.1 0) (abs_nonneg _)),
          abs_of_nonneg (le_max_right p.1 0), abs_abs] at hsum)

end Papers.arxiv_2608_11637
