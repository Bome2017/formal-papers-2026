module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, "Characterisations of
   Kullback--Leibler approximation by finite Gaussian mixtures", arXiv:2604.10899,
   https://arxiv.org/abs/2604.10899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_10899.CompactApprox

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite Log-Moment, Orlicz-Dominated, Bounded, and $\mathcal{L}^p$ Target Density Classes

This module formalizes the finite log-moment target density class $\mathcal{F}_{\mathrm{Ent}}$ and
its Orlicz-dominated ($\mathcal{F}_\Phi$), bounded ($\mathcal{F}_\infty$), and $\mathcal{L}^p$
($\mathcal{F}_p$, $p > 1$) subfamilies on $\mathbb{R}^d$, proving that on each class
Kullback–Leibler approximability by finite Gaussian mixtures is equivalent to finiteness of the
second moment, under standard Lean axioms.

## Main declarations

- **Finite log-moment class $\mathcal{F}_{\mathrm{Ent}}$**: `entClass`, `entClass_def`,
  `mem_entClass_iff`, `hasFiniteSecondMoment_stdGaussianPDF`, `stdGaussianPDF_mem_entClass`,
  `exists_ui_gmm_seq_of_mem_entClass`, and `iInf_densityKL_eq_zero_iff_of_mem_entClass`.
- **Orlicz-dominated density classes $\mathcal{F}_\Phi$**: `DominatesPosEntropy`,
  `dominatesPosEntropy_def`, `orliczClass`, `orliczClass_def`, `mem_orliczClass_iff`,
  `mem_orliczClass_iff_lintegral_lt_top`, `orliczClass_subset_entClass`, and
  `iInf_densityKL_eq_zero_iff_of_mem_orliczClass`.
- **Bounded strictly positive densities $\mathcal{F}_\infty$**: `boundedClass`, `boundedClass_def`,
  `mem_boundedClass_iff`, `stdGaussianPDF_mem_boundedClass`, `boundedClass_subset_entClass`, and
  `iInf_densityKL_eq_zero_iff_of_mem_boundedClass`.
- **$\mathcal{L}^p$ ($p > 1$) strictly positive densities $\mathcal{F}_p$**:
  `mul_posLog_le_rpow_div_sub_one`, `lpClass`, `lpClass_def`, `mem_lpClass_iff`,
  `dominatesPosEntropy_rpow`, `stdGaussianPDF_mem_lpClass`, `lpClass_subset_entClass`, and
  `iInf_densityKL_eq_zero_iff_of_mem_lpClass`.

## Source correspondence

- Finite log-moment class (`\label{def:Fent}` in `arXiv:2604.10899v1`): `entClass`, `entClass_def`,
  `mem_entClass_iff`.
- Equivalence on the finite log-moment class (`\label{thm:entclass-UI}` in `arXiv:2604.10899v1`):
  `exists_ui_gmm_seq_of_mem_entClass`, `iInf_densityKL_eq_zero_iff_of_mem_entClass`.
- Orlicz-dominated density classes (`\label{cor:orlicz}` in `arXiv:2604.10899v1`):
  `DominatesPosEntropy`, `orliczClass`, `orliczClass_subset_entClass`,
  `iInf_densityKL_eq_zero_iff_of_mem_orliczClass`.
- Bounded strictly positive density class (`\label{cor:bounded}` in `arXiv:2604.10899v1`):
  `boundedClass`, `boundedClass_subset_entClass`,
  `iInf_densityKL_eq_zero_iff_of_mem_boundedClass`.
- Power bound for positive entropy (`\label{lem:plogp}` in `arXiv:2604.10899v1`):
  `mul_posLog_le_rpow_div_sub_one`.
- $\mathcal{L}^p$ ($p > 1$) strictly positive density class (`\label{cor:Lp}` in
  `arXiv:2604.10899v1`): `lpClass`, `dominatesPosEntropy_rpow`, `lpClass_subset_entClass`,
  `iInf_densityKL_eq_zero_iff_of_mem_lpClass`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Finite log-moment class and Kullback–Leibler equivalence -/

/-- The finite log-moment class $\mathcal{F}_{\mathrm{Ent}}$ of continuous strictly positive
probability densities $f$ on $\mathbb{R}^d$ satisfying
$\int_{\mathbb{R}^d} f(x) \log_+ f(x)\,\mathrm{d}x < \infty$. -/
def entClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
    Integrable (fun x ↦ f x * Real.posLog (f x)) volume}

/-- Unfolding identity for `entClass`. -/
theorem entClass_def (d : ℕ) :
    entClass d = {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
      Integrable (fun x ↦ f x * Real.posLog (f x)) volume} := by
  rfl

/-- Membership characterization for `entClass`. -/
@[simp, grind =]
theorem mem_entClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ entClass d ↔
      IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
        Integrable (fun x ↦ f x * Real.posLog (f x)) volume := by
  rfl

private lemma stdGaussianPDF_eq_isotropic_one (d : ℕ) :
    TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) =
      isotropicGaussianPDF 1 := by
  ext x
  rw [isotropicGaussianPDF_def, one_pow, one_smul]

private lemma isotropicGaussianPDF_le_one {d : ℕ} {σ : ℝ} (hσ : 1 ≤ σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ x ≤ 1 := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  rw [isotropicGaussianPDF_eq hσ_pos x]
  have hbase : 1 ≤ 2 * Real.pi * σ ^ 2 := by
    have hsq : 1 ≤ σ ^ 2 := by nlinarith
    nlinarith [Real.two_le_pi]
  have hpref : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d)) zero_le_two)
  have hexp : Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg ‖x‖)) (by positivity))
  nlinarith [Real.exp_nonneg (-‖x‖ ^ 2 / (2 * σ ^ 2))]

private lemma stdGaussianPDF_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) x ≤ 1 := by
  rw [stdGaussianPDF_eq_isotropic_one]
  exact isotropicGaussianPDF_le_one le_rfl x

/-- The standard multivariate Gaussian density $\varphi(\cdot; 0, I_d)$ has finite second moment
in every dimension $d$. -/
theorem hasFiniteSecondMoment_stdGaussianPDF (d : ℕ) :
    HasFiniteSecondMoment
      (TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hg := stdGaussianPDF_mem_gmmClass d
  exact hasFiniteSecondMoment_of_densityKL_lt_top (isProbDensity_of_mem_gmmClass hg) hg (by simp)

/-- The standard multivariate Gaussian density $\varphi(\cdot; 0, I_d)$ belongs to `entClass d`. -/
theorem stdGaussianPDF_mem_entClass (d : ℕ) :
    TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) ∈ entClass d := by
  have hg := stdGaussianPDF_mem_gmmClass d
  refine mem_entClass_iff.2 ⟨isProbDensity_of_mem_gmmClass hg, continuous_of_mem_gmmClass hg,
    pos_of_mem_gmmClass hg, ?_⟩
  refine (integrable_zero _ _ _).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hpos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 1 x := pos_of_mem_gmmClass hg x
  have hle : TauCeti.Probability.multivariateGaussianPDFReal 0 1 x ≤ 1 := stdGaussianPDF_le_one d x
  have hlog : Real.posLog (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) = 0 :=
    (Real.posLog_eq_zero_iff _).2 (by rwa [abs_of_pos hpos])
  simp [hlog]

private lemma posLog_mono_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.posLog a ≤ Real.posLog b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.posLog_nonneg]
  · rw [Real.posLog_apply, Real.posLog_apply]
    exact max_le_max le_rfl (Real.log_le_log ha_pos hab)

private lemma abs_log_div_le_of_ge {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log (a / b)| ≤ |a - b| / c := by
  have ha_pos : 0 < a := hc.trans_le ha
  have hb_pos : 0 < b := hc.trans_le hb
  rcases le_total b a with hba | hab
  · have hge1 : 1 ≤ a / b := (one_le_div hb_pos).2 hba
    rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (sub_nonneg.2 hba)]
    calc
      Real.log (a / b)
        ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      _ = (a - b) / b := by rw [sub_div, div_self hb_pos.ne']
      _ ≤ (a - b) / c := div_le_div_of_nonneg_left (sub_nonneg.2 hba) hc hb
  · have hge1 : 1 ≤ b / a := (one_le_div ha_pos).2 hab
    have hinv : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv, abs_neg, abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonpos (sub_nonpos.2 hab),
      neg_sub]
    calc
      Real.log (b / a)
        ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      _ = (b - a) / a := by rw [sub_div, div_self ha_pos.ne']
      _ ≤ (b - a) / c := div_le_div_of_nonneg_left (sub_nonneg.2 hab) hc ha

private lemma log_one_div_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.log (1 / (1 - u)) ≤ 2 * u := by
  have h1u : 1 / 2 ≤ 1 - u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  calc
    Real.log (1 / (1 - u))
      ≤ 1 / (1 - u) - 1 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1u_pos)
    _ = u / (1 - u) := by field_simp; ring
    _ ≤ u / (1 / 2) := div_le_div_of_nonneg_left hu0 (by positivity) h1u
    _ = 2 * u := by ring

private lemma setIntegral_compl_closedBall_pos {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_prob : IsProbDensity f)
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) (R : ℝ) :
    0 < ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, f x := by
  let a : Fin d → ℝ := fun _ ↦ max R 0 + 1
  let C : Set (EuclideanSpace ℝ (Fin d)) := closedCube a 1
  have hC_sub : C ⊆ (Metric.closedBall 0 R)ᶜ := by
    intro y hy hball
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    let i₀ : Fin d := ⟨0, hd⟩
    have hy0 : max R 0 + 1 ≤ y i₀ := (mem_closedCube_iff.1 hy i₀).1
    have hnorm : |y i₀| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i₀
    have habs : y i₀ ≤ |y i₀| := le_abs_self (y i₀)
    linarith [le_max_left R 0]
  obtain ⟨x₀, hx₀C, hx₀_min⟩ :=
    (isCompact_closedCube a 1).exists_isMinOn (nonempty_closedCube a zero_le_one)
      hf_cont.continuousOn
  have hvol : (volume C).toReal = 1 := by
    rw [volume_closedCube a zero_le_one, one_pow, ENNReal.ofReal_one, ENNReal.toReal_one]
  calc
    0 < f x₀ := hf_pos x₀
    _ = ∫ _x in C, f x₀ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol, one_mul]
    _ ≤ ∫ x in C, f x :=
        setIntegral_mono_on (integrableOn_const (by rw [volume_closedCube a zero_le_one]; simp))
          hf_prob.integrable.integrableOn (measurableSet_closedCube a 1) fun x hx ↦ hx₀_min hx
    _ ≤ ∫ x in (Metric.closedBall 0 R)ᶜ, f x :=
        setIntegral_mono_set hf_prob.integrable.integrableOn
          (ae_of_all _ hf_prob.nonneg) (Eventually.of_forall hC_sub)

private lemma exists_radius_seq_for_entClass {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ entClass d) (hmom : HasFiniteSecondMoment f) :
    ∃ R : ℕ → ℝ,
      (∀ m : ℕ, (m : ℝ) + 1 ≤ R m) ∧
      (∀ m, ∫ x in (Metric.closedBall 0 (R m))ᶜ, f x < (1 / 2 : ℝ) ^ (m + 4)) ∧
      (∀ m, ∫ x in (Metric.closedBall 0 (R m))ᶜ, f x * Real.posLog (f x) <
        (1 / 2 : ℝ) ^ (m + 4)) ∧
      (∀ m, (∫ x in (Metric.closedBall 0 (R m))ᶜ, f x) *
          Real.log (1 / ∫ x in (Metric.closedBall 0 (R m))ᶜ, f x) <
        (1 / 2 : ℝ) ^ (m + 4)) ∧
      (∀ m, (∫ x in (Metric.closedBall 0 (R m))ᶜ, f x) *
          ((d : ℝ) / 2 * Real.log (2 * Real.pi * (R m) ^ 2)) <
        (1 / 2 : ℝ) ^ (m + 4)) ∧
      (∀ m, (∫ x in (Metric.closedBall 0 (R m))ᶜ, ‖x‖ ^ 2 * f x) / (2 * (R m) ^ 2) <
        (1 / 2 : ℝ) ^ (m + 4)) := by
  obtain ⟨hf_prob, -, -, hf_ent⟩ := mem_entClass_iff.1 hf
  have hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume := hasFiniteSecondMoment_def f |>.1 hmom
  let T : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (Metric.closedBall 0 (k : ℝ))ᶜ
  have hT_meas : ∀ k, MeasurableSet (T k) := fun _ ↦ Metric.isClosed_closedBall.measurableSet.compl
  have hT_anti : Antitone T := fun j k hjk ↦
    compl_subset_compl.2 (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hjk))
  have hT_inter : (⋂ k : ℕ, T k) = ∅ := by
    ext x
    simp only [T, mem_iInter, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, hk.le⟩
  have htail_zero : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable g volume →
      Tendsto (fun k : ℕ ↦ ∫ x in T k, g x) atTop (nhds 0) := by
    intro g hg
    have h := hT_anti.tendsto_setIntegral hT_meas hg.integrableOn
    rwa [hT_inter, setIntegral_empty] at h
  let α : ℕ → ℝ := fun k ↦ ∫ x in T k, f x
  let β : ℕ → ℝ := fun k ↦ ∫ x in T k, f x * Real.posLog (f x)
  let μ2 : ℕ → ℝ := fun k ↦ ∫ x in T k, ‖x‖ ^ 2 * f x
  have hα_lim : Tendsto α atTop (nhds 0) := htail_zero hf_prob.integrable
  have hβ_lim : Tendsto β atTop (nhds 0) := htail_zero hf_ent
  have hμ2_lim : Tendsto μ2 atTop (nhds 0) := htail_zero hf_mom
  have hαlog_lim : Tendsto (fun k ↦ α k * Real.log (1 / α k)) atTop (nhds 0) := by
    have hmul : Tendsto (fun k ↦ -(α k * Real.log (α k))) atTop (nhds 0) := by
      simpa using ((Real.continuous_mul_log.tendsto 0).comp hα_lim).neg
    refine hmul.congr fun k ↦ ?_
    rw [one_div, Real.log_inv]
    ring
  have hαR_lim : Tendsto (fun k : ℕ ↦ α k * ((d : ℝ) / 2 * Real.log (2 * Real.pi * (k : ℝ) ^ 2)))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ ((d : ℝ) * Real.pi) * μ2 k) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (d : ℝ) * Real.pi)).mul hμ2_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩) (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
      have hα_nn : 0 ≤ α k := setIntegral_nonneg (hT_meas k) fun x _ ↦ hf_prob.nonneg x
      have hbase : 1 ≤ 2 * Real.pi * (k : ℝ) ^ 2 := by
        have hsq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith [Real.two_le_pi]
      exact mul_nonneg hα_nn (mul_nonneg (by positivity) (Real.log_nonneg hbase))
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
      have hα_nn : 0 ≤ α k := setIntegral_nonneg (hT_meas k) fun x _ ↦ hf_prob.nonneg x
      have hmarkov : (k : ℝ) ^ 2 * α k ≤ μ2 k := by
        have hmul_eq : (k : ℝ) ^ 2 * α k = ∫ x in T k, (k : ℝ) ^ 2 * f x :=
          (integral_const_mul _ _).symm
        rw [hmul_eq]
        refine setIntegral_mono_on (hf_prob.integrable.const_mul _).integrableOn
          hf_mom.integrableOn (hT_meas k) fun x hx ↦ ?_
        have hkx : (k : ℝ) < ‖x‖ := by
          simpa [T, Metric.mem_closedBall, dist_zero_right] using hx
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk_pos.le hkx.le 2) (hf_prob.nonneg x)
      have hlog_le : Real.log (2 * Real.pi * (k : ℝ) ^ 2) ≤ 2 * Real.pi * (k : ℝ) ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi * (k : ℝ) ^ 2)]
      calc
        α k * ((d : ℝ) / 2 * Real.log (2 * Real.pi * (k : ℝ) ^ 2))
          ≤ α k * ((d : ℝ) / 2 * (2 * Real.pi * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hα_nn
        _ = ((d : ℝ) * Real.pi) * ((k : ℝ) ^ 2 * α k) := by ring
        _ ≤ ((d : ℝ) * Real.pi) * μ2 k :=
            mul_le_mul_of_nonneg_left hmarkov (by positivity)
  have hμ2R_lim : Tendsto (fun k : ℕ ↦ μ2 k / (2 * (k : ℝ) ^ 2)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ2_lim
      (eventually_atTop.2 ⟨1, fun k _ ↦ div_nonneg
        (setIntegral_nonneg (hT_meas k) fun x _ ↦ mul_nonneg (sq_nonneg _) (hf_prob.nonneg x))
        (by positivity)⟩)
      (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
      nlinarith
    exact div_le_self
      (setIntegral_nonneg (hT_meas k) fun x _ ↦ mul_nonneg (sq_nonneg _) (hf_prob.nonneg x)) hk1
  have hex : ∀ m : ℕ, ∃ k : ℕ, m + 1 ≤ k ∧
      α k < (1 / 2 : ℝ) ^ (m + 4) ∧
      β k < (1 / 2 : ℝ) ^ (m + 4) ∧
      α k * Real.log (1 / α k) < (1 / 2 : ℝ) ^ (m + 4) ∧
      α k * ((d : ℝ) / 2 * Real.log (2 * Real.pi * (k : ℝ) ^ 2)) < (1 / 2 : ℝ) ^ (m + 4) ∧
      μ2 k / (2 * (k : ℝ) ^ 2) < (1 / 2 : ℝ) ^ (m + 4) := by
    intro m
    set ε : ℝ := (1 / 2 : ℝ) ^ (m + 4)
    have hε : 0 < ε := by positivity
    have hev := (((((eventually_ge_atTop (m + 1)).and (hα_lim.eventually (gt_mem_nhds hε))).and
      (hβ_lim.eventually (gt_mem_nhds hε))).and
      (hαlog_lim.eventually (gt_mem_nhds hε))).and
      (hαR_lim.eventually (gt_mem_nhds hε))).and
      (hμ2R_lim.eventually (gt_mem_nhds hε))
    obtain ⟨k, ⟨⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩, hk5⟩, hk6⟩⟩ := hev.exists
    exact ⟨k, hk1, hk2, hk3, hk4, hk5, hk6⟩
  choose k hk_ge hk_α hk_β hk_αlog hk_αR hk_μ2 using hex
  refine ⟨fun m ↦ (k m : ℝ), fun m ↦ ?_, hk_α, hk_β, hk_αlog, hk_αR, hk_μ2⟩
  dsimp only
  exact_mod_cast hk_ge m

/-- Every density $f \in \mathcal{F}_{\mathrm{Ent}}$ with finite second moment admits a sequence of
finite Gaussian mixtures $(g_m)_{m \in \mathbb{N}} \subseteq \mathcal{M}$ such that
$f(x) / g_m(x) \to 1$ for every $x \in \mathbb{R}^d$ and the positive log-ratios
$\log_+(f / g_m)$ are uniformly integrable under `densityMeasure f`. -/
theorem exists_ui_gmm_seq_of_mem_entClass {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ entClass d) (hmom : HasFiniteSecondMoment f) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ m, g m ∈ gmmClass d) ∧
      (∀ x, Filter.Tendsto (fun m ↦ f x / g m x) Filter.atTop (nhds 1)) ∧
      IsUniformlyIntegrableNonneg (densityMeasure f)
        (fun m x ↦ Real.posLog (f x / g m x)) := by
  obtain ⟨hf_prob, hf_cont, hf_pos, hf_ent⟩ := mem_entClass_iff.1 hf
  have hprob_F : IsProbabilityMeasure (densityMeasure f) :=
    hf_prob.isProbabilityMeasure_densityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Zero-dimensional edge case: EuclideanSpace ℝ (Fin 0) is a singleton of Lebesgue measure 1.
    have hg0_mem : (isotropicGaussianPDF 1 : EuclideanSpace ℝ (Fin 0) → ℝ) ∈ gmmClass 0 :=
      isotropicGaussianPDF_mem_gmmClass zero_lt_one
    have hg0_eq_one : ∀ x : EuclideanSpace ℝ (Fin 0), isotropicGaussianPDF 1 x = 1 := fun x ↦ by
      rw [isotropicGaussianPDF_eq zero_lt_one x]
      simp [Subsingleton.elim x 0]
    have hf_eq_one : ∀ x : EuclideanSpace ℝ (Fin 0), f x = 1 := by
      have hconst : f = fun _ : EuclideanSpace ℝ (Fin 0) ↦ f 0 :=
        funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      have hint1 : ∫ _x : EuclideanSpace ℝ (Fin 0), (1 : ℝ) = 1 := by
        simpa [hg0_eq_one] using integral_isotropicGaussianPDF (d := 0) zero_lt_one
      have hf0 : f 0 = 1 := by
        have h := hf_prob.integral_eq_one
        have hmul1 : (fun _ : EuclideanSpace ℝ (Fin 0) ↦ f 0) = fun _ ↦ f 0 * (1 : ℝ) := by
          ext; ring
        rw [hconst, hmul1, integral_const_mul, hint1, mul_one] at h
        exact h
      intro x
      rw [Subsingleton.elim x 0, hf0]
    refine ⟨fun _ ↦ isotropicGaussianPDF 1, fun _ ↦ hg0_mem, fun x ↦ ?_, ?_⟩
    · simp [hf_eq_one x, hg0_eq_one x]
    · have hzero : (fun (_ : ℕ) (x : EuclideanSpace ℝ (Fin 0)) ↦
          Real.posLog (f x / isotropicGaussianPDF 1 x)) = fun _ _ ↦ 0 := by
        ext m x
        simp [hf_eq_one x, hg0_eq_one x]
      rw [hzero]
      exact isUniformlyIntegrableNonneg_of_tendsto_integral_zero
        (fun _ ↦ measurable_const) (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_zero _ _ _)
        (by simp)
  · -- Positive dimension d > 0: compact-ball GMM approximation mixed with wide Gaussian tail.
    obtain ⟨R, hR_ge, hα_lt, hβ_lt, hαlog_lt, hαR_lt, hμ2R_lt⟩ :=
      exists_radius_seq_for_entClass hf hmom
    have hR_one : ∀ m, 1 ≤ R m := fun m ↦ by linarith [hR_ge m]
    have hR_pos : ∀ m, 0 < R m := fun m ↦ lt_of_lt_of_le zero_lt_one (hR_one m)
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ Metric.closedBall 0 (R m)
    let α : ℕ → ℝ := fun m ↦ ∫ x in (B m)ᶜ, f x
    have hα_pos : ∀ m, 0 < α m :=
      fun m ↦ setIntegral_compl_closedBall_pos hd hf_prob hf_cont hf_pos (R m)
    have hα_quarter : ∀ m, α m < 1 / 4 := fun m ↦
      (hα_lt m).trans_le (by
        calc
          (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 4 m)
          _ ≤ 1 / 4 := by norm_num)
    have hmin_ex : ∀ m, ∃ x₀ ∈ B m, ∀ x ∈ B m, f x₀ ≤ f x := fun m ↦
      (isCompact_closedBall 0 (R m)).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self (hR_pos m).le⟩ hf_cont.continuousOn
    choose xmin _ hxmin_le using hmin_ex
    let mseq : ℕ → ℝ := fun m ↦ f (xmin m)
    have hmseq_pos : ∀ m, 0 < mseq m := fun m ↦ hf_pos (xmin m)
    let η : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 3) * mseq m
    have hη_pos : ∀ m, 0 < η m := fun m ↦ mul_pos (by positivity) (hmseq_pos m)
    choose h hh_mem hh_close using fun m ↦
      (exists_mem_gmmClass_abs_sub_lt_on_closedBall hf_prob hf_cont (hR_pos m) (hη_pos m))
    have hh_lower : ∀ m, ∀ x ∈ B m, mseq m / 2 ≤ h m x := by
      intro m x hx
      have hclose : |h m x - f x| < η m := (hh_close m).2 x hx
      have hfx_ge : mseq m ≤ f x := hxmin_le m x hx
      have hpow_le : (1 / 2 : ℝ) ^ (m + 3) ≤ 1 / 2 := by
        have h1 : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        simpa using h1
      have hη_le : η m ≤ mseq m / 2 := by
        dsimp [η]
        nlinarith [hmseq_pos m]
      linarith [(abs_lt.1 hclose).1]
    let ϕ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ isotropicGaussianPDF (R m)
    let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun m x ↦ (1 - α m) * h m x + α m * ϕ m x
    have hg_mem : ∀ m, g m ∈ gmmClass d := fun m ↦
      convex_comb_mem_gmmClass (hh_mem m) (isotropicGaussianPDF_mem_gmmClass (hR_pos m))
        (by linarith [hα_quarter m]) (hα_pos m).le (by ring)
    -- Pointwise convergence f x / g m x → 1 for every x ∈ ℝ^d.
    have hpt : ∀ x, Tendsto (fun m ↦ f x / g m x) atTop (nhds 1) := by
      intro x
      have hg_to_f : Tendsto (fun m ↦ g m x) atTop (nhds (f x)) := by
        have hsub_zero : Tendsto (fun m ↦ |g m x - f x|) atTop (nhds 0) := by
          have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          have hupper : Tendsto
              (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ((1 / 8) * f x + (1 / 16) * f x + 1 / 16))
              atTop (nhds 0) := by
            simpa using hpow0.mul_const ((1 / 8) * f x + (1 / 16) * f x + 1 / 16)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (eventually_atTop.2 ⟨⌈‖x‖⌉₊, fun m hm ↦ ?_⟩)
          have hxB : x ∈ B m := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hceil : ‖x‖ ≤ (m : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.2 hm)
            linarith [hR_ge m]
          have h1 : |h m x - f x| ≤ (1 / 2 : ℝ) ^ (m + 3) * f x :=
            ((hh_close m).2 x hxB).le.trans
              (mul_le_mul_of_nonneg_left (hxmin_le m x hxB) (by positivity))
          have hϕ_le : ϕ m x ≤ 1 := isotropicGaussianPDF_le_one (hR_one m) x
          have hϕ_nn : 0 ≤ ϕ m x := (pos_of_mem_gmmClass
            (isotropicGaussianPDF_mem_gmmClass (hR_pos m)) x).le
          have hsplit : g m x - f x =
              (1 - α m) * (h m x - f x) + (-α m * f x + α m * ϕ m x) := by
            dsimp [g]; ring
          have habs1 : |g m x - f x| ≤
              (1 - α m) * |h m x - f x| + α m * f x + α m * ϕ m x := by
            rw [hsplit]
            have ht1 := abs_add_le ((1 - α m) * (h m x - f x)) (-α m * f x + α m * ϕ m x)
            have ht2 := abs_add_le (-α m * f x) (α m * ϕ m x)
            rw [abs_mul, abs_of_nonneg (by linarith [hα_quarter m] : 0 ≤ 1 - α m)] at ht1
            rw [abs_mul, abs_neg, abs_of_pos (hα_pos m), abs_of_pos (hf_pos x),
              abs_mul, abs_of_pos (hα_pos m), abs_of_nonneg hϕ_nn] at ht2
            linarith
          have h1' : (1 - α m) * |h m x - f x| ≤ (1 / 2 : ℝ) ^ (m + 3) * f x := by
            calc
              (1 - α m) * |h m x - f x| ≤ 1 * |h m x - f x| :=
                mul_le_mul_of_nonneg_right (by linarith [hα_pos m]) (abs_nonneg _)
              _ = |h m x - f x| := one_mul _
              _ ≤ (1 / 2 : ℝ) ^ (m + 3) * f x := h1
          have h2' : α m * f x ≤ (1 / 2 : ℝ) ^ (m + 4) * f x :=
            mul_le_mul_of_nonneg_right (hα_lt m).le (hf_pos x).le
          have h3' : α m * ϕ m x ≤ (1 / 2 : ℝ) ^ (m + 4) := by
            calc
              α m * ϕ m x ≤ α m * 1 := mul_le_mul_of_nonneg_left hϕ_le (hα_pos m).le
              _ ≤ (1 / 2 : ℝ) ^ (m + 4) := by linarith [hα_lt m]
          calc
            |g m x - f x|
              ≤ (1 / 2 : ℝ) ^ (m + 3) * f x + (1 / 2 : ℝ) ^ (m + 4) * f x +
                  (1 / 2 : ℝ) ^ (m + 4) := by linarith
            _ = (1 / 2 : ℝ) ^ m * ((1 / 8) * f x + (1 / 16) * f x + 1 / 16) := by ring
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [Real.norm_eq_abs] using hsub_zero
      rw [← div_self (hf_pos x).ne']
      exact tendsto_const_nhds.div hg_to_f (hf_pos x).ne'
    -- Uniform integrability of L m x = posLog (f x / g m x) via L^1(F) convergence to 0.
    let L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦ Real.posLog (f x / g m x)
    have hL_meas : ∀ m, Measurable (L m) := fun m ↦
      Real.continuous_posLog.measurable.comp
        (hf_cont.measurable.div (measurable_of_mem_gmmClass (hg_mem m)))
    have hL_nn : ∀ m x, 0 ≤ L m x := fun _ _ ↦ Real.posLog_nonneg
    -- Global envelope bounding L m on ℝ^d and giving tail bound on (B m)ᶜ.
    let Ctail : ℕ → ℝ := fun m ↦
      Real.log (1 / α m) + (d : ℝ) / 2 * Real.log (2 * Real.pi * (R m) ^ 2)
    let U : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
      Real.posLog (f x) + Ctail m + ‖x‖ ^ 2 / (2 * (R m) ^ 2)
    have hL_le_U : ∀ m x, L m x ≤ U m x := by
      intro m x
      have hϕ_pos : 0 < ϕ m x :=
        pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass (hR_pos m)) x
      have hϕ_le : ϕ m x ≤ 1 := isotropicGaussianPDF_le_one (hR_one m) x
      have hαϕ_pos : 0 < α m * ϕ m x := mul_pos (hα_pos m) hϕ_pos
      have hαϕ_le_one : α m * ϕ m x ≤ 1 := by nlinarith [hα_quarter m, hϕ_pos, hϕ_le]
      have hg_ge : α m * ϕ m x ≤ g m x := by
        have hh_pos : 0 < h m x := pos_of_mem_gmmClass (hh_mem m) x
        have h1 : 0 ≤ (1 - α m) * h m x :=
          mul_nonneg (by linarith [hα_quarter m]) hh_pos.le
        dsimp [g]
        linarith
      have hdiv_le : f x / g m x ≤ f x * (1 / (α m * ϕ m x)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (hf_pos x).le hαϕ_pos hg_ge
      have hlog_inv_nn : 0 ≤ Real.log (1 / (α m * ϕ m x)) :=
        Real.log_nonneg ((one_le_div hαϕ_pos).2 hαϕ_le_one)
      have hlog_le : Real.log (f x / g m x) ≤
          Real.posLog (f x) + Real.log (1 / (α m * ϕ m x)) := by
        have h1 := Real.log_le_log (div_pos (hf_pos x) (pos_of_mem_gmmClass (hg_mem m) x)) hdiv_le
        rw [Real.log_mul (hf_pos x).ne' (one_div_pos.2 hαϕ_pos).ne'] at h1
        refine h1.trans (add_le_add ?_ le_rfl)
        rw [Real.posLog_apply]
        exact le_max_right 0 (Real.log (f x))
      have hposLog_le : L m x ≤ Real.posLog (f x) + Real.log (1 / (α m * ϕ m x)) := by
        dsimp [L]
        rw [Real.posLog_apply]
        exact max_le (add_nonneg Real.posLog_nonneg hlog_inv_nn) hlog_le
      have hlog_ϕ : -Real.log (ϕ m x) =
          (d : ℝ) / 2 * Real.log (2 * Real.pi * (R m) ^ 2) + ‖x‖ ^ 2 / (2 * (R m) ^ 2) := by
        have h2pi_pos : 0 < 2 * Real.pi * (R m) ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_pos (hR_pos m))
        have hrpow_pos : 0 < (2 * Real.pi * (R m) ^ 2) ^ (-(d : ℝ) / 2) :=
          Real.rpow_pos_of_pos h2pi_pos _
        dsimp [ϕ]
        rw [isotropicGaussianPDF_eq (hR_pos m) x,
          Real.log_mul hrpow_pos.ne' (Real.exp_pos _).ne',
          Real.log_rpow h2pi_pos, Real.log_exp]
        ring
      have hlog_split : Real.log (1 / (α m * ϕ m x)) =
          Real.log (1 / α m) - Real.log (ϕ m x) := by
        rw [one_div, mul_inv, Real.log_mul (inv_ne_zero (hα_pos m).ne') (inv_ne_zero hϕ_pos.ne'),
          Real.log_inv (ϕ m x), ← one_div]
        ring
      dsimp [U, Ctail]
      linarith
    have hU_int : ∀ m, Integrable (U m) (densityMeasure f) := by
      intro m
      have h1 : Integrable (fun x ↦ Real.posLog (f x)) (densityMeasure f) := by
        rw [integrable_densityMeasure_iff hf_prob.measurable hf_prob.nonneg]
        exact hf_ent.congr (ae_of_all _ fun x ↦ mul_comm (f x) (Real.posLog (f x)))
      have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ Ctail m) (densityMeasure f) :=
        integrable_const (Ctail m)
      have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / (2 * (R m) ^ 2))
          (densityMeasure f) :=
        ((hasFiniteSecondMoment_iff_integrable_densityMeasure
          hf_prob.measurable hf_prob.nonneg).1 hmom).div_const (2 * (R m) ^ 2)
      exact (h1.add h2).add h3
    have hL_int : ∀ m, Integrable (L m) (densityMeasure f) := fun m ↦
      (hU_int m).mono' (hL_meas m).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hL_nn m x)]; exact hL_le_U m x)
    -- Compact-ball bound on B m.
    have hL_le_ball : ∀ m, ∀ x ∈ B m, L m x ≤ (1 / 2 : ℝ) ^ (m + 2) + 2 * α m := by
      intro m x hx
      have hh_ge : mseq m / 2 ≤ h m x := hh_lower m x hx
      have hf_ge : mseq m / 2 ≤ f x := by linarith [hxmin_le m x hx, hmseq_pos m]
      have h1α_pos : 0 < 1 - α m := by linarith [hα_quarter m]
      have h1α_le : 1 - α m ≤ 1 := by linarith [hα_pos m]
      have hg_ge : (1 - α m) * h m x ≤ g m x := by
        have hϕ_nn : 0 ≤ ϕ m x :=
          (pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass (hR_pos m)) x).le
        dsimp [g]
        linarith [mul_nonneg (hα_pos m).le hϕ_nn]
      have hdenom_pos : 0 < (1 - α m) * h m x := mul_pos h1α_pos (pos_of_mem_gmmClass (hh_mem m) x)
      have hdiv_le : f x / g m x ≤ (f x / h m x) * (1 / (1 - α m)) := by
        calc
          f x / g m x ≤ f x / ((1 - α m) * h m x) :=
            div_le_div_of_nonneg_left (hf_pos x).le hdenom_pos hg_ge
          _ = (f x / h m x) * (1 / (1 - α m)) := by
            rw [mul_comm (1 - α m), div_mul_eq_div_div, div_eq_mul_one_div]
      have hlog_le : Real.log (f x / g m x) ≤
          |Real.log (f x / h m x)| + Real.log (1 / (1 - α m)) := by
        have h1 := Real.log_le_log (div_pos (hf_pos x) (pos_of_mem_gmmClass (hg_mem m) x)) hdiv_le
        rw [Real.log_mul (div_pos (hf_pos x) (pos_of_mem_gmmClass (hh_mem m) x)).ne'
          (one_div_pos.2 h1α_pos).ne'] at h1
        exact h1.trans (add_le_add (le_abs_self _) le_rfl)
      have hlog_1α_nn : 0 ≤ Real.log (1 / (1 - α m)) :=
        Real.log_nonneg ((one_le_div h1α_pos).2 h1α_le)
      have hposLog_le : L m x ≤ |Real.log (f x / h m x)| + Real.log (1 / (1 - α m)) := by
        dsimp [L]
        rw [Real.posLog_apply]
        exact max_le (add_nonneg (abs_nonneg _) hlog_1α_nn) hlog_le
      have hlog_fh : |Real.log (f x / h m x)| ≤ (1 / 2 : ℝ) ^ (m + 2) := by
        have hm2_pos : 0 < mseq m / 2 := half_pos (hmseq_pos m)
        calc
          |Real.log (f x / h m x)|
            ≤ |f x - h m x| / (mseq m / 2) := abs_log_div_le_of_ge hm2_pos hf_ge hh_ge
          _ ≤ η m / (mseq m / 2) := by
              rw [abs_sub_comm]
              exact div_le_div_of_nonneg_right ((hh_close m).2 x hx).le hm2_pos.le
          _ = (1 / 2 : ℝ) ^ (m + 2) := by
              dsimp [η]
              have hm_ne : mseq m ≠ 0 := (hmseq_pos m).ne'
              field_simp
              ring
      have hlog_1α : Real.log (1 / (1 - α m)) ≤ 2 * α m :=
        log_one_div_one_sub_le_two_mul (hα_pos m).le (by linarith [hα_quarter m])
      linarith
    have hint_ball : ∀ m, ∫ x in B m, L m x ∂densityMeasure f ≤
        (1 / 2 : ℝ) ^ (m + 2) + 2 * α m := by
      intro m
      have hBm : MeasurableSet (B m) := Metric.isClosed_closedBall.measurableSet
      let c : ℝ := (1 / 2 : ℝ) ^ (m + 2) + 2 * α m
      have hc_nn : 0 ≤ c := add_nonneg (by positivity) (mul_nonneg zero_le_two (hα_pos m).le)
      have hm_le : (densityMeasure f).real (B m) ≤ 1 := by
        calc
          (densityMeasure f).real (B m)
            ≤ (densityMeasure f).real Set.univ := measureReal_mono (subset_univ _)
          _ = 1 := probReal_univ
      calc
        ∫ x in B m, L m x ∂densityMeasure f
          ≤ ∫ _x in B m, c ∂densityMeasure f :=
            setIntegral_mono_on (hL_int m).integrableOn (integrable_const c).integrableOn hBm
              (hL_le_ball m)
        _ = (densityMeasure f).real (B m) * c := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right hm_le hc_nn
        _ = c := one_mul c
    have hint_tail : ∀ m, ∫ x in (B m)ᶜ, L m x ∂densityMeasure f ≤
        (1 / 2 : ℝ) ^ (m + 2) := by
      intro m
      have hBc : MeasurableSet (B m)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
      have hmono : ∫ x in (B m)ᶜ, L m x ∂densityMeasure f ≤
          ∫ x in (B m)ᶜ, U m x ∂densityMeasure f :=
        setIntegral_mono_on (hL_int m).integrableOn (hU_int m).integrableOn hBc
          fun x _ ↦ hL_le_U m x
      have hU_eq : ∫ x in (B m)ᶜ, U m x ∂densityMeasure f =
          (∫ x in (B m)ᶜ, f x * Real.posLog (f x)) +
          α m * Real.log (1 / α m) +
          α m * ((d : ℝ) / 2 * Real.log (2 * Real.pi * (R m) ^ 2)) +
          (∫ x in (B m)ᶜ, ‖x‖ ^ 2 * f x) / (2 * (R m) ^ 2) := by
        rw [setIntegral_densityMeasure hf_prob.measurable hf_prob.nonneg (U m) hBc]
        have hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume :=
          (hasFiniteSecondMoment_def f).1 hmom
        let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x * Real.posLog (f x)
        let g2 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x * Ctail m
        let g3 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (‖x‖ ^ 2 * f x) / (2 * (R m) ^ 2)
        have hi1 : IntegrableOn g1 (B m)ᶜ volume := hf_ent.integrableOn
        have hi2 : IntegrableOn g2 (B m)ᶜ volume :=
          (hf_prob.integrable.mul_const (Ctail m)).integrableOn
        have hi3 : IntegrableOn g3 (B m)ᶜ volume :=
          (hf_mom.div_const (2 * (R m) ^ 2)).integrableOn
        have hcongr : ∀ x ∈ (B m)ᶜ, f x • U m x = (g1 x + g2 x) + g3 x := fun x _ ↦ by
          dsimp [U, g1, g2, g3]
          ring
        rw [setIntegral_congr_fun hBc hcongr,
          integral_add (f := fun x ↦ g1 x + g2 x) (g := g3) (hi1.add hi2) hi3,
          integral_add (f := g1) (g := g2) hi1 hi2]
        dsimp [g1, g2, g3, α, Ctail]
        rw [integral_mul_const, integral_div]
        ring
      have hsum_lt :
          (∫ x in (B m)ᶜ, f x * Real.posLog (f x)) +
          α m * Real.log (1 / α m) +
          α m * ((d : ℝ) / 2 * Real.log (2 * Real.pi * (R m) ^ 2)) +
          (∫ x in (B m)ᶜ, ‖x‖ ^ 2 * f x) / (2 * (R m) ^ 2) ≤
            (1 / 2 : ℝ) ^ (m + 2) := by
        have h1 := hβ_lt m
        have h2 := hαlog_lt m
        have h3 := hαR_lt m
        have h4 := hμ2R_lt m
        have hfour : 4 * (1 / 2 : ℝ) ^ (m + 4) = (1 / 2 : ℝ) ^ (m + 2) := by ring
        linarith
      linarith
    have hint_zero : Tendsto (fun m ↦ ∫ x, L m x ∂densityMeasure f) atTop (nhds 0) := by
      have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (5 / 8)) atTop (nhds 0) := by
        have hp : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa using hp.mul_const (5 / 8)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
        (fun m ↦ integral_nonneg (hL_nn m)) (fun m ↦ ?_)
      have hBm : MeasurableSet (B m) := Metric.isClosed_closedBall.measurableSet
      rw [← integral_add_compl hBm (hL_int m)]
      have h1 := hint_ball m
      have h2 := hint_tail m
      have h3 : α m < (1 / 2 : ℝ) ^ (m + 4) := hα_lt m
      have hcomb : (1 / 2 : ℝ) ^ (m + 2) + 2 * (1 / 2 : ℝ) ^ (m + 4) + (1 / 2 : ℝ) ^ (m + 2) =
          (1 / 2 : ℝ) ^ m * (5 / 8) := by ring
      linarith
    exact ⟨g, hg_mem, hpt,
      isUniformlyIntegrableNonneg_of_tendsto_integral_zero hL_meas hL_nn hL_int hint_zero⟩

/-- Equivalence on the finite log-moment class $\mathcal{F}_{\mathrm{Ent}}$: for every
$f \in \mathcal{F}_{\mathrm{Ent}}$, $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ if and
only if $f$ has finite second moment. -/
theorem iInf_densityKL_eq_zero_iff_of_mem_entClass {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ entClass d) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f := by
  refine iInf_densityKL_eq_zero_iff_of_class (fun _ hf' ↦ (mem_entClass_iff.1 hf').1)
    (fun _ hf' hmom ↦ ?_) hf
  obtain ⟨g, hg_mem, hpt, hUI⟩ := exists_ui_gmm_seq_of_mem_entClass hf' hmom
  exact ⟨g, hg_mem, ae_of_all _ hpt, hUI⟩

/-! ### Orlicz-dominated density classes -/

/-- A function $\Phi : [0, \infty) \to [0, \infty)$ dominates the positive entropy if $\Phi$ is
measurable and there exist constants $A, B \ge 0$ such that
$t \log_+ t \le A \Phi(t) + B t$ for all $t \ge 0$. -/
def DominatesPosEntropy (Φ : ℝ≥0 → ℝ≥0) : Prop :=
  Measurable Φ ∧ ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
    ∀ t : ℝ≥0, (t : ℝ) * Real.posLog (t : ℝ) ≤ A * (Φ t : ℝ) + B * (t : ℝ)

/-- Unfolding equivalence for `DominatesPosEntropy`. -/
theorem dominatesPosEntropy_def (Φ : ℝ≥0 → ℝ≥0) :
    DominatesPosEntropy Φ ↔
      Measurable Φ ∧ ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
        ∀ t : ℝ≥0, (t : ℝ) * Real.posLog (t : ℝ) ≤ A * (Φ t : ℝ) + B * (t : ℝ) := by
  rfl

/-- The Orlicz-type target density class $\mathcal{F}_\Phi$ of continuous strictly positive
probability densities $f$ on $\mathbb{R}^d$ satisfying
$\int_{\mathbb{R}^d} \Phi(f(x))\,\mathrm{d}x < \infty$. -/
def orliczClass (d : ℕ) (Φ : ℝ≥0 → ℝ≥0) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
    Integrable (fun x ↦ (Φ (Real.toNNReal (f x)) : ℝ)) volume}

/-- Unfolding identity for `orliczClass`. -/
theorem orliczClass_def (d : ℕ) (Φ : ℝ≥0 → ℝ≥0) :
    orliczClass d Φ = {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
      Integrable (fun x ↦ (Φ (Real.toNNReal (f x)) : ℝ)) volume} := by
  rfl

/-- Membership characterization for `orliczClass`. -/
@[simp, grind =]
theorem mem_orliczClass_iff {d : ℕ} {Φ : ℝ≥0 → ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ orliczClass d Φ ↔
      IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
        Integrable (fun x ↦ (Φ (Real.toNNReal (f x)) : ℝ)) volume := by
  rfl

/-- For measurable $\Phi$, membership in `orliczClass d Φ` is equivalent to finiteness of the
lower Lebesgue integral $\int^- \Phi(f(x))\,\mathrm{d}x < \infty$ together with `IsProbDensity f`,
continuity, and strict positivity. -/
theorem mem_orliczClass_iff_lintegral_lt_top {d : ℕ} {Φ : ℝ≥0 → ℝ≥0}
    (hΦ : Measurable Φ) {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ orliczClass d Φ ↔
      IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
        ∫⁻ x, ((Φ (Real.toNNReal (f x)) : ℝ≥0) : ℝ≥0∞) < ⊤ := by
  rw [mem_orliczClass_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hcont ↦ and_congr_right fun _ ↦ ?_
  have hcont_nn : Continuous (fun x ↦ Real.toNNReal (f x)) :=
    (hcont.max continuous_const).subtype_mk fun x ↦ le_max_right (f x) 0
  have hmeas : Measurable (fun x ↦ (Φ (Real.toNNReal (f x)) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hΦ.comp hcont_nn.measurable)
  rw [Integrable, and_iff_right hmeas.aestronglyMeasurable, HasFiniteIntegral]
  have heq : (∫⁻ x, ‖(Φ (Real.toNNReal (f x)) : ℝ)‖ₑ) =
      ∫⁻ x, ((Φ (Real.toNNReal (f x)) : ℝ≥0) : ℝ≥0∞) :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_of_nonneg (Φ (Real.toNNReal (f x))).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [heq]

/-- Whenever $\Phi$ dominates the positive entropy, every density in `orliczClass d Φ` belongs to
the finite log-moment class `entClass d`. -/
theorem orliczClass_subset_entClass {d : ℕ} {Φ : ℝ≥0 → ℝ≥0}
    (hΦ : DominatesPosEntropy Φ) :
    orliczClass d Φ ⊆ entClass d := by
  obtain ⟨_, A, _, B, _, hdom⟩ := dominatesPosEntropy_def Φ |>.1 hΦ
  intro f hf
  obtain ⟨hf_prob, hf_cont, hf_pos, hf_int⟩ := mem_orliczClass_iff.1 hf
  refine mem_entClass_iff.2 ⟨hf_prob, hf_cont, hf_pos, ?_⟩
  have hmeas : Measurable (fun x ↦ f x * Real.posLog (f x)) :=
    hf_cont.measurable.mul (Real.continuous_posLog.measurable.comp hf_cont.measurable)
  refine ((hf_int.const_mul A).add (hf_prob.integrable.const_mul B)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ f x * Real.posLog (f x) := mul_nonneg (hf_pos x).le Real.posLog_nonneg
  rw [Real.norm_of_nonneg hnn]
  have htx : (Real.toNNReal (f x) : ℝ) = f x := Real.coe_toNNReal (f x) (hf_pos x).le
  have h := hdom (Real.toNNReal (f x))
  rwa [htx] at h

/-- Kullback–Leibler approximation characterization on any Orlicz-dominated class $\mathcal{F}_\Phi$
whose Young-type function $\Phi$ dominates the positive entropy. -/
theorem iInf_densityKL_eq_zero_iff_of_mem_orliczClass {d : ℕ} {Φ : ℝ≥0 → ℝ≥0}
    (hΦ : DominatesPosEntropy Φ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ orliczClass d Φ) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f :=
  iInf_densityKL_eq_zero_iff_of_mem_entClass (orliczClass_subset_entClass hΦ hf)

/-! ### Bounded strictly positive density class -/

/-- The class $\mathcal{F}_\infty$ of bounded, continuous, strictly positive probability densities
on $\mathbb{R}^d$ satisfying $\lVert f \rVert_\infty < \infty$. -/
def boundedClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
    MeasureTheory.eLpNorm f ⊤ volume < ⊤}

/-- Unfolding identity for `boundedClass`. -/
theorem boundedClass_def (d : ℕ) :
    boundedClass d = {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
      MeasureTheory.eLpNorm f ⊤ volume < ⊤} := by
  rfl

/-- Membership characterization for `boundedClass`. -/
@[simp, grind =]
theorem mem_boundedClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ boundedClass d ↔
      IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
        MeasureTheory.eLpNorm f ⊤ volume < ⊤ := by
  rfl

/-- The standard multivariate Gaussian density $\varphi(\cdot; 0, I_d)$ belongs to
`boundedClass d`. -/
theorem stdGaussianPDF_mem_boundedClass (d : ℕ) :
    TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) ∈ boundedClass d := by
  have hg := stdGaussianPDF_mem_gmmClass d
  have hcont := continuous_of_mem_gmmClass hg
  have hpos := pos_of_mem_gmmClass hg
  have hmemLp : MemLp (TauCeti.Probability.multivariateGaussianPDFReal 0 1) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    memLp_top_of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hpos x).le]
      exact stdGaussianPDF_le_one d x)
  exact mem_boundedClass_iff.2
    ⟨isProbDensity_of_mem_gmmClass hg, hcont, hpos, hmemLp.eLpNorm_lt_top⟩

/-- Every bounded continuous strictly positive density belongs to the finite log-moment class
`entClass d`. -/
theorem boundedClass_subset_entClass (d : ℕ) : boundedClass d ⊆ entClass d := by
  intro f hf
  obtain ⟨hf_prob, hf_cont, hf_pos, hlinf⟩ := mem_boundedClass_iff.1 hf
  refine mem_entClass_iff.2 ⟨hf_prob, hf_cont, hf_pos, ?_⟩
  set M : ℝ := (eLpNorm f ⊤ volume).toReal
  have hmeas : Measurable (fun x ↦ f x * Real.posLog (f x)) :=
    hf_cont.measurable.mul (Real.continuous_posLog.measurable.comp hf_cont.measurable)
  have hae_le : ∀ᵐ x ∂volume, f x ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hf_cont.aestronglyMeasurable] at hx
    have hofReal : ENNReal.ofReal (f x) ≤ eLpNorm f ⊤ volume := by
      rwa [Real.eNorm_of_nonneg (hf_pos x).le] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hlinf.ne).1 hofReal
  refine (hf_prob.integrable.mul_const (Real.posLog M)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hae_le] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (hf_pos x).le Real.posLog_nonneg)]
  exact mul_le_mul_of_nonneg_left (posLog_mono_of_nonneg (hf_pos x).le hx) (hf_pos x).le

/-- Kullback–Leibler approximation characterization on the bounded density class
$\mathcal{F}_\infty$: for every $f \in \mathcal{F}_\infty$,
$\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ if and only if $f$ has finite second moment.
-/
theorem iInf_densityKL_eq_zero_iff_of_mem_boundedClass {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ boundedClass d) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f :=
  iInf_densityKL_eq_zero_iff_of_mem_entClass (boundedClass_subset_entClass d hf)

/-! ### $\mathcal{L}^p$ ($p > 1$) strictly positive density classes -/

/-- Power upper bound on the positive entropy function: for $p > 1$ and $t \ge 0$,
$t \log_+ t \le t^p / (p - 1)$. -/
theorem mul_posLog_le_rpow_div_sub_one {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    t * Real.posLog t ≤ t ^ p / (p - 1) := by
  have hp_sub : 0 < p - 1 := sub_pos.2 hp
  rcases le_or_gt t 1 with ht1 | ht1
  · have hzero : Real.posLog t = 0 :=
      (Real.posLog_eq_zero_iff t).2 (by rwa [abs_of_nonneg ht])
    rw [hzero, mul_zero]
    exact div_nonneg (Real.rpow_nonneg ht p) hp_sub.le
  · have ht_pos : 0 < t := zero_lt_one.trans ht1
    rw [Real.posLog_eq_log (ht1.le.trans (le_abs_self t))]
    have hlog_le : Real.log t ≤ t ^ (p - 1) / (p - 1) := by
      rw [le_div_iff₀ hp_sub, mul_comm, ← Real.log_rpow ht_pos (p - 1)]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos (p - 1))]
    calc
      t * Real.log t ≤ t * (t ^ (p - 1) / (p - 1)) :=
        mul_le_mul_of_nonneg_left hlog_le ht_pos.le
      _ = (t ^ (1 : ℝ) * t ^ (p - 1)) / (p - 1) := by rw [Real.rpow_one, mul_div_assoc]
      _ = t ^ p / (p - 1) := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel]

/-- The class $\mathcal{F}_p$ of continuous strictly positive probability densities on
$\mathbb{R}^d$ belonging to $\mathcal{L}^p(\mathbb{R}^d)$. -/
def lpClass (d : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
    MeasureTheory.MemLp f (ENNReal.ofReal p) volume}

/-- Unfolding identity for `lpClass`. -/
theorem lpClass_def (d : ℕ) (p : ℝ) :
    lpClass d p = {f | IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
      MeasureTheory.MemLp f (ENNReal.ofReal p) volume} := by
  rfl

/-- Membership characterization for `lpClass`. -/
@[simp, grind =]
theorem mem_lpClass_iff {d : ℕ} {p : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ lpClass d p ↔
      IsProbDensity f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
        MeasureTheory.MemLp f (ENNReal.ofReal p) volume := by
  rfl

/-- For every $p > 1$, the power function $t \mapsto t^p$ on $[0, \infty)$ dominates the positive
entropy. -/
theorem dominatesPosEntropy_rpow {p : ℝ} (hp : 1 < p) :
    DominatesPosEntropy (fun t : ℝ≥0 ↦ t ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.2 hp
  refine dominatesPosEntropy_def _ |>.2
    ⟨(NNReal.continuous_rpow_const hp_pos.le).measurable,
     1 / (p - 1), by positivity, 0, le_rfl, fun t ↦ ?_⟩
  rw [NNReal.coe_rpow, zero_mul, add_zero, one_div_mul_eq_div]
  exact mul_posLog_le_rpow_div_sub_one hp t.coe_nonneg

/-- For every $p > 1$, the standard multivariate Gaussian density $\varphi(\cdot; 0, I_d)$ belongs
to `lpClass d p`. -/
theorem stdGaussianPDF_mem_lpClass (d : ℕ) {p : ℝ} (hp : 1 < p) :
    TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) ∈ lpClass d p := by
  have hg := stdGaussianPDF_mem_gmmClass d
  have hf_prob := isProbDensity_of_mem_gmmClass hg
  have hf_cont := continuous_of_mem_gmmClass hg
  have hf_pos := pos_of_mem_gmmClass hg
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine mem_lpClass_iff.2 ⟨hf_prob, hf_cont, hf_pos, ?_⟩
  have hint_rpow : Integrable
      (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin d)) 1 x‖ ^ p) volume := by
    have hmeas : Measurable (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin d)) 1 x‖ ^ p) :=
      (hf_cont.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable
    refine hf_prob.integrable.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hx_pos := hf_pos x
    have hx_le := stdGaussianPDF_le_one d x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), Real.norm_of_nonneg hx_pos.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le hp.le
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
      hf_cont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  have heq : (∫⁻ x, ‖TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin d)) 1 x‖ₑ ^ p) =
      ∫⁻ x, ‖‖TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin d)) 1 x‖ ^ p‖ₑ :=
    lintegral_congr fun x ↦ by
      have hx_nn : 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal
          (0 : EuclideanSpace ℝ (Fin d)) 1 x := (hf_pos x).le
      rw [Real.eNorm_of_nonneg hx_nn,
        Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
        Real.norm_of_nonneg hx_nn,
        ENNReal.ofReal_rpow_of_nonneg hx_nn hp_pos.le]
  rw [heq]
  exact hint_rpow.2

/-- For every $p > 1$, `lpClass d p` is contained in the finite log-moment class `entClass d`. -/
theorem lpClass_subset_entClass (d : ℕ) {p : ℝ} (hp : 1 < p) :
    lpClass d p ⊆ entClass d := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  intro f hf
  obtain ⟨hf_prob, hf_cont, hf_pos, hmem⟩ := mem_lpClass_iff.1 hf
  refine orliczClass_subset_entClass (dominatesPosEntropy_rpow hp) (mem_orliczClass_iff.2
    ⟨hf_prob, hf_cont, hf_pos, ?_⟩)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hint := hmem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hint
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [NNReal.coe_rpow, Real.coe_toNNReal (f x) (hf_pos x).le, Real.norm_of_nonneg (hf_pos x).le]

/-- Kullback–Leibler approximation characterization on $\mathcal{F}_p$ ($p > 1$): for every
$f \in \mathcal{F}_p$, $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ if and only if $f$ has
finite second moment. -/
theorem iInf_densityKL_eq_zero_iff_of_mem_lpClass {d : ℕ} {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ lpClass d p) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f :=
  iInf_densityKL_eq_zero_iff_of_mem_entClass (lpClass_subset_entClass d hp hf)

end Papers.arxiv_2604_10899
