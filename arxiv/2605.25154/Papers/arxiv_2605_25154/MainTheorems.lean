module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, "Eigenvalues and
   eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric
   kernel", arXiv:2605.25154, https://arxiv.org/abs/2605.25154. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25154.Defs
public import Papers.arxiv_2605_25154.Galerkin
public import Papers.arxiv_2605_25154.ScalingAndExamples
public import Papers.arxiv_2605_25154.SpectrumBounds

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spectral Gap Theorem and Non-Local Spectral Theorem

Formalizes the two main theorems of `arXiv:2605.25154` (`main.tex`),
together with the direct spectral-gap implications of Assumptions 1.3 and 1.4, the accumulation
of infinite discrete eigenvalues at the upper edge of the essential spectrum, and a counterexample
documenting the missing minus sign in equation `(1.7)` (`main.tex:177`).

## Main declarations

- `spectral_gap_of_domainProperties2`: strict principal spectral gap `supContinuousSpectrum J Ω <
  principalRayleighSup J Ω` under Assumption 1.3 (`DomainProperties2 J Ω`).
- `spectral_gap_ortho_of_domainProperties3`: strict higher-order spectral gaps
  `supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev` (`1 ≤ j ≤ k`) under Assumption 1.4
  (`DomainProperties3 J Ω k`).
- `tendsto_eigenvalues_supContinuousSpectrum_of_infinite`: accumulation `β k → sup σ_c` as
  `k → ∞` for an infinite orthonormal sequence of discrete eigenpairs (`main.tex:253`).
- `spectral_gap_theorem`: Theorem 1.3 (`\label{thm:spectral_gap_theorem}`, `main.tex:201-225`).
- `nonlocal_spectral_theorem`: Theorem 1.4 (`\label{thm:spectral_theorem}`, `main.tex:229-254`).
- `not_max_localPotential_le_principalRayleighSup`, `erratum_line177_counterexample_exp1D`:
  counterexample to `max_{x ∈ closure Ω} b(x) ≤ β₁ < 0` (`main.tex:177`).

## Source correspondence (`main.tex`, `arXiv:2605.25154`)

- Theorem 1.3 (`\label{thm:spectral_gap_theorem}`, lines 201–225): `spectral_gap_theorem`.
- Theorem 1.4 (`\label{thm:spectral_theorem}`, lines 229–254): `nonlocal_spectral_theorem`,
  `tendsto_eigenvalues_supContinuousSpectrum_of_infinite`.
- Theorem 1.1 (`\label{thm:beta1_bounds}`, lines 173–182):
  `not_max_localPotential_le_principalRayleighSup`, `erratum_line177_counterexample_exp1D`.

## Formalization notes

- In `main.tex:177` (Theorem 1.1, `\label{thm:beta1_bounds}`), the lower bound is printed as
  `\max_{x\in\overline{\Omega}} b(x) \leq \beta_1 < 0` without the minus sign; since `b(x) > 0`
  on `\overline{\Omega}`, the intended bound is `\sup \sigma_c \leq \beta_1 < 0` (Theorem 2.2,
  `main.tex:291`).
- In `main.tex:155` (Assumption 1.3, `\label{asm:DomainProperties_2}`), `I_{max}` is written without
  centering at the domain barycenter (unlike Lemma 2.1 at `main.tex:489`); `maxMomentOfInertia` is
  defined around the barycenter of `\Omega_0` so Assumption 1.3 is translation-invariant.
- In `main.tex:205` and `main.tex:233`, the eigenvalue chains are printed with strict inequalities
  `\beta_k < \dots < \beta_1`, whereas the proofs (`main.tex:224, 251`) establish non-strict
  monotonicity `\beta_k \leq \dots \leq \beta_1 < \beta_0 = 0` (allowing eigenvalues of multiplicity
  greater than one).
- Standing domain and dimension conventions (`IsConnected Ω`, `1 ≤ n`) and additional statement
  clarifications are documented in `Papers/arxiv_2605_25154/README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2605_25154

/-! ### Scaling and direct spectral-gap implications of Assumptions 1.3 and 1.4 -/

section DomainGapCriteria

private abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def coordCLM (n : ℕ) (i : Fin n) : ESpace n →L[ℝ] ℝ :=
  { toLinearMap := { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _) }

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le,
    show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one]

private lemma isBoundedOpenDomain_smul {n : ℕ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) {lam : ℝ} (hlam : 0 < lam) : IsBoundedOpenDomain (lam • Ω) := by
  refine ⟨(Homeomorph.smulOfNeZero lam hlam.ne').isOpenMap Ω hΩ.isOpen, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ESpace n)) (r := lam * R)).subset
      fun _ ⟨y, hy, h⟩ ↦ ?_
    rw [← h, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hy)) hlam.le
  · obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    exact ⟨lam • x₀, smul_mem_smul_set hx₀⟩

private lemma closure_smul_eq {n : ℕ} (Ω : Set (ESpace n)) {lam : ℝ} (hlam : 0 < lam) :
    closure (lam • Ω) = lam • closure Ω :=
  ((Homeomorph.smulOfNeZero lam hlam.ne').image_closure Ω).symm

private lemma volume_real_smul_eq {n : ℕ} (Ω : Set (ESpace n)) {lam : ℝ} (hlam : 0 < lam) :
    volume.real (lam • Ω) = lam ^ n * volume.real Ω := by
  simp only [Measure.real, Measure.addHaar_smul_of_nonneg volume hlam.le Ω,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam.le n)]

private lemma measurePreserving_smul_set {n : ℕ} (Ω : Set (ESpace n)) {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving (fun y : ESpace n ↦ lam • y)
      (ENNReal.ofReal (lam ^ n) • volume.restrict Ω) (volume.restrict (lam • Ω)) := by
  have hemb : MeasurableEmbedding (fun y : ESpace n ↦ lam • y) :=
    (Homeomorph.smulOfNeZero lam hlam.ne').measurableEmbedding
  refine ⟨hemb.measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hemb.measurable hS, smul_apply, Measure.restrict_apply (hemb.measurable hS),
    Measure.restrict_apply hS, smul_eq_mul,
    show S ∩ lam • Ω = lam • ((fun y : ESpace n ↦ lam • y) ⁻¹' S ∩ Ω) by
      ext x; simp only [mem_smul_set, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hxS, y, hyΩ, h⟩ ↦ ⟨y, ⟨h ▸ hxS, hyΩ⟩, h⟩,
        fun ⟨y, ⟨hyS, hyΩ⟩, h⟩ ↦ ⟨h ▸ hyS, y, hyΩ, h⟩⟩,
    Measure.addHaar_smul_of_nonneg volume hlam.le, finrank_euclideanSpace_fin]

private lemma integral_smul_set {n : ℕ} (Ω : Set (ESpace n)) {lam : ℝ} (hlam : 0 < lam)
    (f : ESpace n → ℝ) : ∫ x in lam • Ω, f x = lam ^ n * ∫ y in Ω, f (lam • y) := by
  have hemb : MeasurableEmbedding (fun y : ESpace n ↦ lam • y) :=
    (Homeomorph.smulOfNeZero lam hlam.ne').measurableEmbedding
  rw [← (measurePreserving_smul_set Ω hlam).map_eq, hemb.integral_map f,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hlam.le n), smul_eq_mul]

private lemma setIntegral_sq_pos_of_continuousOn {n : ℕ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) {f : ESpace n → ℝ} (hf : ContinuousOn f (closure Ω))
    {x₀ : ESpace n} (hx₀ : x₀ ∈ Ω) (hf₀ : f x₀ ≠ 0) : 0 < ∫ x in Ω, (f x) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hint : IntegrableOn (fun x ↦ (f x) ^ 2) Ω volume :=
    ((hf.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg (f x)) hint]
  refine lt_of_lt_of_le (((hf.mono subset_closure).isOpen_inter_preimage
    hΩ.isOpen isOpen_ne).measure_pos volume ⟨x₀, hx₀, hf₀⟩) (measure_mono ?_)
  rintro x ⟨hxΩ, hfx⟩
  exact ⟨by simp [show f x ≠ 0 from hfx], hxΩ⟩

private lemma exists_coord_ne {n : ℕ} {Ω : Set (ESpace n)} (hΩ : IsBoundedOpenDomain Ω)
    (i : Fin n) (c : ℝ) : ∃ x ∈ Ω, x i ≠ c := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  by_cases h0 : x₀ i = c
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
    have hnorm_single : ‖(EuclideanSpace.single i (1 : ℝ) : ESpace n)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]
    refine ⟨x₀ + (r / 2) • EuclideanSpace.single i 1, hball ?_, by simp [h0, hr.ne']⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm_single, mul_one]
    linarith
  · exact ⟨x₀, hx₀, h0⟩

private lemma memLp_two_of_continuousOn {n : ℕ} {Ω : Set (ESpace n)} (hΩ : IsBoundedOpenDomain Ω)
    {f : ESpace n → ℝ} (hf : ContinuousOn f (closure Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) M
    (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ↦ hM x (subset_closure hx))).mono_exponent
    le_top

private lemma energy_lipschitz_domain_ge {n : ℕ} {Ω : Set (ESpace n)} (hΩ : IsBoundedOpenDomain Ω)
    {J : ESpace n → ℝ} (hJ : KernelProperties J) {L : ℝ} (hL : 0 < L)
    {f : ESpace n → ℝ} (hf : ContinuousOn f (closure Ω))
    (hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, (f x - f y) ^ 2 ≤ L * ‖x - y‖ ^ 2) :
    -(L / 2 * volume.real Ω * secondMoment J) ≤
      ⟪nonlocalNeumannOp J Ω ((memLp_two_of_continuousOn hΩ hf).toLp f),
        (memLp_two_of_continuousOn hΩ hf).toLp f⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hprod_eq : (volume.restrict Ω).prod (volume.restrict Ω) = volume.restrict (Ω ×ˢ Ω) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  let v := (memLp_two_of_continuousOn hΩ hf).toLp f
  have hcoe := (memLp_two_of_continuousOn hΩ hf).coeFn_toLp
  have hae1 : ∀ᵐ p : ESpace n × ESpace n ∂volume.restrict (Ω ×ˢ Ω), v p.1 = f p.1 := by
    rw [← hprod_eq]
    exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω)
      (ν := volume.restrict Ω)).ae hcoe
  have hae2 : ∀ᵐ p : ESpace n × ESpace n ∂volume.restrict (Ω ×ˢ Ω), v p.2 = f p.2 := by
    rw [← hprod_eq]
    exact (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)
      (ν := volume.restrict Ω)).ae hcoe
  have hdiff_cont : ContinuousOn (fun p : ESpace n × ESpace n ↦ (f p.1 - f p.2) ^ 2)
      (closure Ω ×ˢ closure Ω) :=
    ((hf.comp continuousOn_fst fun p hp ↦ (Set.mem_prod.mp hp).1).sub
      (hf.comp continuousOn_snd fun p hp ↦ (Set.mem_prod.mp hp).2)).pow 2
  have hint_prod : IntegrableOn (fun p : ESpace n × ESpace n ↦
      J (p.1 - p.2) * (f p.1 - f p.2) ^ 2) (Ω ×ˢ Ω) volume :=
    ((((hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn).mul
      hdiff_cont).integrableOn_compact
        (hΩ.isCompact_closure.prod hΩ.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
  have hwt_int : IntegrableOn (fun p : ESpace n × ESpace n ↦
      J (p.1 - p.2) * ‖p.1 - p.2‖ ^ 2) (Ω ×ˢ Ω) volume :=
    ((((hJ.continuous.comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_fst.sub continuous_snd).norm.pow 2)).continuousOn).integrableOn_compact
        (hΩ.isCompact_closure.prod hΩ.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
  have hdom_prod : ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (f p.1 - f p.2) ^ 2 ≤
      L * (volume.real Ω * secondMoment J) := by
    have h1 := setIntegral_mono_on hint_prod (hwt_int.const_mul L)
      (hΩ.measurableSet.prod hΩ.measurableSet) fun p hp ↦
      (mul_le_mul_of_nonneg_left (hf_lip p.1 hp.1 p.2 hp.2) (hJ.nonneg _)).trans_eq (by ring)
    rw [integral_const_mul, ← hprod_eq] at h1
    have hwt_prod : Integrable (fun p : ESpace n × ESpace n ↦
        J (p.1 - p.2) * ‖p.1 - p.2‖ ^ 2) ((volume.restrict Ω).prod (volume.restrict Ω)) := by
      rwa [hprod_eq]
    rw [MeasureTheory.integral_prod _ hwt_prod] at h1
    have houter : ∫ x in Ω, ∫ y in Ω, J (x - y) * ‖x - y‖ ^ 2 ≤ ∫ _ in Ω, secondMoment J :=
      setIntegral_mono_on hwt_prod.integral_prod_left
        (integrableOn_const (hs := hΩ.volume_ne_top)) hΩ.measurableSet fun x _ ↦
          (setIntegral_le_integral (by simpa using hJ.integrable_secondMoment.comp_sub_left x)
            (ae_of_all _ fun y ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _))).trans_eq
            (integral_sub_left_eq_self (fun z ↦ J z * ‖z‖ ^ 2) volume x)
    rw [setIntegral_const, smul_eq_mul] at houter
    rw [hprod_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left houter hL.le)
  rw [inner_nonlocalNeumannOp_self hΩ hJ.continuous hJ.symm,
    show ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 =
      ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (f p.1 - f p.2) ^ 2 by
      refine integral_congr_ae ?_; filter_upwards [hae1, hae2] with p h1 h2; rw [h1, h2]]
  linarith

/-- Assumption 1.3 (`asm:DomainProperties_2`) directly implies a strict principal spectral gap
`supContinuousSpectrum J Ω < principalRayleighSup J Ω` on `Ω`. -/
theorem spectral_gap_of_domainProperties2 {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hJ : KernelProperties J)
    (hdom2 : DomainProperties2 J Ω) :
    supContinuousSpectrum J Ω < principalRayleighSup J Ω := by
  obtain ⟨hΩ, hn, hvar⟩ := hdom2
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let s : ℝ := (volume.real Ω) ^ ((1 : ℝ) / (n : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hΩ.volume_real_pos _
  let Ω₀ : Set (ESpace n) := ((volume.real Ω) ^ (-(1 : ℝ) / (n : ℝ))) • Ω
  have hΩ₀_eq : Ω₀ = s⁻¹ • Ω := by
    dsimp [Ω₀, s]; rw [← Real.rpow_neg hΩ.volume_real_pos.le, neg_div]
  have hΩ₀ : IsBoundedOpenDomain Ω₀ := hΩ₀_eq ▸ isBoundedOpenDomain_smul hΩ (inv_pos.2 hs_pos)
  have hΩ_eq : s • Ω₀ = Ω := by rw [hΩ₀_eq, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hsn : s ^ n = volume.real Ω := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΩ.volume_real_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hvol_Ω₀ : volume.real Ω₀ = 1 := by
    rw [hΩ₀_eq, volume_real_smul_eq Ω (inv_pos.2 hs_pos), inv_pow, hsn,
      inv_mul_cancel₀ hΩ.volume_real_pos.ne']
  let xbar : ESpace n := (volume.real Ω)⁻¹ • ∫ y in Ω, y
  let xbar₀ : ESpace n := (volume.real Ω₀)⁻¹ • ∫ z in Ω₀, z
  have hxbar_scale : xbar = s • xbar₀ := by
    have hint_Ω : ∫ y in Ω, y = s ^ n • ∫ z in Ω₀, s • z := by
      conv_lhs => rw [← hΩ_eq]
      have hemb : MeasurableEmbedding (fun z : ESpace n ↦ s • z) :=
        (Homeomorph.smulOfNeZero s hs_pos.ne').measurableEmbedding
      rw [← (measurePreserving_smul_set Ω₀ hs_pos).map_eq, hemb.integral_map (fun y ↦ y),
        integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le n)]
    have hint_smul : ∫ z in Ω₀, s • z = s • ∫ z in Ω₀, z := integral_smul s _
    dsimp [xbar, xbar₀]
    rw [hint_Ω, hint_smul, hvol_Ω₀, inv_one, one_smul, ← hsn, smul_smul, smul_smul]
    congr 1
    rw [inv_mul_cancel₀ (pow_ne_zero n hs_pos.ne'), one_mul]
  have hint_y : Integrable (fun y : ESpace n ↦ y) (volume.restrict Ω) :=
    (continuous_id.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hxbar_int (i : Fin n) : ∫ y in Ω, (y i - xbar i) = 0 := by
    change ∫ y in Ω, (coordCLM n i y - coordCLM n i xbar) = 0
    rw [integral_sub ((coordCLM n i).integrable_comp hint_y) (integrable_const _),
      setIntegral_const, smul_eq_mul, (coordCLM n i).integral_comp_comm hint_y]
    change (∫ y in Ω, y) i - volume.real Ω * ((volume.real Ω)⁻¹ * (∫ y in Ω, y) i) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hΩ.volume_real_pos.ne', one_mul, sub_self]
  let J_cent (i : Fin n) : ℝ := ∫ y in Ω, (y i - xbar i) ^ 2
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ J_cent ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hJk_pos : 0 < J_cent k := by
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := exists_coord_ne hΩ k (xbar k)
    exact setIntegral_sq_pos_of_continuousOn hΩ
      ((coordCLM n k).continuous.sub continuous_const).continuousOn hx₁ (sub_ne_zero.2 hx₁_ne)
  have hJk_ge : (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) *
      (volume.real Ω * maxMomentOfInertia Ω₀) ≤ J_cent k := by
    have hs2 : s ^ 2 = (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΩ.volume_real_pos.le]
      congr 1; push_cast; ring
    have hscale_i (i : Fin n) :
        J_cent i = (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) *
          (volume.real Ω * ∫ z in Ω₀, (z i - xbar₀ i) ^ 2) := by
      dsimp [J_cent]
      conv_lhs => rw [← hΩ_eq]
      rw [integral_smul_set Ω₀ hs_pos,
        show (fun z : ESpace n ↦ ((s • z) i - xbar i) ^ 2) =
          fun z ↦ s ^ 2 * (z i - xbar₀ i) ^ 2 by
          ext z; rw [hxbar_scale]; change (s * z i - s * xbar₀ i) ^ 2 = s ^ 2 * (z i - xbar₀ i) ^ 2
          ring,
        integral_const_mul, hsn, hs2]
      ring
    have hI_le : maxMomentOfInertia Ω₀ ≤ ∫ z in Ω₀, (z k - xbar₀ k) ^ 2 := by
      rw [maxMomentOfInertia_def]
      dsimp only [xbar₀]
      refine csSup_le ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩ ?_
      rintro _ ⟨i, rfl⟩
      have hi_le : J_cent i ≤ J_cent k := hk_max i (Finset.mem_univ i)
      rw [hscale_i i, hscale_i k] at hi_le
      dsimp only [xbar₀] at hi_le
      have hfac_pos : 0 < (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) * volume.real Ω :=
        mul_pos (Real.rpow_pos_of_pos hΩ.volume_real_pos _) hΩ.volume_real_pos
      nlinarith
    calc (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) * (volume.real Ω * maxMomentOfInertia Ω₀)
        ≤ (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) *
            (volume.real Ω * ∫ z in Ω₀, (z k - xbar₀ k) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_le hΩ.volume_real_pos.le)
            (Real.rpow_nonneg hΩ.volume_real_pos.le _)
      _ = J_cent k := (hscale_i k).symm
  let u : ESpace n → ℝ := fun y ↦ (J_cent k) ^ (-(1 : ℝ) / 2) * (y k - xbar k)
  have hu_cont : ContinuousOn u (closure Ω) :=
    continuousOn_const.mul ((coordCLM n k).continuous.sub continuous_const).continuousOn
  let v : Lp ℝ 2 (volume.restrict Ω) := (memLp_two_of_continuousOn hΩ hu_cont).toLp u
  have hv_coe : (v : ESpace n → ℝ) =ᵐ[volume.restrict Ω] u :=
    (memLp_two_of_continuousOn hΩ hu_cont).coeFn_toLp
  have hv_mem : v ∈ admissibleFirstSet Ω := by
    refine ⟨?_, ?_⟩
    · have hsq : ‖v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def,
          show ∫ x in Ω, ⟪v x, v x⟫_ℝ = ∫ x in Ω, (u x) ^ 2 by
            refine integral_congr_ae ?_; filter_upwards [hv_coe] with x hx; simp [inner, hx, sq]]
        simp only [u, mul_pow, integral_const_mul]
        change ((J_cent k) ^ (-(1 : ℝ) / 2)) ^ 2 * J_cent k = 1
        rw [rpow_neg_half_sq hJk_pos, inv_mul_cancel₀ hJk_pos.ne']
      nlinarith [norm_nonneg v]
    · rw [setIntegral_congr_ae hΩ.measurableSet ((ae_restrict_iff' hΩ.measurableSet).1 hv_coe)]
      simp only [u, integral_const_mul, hxbar_int k, mul_zero]
  have hu_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, (u x - u y) ^ 2 ≤ (J_cent k)⁻¹ * ‖x - y‖ ^ 2 := by
    intro x _ y _
    have h1 : |x k - y k| ≤ ‖x - y‖ := by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) k
    rw [show u x - u y = (J_cent k) ^ (-(1 : ℝ) / 2) * (x k - y k) by dsimp [u]; ring,
      mul_pow, rpow_neg_half_sq hJk_pos]
    exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      (inv_nonneg.2 hJk_pos.le)
  have hray_ge : -((J_cent k)⁻¹ / 2 * volume.real Ω * secondMoment J) ≤ principalRayleighSup J Ω :=
    (energy_lipschitz_domain_ge hΩ hJ (inv_pos.2 hJk_pos) hu_cont hu_lip).trans
      (inner_le_principalRayleighSup hΩ hJ hv_mem)
  have hImax_pos : 0 < maxMomentOfInertia Ω₀ := by
    let i₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := exists_coord_ne hΩ₀ i₀ (xbar₀ i₀)
    exact lt_of_lt_of_le (setIntegral_sq_pos_of_continuousOn hΩ₀
      ((coordCLM n i₀).continuous.sub continuous_const).continuousOn hx₁ (sub_ne_zero.2 hx₁_ne))
      (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)
  have hpow_pos : 0 < (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hΩ.volume_real_pos _
  have hden_pos : 0 < (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) * (2 * maxMomentOfInertia Ω₀) :=
    by positivity
  have hcomp_le : (J_cent k)⁻¹ / 2 * volume.real Ω * secondMoment J ≤
      (1 / (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ))) *
        (secondMoment J / (2 * maxMomentOfInertia Ω₀)) := by
    have hfrac : volume.real Ω / (2 * J_cent k) ≤
        1 / ((volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) * (2 * maxMomentOfInertia Ω₀)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [hJk_ge]
    calc (J_cent k)⁻¹ / 2 * volume.real Ω * secondMoment J
        = (volume.real Ω / (2 * J_cent k)) * secondMoment J := by ring
      _ ≤ (1 / ((volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) * (2 * maxMomentOfInertia Ω₀))) *
            secondMoment J := mul_le_mul_of_nonneg_right hfrac (secondMoment_nonneg hJ)
      _ = (1 / (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ))) *
            (secondMoment J / (2 * maxMomentOfInertia Ω₀)) := by ring
  rw [supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous]
  dsimp only at hvar
  linarith

/-- Assumption 1.4 (`asm:DomainProperties_3`) implies strict spectral gaps
`supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev` for all `1 ≤ j ≤ k` and every `j`-tuple
`prev` in `L²(Ω)` (and in particular `supContinuousSpectrum J Ω < principalRayleighSup J Ω`). -/
theorem spectral_gap_ortho_of_domainProperties3 {n k : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hJ : KernelProperties J) (hdom3 : DomainProperties3 J Ω k) :
    (∀ (j : ℕ), 1 ≤ j → j ≤ k →
      ∀ prev : Fin j → Lp ℝ 2 (volume.restrict Ω),
        supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev) ∧
    supContinuousSpectrum J Ω < principalRayleighSup J Ω := by
  obtain ⟨hΩ, hn, hk, C, ⟨hC_pos, W₀, hW₀_dim, hW₀_faith, hW₀_cont, hW₀_lip⟩, hvar⟩ := hdom3
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let s : ℝ := (volume.real Ω) ^ ((1 : ℝ) / (n : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hΩ.volume_real_pos _
  let Ω₀ : Set (ESpace n) := ((volume.real Ω) ^ (-(1 : ℝ) / (n : ℝ))) • Ω
  have hΩ₀_eq : Ω₀ = s⁻¹ • Ω := by
    dsimp [Ω₀, s]; rw [← Real.rpow_neg hΩ.volume_real_pos.le, neg_div]
  have hΩ₀ : IsBoundedOpenDomain Ω₀ := hΩ₀_eq ▸ isBoundedOpenDomain_smul hΩ (inv_pos.2 hs_pos)
  have hΩ_eq : s • Ω₀ = Ω := by rw [hΩ₀_eq, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hsn : s ^ n = volume.real Ω := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΩ.volume_real_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hvol_Ω₀ : volume.real Ω₀ = 1 := by
    rw [hΩ₀_eq, volume_real_smul_eq Ω (inv_pos.2 hs_pos), inv_pow, hsn,
      inv_mul_cancel₀ hΩ.volume_real_pos.ne']
  have hs2 : s ^ 2 = (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ)) := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΩ.volume_real_pos.le]
    congr 1; push_cast; ring
  have hortho_gap : ∀ (j : ℕ), 1 ≤ j → j ≤ k →
      ∀ prev : Fin j → Lp ℝ 2 (volume.restrict Ω),
        supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev := by
    intro j _ hjk prev
    have hmem_int (i : Fin j) (w : W₀) :
        Integrable (fun y ↦ w.1 y * prev i (s • y)) (volume.restrict Ω₀) := by
      obtain ⟨M, hM⟩ := hΩ₀.isCompact_closure.exists_bound_of_continuousOn (hW₀_cont w.1 w.2)
      have hint_prev : Integrable (fun y ↦ prev i (s • y)) (volume.restrict Ω₀) := by
        have hp1 : Integrable (fun x ↦ prev i x) (volume.restrict (s • Ω₀)) :=
          hΩ_eq.symm ▸ ((Lp.memLp (prev i)).integrable one_le_two)
        have hp2 := ((measurePreserving_smul_set Ω₀ hs_pos).integrable_comp_emb
          (Homeomorph.smulOfNeZero s hs_pos.ne').measurableEmbedding).2 hp1
        exact (MeasureTheory.integrable_smul_measure
          (ENNReal.ofReal_pos.2 (pow_pos hs_pos n)).ne' ENNReal.ofReal_ne_top).1 hp2
      exact hint_prev.bdd_mul
        ((hW₀_cont w.1 w.2).mono subset_closure |>.aestronglyMeasurable hΩ₀.measurableSet)
        (ae_restrict_of_forall_mem hΩ₀.measurableSet fun y hy ↦ hM y (subset_closure hy))
    let T : W₀ →ₗ[ℝ] (Fin j → ℝ) :=
      { toFun := fun u i ↦ ∫ y in Ω₀, u.1 y * prev i (s • y)
        map_add' := fun u₁ u₂ ↦ by
          ext i; simp only [Submodule.coe_add, Pi.add_apply, add_mul]
          exact integral_add (hmem_int i u₁) (hmem_int i u₂)
        map_smul' := fun r u ↦ by
          ext i; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            mul_assoc, integral_const_mul] }
    have : Module.Finite ℝ W₀ := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ W₀)
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker T
      have hle_j : Module.finrank ℝ (LinearMap.range T) ≤ j :=
        (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
      omega
    have : Nontrivial (LinearMap.ker T) := Module.nontrivial_of_finrank_pos (R := ℝ) hker_pos
    obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : LinearMap.ker T)
    have hu₀_norm_pos : 0 < ∫ y in Ω₀, (u₀.1.1 y) ^ 2 := by
      obtain ⟨x₁, hx₁, hfx₁⟩ : ∃ x ∈ Ω₀, u₀.1.1 x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hu₀_ne (Subtype.ext (Subtype.ext (hW₀_faith u₀.1.1 u₀.1.2 hall)))
      exact setIntegral_sq_pos_of_continuousOn hΩ₀ (hW₀_cont u₀.1.1 u₀.1.2) hx₁ hfx₁
    let c_norm : ℝ := (∫ y in Ω₀, (u₀.1.1 y) ^ 2) ^ (-(1 : ℝ) / 2)
    let u : ESpace n → ℝ := fun y ↦ c_norm * u₀.1.1 y
    have hu_mem : u ∈ W₀ := Submodule.smul_mem W₀ c_norm u₀.1.2
    have hu_norm : ∫ y in Ω₀, (u y) ^ 2 = 1 := by
      simp only [u, mul_pow, integral_const_mul]; dsimp [c_norm]
      rw [rpow_neg_half_sq hu₀_norm_pos, inv_mul_cancel₀ hu₀_norm_pos.ne']
    let f : ESpace n → ℝ := fun x ↦ s ^ (-(n : ℝ) / 2) * u (s⁻¹ • x)
    have hf_cont : ContinuousOn f (closure Ω) := by
      refine continuousOn_const.mul ((hW₀_cont u hu_mem).comp
        (continuous_const_smul s⁻¹).continuousOn fun x hx ↦ ?_)
      have hpow_eq : (volume.real Ω) ^ (-(1 : ℝ) / (n : ℝ)) = s⁻¹ := by
        dsimp [s]; rw [← Real.rpow_neg hΩ.volume_real_pos.le, neg_div]
      rw [hpow_eq, closure_smul_eq Ω (inv_pos.2 hs_pos)]
      exact smul_mem_smul_set hx
    let v : Lp ℝ 2 (volume.restrict Ω) := (memLp_two_of_continuousOn hΩ hf_cont).toLp f
    have hv_coe : (v : ESpace n → ℝ) =ᵐ[volume.restrict Ω] f :=
      (memLp_two_of_continuousOn hΩ hf_cont).coeFn_toLp
    have hv_mem : v ∈ admissibleOrthoSet Ω prev := by
      refine ⟨?_, fun i ↦ ?_⟩
      · have hsq : ‖v‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def,
            show ∫ x in Ω, ⟪v x, v x⟫_ℝ = ∫ x in Ω, (f x) ^ 2 by
              refine integral_congr_ae ?_; filter_upwards [hv_coe] with x hx; simp [inner, hx, sq]]
          rw [← hΩ_eq, integral_smul_set Ω₀ hs_pos,
            show (fun y ↦ (f (s • y)) ^ 2) = fun y ↦ (s ^ (-(n : ℝ) / 2)) ^ 2 * (u y) ^ 2 by
              ext y; dsimp [f]; rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, mul_pow],
            integral_const_mul, hu_norm, mul_one, ← Real.rpow_natCast,
            ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos,
            show (n : ℝ) + -(n : ℝ) / 2 * (2 : ℕ) = 0 by push_cast; ring, Real.rpow_zero]
        nlinarith [norm_nonneg v]
      · rw [L2.inner_def,
          show ∫ x in Ω, ⟪v x, prev i x⟫_ℝ = ∫ x in Ω, f x * prev i x by
            refine integral_congr_ae ?_; filter_upwards [hv_coe] with x hx
            simp [inner, hx, mul_comm],
          show ∫ x in Ω, f x * prev i x = ∫ x in s • Ω₀, f x * prev i x by rw [hΩ_eq],
          integral_smul_set Ω₀ hs_pos,
          show (fun y ↦ f (s • y) * prev i (s • y)) =
            fun y ↦ (s ^ (-(n : ℝ) / 2) * c_norm) * (u₀.1.1 y * prev i (s • y)) by
              ext y; dsimp [f, u]; rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]; ring,
          integral_const_mul]
        have hTi : T u₀.1 i = 0 := congrFun (LinearMap.mem_ker.1 u₀.2) i
        change s ^ n * ((s ^ (-(n : ℝ) / 2) * c_norm) * T u₀.1 i) = 0
        rw [hTi, mul_zero, mul_zero]
    let L_Ω : ℝ := 2 * C * s ^ (-(n : ℝ)) * s⁻¹ ^ 2
    have hL_Ω_pos : 0 < L_Ω := by positivity
    have hf_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, (f x - f y) ^ 2 ≤ L_Ω * ‖x - y‖ ^ 2 := by
      intro x hx y hy
      rw [← hΩ_eq] at hx hy
      rcases hx with ⟨x₀, hx₀, rfl⟩
      rcases hy with ⟨y₀, hy₀, rfl⟩
      have hdiff : f (s • x₀) - f (s • y₀) = s ^ (-(n : ℝ) / 2) * (u x₀ - u y₀) := by
        dsimp [f]
        rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne',
          one_smul]
        ring
      rw [hdiff, mul_pow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs_pos.le,
        show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
        ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
      exact (mul_le_mul_of_nonneg_left (hW₀_lip u hu_mem hu_norm x₀ hx₀ y₀ hy₀)
        (Real.rpow_nonneg hs_pos.le _)).trans_eq (by dsimp [L_Ω]; field_simp)
    have he := (energy_lipschitz_domain_ge hΩ hJ hL_Ω_pos hf_cont hf_lip).trans
      (inner_le_orthoRayleighSup hΩ hJ hv_mem)
    have halg : L_Ω / 2 * volume.real Ω * secondMoment J =
        C * (secondMoment J / (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ))) := by
      dsimp [L_Ω]
      rw [← hs2, ← hsn, ← Real.rpow_natCast s n,
        show 2 * C * s ^ (-(n : ℝ)) * s⁻¹ ^ 2 / 2 * s ^ (n : ℝ) * secondMoment J =
          C * (s ^ (-(n : ℝ)) * s ^ (n : ℝ)) * (secondMoment J * s⁻¹ ^ 2) by ring,
        ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
      field_simp
    rw [supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous]
    linarith
  refine ⟨hortho_gap, ?_⟩
  let prev₀ : Fin 1 → Lp ℝ 2 (volume.restrict Ω) := fun _ ↦ trivialEigenfunction Ω
  have hray_eq : orthoRayleighSup J Ω prev₀ = principalRayleighSup J Ω := by
    have hadm : admissibleOrthoSet Ω prev₀ = admissibleFirstSet Ω := by
      ext v; simp [prev₀, inner_trivialEigenfunction_eq_zero_iff hΩ]
    change sSup (Set.range fun v : admissibleOrthoSet Ω prev₀ ↦
      ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ) =
      sSup (Set.range fun v : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ)
    rw [hadm]
  rw [← hray_eq]
  exact hortho_gap 1 le_rfl hk prev₀

end DomainGapCriteria

/-! ### Eigenvalue monotonicity and accumulation at the essential spectrum edge -/

section SpectralSequence

private lemma orthoRayleighSup_succ_le {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {m : ℕ} {prev : Fin m → Lp ℝ 2 (volume.restrict Ω)}
    {prev_ext : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)}
    (hext : ∀ i : Fin m, prev_ext (Fin.castSucc i) = prev i)
    (hne : (admissibleOrthoSet Ω prev_ext).Nonempty) :
    orthoRayleighSup J Ω prev_ext ≤ orthoRayleighSup J Ω prev := by
  obtain ⟨w, hw⟩ := hne
  refine csSup_le ⟨_, ⟨⟨w, hw⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  refine inner_le_orthoRayleighSup hΩ hJ ⟨hv.1, fun i ↦ ?_⟩
  rw [← hext i]
  exact hv.2 (Fin.castSucc i)

private lemma tendsto_inner_nonlocalKernelOp_of_orthonormal {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {v : ℕ → Lp ℝ 2 (volume.restrict Ω)} (hv_ortho : Orthonormal ℝ v) :
    Filter.Tendsto (fun m ↦ ⟪nonlocalKernelOp J Ω (v m), v m⟫_ℝ) Filter.atTop (nhds 0) := by
  have hweak : ∀ y : Lp ℝ 2 (volume.restrict Ω),
      Filter.Tendsto (fun m ↦ ⟪v m, y⟫_ℝ) Filter.atTop (nhds 0) := by
    intro y
    have hsum_le : ∀ M : ℕ, ∑ m ∈ Finset.range M, ⟪v m, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := fun M ↦ by
      have hb := hv_ortho.sum_inner_products_le y (s := Finset.range M)
      simpa [Real.norm_eq_abs, sq_abs] using hb
    have hsumm : Summable (fun m ↦ ⟪v m, y⟫_ℝ ^ 2) :=
      summable_of_sum_range_le (fun m ↦ sq_nonneg _) hsum_le
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq0 : Filter.Tendsto (fun m ↦ ‖⟪v m, y⟫_ℝ‖ ^ 2) Filter.atTop (nhds 0) := by
      simpa [Real.norm_eq_abs, sq_abs] using hsumm.tendsto_atTop_zero
    have hsqrt_eq : (fun m ↦ ‖⟪v m, y⟫_ℝ‖) = fun m ↦ Real.sqrt (‖⟪v m, y⟫_ℝ‖ ^ 2) :=
      funext fun m ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hsqrt_eq]
    simpa using hsq0.sqrt
  let K := nonlocalKernelOp J Ω
  obtain ⟨C_set, hC_comp, hC_nhds⟩ := isCompactOperator_nonlocalKernelOp hΩ hJ.continuous
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
  let ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  have hK_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalKernelOp hΩ hJ.continuous hJ.symm)
  have hK_strong : Filter.Tendsto (fun m ↦ K (v m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    let r : ℕ → ℕ := Nat.rec (hfreq 0).choose fun m ih ↦ (hfreq (ih + 1)).choose
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun m ↦ by
      have hge := (hfreq (r m + 1)).choose_spec.1
      change r m < (hfreq (r m + 1)).choose
      omega
    have hr_ge : ∀ m, ε ≤ dist (K (v (r m))) 0 := fun m ↦ by
      cases m with
      | zero => exact (hfreq 0).choose_spec.2
      | succ m => exact (hfreq (r m + 1)).choose_spec.2
    have hmem_C : ∀ m, ρ • K (v (r m)) ∈ C_set := fun m ↦ by
      have hball : ρ • v (r m) ∈ Metric.ball (0 : Lp ℝ 2 (volume.restrict Ω)) δ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
          hv_ortho.1 (r m), mul_one]
        dsimp [ρ]; linarith
      have hmem' : K (ρ • v (r m)) ∈ C_set := hδ_sub hball
      rwa [map_smul] at hmem'
    obtain ⟨w', _, s, hs_mono, hs_lim'⟩ := hC_comp.tendsto_subseq hmem_C
    let w := ρ⁻¹ • w'
    have hs_lim : Filter.Tendsto (fun m ↦ K (v (r (s m)))) Filter.atTop (nhds w) := by
      have hscaled : Filter.Tendsto (fun m ↦ ρ⁻¹ • (ρ • K (v (r (s m))))) Filter.atTop
          (nhds (ρ⁻¹ • w')) :=
        (continuous_const_smul ρ⁻¹).continuousAt.tendsto.comp hs_lim'
      simpa [w, smul_smul, inv_mul_cancel₀ hρ_pos.ne'] using hscaled
    have hw_eq : w = 0 := by
      apply ext_inner_right ℝ
      intro y
      have h1 : Filter.Tendsto (fun m ↦ ⟪K (v (r (s m))), y⟫_ℝ) Filter.atTop (nhds ⟪w, y⟫_ℝ) :=
        (continuous_id.inner continuous_const).continuousAt.tendsto.comp hs_lim
      have h2 : Filter.Tendsto (fun m ↦ ⟪K (v (r (s m))), y⟫_ℝ) Filter.atTop (nhds ⟪(0 : Lp ℝ 2
          (volume.restrict Ω)), y⟫_ℝ) := by
        have hlhs : (fun m ↦ ⟪K (v (r (s m))), y⟫_ℝ) = fun m ↦ ⟪v (r (s m)), K y⟫_ℝ :=
          funext fun m ↦ hK_sym _ _
        rw [hlhs, inner_zero_left]
        exact (hweak (K y)).comp (hr_mono.comp hs_mono).tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    rw [hw_eq] at hs_lim
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hs_lim ε hε
    linarith [hM M le_rfl, hr_ge (s M)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun m ↦ ‖K (v m)‖) (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
  · calc ‖⟪K (v m), v m⟫_ℝ‖ ≤ ‖K (v m)‖ * ‖v m‖ := abs_real_inner_le_norm _ _
      _ = ‖K (v m)‖ := by rw [hv_ortho.1 m, mul_one]
  · simpa [dist_zero_right] using Metric.tendsto_atTop.mp hK_strong |> fun _ ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp hK_strong)

/-- Accumulation of discrete eigenvalues (`main.tex:253`): if `(β_k, v_k)_{k=0}^∞` is an infinite
orthonormal sequence of eigenpairs of `nonlocalNeumannOp J Ω` with `supContinuousSpectrum J Ω <
β_k` and `β_{k+1} ≤ β_k` for `k ≥ 1`, then `β_k → supContinuousSpectrum J Ω` as `k → ∞`. -/
theorem tendsto_eigenvalues_supContinuousSpectrum_of_infinite {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {β : ℕ → ℝ} {v : ℕ → Lp ℝ 2 (volume.restrict Ω)}
    (hv_ortho : Orthonormal ℝ v)
    (heig : ∀ m : ℕ, IsNonlocalEigenpair J Ω (β m) (v m))
    (hgt : ∀ m : ℕ, 1 ≤ m → supContinuousSpectrum J Ω < β m)
    (hanti : ∀ m : ℕ, 1 ≤ m → β (m + 1) ≤ β m) :
    Filter.Tendsto β Filter.atTop (nhds (supContinuousSpectrum J Ω)) := by
  let bSeq : ℕ → ℝ := fun k ↦ β (k + 1)
  have hmono : Antitone bSeq := antitone_nat_of_succ_le fun k ↦ hanti (k + 1) (by omega)
  have hbdd : BddBelow (Set.range bSeq) := ⟨supContinuousSpectrum J Ω, by
    rintro _ ⟨k, rfl⟩; exact (hgt (k + 1) (by omega)).le⟩
  let L := ⨅ k : ℕ, bSeq k
  have ht_shift : Filter.Tendsto bSeq Filter.atTop (nhds L) := tendsto_atTop_ciInf hmono hbdd
  have ht : Filter.Tendsto β Filter.atTop (nhds L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact ht_shift
  have hsup_le_L : supContinuousSpectrum J Ω ≤ L :=
    le_ciInf fun k ↦ (hgt (k + 1) (by omega)).le
  by_cases hEq : L = supContinuousSpectrum J Ω
  · rwa [hEq] at ht
  · exfalso
    have hL_gt : supContinuousSpectrum J Ω < L := lt_of_le_of_ne hsup_le_L (Ne.symm hEq)
    let c : ℝ := (L - supContinuousSpectrum J Ω) / 2
    have hc_pos : 0 < c := half_pos (sub_pos.mpr hL_gt)
    have hK_ge : ∀ k : ℕ, c ≤ ⟪nonlocalKernelOp J Ω (v (k + 1)), v (k + 1)⟫_ℝ := by
      intro k
      have hL_le : L ≤ β (k + 1) := ciInf_le hbdd k
      have hnorm1 : ‖v (k + 1)‖ = 1 := hv_ortho.1 (k + 1)
      have hOp : nonlocalKernelOp J Ω (v (k + 1)) =
          β (k + 1) • v (k + 1) + nonlocalMultOp J Ω (v (k + 1)) := by
        have h1 := (heig (k + 1)).1
        rw [nonlocalNeumannOp_def, sub_apply, sub_eq_iff_eq_add] at h1
        exact h1
      have hnorm_int : c * ‖v (k + 1)‖ ^ 2 =
          ∫ x, c * (v (k + 1) x) ^ 2 ∂(volume.restrict Ω) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [inner, RCLike.re_to_real, star_trivial]; ring
      have hop_int : ⟪nonlocalKernelOp J Ω (v (k + 1)), v (k + 1)⟫_ℝ =
          ∫ x, (β (k + 1) + localPotential J Ω x) * (v (k + 1) x) ^ 2 ∂(volume.restrict Ω) := by
        rw [hOp, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (β (k + 1) • v (k + 1)) (nonlocalMultOp J Ω (v (k + 1))),
          Lp.coeFn_smul (β (k + 1)) (v (k + 1)),
          coeFn_nonlocalMultOp hΩ hJ.continuous (v (k + 1))] with x hadd hsmul hM
        simp only [inner, RCLike.re_to_real, star_trivial, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
          smul_eq_mul, hM]
        ring
      have hsq : Integrable (fun x ↦ (v (k + 1) x) ^ 2) (volume.restrict Ω) := by
        have h0 := (Lp.memLp (v (k + 1))).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h0
      have hint_rhs : Integrable (fun x ↦ (β (k + 1) + localPotential J Ω x) *
          (v (k + 1) x) ^ 2) (volume.restrict Ω) := by
        have hae : (fun x ↦ (β (k + 1) + localPotential J Ω x) * (v (k + 1) x) ^ 2) =ᵐ[
            volume.restrict Ω] fun x ↦ ⟪nonlocalKernelOp J Ω (v (k + 1)) x, v (k + 1) x⟫_ℝ := by
          rw [hOp]
          filter_upwards [Lp.coeFn_add (β (k + 1) • v (k + 1)) (nonlocalMultOp J Ω (v (k + 1))),
            Lp.coeFn_smul (β (k + 1)) (v (k + 1)),
            coeFn_nonlocalMultOp hΩ hJ.continuous (v (k + 1))] with x hadd hsmul hM
          simp only [inner, RCLike.re_to_real, star_trivial, hadd, Pi.add_apply, hsmul,
            Pi.smul_apply, smul_eq_mul, hM]
          ring
        exact (L2.integrable_inner (nonlocalKernelOp J Ω (v (k + 1))) (v (k + 1))).congr hae.symm
      rw [← show c * ‖v (k + 1)‖ ^ 2 = c by rw [hnorm1]; ring, hnorm_int, hop_int]
      refine integral_mono_ae (hsq.const_mul c) hint_rhs ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      have hmin := minLocalPotential_le_localPotential hΩ hJ.continuous (subset_closure hx)
      have hsup := supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous
      exact mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (sq_nonneg _)
    have hK_lim : Filter.Tendsto (fun k ↦ ⟪nonlocalKernelOp J Ω (v (k + 1)), v (k + 1)⟫_ℝ)
        Filter.atTop (nhds 0) :=
      (tendsto_inner_nonlocalKernelOp_of_orthonormal hΩ hJ hv_ortho).comp (tendsto_add_atTop_nat 1)
    have h0_ge := ge_of_tendsto' hK_lim hK_ge
    linarith

private def ValidEigenPrefix {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (β : Fin (m + 1) → ℝ) (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  β 0 = 0 ∧ v 0 = trivialEigenfunction Ω ∧ Orthonormal ℝ v ∧
  (∀ j : Fin (m + 1), IsNonlocalEigenpair J Ω (β j) (v j)) ∧
  (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m),
    v ⟨j, by omega⟩ ∈ admissibleOrthoSet Ω (fun i : Fin j ↦ v ⟨i, by omega⟩) ∧
    β ⟨j, by omega⟩ = orthoRayleighSup J Ω (fun i : Fin j ↦ v ⟨i, by omega⟩)) ∧
  (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m),
    supContinuousSpectrum J Ω < β ⟨j, by omega⟩) ∧
  (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m),
    β ⟨j + 1, by omega⟩ ≤ β ⟨j, by omega⟩)

private lemma validEigenPrefix_zero {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J) :
    ValidEigenPrefix J Ω 0 (fun _ ↦ 0) (fun _ ↦ trivialEigenfunction Ω) := by
  refine ⟨rfl, rfl, ?_, fun j ↦ ?_, fun _ hj1 hjm ↦ by omega,
    fun _ hj1 hjm ↦ by omega, fun _ hj1 hjm ↦ by omega⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [norm_trivialEigenfunction hΩ]
  · fin_cases j
    exact trivialEigenpair_isNonlocalEigenpair hΩ hJ.continuous

private lemma validEigenPrefix_step {n : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {m : ℕ} {β : Fin (m + 1) → ℝ} {v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)}
    (hpre : ValidEigenPrefix J Ω m β v)
    (hgap : supContinuousSpectrum J Ω < orthoRayleighSup J Ω v) :
    ∃ (β' : Fin (m + 2) → ℝ) (v' : Fin (m + 2) → Lp ℝ 2 (volume.restrict Ω)),
      (∀ i : Fin (m + 1), β' (Fin.castSucc i) = β i) ∧
      (∀ i : Fin (m + 1), v' (Fin.castSucc i) = v i) ∧
      ValidEigenPrefix J Ω (m + 1) β' v' := by
  rcases hpre with ⟨hβ0, hv0, hortho, heig, hvar, hgt, hanti⟩
  obtain ⟨v_next, hv_adm, hv_eig⟩ :=
    inductive_eigenpair_step hn hΩ hJ hortho (fun i ↦ (heig i).1) hgap
  let β' : Fin (m + 2) → ℝ := Fin.snoc β (orthoRayleighSup J Ω v)
  let v' : Fin (m + 2) → Lp ℝ 2 (volume.restrict Ω) := Fin.snoc v v_next
  have hβ'_cast : ∀ i : Fin (m + 1), β' (Fin.castSucc i) = β i := fun i ↦ by simp [β']
  have hv'_cast : ∀ i : Fin (m + 1), v' (Fin.castSucc i) = v i := fun i ↦ by simp [v']
  refine ⟨β', v', hβ'_cast, hv'_cast, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hβ'_cast 0).trans hβ0
  · exact (hv'_cast 0).trans hv0
  · rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp [v', hv_adm.1]
      · simp [v', (Fin.castSucc_ne_last j₀).symm, hv_adm.2 j₀]
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp only [v', Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
        rw [real_inner_comm]
        exact hv_adm.2 i₀
      · simp only [hv'_cast, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp hortho i₀ j₀
  · intro j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simpa [β', v'] using hv_eig
    · rw [hβ'_cast j₀, hv'_cast j₀]
      exact heig j₀
  · intro j hj1 hjm
    by_cases hjm' : j ≤ m
    · have hprev_eq : (fun i : Fin j ↦ v' ⟨i, by omega⟩) = fun i : Fin j ↦ v ⟨i, by omega⟩ :=
        funext fun i ↦ hv'_cast ⟨i, by omega⟩
      have hv_eq : v' ⟨j, by omega⟩ = v ⟨j, by omega⟩ := hv'_cast ⟨j, by omega⟩
      have hβ_eq : β' ⟨j, by omega⟩ = β ⟨j, by omega⟩ := hβ'_cast ⟨j, by omega⟩
      simp only [hprev_eq, hv_eq, hβ_eq]
      exact hvar j hj1 hjm'
    · have hj_eq : j = m + 1 := by omega
      subst j
      have hprev_eq : (fun i : Fin (m + 1) ↦ v' ⟨i, by omega⟩) = v :=
        funext fun i ↦ hv'_cast i
      have hv_last : v' ⟨m + 1, by omega⟩ = v_next :=
        Fin.snoc_last (α := fun _ ↦ Lp ℝ 2 (volume.restrict Ω)) v_next v
      have hβ_last : β' ⟨m + 1, by omega⟩ = orthoRayleighSup J Ω v :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (orthoRayleighSup J Ω v) β
      simp only [hprev_eq, hv_last, hβ_last]
      exact ⟨hv_adm, trivial⟩
  · intro j hj1 hjm
    by_cases hjm' : j ≤ m
    · have hβ_eq : β' ⟨j, by omega⟩ = β ⟨j, by omega⟩ := hβ'_cast ⟨j, by omega⟩
      simp only [hβ_eq]
      exact hgt j hj1 hjm'
    · have hj_eq : j = m + 1 := by omega
      subst j
      have hβ_last : β' ⟨m + 1, by omega⟩ = orthoRayleighSup J Ω v :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (orthoRayleighSup J Ω v) β
      simp only [hβ_last]
      exact hgap
  · intro j hj1 hjm
    by_cases hjm' : j < m
    · have hβ_eq1 : β' ⟨j + 1, by omega⟩ = β ⟨j + 1, by omega⟩ := hβ'_cast ⟨j + 1, by omega⟩
      have hβ_eq2 : β' ⟨j, by omega⟩ = β ⟨j, by omega⟩ := hβ'_cast ⟨j, by omega⟩
      simp only [hβ_eq1, hβ_eq2]
      exact hanti j hj1 hjm'
    · have hj_eq : j = m := by omega
      subst j
      have hβ_last : β' ⟨m + 1, by omega⟩ = orthoRayleighSup J Ω v :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (orthoRayleighSup J Ω v) β
      have hβ_eq : β' ⟨m, by omega⟩ = β ⟨m, by omega⟩ := hβ'_cast ⟨m, by omega⟩
      simp only [hβ_last, hβ_eq]
      rw [(hvar m hj1 le_rfl).2]
      exact orthoRayleighSup_succ_le hΩ hJ (fun _ ↦ rfl) ⟨v_next, hv_adm⟩

private def stepPrefix {n : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {m : ℕ} (prev : Σ' (β : Fin (m + 1) → ℝ) (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)),
      ValidEigenPrefix J Ω m β v)
    (hgap : supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev.2.1) :
    Σ' (β' : Fin (m + 2) → ℝ) (v' : Fin (m + 2) → Lp ℝ 2 (volume.restrict Ω)),
      ValidEigenPrefix J Ω (m + 1) β' v' :=
  let ex := validEigenPrefix_step hn hΩ hJ prev.2.2 hgap
  ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.2.2⟩

private lemma stepPrefix_castSucc {n : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {m : ℕ} (prev : Σ' (β : Fin (m + 1) → ℝ) (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)),
      ValidEigenPrefix J Ω m β v)
    (hgap : supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev.2.1)
    (i : Fin (m + 1)) :
    (stepPrefix hn hΩ hJ prev hgap).1 (Fin.castSucc i) = prev.1 i ∧
    (stepPrefix hn hΩ hJ prev hgap).2.1 (Fin.castSucc i) = prev.2.1 i := by
  dsimp only [stepPrefix]
  set ex := validEigenPrefix_step hn hΩ hJ prev.2.2 hgap
  exact ⟨ex.choose_spec.choose_spec.1 i, ex.choose_spec.choose_spec.2.1 i⟩

end SpectralSequence

/-! ### Main Theorems (Theorems 1.3 and 1.4) and Section 1.1 erratum counterexample -/

section MainTheorems

/-- **Theorem 1.3 (Spectral Gap Theorem, `\label{thm:spectral_gap_theorem}`, `main.tex:201-225`)**:
Assume that the kernel `J` satisfies Assumption 1.1 (`KernelProperties J`) and that the bounded
connected open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) satisfies Assumption 1.4 (`DomainProperties3 J Ω k`)
for a fixed integer `k ≥ 1`. Then there exist eigenvalues `β₀, β₁, …, β_k` and orthonormal
eigenfunctions `v₀, v₁, …, v_k` solving `𝓛 v_j = β_j v_j` (`β₀ = 0`, `v₀ = |Ω|⁻¹ᐟ²`) with
variational characterization `β_j = sup_{v ∈ A_j} ⟪𝓛 v, v⟫` (`1 ≤ j ≤ k`) and strict spectral gap
`sup σ_c < β_k ≤ … ≤ β₁ < β₀ = 0`. -/
theorem spectral_gap_theorem {n k : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hconn : IsConnected Ω) (hJ : KernelProperties J) (hdom3 : DomainProperties3 J Ω k) :
    ∃ (β : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Lp ℝ 2 (volume.restrict Ω)),
      β 0 = 0 ∧ v 0 = trivialEigenfunction Ω ∧ Orthonormal ℝ v ∧
      (∀ j : Fin (k + 1), IsNonlocalEigenpair J Ω (β j) (v j)) ∧
      (∀ (j : ℕ) (_ : 1 ≤ j) (hjk : j ≤ k),
        v ⟨j, by omega⟩ ∈ admissibleOrthoSet Ω (fun i : Fin j ↦ v ⟨i, by omega⟩) ∧
        β ⟨j, by omega⟩ = orthoRayleighSup J Ω (fun i : Fin j ↦ v ⟨i, by omega⟩)) ∧
      supContinuousSpectrum J Ω < β ⟨k, Nat.lt_succ_self k⟩ ∧
      (∀ (j : ℕ) (_ : 1 ≤ j) (hjk : j < k),
        β ⟨j + 1, by omega⟩ ≤ β ⟨j, by omega⟩) ∧
      β ⟨1, by have := hdom3.2.2.1; omega⟩ < β 0 := by
  have hΩ : IsBoundedOpenDomain Ω := hdom3.1
  have hk1 : 1 ≤ k := hdom3.2.2.1
  obtain ⟨hortho_gap, hprin_gap⟩ := spectral_gap_ortho_of_domainProperties3 hJ hdom3
  have hex_prefix : ∀ m ≤ k, ∃ (β : Fin (m + 1) → ℝ)
      (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)), ValidEigenPrefix J Ω m β v := by
    intro m hm
    induction m with
    | zero => exact ⟨_, _, validEigenPrefix_zero hΩ hJ⟩
    | succ m ih =>
      obtain ⟨β, v, hpre⟩ := ih (by omega)
      have hgap_m : supContinuousSpectrum J Ω < orthoRayleighSup J Ω v :=
        hortho_gap (m + 1) (by omega) hm v
      obtain ⟨β', v', _, _, hpre'⟩ := validEigenPrefix_step hn hΩ hJ hpre hgap_m
      exact ⟨β', v', hpre'⟩
  obtain ⟨β, v, hβ0, hv0, hortho, heig, hvar, hgt, hanti⟩ := hex_prefix k le_rfl
  refine ⟨β, v, hβ0, hv0, hortho, heig, hvar, hgt k hk1 le_rfl, hanti, ?_⟩
  rw [hβ0]
  have h1 := (hvar 1 le_rfl hk1).2
  have hprev1 : (fun i : Fin 1 ↦ v ⟨i, by omega⟩) = fun _ ↦ trivialEigenfunction Ω :=
    funext fun i ↦ by fin_cases i; exact hv0
  have hadm1 : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) =
      admissibleFirstSet Ω := by
    ext w; simp [inner_trivialEigenfunction_eq_zero_iff hΩ]
  have hsup1 : orthoRayleighSup J Ω (fun i : Fin 1 ↦ v ⟨i, by omega⟩) =
      principalRayleighSup J Ω := by
    rw [hprev1]
    change sSup (Set.range fun w : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) ↦
      ⟪nonlocalNeumannOp J Ω w.1, w.1⟫_ℝ) =
      sSup (Set.range fun w : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω w.1, w.1⟫_ℝ)
    rw [hadm1]
  rw [h1, hsup1]
  exact principalRayleighSup_lt_zero hΩ hconn hn hJ

/-- **Theorem 1.4 (Non-local Spectral Theorem, `\label{thm:spectral_theorem}`,
`main.tex:229-254`)**:
Assume that `J` satisfies Assumption 1.1 (`KernelProperties J`) and that the bounded connected open
domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) satisfies Assumption 1.2 (`DomainProperties1 J Ω`), Assumption 1.3
(`DomainProperties2 J Ω`), or Assumption 1.4 (`DomainProperties3 J Ω k` for some `k ≥ 1`). Then
there exists either:
- a maximal finite sequence of orthonormal eigenpairs `(β_j, v_j)_{j=0}^M` (`M ≥ 1`) with
  `-min_{x ∈ closure Ω} ∫_Ω J(x-y) dy = sup σ_c < β_M ≤ … ≤ β₁ < β₀ = 0` whose spectral gap
  closes at `M + 1`, or
- an infinite sequence of orthonormal eigenpairs `(β_j, v_j)_{j=0}^∞` satisfying
  `-min_{x ∈ closure Ω} ∫_Ω J(x-y) dy = sup σ_c < β_j` and `β_{j+1} ≤ β_j` for all `j ≥ 1`,
  `β₁ < β₀ = 0`, and `lim_{j → ∞} β_j = sup σ_c`. -/
theorem nonlocal_spectral_theorem {n : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hconn : IsConnected Ω) (hJ : KernelProperties J)
    (hdom : DomainProperties1 J Ω ∨ DomainProperties2 J Ω ∨ ∃ k ≥ 1, DomainProperties3 J Ω k) :
    (∃ (M : ℕ) (hM : 1 ≤ M) (β : Fin (M + 1) → ℝ)
        (v : Fin (M + 1) → Lp ℝ 2 (volume.restrict Ω)),
      β 0 = 0 ∧ v 0 = trivialEigenfunction Ω ∧ Orthonormal ℝ v ∧
      (∀ j : Fin (M + 1), IsNonlocalEigenpair J Ω (β j) (v j)) ∧
      (∀ (j : ℕ) (_ : 1 ≤ j) (hjM : j ≤ M),
        v ⟨j, by omega⟩ ∈ admissibleOrthoSet Ω (fun i : Fin j ↦ v ⟨i, by omega⟩) ∧
        β ⟨j, by omega⟩ = orthoRayleighSup J Ω (fun i : Fin j ↦ v ⟨i, by omega⟩)) ∧
      -minLocalPotential J Ω = supContinuousSpectrum J Ω ∧
      supContinuousSpectrum J Ω < β ⟨M, Nat.lt_succ_self M⟩ ∧
      (∀ (j : ℕ) (_ : 1 ≤ j) (hjM : j < M),
        β ⟨j + 1, by omega⟩ ≤ β ⟨j, by omega⟩) ∧
      β ⟨1, by omega⟩ < β 0 ∧
      orthoRayleighSup J Ω v ≤ supContinuousSpectrum J Ω) ∨
    (∃ (β : ℕ → ℝ) (v : ℕ → Lp ℝ 2 (volume.restrict Ω)),
      β 0 = 0 ∧ v 0 = trivialEigenfunction Ω ∧ Orthonormal ℝ v ∧
      (∀ j : ℕ, IsNonlocalEigenpair J Ω (β j) (v j)) ∧
      (∀ (j : ℕ), 1 ≤ j →
        v j ∈ admissibleOrthoSet Ω (fun i : Fin j ↦ v i) ∧
        β j = orthoRayleighSup J Ω (fun i : Fin j ↦ v i)) ∧
      -minLocalPotential J Ω = supContinuousSpectrum J Ω ∧
      (∀ (j : ℕ), 1 ≤ j → supContinuousSpectrum J Ω < β j) ∧
      (∀ (j : ℕ), 1 ≤ j → β (j + 1) ≤ β j) ∧
      β 1 < β 0 ∧
      Filter.Tendsto β Filter.atTop (nhds (supContinuousSpectrum J Ω))) := by
  have hΩ : IsBoundedOpenDomain Ω := by
    rcases hdom with h1 | h2 | ⟨_, _, h3⟩
    · exact h1.1
    · exact h2.1
    · exact h3.1
  have hgap1 : supContinuousSpectrum J Ω < principalRayleighSup J Ω := by
    rcases hdom with h1 | h2 | ⟨_, _, h3⟩
    · exact spectral_gap_of_domainProperties1 hJ h1
    · exact spectral_gap_of_domainProperties2 hJ h2
    · exact (spectral_gap_ortho_of_domainProperties3 hJ h3).2
  have hsup_eq_neg : -minLocalPotential J Ω = supContinuousSpectrum J Ω :=
    (supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous).symm
  let P : ℕ → Prop := fun m ↦ ∀ (β : Fin (m + 1) → ℝ)
    (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)),
    ValidEigenPrefix J Ω m β v → supContinuousSpectrum J Ω < orthoRayleighSup J Ω v
  have hP0 : P 0 := by
    intro β v hpre
    have hv0 : v = fun _ : Fin 1 ↦ trivialEigenfunction Ω :=
      funext fun i ↦ by fin_cases i; exact hpre.2.1
    have hadm0 : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) =
        admissibleFirstSet Ω := by
      ext w; simp [inner_trivialEigenfunction_eq_zero_iff hΩ]
    have hsup0 : orthoRayleighSup J Ω v = principalRayleighSup J Ω := by
      rw [hv0]
      change sSup (Set.range fun w : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) ↦
        ⟪nonlocalNeumannOp J Ω w.1, w.1⟫_ℝ) =
        sSup (Set.range fun w : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω w.1, w.1⟫_ℝ)
      rw [hadm0]
    rwa [hsup0]
  have hbeta1_lt : ∀ {m : ℕ} (hm : 1 ≤ m) {β : Fin (m + 1) → ℝ}
      {v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)},
      ValidEigenPrefix J Ω m β v → β ⟨1, by omega⟩ < β 0 := by
    intro m hm β v hpre
    rw [hpre.1]
    have h1 := (hpre.2.2.2.2.1 1 le_rfl hm).2
    have hprev1 : (fun i : Fin 1 ↦ v ⟨i, by omega⟩) = fun _ ↦ trivialEigenfunction Ω :=
      funext fun i ↦ by fin_cases i; exact hpre.2.1
    have hadm1 : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) =
        admissibleFirstSet Ω := by
      ext w; simp [inner_trivialEigenfunction_eq_zero_iff hΩ]
    have hsup1 : orthoRayleighSup J Ω (fun i : Fin 1 ↦ v ⟨i, by omega⟩) =
        principalRayleighSup J Ω := by
      rw [hprev1]
      change sSup (Set.range fun w : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) ↦
        ⟪nonlocalNeumannOp J Ω w.1, w.1⟫_ℝ) =
        sSup (Set.range fun w : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω w.1, w.1⟫_ℝ)
      rw [hadm1]
    rw [h1, hsup1]
    exact principalRayleighSup_lt_zero hΩ hconn hn hJ
  by_cases hall : ∀ m : ℕ, P m
  · right
    let buildPrefix : (m : ℕ) →
        Σ' (β : Fin (m + 1) → ℝ) (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)),
          ValidEigenPrefix J Ω m β v :=
      Nat.rec ⟨_, _, validEigenPrefix_zero hΩ hJ⟩ fun m prev ↦
        stepPrefix hn hΩ hJ prev (hall m prev.1 prev.2.1 prev.2.2)
    have hcompat : ∀ (m : ℕ) (i : Fin (m + 1)),
        (buildPrefix (m + 1)).1 (Fin.castSucc i) = (buildPrefix m).1 i ∧
        (buildPrefix (m + 1)).2.1 (Fin.castSucc i) = (buildPrefix m).2.1 i := fun m i ↦
      stepPrefix_castSucc hn hΩ hJ (buildPrefix m)
        (hall m (buildPrefix m).1 (buildPrefix m).2.1 (buildPrefix m).2.2) i
    let β_inf : ℕ → ℝ := fun j ↦ (buildPrefix j).1 (Fin.last j)
    let v_inf : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun j ↦ (buildPrefix j).2.1 (Fin.last j)
    have hagree : ∀ (m : ℕ) (i : Fin (m + 1)),
        (buildPrefix m).1 i = β_inf i ∧ (buildPrefix m).2.1 i = v_inf i := by
      intro m
      induction m with
      | zero =>
        intro i; fin_cases i; exact ⟨rfl, rfl⟩
      | succ m ih =>
        intro i
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · exact ⟨rfl, rfl⟩
        · have h1 := hcompat m i₀
          have h2 := ih i₀
          simp only [Fin.val_castSucc]
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    have hβ0 : β_inf 0 = 0 := (buildPrefix 0).2.2.1
    have hv0 : v_inf 0 = trivialEigenfunction Ω := (buildPrefix 0).2.2.2.1
    have hortho : Orthonormal ℝ v_inf := by
      rw [orthonormal_iff_ite]
      intro i j
      let m := max i j
      have hi : i < m + 1 := Nat.lt_succ_of_le (le_max_left i j)
      have hj : j < m + 1 := Nat.lt_succ_of_le (le_max_right i j)
      rw [← (hagree m ⟨i, hi⟩).2, ← (hagree m ⟨j, hj⟩).2]
      have horth_m := orthonormal_iff_ite.mp (buildPrefix m).2.2.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Fin.mk.injEq] at horth_m
      exact horth_m
    have heig : ∀ j : ℕ, IsNonlocalEigenpair J Ω (β_inf j) (v_inf j) := fun j ↦
      (buildPrefix j).2.2.2.2.2.1 (Fin.last j)
    have hvar : ∀ (j : ℕ) (hj1 : 1 ≤ j),
        v_inf j ∈ admissibleOrthoSet Ω (fun i : Fin j ↦ v_inf i) ∧
        β_inf j = orthoRayleighSup J Ω (fun i : Fin j ↦ v_inf i) := by
      intro j hj1
      have hprev_eq : (fun i : Fin j ↦ (buildPrefix j).2.1 ⟨i, by omega⟩) =
          fun i : Fin j ↦ v_inf i :=
        funext fun i ↦ (hagree j ⟨i, by omega⟩).2
      have hv_eq : (buildPrefix j).2.1 ⟨j, Nat.lt_succ_self j⟩ = v_inf j := rfl
      have hβ_eq : (buildPrefix j).1 ⟨j, Nat.lt_succ_self j⟩ = β_inf j := rfl
      have h1 := (buildPrefix j).2.2.2.2.2.2.1 j hj1 le_rfl
      rwa [hprev_eq, hv_eq, hβ_eq] at h1
    have hgt : ∀ (j : ℕ) (hj1 : 1 ≤ j), supContinuousSpectrum J Ω < β_inf j := fun j hj1 ↦
      (buildPrefix j).2.2.2.2.2.2.2.1 j hj1 le_rfl
    have hanti : ∀ (j : ℕ) (hj1 : 1 ≤ j), β_inf (j + 1) ≤ β_inf j := by
      intro j hj1
      have h1 := (buildPrefix (j + 1)).2.2.2.2.2.2.2.2 j hj1 (Nat.lt_succ_self j)
      have hlast : (buildPrefix (j + 1)).1 ⟨j + 1, by omega⟩ = β_inf (j + 1) := rfl
      have hprev : (buildPrefix (j + 1)).1 ⟨j, by omega⟩ = β_inf j :=
        (hagree (j + 1) ⟨j, by omega⟩).1
      rwa [hlast, hprev] at h1
    have hβ1_lt : β_inf 1 < β_inf 0 := by
      have h1 := hbeta1_lt (m := 1) le_rfl (buildPrefix 1).2.2
      have hlast : (buildPrefix 1).1 ⟨1, by omega⟩ = β_inf 1 := rfl
      have hzero : (buildPrefix 1).1 0 = β_inf 0 := (hagree 1 0).1
      rwa [hlast, hzero] at h1
    exact ⟨β_inf, v_inf, hβ0, hv0, hortho, heig, hvar, hsup_eq_neg, hgt, hanti, hβ1_lt,
      tendsto_eigenvalues_supContinuousSpectrum_of_infinite hΩ hJ hortho heig hgt hanti⟩
  · left
    classical
    have hex_not : ∃ m : ℕ, ¬ P m := not_forall.mp hall
    let M : ℕ := Nat.find hex_not
    have hnot_PM : ¬ P M := Nat.find_spec hex_not
    have hM_ne_zero : M ≠ 0 := fun h0 ↦ hnot_PM (h0 ▸ hP0)
    have hM_ge_one : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_ne_zero
    have hP_lt : ∀ m < M, P m := fun m hm ↦ not_not.mp (Nat.find_min hex_not hm)
    have hex_prefix : ∀ m ≤ M, ∃ (β : Fin (m + 1) → ℝ)
        (v : Fin (m + 1) → Lp ℝ 2 (volume.restrict Ω)), ValidEigenPrefix J Ω m β v := by
      intro m hm
      induction m with
      | zero => exact ⟨_, _, validEigenPrefix_zero hΩ hJ⟩
      | succ m ih =>
        obtain ⟨β, v, hpre⟩ := ih (by omega)
        obtain ⟨β', v', _, _, hpre'⟩ :=
          validEigenPrefix_step hn hΩ hJ hpre (hP_lt m (by omega) β v hpre)
        exact ⟨β', v', hpre'⟩
    have hex_bad : ∃ (β : Fin (M + 1) → ℝ) (v : Fin (M + 1) → Lp ℝ 2 (volume.restrict Ω)),
        ValidEigenPrefix J Ω M β v ∧ orthoRayleighSup J Ω v ≤ supContinuousSpectrum J Ω := by
      by_contra hno
      push Not at hno
      exact hnot_PM fun β v hpre ↦ hno β v hpre
    obtain ⟨β, v, hpre, hclose⟩ := hex_bad
    have hβ1_lt := hbeta1_lt hM_ge_one hpre
    rcases hpre with ⟨hβ0, hv0, hortho, heig, hvar, hgt, hanti⟩
    exact ⟨M, hM_ge_one, β, v, hβ0, hv0, hortho, heig, hvar, hsup_eq_neg,
      hgt M hM_ge_one le_rfl, hanti, hβ1_lt, hclose⟩

/-- Counterexample lemma for the missing minus sign in `main.tex:177` (Theorem 1.1,
`\label{thm:beta1_bounds}`): for every kernel `J` satisfying Assumption 1.1 and every bounded
connected open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), `max_{x ∈ closure Ω} b(x) > 0 > β₁`, so
`max_{x ∈ closure Ω} b(x) ≤ β₁` does not hold. -/
theorem not_max_localPotential_le_principalRayleighSup {n : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hconn : IsConnected Ω) (hJ : KernelProperties J) :
    ¬ (sSup (localPotential J Ω '' closure Ω) ≤ principalRayleighSup J Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp
    (hJ.continuous.continuousAt (x := (0 : ESpace n))) (J 0 / 2) (by linarith [hJ.pos_zero])
  let U := Metric.ball x₀ δ ∩ Ω
  have hUopen : IsOpen U := Metric.isOpen_ball.inter hΩ.isOpen
  have hUne : U.Nonempty := ⟨x₀, Metric.mem_ball_self hδpos, hx₀⟩
  have hUpos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hUopen.measure_pos volume hUne).ne'
      ((measure_mono inter_subset_right).trans_lt hΩ.volume_lt_top).ne
  have hint_J : IntegrableOn (fun y ↦ J (x₀ - y)) Ω volume :=
    ((hJ.continuous.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hloc_pos : 0 < localPotential J Ω x₀ := by
    have hsub : ∫ y in U, (J 0 / 2) ≤ ∫ y in U, J (x₀ - y) := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := ((measure_mono inter_subset_right).trans_lt
          hΩ.volume_lt_top).ne))
        (hint_J.mono_set inter_subset_right) hUopen.measurableSet fun y hy ↦ ?_
      have hdist : dist (x₀ - y) 0 < δ := by
        rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hy.1
      linarith [(abs_lt.mp (hδball hdist)).1, hJ.pos_zero]
    have hmono := setIntegral_mono_set (s := U) (t := Ω) hint_J (ae_of_all _ fun _ ↦ hJ.nonneg _)
      (ae_subset.mpr (by rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]))
    rw [integral_const, smul_eq_mul] at hsub
    simp only [Measure.real, Measure.restrict_apply_univ] at hsub
    have hJ0pos : 0 < J 0 / 2 := by linarith [hJ.pos_zero]
    change 0 < ∫ y in Ω, J (x₀ - y)
    linarith [mul_pos hUpos hJ0pos]
  have hbdd : BddAbove (localPotential J Ω '' closure Ω) :=
    (hΩ.isCompact_closure.image (continuous_localPotential hΩ hJ.continuous)).bddAbove
  have hmax_pos : 0 < sSup (localPotential J Ω '' closure Ω) :=
    lt_of_lt_of_le hloc_pos (le_csSup hbdd ⟨x₀, subset_closure hx₀, rfl⟩)
  have hbeta1_neg : principalRayleighSup J Ω < 0 :=
    principalRayleighSup_lt_zero hΩ hconn hn hJ
  linarith

/-- Explicit 1D exponential-kernel counterexample to `max_{x ∈ closure Ω} b(x) ≤ β₁ < 0`
(`main.tex:177`) on `Ω = (-1, 1)` with `J(z) = C e^{-|z|}`. -/
theorem erratum_line177_counterexample_exp1D :
    ∃ (C : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      0 < C ∧ IsBoundedOpenDomain Ω ∧ IsConnected Ω ∧
      KernelProperties (generalizedExpKernel 1 1 C) ∧
      ¬ (sSup (localPotential (generalizedExpKernel 1 1 C) Ω '' closure Ω) ≤
          principalRayleighSup (generalizedExpKernel 1 1 C) Ω) := by
  obtain ⟨C, hC, hJ⟩ := exists_generalizedExpKernel_normalized zero_lt_one zero_lt_one
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  have hΩ : IsBoundedOpenDomain Ω :=
    ⟨Metric.isOpen_ball, Metric.isBounded_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
  have hconn : IsConnected Ω :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact ⟨C, Ω, hC, hΩ, hconn, hJ,
    not_max_localPotential_le_principalRayleighSup le_rfl hΩ hconn hJ⟩

end MainTheorems

end Papers.arxiv_2605_25154
