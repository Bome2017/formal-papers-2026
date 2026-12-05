module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383. Original
paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs

import PaperLib.Probability.SpinGlassConformalKPZ.GaussianPoincare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Zero-Field Lipschitz Continuity and High-Temperature Replica Symmetry (`arXiv:2602.04383v1`)

Formalizes the zero-field temperature-continuity and high-temperature replica-symmetry ingredients
used in Section 2 (`The_generalized_AT-line.tex`, lines 538–551,
`arXiv:2602.04383v1`) to establish positivity of the critical inverse temperature $\beta_c > 0$ and
continuity of the limiting free energy at $\beta_c$:

1. **Uniform Lipschitz continuity in $\beta$ at $h = 0$**:
   `lipschitzWith_paperParisiInf_zero_field` and `continuous_paperParisiInf_zero_field` show that
   $\beta \mapsto \inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0)$ is globally Lipschitz on $\mathbb{R}$
   with Lipschitz constant $\sqrt{2 \log 2 \cdot \xi_0(1)}$, proved via uniform finite-volume
   log-partition perturbation bounds and exponential Gaussian maximum estimates.
2. **High-temperature zero-field replica symmetry ($\beta^2 \xi_0(1) \le 1/4$)**:
   `paperParisiInf_eq_rsZero_of_high_temp`, `isUniqueMinimizer_parisiDiracZero_of_high_temp`, and
   `mem_rsRegion_zero_field_of_high_temp` prove that whenever $\beta^2 \xi_0(1) \le 1/4$, the
   limiting free energy equals the annealed value $\frac{1}{2}\beta^2 \xi_0(1)$ and (for
   $\beta \ne 0$, $\xi_0(1) > 0$) $(\beta, 0) \in \mathrm{RS}$ with unique minimizer $\delta_0$,
   via the Gaussian Poincaré variance bound (`variance_logSumExp_linear_le`), second-moment
   Gaussian linearization, Paley–Zygmund lower tail bounds, and Chebyshev concentration.

## Main declarations

- `Papers.arxiv_2602_04383.lipschitzWith_paperParisiInf_zero_field`,
  `Papers.arxiv_2602_04383.continuous_paperParisiInf_zero_field`.
- `Papers.arxiv_2602_04383.paperParisiInf_eq_rsZero_of_high_temp`,
  `Papers.arxiv_2602_04383.isUniqueMinimizer_parisiDiracZero_of_high_temp`,
  `Papers.arxiv_2602_04383.mem_rsRegion_zero_field_of_high_temp`,
  `Papers.arxiv_2602_04383.exists_pos_mem_rsRegion_zero_field`,
  `Papers.arxiv_2602_04383.paperParisiInf_eq_rsZero_of_isLUB`.

## Source correspondence

- `The_generalized_AT-line.tex` (`arXiv:2602.04383`):
  - Section 2 (lines 538–551): positivity of $\beta_c$, continuity of
    $\beta \mapsto \lim_{N \to \infty} F_N(\beta, 0)$, and replica symmetry at $\beta_c$.
-/

@[expose] public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Uniform Lipschitz Continuity of `β ↦ paperParisiInf c β 0` -/

section ZeroFieldLipschitz

private noncomputable def canonDisorderMeasure (N : ℕ) :
    Measure (PSpinCouplingIndex N → ℝ) :=
  Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)

private def canonDisorderField (N : ℕ) (idx : PSpinCouplingIndex N)
    (ω : PSpinCouplingIndex N → ℝ) : ℝ :=
  ω idx

private lemma isStandardGaussianDisorder_canon (N : ℕ) :
    IsStandardGaussianDisorder (canonDisorderMeasure N) (canonDisorderField N) :=
  isStandardGaussianDisorder_infinitePi N

private lemma integrable_sup_scaled_pSpinHamiltonian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (δ : ℝ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω)) P := by
  classical
  have := hdis.1
  have hintH (σ : Fin N → Bool) :
      Integrable (fun ω ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω) P := by
    have hlaw := hasLaw_pSpinHamiltonian hc.isAdmissiblePSpinWeights_sqrt hdis σ
    have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
        (gaussianReal 0 (((N : ℝ) * pSpinCovSeries (pSpinWeight c) 1).toNNReal)) :=
      memLp_id_gaussianReal 2
    rw [← hlaw.map_eq] at hm2
    have hmH : MemLp (pSpinHamiltonian (pSpinWeight c) g σ) 2 P := by
      simpa using hm2.comp_of_map hlaw.aemeasurable
    exact (hmH.integrable one_le_two).const_mul δ
  have hsup : ∀ (s : Finset (Fin N → Bool)) (hs : s.Nonempty),
      Integrable (fun ω ↦ s.sup' hs fun σ ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω) P := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hintH a
    | cons a t hat hne ih =>
      have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
          (fun σ ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω)) =
          fun ω ↦ (δ * pSpinHamiltonian (pSpinWeight c) g a ω) ⊔
            t.sup' hne (fun σ ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω) := by
        ext ω; exact Finset.sup'_cons hne _
      rw [heq]; exact (hintH a).sup ih
  exact hsup Finset.univ Finset.univ_nonempty

private lemma integral_sup_scaled_pSpinHamiltonian_le {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (δ : ℝ) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω) ∂P ≤
      |δ| * (N : ℝ) * Real.sqrt (2 * Real.log 2 * xi0 c 1) := by
  have := hdis.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hadm := hc.isAdmissiblePSpinWeights_sqrt
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  · rcases (xi0_nonneg (c := c) zero_le_one).eq_or_lt with hxi0 | hxipos
    · have hae0 : ∀ σ : Fin N → Bool,
          (fun ω ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω) =ᵐ[P] 0 := fun σ ↦ by
        have hlaw := hasLaw_pSpinHamiltonian hadm hdis σ
        have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
            (gaussianReal 0 (((N : ℝ) * pSpinCovSeries (pSpinWeight c) 1).toNNReal)) :=
          memLp_id_gaussianReal 2
        rw [← hlaw.map_eq] at hm2
        have hmH : MemLp (pSpinHamiltonian (pSpinWeight c) g σ) 2 P := by
          simpa using hm2.comp_of_map hlaw.aemeasurable
        have hsq : ∫ ω, (pSpinHamiltonian (pSpinWeight c) g σ ω) ^ 2 ∂P = 0 := by
          rw [integral_pSpinHamiltonian_sq hadm hdis σ, ← xi0_def, ← hxi0, mul_zero]
        have h0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hmH.integrable_sq).mp hsq
        filter_upwards [h0] with ω hω
        simp [sq_eq_zero_iff.mp hω]
      have haeSup : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω)) =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ σ : Fin N → Bool,
            δ * pSpinHamiltonian (pSpinWeight c) g σ ω = 0 :=
          ae_all_iff.mpr hae0
        filter_upwards [hall] with ω hω
        simp [hω]
      rw [integral_congr_ae haeSup, ← hxi0]
      simp
    · set ξ₁ : ℝ := xi0 c 1
      let t : ℝ := Real.sqrt (2 * Real.log 2 / (δ ^ 2 * ξ₁))
      have htpos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      let M : ℝ := (2 : ℝ) ^ N * Real.exp ((t ^ 2 / 2) * ((N : ℝ) * (δ ^ 2 * ξ₁)))
      have hMpos : 0 < M := by positivity
      let S : Ω → ℝ := fun ω ↦
        ∑ σ : Fin N → Bool, Real.exp ((t * δ) * pSpinHamiltonian (pSpinWeight c) g σ ω)
      have hSpos (ω : Ω) : 0 < S ω :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hintS : Integrable S P :=
        integrable_finsetSum Finset.univ fun σ _ ↦
          integrable_exp_mul_pSpinHamiltonian hadm hdis (t * δ) σ
      have hint_sup := integrable_sup_scaled_pSpinHamiltonian hc hdis δ
      have hpw (ω : Ω) :
          t * (Finset.univ.sup' Finset.univ_nonempty
              (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω)) -
            Real.log M ≤ S ω / M - 1 := by
        obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω)
        rw [hσ₀]
        have hleS : Real.exp (t * (δ * pSpinHamiltonian (pSpinWeight c) g σ₀ ω)) ≤ S ω := by
          rw [← mul_assoc]
          exact Finset.single_le_sum
            (f := fun σ ↦ Real.exp ((t * δ) * pSpinHamiltonian (pSpinWeight c) g σ ω))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
        have hlog : t * (δ * pSpinHamiltonian (pSpinWeight c) g σ₀ ω) - Real.log M ≤
            Real.log (S ω / M) := by
          rw [Real.log_div (hSpos ω).ne' hMpos.ne', sub_le_sub_iff_right]
          exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hleS)
        exact hlog.trans (Real.log_le_sub_one_of_pos (div_pos (hSpos ω) hMpos))
      have hint_lhs : Integrable (fun ω ↦ t * (Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω)) -
            Real.log M) P :=
        (hint_sup.const_mul t).sub (integrable_const _)
      have hint_rhs : Integrable (fun ω ↦ S ω / M - 1) P :=
        (hintS.div_const M).sub (integrable_const 1)
      have hmono := integral_mono hint_lhs hint_rhs hpw
      have hsumS : ∫ ω, S ω ∂P = M := by
        simp_rw [S]
        rw [integral_finsetSum Finset.univ fun σ _ ↦
          integrable_exp_mul_pSpinHamiltonian hadm hdis (t * δ) σ]
        simp_rw [integral_exp_mul_pSpinHamiltonian hadm hdis (t * δ), ← xi0_def]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          nsmul_eq_mul]
        dsimp only [M, ξ₁]
        congr 1
        · simp
        · congr 1; ring
      rw [integral_sub (hint_sup.const_mul t) (integrable_const _), integral_const_mul,
        integral_sub (hintS.div_const M) (integrable_const 1), integral_div, hsumS,
        div_self hMpos.ne', integral_const, integral_const, probReal_univ, one_smul, one_smul,
        sub_self] at hmono
      have htsq : t ^ 2 = 2 * Real.log 2 / (δ ^ 2 * ξ₁) :=
        Real.sq_sqrt (by positivity)
      have hlogM : Real.log M = 2 * (N : ℝ) * Real.log 2 := by
        dsimp only [M]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, htsq]
        have hne : δ ^ 2 * ξ₁ ≠ 0 := by positivity
        field_simp [hne]
        ring
      have hbound : t * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin N → Bool ↦ δ * pSpinHamiltonian (pSpinWeight c) g σ ω) ∂P ≤
          2 * (N : ℝ) * Real.log 2 := by
        linarith
      rw [← le_div_iff₀' htpos] at hbound
      refine hbound.trans_eq ?_
      have hsqrt_eq : t = Real.sqrt (2 * Real.log 2) / (|δ| * Real.sqrt ξ₁) := by
        dsimp only [t]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]
      rw [hsqrt_eq]
      have hrt : Real.sqrt (2 * Real.log 2 * ξ₁) = Real.sqrt (2 * Real.log 2) * Real.sqrt ξ₁ :=
        Real.sqrt_mul (by positivity) ξ₁
      have hne1 : Real.sqrt (2 * Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : |δ| ≠ 0 := abs_ne_zero.mpr hδ
      have hne3 : Real.sqrt ξ₁ ≠ 0 := (Real.sqrt_pos.mpr hxipos).ne'
      calc 2 * (N : ℝ) * Real.log 2 / (Real.sqrt (2 * Real.log 2) / (|δ| * Real.sqrt ξ₁))
          = |δ| * (N : ℝ) * (2 * Real.log 2 / Real.sqrt (2 * Real.log 2)) * Real.sqrt ξ₁ := by
            field_simp [hne1, hne2, hne3]
        _ = |δ| * (N : ℝ) * Real.sqrt (2 * Real.log 2) * Real.sqrt ξ₁ := by rw [Real.div_sqrt]
        _ = |δ| * (N : ℝ) * Real.sqrt (2 * Real.log 2 * ξ₁) := by rw [hrt]; ring

private lemma paperFreeEnergy_zero_field_sub_le {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (β₁ β₂ : ℝ) :
    paperFreeEnergy P c g β₁ 0 - paperFreeEnergy P c g β₂ 0 ≤
      |β₁ - β₂| * Real.sqrt (2 * Real.log 2 * xi0 c 1) := by
  have := hdis.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [paperFreeEnergy_eq_pSpinFreeEnergy_sub_log_two hN hc hdis β₁ 0,
    paperFreeEnergy_eq_pSpinFreeEnergy_sub_log_two hN hc hdis β₂ 0, sub_sub_sub_cancel_right]
  rw [← integral_pSpinRandomFreeEnergy, ← integral_pSpinRandomFreeEnergy]
  have hi1 : Integrable (pSpinRandomFreeEnergy (scaledPSpinWeight c β₁) g 0) P :=
    (integrable_log_pSpinPartition_of_admissible
      (hc.isAdmissiblePSpinWeights_mul_sqrt β₁) hdis 0).const_mul _
  have hi2 : Integrable (pSpinRandomFreeEnergy (scaledPSpinWeight c β₂) g 0) P :=
    (integrable_log_pSpinPartition_of_admissible
      (hc.isAdmissiblePSpinWeights_mul_sqrt β₂) hdis 0).const_mul _
  have hint_sup := (integrable_sup_scaled_pSpinHamiltonian hc hdis (β₁ - β₂)).const_mul
    (1 / (N : ℝ))
  have hpw (ω : Ω) :
      pSpinRandomFreeEnergy (scaledPSpinWeight c β₁) g 0 ω -
        pSpinRandomFreeEnergy (scaledPSpinWeight c β₂) g 0 ω ≤
      (1 / (N : ℝ)) * Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Fin N → Bool ↦ (β₁ - β₂) * pSpinHamiltonian (pSpinWeight c) g σ ω) := by
    set S := Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Fin N → Bool ↦ (β₁ - β₂) * pSpinHamiltonian (pSpinWeight c) g σ ω)
    have hZ : pSpinPartition (scaledPSpinWeight c β₁) g 0 ω ≤
        pSpinPartition (scaledPSpinWeight c β₂) g 0 ω * Real.exp S := by
      simp_rw [pSpinPartition_def, zero_mul, add_zero, Finset.sum_mul]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs1 : pSpinHamiltonian (scaledPSpinWeight c β₁) g σ ω =
          β₁ * pSpinHamiltonian (pSpinWeight c) g σ ω :=
        pSpinHamiltonian_smul β₁ (pSpinWeight c) g σ ω
      have hs2 : pSpinHamiltonian (scaledPSpinWeight c β₂) g σ ω =
          β₂ * pSpinHamiltonian (pSpinWeight c) g σ ω :=
        pSpinHamiltonian_smul β₂ (pSpinWeight c) g σ ω
      have hle : (β₁ - β₂) * pSpinHamiltonian (pSpinWeight c) g σ ω ≤ S :=
        Finset.le_sup' (f := fun τ ↦ (β₁ - β₂) * pSpinHamiltonian (pSpinWeight c) g τ ω)
          (Finset.mem_univ σ)
      linarith
    have hlog := (Real.log_le_log (pSpinPartition_pos _ _ _ _) hZ).trans_eq
      ((Real.log_mul (pSpinPartition_pos _ _ _ _).ne' (Real.exp_pos _).ne').trans
        (by rw [Real.log_exp]))
    rw [pSpinRandomFreeEnergy_def, pSpinRandomFreeEnergy_def, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← integral_sub hi1 hi2]
  refine (integral_mono (hi1.sub hi2) hint_sup hpw).trans ?_
  rw [integral_const_mul]
  have hsup_le := integral_sup_scaled_pSpinHamiltonian_le hN hc hdis (β₁ - β₂)
  calc (1 / (N : ℝ)) * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin N → Bool ↦ (β₁ - β₂) * pSpinHamiltonian (pSpinWeight c) g σ ω) ∂P
      ≤ (1 / (N : ℝ)) * (|β₁ - β₂| * (N : ℝ) * Real.sqrt (2 * Real.log 2 * xi0 c 1)) :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)
    _ = |β₁ - β₂| * Real.sqrt (2 * Real.log 2 * xi0 c 1) := by
        field_simp [hNpos.ne']

/-- Uniform Lipschitz continuity of $\beta \mapsto \inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0)$
on $\mathbb{R}$ with constant $\sqrt{2 \log 2 \cdot \xi_0(1)}$. -/
theorem lipschitzWith_paperParisiInf_zero_field {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    LipschitzWith (Real.sqrt (2 * Real.log 2 * xi0 c 1)).toNNReal
      (fun β : ℝ ↦ paperParisiInf c β 0) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro β₁ β₂
  let L : ℝ := Real.sqrt (2 * Real.log 2 * xi0 c 1)
  have hL_coe : ((Real.sqrt (2 * Real.log 2 * xi0 c 1)).toNNReal : ℝ) = L :=
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have ht1 := tendsto_paperFreeEnergy_eq_paperParisiInf.{0} hc β₁ 0
    (fun N ↦ PSpinCouplingIndex N → ℝ) canonDisorderMeasure canonDisorderField
    (fun N _ ↦ isStandardGaussianDisorder_canon N)
  have ht2 := tendsto_paperFreeEnergy_eq_paperParisiInf.{0} hc β₂ 0
    (fun N ↦ PSpinCouplingIndex N → ℝ) canonDisorderMeasure canonDisorderField
    (fun N _ ↦ isStandardGaussianDisorder_canon N)
  have hlim : Tendsto (fun N : ℕ ↦
      |paperFreeEnergy (canonDisorderMeasure N) c (canonDisorderField N) β₁ 0 -
        paperFreeEnergy (canonDisorderMeasure N) c (canonDisorderField N) β₂ 0|)
      atTop (𝓝 |paperParisiInf c β₁ 0 - paperParisiInf c β₂ 0|) :=
    (ht1.sub ht2).abs
  have hev : ∀ᶠ N : ℕ in atTop,
      |paperFreeEnergy (canonDisorderMeasure N) c (canonDisorderField N) β₁ 0 -
        paperFreeEnergy (canonDisorderMeasure N) c (canonDisorderField N) β₂ 0| ≤
      L * |β₁ - β₂| := by
    refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hdis := isStandardGaussianDisorder_canon N
    rw [abs_le, mul_comm L]
    refine ⟨?_, paperFreeEnergy_zero_field_sub_le hN hc hdis β₁ β₂⟩
    have hrev := paperFreeEnergy_zero_field_sub_le hN hc hdis β₂ β₁
    rw [abs_sub_comm] at hrev
    linarith
  simpa [Real.dist_eq, hL_coe] using le_of_tendsto_of_tendsto hlim tendsto_const_nhds hev

/-- Continuity of $\beta \mapsto \inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0)$ on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_paperParisiInf_zero_field {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) :
    Continuous (fun β : ℝ ↦ paperParisiInf c β 0) :=
  (lipschitzWith_paperParisiInf_zero_field hc).continuous

end ZeroFieldLipschitz

/-! ### Part 2: High-Temperature Replica Symmetry at Zero Field (`β^2 * xi0 c 1 ≤ 1 / 4`) -/

section HighTempZeroFieldRS

private abbrev TruncPSpinIndex (P N : ℕ) : Type := Σ k : Fin P, (Fin (k.1 + 2) → Fin N)

private def truncEmbed {P N : ℕ} (p : TruncPSpinIndex P N) : PSpinCouplingIndex N :=
  ⟨p.1.1, p.2⟩

private lemma injective_truncEmbed (P N : ℕ) :
    Function.Injective (truncEmbed (P := P) (N := N)) := by
  rintro ⟨⟨k₁, hk₁⟩, idx₁⟩ ⟨⟨k₂, hk₂⟩, idx₂⟩ h
  obtain ⟨rfl, hidx⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hidx
  rfl

private noncomputable def truncCoeff (c : ℕ → ℝ) (β : ℝ) (P N : ℕ)
    (p : TruncPSpinIndex P N) (σ : Fin N → Bool) : ℝ :=
  (scaledPSpinWeight c β (p.1.1 + 2) / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
    ∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))

private lemma pSpinHamiltonian_eq_trunc_sum {c : ℕ → ℝ}
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) (β : ℝ) (N : ℕ) (σ : Fin N → Bool)
    (ω : PSpinCouplingIndex N → ℝ) :
    pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ ω =
      ∑ p : TruncPSpinIndex P N, ω (truncEmbed p) * truncCoeff c β P N p σ := by
  rw [pSpinHamiltonian_def]
  have htsum : ∑' k : ℕ, pSpinTerm (scaledPSpinWeight c β) (canonDisorderField N) k σ ω =
      ∑ k ∈ Finset.range P, pSpinTerm (scaledPSpinWeight c β) (canonDisorderField N) k σ ω := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hge : P ≤ k + 2 := by
      have : ¬ k < P := by simpa using hk
      omega
    simp [pSpinTerm_def, scaledPSpinWeight_def, hP (k + 2) hge]
  rw [htsum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pSpinTerm_def, canonDisorderField, truncCoeff, truncEmbed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

private lemma truncCoeff_norm_sq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (P : ℕ) (p : TruncPSpinIndex P N) :
    ‖truncCoeff c β P N p‖ ^ 2 = (β ^ 2 * c (p.1.1 + 2)) / (N : ℝ) ^ (p.1.1 + 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
  let val : ℝ := |scaledPSpinWeight c β (p.1.1 + 2)| / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)
  have habs (σ : Fin N → Bool) : ‖truncCoeff c β P N p σ‖ = val := by
    rw [Real.norm_eq_abs, truncCoeff, abs_mul, abs_div, abs_of_pos hden_pos,
      Finset.abs_prod]
    simp [abs_isingSpin, val]
  have hnorm : ‖truncCoeff c β P N p‖ = val := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun σ ↦ (habs σ).le
    · let σ₀ : Fin N → Bool := fun _ ↦ true
      exact (habs σ₀).symm.trans_le (norm_le_pi_norm (truncCoeff c β P N p) σ₀)
  rw [hnorm]
  dsimp only [val]
  rw [div_pow, sq_abs, scaledPSpinWeight_sq hc]
  congr 1
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le, Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

private lemma sum_truncCoeff_norm_sq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ p : TruncPSpinIndex P N, ‖truncCoeff c β P N p‖ ^ 2 = (N : ℝ) * β ^ 2 * xi0 c 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [Fintype.sum_sigma, truncCoeff_norm_sq hc β hN P, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hterm (k : Fin P) :
      (N : ℝ) ^ (k.1 + 2) * ((β ^ 2 * c (k.1 + 2)) / (N : ℝ) ^ (k.1 + 1)) =
        ((N : ℝ) * β ^ 2) * (c (k.1 + 2) * (1 : ℝ) ^ (k.1 + 2)) := by
    rw [one_pow, mul_one, pow_succ' (N : ℝ) (k.1 + 1)]
    field_simp [pow_ne_zero _ hN0]
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ c (k + 2) * (1 : ℝ) ^ (k + 2)) P, ← xi0_eq_sum hc hP 1]

private lemma map_canonDisorderMeasure_trunc {P N : ℕ} :
    (canonDisorderMeasure N).map (fun (ω : PSpinCouplingIndex N → ℝ) (p : TruncPSpinIndex P N) ↦
      ω (truncEmbed p)) =
      Measure.pi (fun _ : TruncPSpinIndex P N ↦ gaussianReal 0 1) := by
  rw [canonDisorderMeasure, Measure.map_infinitePi_infinitePi_of_inj (injective_truncEmbed P N)]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have h1 := Measure.infinitePi_pi (fun _ : TruncPSpinIndex P N ↦ gaussianReal 0 1)
    (s := Finset.univ) (t := s) (fun i _ ↦ hs i)
  simpa using h1

private lemma measurable_pSpinHamiltonian_trunc {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) (N : ℕ) (σ : Fin N → Bool) :
    Measurable (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ) := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have heq : pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ =
      fun ω ↦ ∑ p : TruncPSpinIndex P N, ω (truncEmbed p) * truncCoeff c β P N p σ :=
    funext (pSpinHamiltonian_eq_trunc_sum hP β N σ)
  rw [heq]
  fun_prop

private lemma measurable_paperPartition_canon (c : ℕ → ℝ) (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) (N : ℕ) :
    Measurable (paperPartition c (canonDisorderField N) β 0) := by
  have heq : paperPartition c (canonDisorderField N) β 0 = fun ω ↦
      (1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
        Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ ω) := by
    ext ω
    simp [paperPartition_def, pSpinPartition_def]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦
    Real.measurable_exp.comp (measurable_pSpinHamiltonian_trunc hc β N σ))

private lemma variance_log_paperPartition_le {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    variance (fun ω ↦ Real.log (paperPartition c (canonDisorderField N) β 0 ω))
        (canonDisorderMeasure N) ≤
      (N : ℝ) * β ^ 2 * xi0 c 1 := by
  have := (isStandardGaussianDisorder_canon N).1
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  let proj : (PSpinCouplingIndex N → ℝ) → (TruncPSpinIndex P N → ℝ) :=
    fun ω p ↦ ω (truncEmbed p)
  have hproj_meas : Measurable proj := by fun_prop
  let Φ : (TruncPSpinIndex P N → ℝ) → ℝ := fun y ↦
    Real.log (∑ σ : Fin N → Bool,
      Real.exp (0 + ∑ p : TruncPSpinIndex P N, y p * truncCoeff c β P N p σ))
  have hΦ_meas : Measurable Φ := by fun_prop
  have hlog_eq : (fun ω ↦ Real.log (paperPartition c (canonDisorderField N) β 0 ω)) =
      fun ω ↦ Φ (proj ω) - (N : ℝ) * Real.log 2 := by
    ext ω
    rw [paperPartition_def, one_div, Real.log_mul (by positivity) (pSpinPartition_pos _ _ _ _).ne',
      Real.log_inv, Real.log_pow]
    have hZ : pSpinPartition (scaledPSpinWeight c β) (canonDisorderField N) 0 ω =
        ∑ σ : Fin N → Bool, Real.exp (0 + ∑ p : TruncPSpinIndex P N,
          proj ω p * truncCoeff c β P N p σ) := by
      simp only [pSpinPartition_def, zero_mul, add_zero, zero_add]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [pSpinHamiltonian_eq_trunc_sum hP β N σ ω]
    rw [hZ]
    dsimp only [Φ]
    ring
  rw [hlog_eq]
  change variance (fun ω ↦ (Φ ∘ proj) ω - (N : ℝ) * Real.log 2) (canonDisorderMeasure N) ≤ _
  rw [variance_sub_const (hΦ_meas.comp hproj_meas).aestronglyMeasurable _,
    ← variance_map hΦ_meas.aemeasurable hproj_meas.aemeasurable,
    map_canonDisorderMeasure_trunc, ← sum_truncCoeff_norm_sq hc hP β hN]
  exact variance_logSumExp_linear_le (fun _ ↦ 0) (truncCoeff c β P N)

private lemma truncCoeff_sum_sq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (σ₁ σ₂ : Fin N → Bool) :
    ∑ p : TruncPSpinIndex P N, (truncCoeff c β P N p σ₁ + truncCoeff c β P N p σ₂) ^ 2 =
      2 * (N : ℝ) * β ^ 2 * (xi0 c 1 + xi0 c (pSpinOverlap σ₁ σ₂)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq (σ : Fin N → Bool) (k : Fin P) (idx : Fin (k.1 + 2) → Fin N) :
      (∏ r : Fin (k.1 + 2), isingSpin (σ (idx r))) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; simp
  have hinner (k : Fin P) :
      ∑ idx : Fin (k.1 + 2) → Fin N,
        (truncCoeff c β P N ⟨k, idx⟩ σ₁ + truncCoeff c β P N ⟨k, idx⟩ σ₂) ^ 2 =
      2 * (N : ℝ) * β ^ 2 * (c (k.1 + 2) + c (k.1 + 2) * (pSpinOverlap σ₁ σ₂) ^ (k.1 + 2)) := by
    have hexp (idx : Fin (k.1 + 2) → Fin N) :
        (truncCoeff c β P N ⟨k, idx⟩ σ₁ + truncCoeff c β P N ⟨k, idx⟩ σ₂) ^ 2 =
        ((scaledPSpinWeight c β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1)) *
          (2 + 2 * ∏ r : Fin (k.1 + 2), (isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)))) := by
      dsimp only [truncCoeff]
      have hp := (Finset.prod_mul_distrib (s := Finset.univ)
        (f := fun r : Fin (k.1 + 2) ↦ isingSpin (σ₁ (idx r)))
        (g := fun r : Fin (k.1 + 2) ↦ isingSpin (σ₂ (idx r)))).symm
      have hden : ((N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (k.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [← mul_add, mul_pow, div_pow, hden, add_sq, hsq σ₁, hsq σ₂]
      linear_combination ((scaledPSpinWeight c β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1)) * 2 * hp
    have hprod : (∑ idx : Fin (k.1 + 2) → Fin N,
        ∏ r : Fin (k.1 + 2), isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r))) =
        (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) ^ (k.1 + 2) := by
      symm
      calc (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) ^ (k.1 + 2)
        _ = ∏ _ : Fin (k.1 + 2), ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i) := by simp
        _ = ∑ idx : Fin (k.1 + 2) → Fin N,
            ∏ r : Fin (k.1 + 2), isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)) :=
          Fintype.prod_sum _
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hprod,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, scaledPSpinWeight_sq hc]
    have hov : (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
        (N : ℝ) * pSpinOverlap σ₁ σ₂ := by
      rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply]; field_simp [hN0]
    rw [hov, mul_pow, pow_succ' (N : ℝ) (k.1 + 1)]
    field_simp [pow_ne_zero _ hN0]
  simp_rw [Fintype.sum_sigma, hinner]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ c (k + 2) +
      c (k + 2) * (pSpinOverlap σ₁ σ₂) ^ (k + 2)) P,
    Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range P, c (k + 2) = xi0 c 1 := by
    rw [xi0_eq_sum hc (P := P) hP 1]
    simp only [one_pow, mul_one]
  have h2 : ∑ k ∈ Finset.range P, c (k + 2) * (pSpinOverlap σ₁ σ₂) ^ (k + 2) =
      xi0 c (pSpinOverlap σ₁ σ₂) :=
    (xi0_eq_sum hc (P := P) hP (pSpinOverlap σ₁ σ₂)).symm
  rw [h1, h2]

private lemma integrable_and_integral_exp_sum_pSpinHamiltonian {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (σ₁ σ₂ : Fin N → Bool) :
    Integrable (fun ω ↦ Real.exp
        (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω +
          pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₂ ω))
        (canonDisorderMeasure N) ∧
      ∫ ω, Real.exp
        (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω +
          pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₂ ω)
        ∂(canonDisorderMeasure N) =
      Real.exp ((N : ℝ) * β ^ 2 * (xi0 c 1 + xi0 c (pSpinOverlap σ₁ σ₂))) := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  let proj : (PSpinCouplingIndex N → ℝ) → (TruncPSpinIndex P N → ℝ) :=
    fun ω p ↦ ω (truncEmbed p)
  have hproj_meas : Measurable proj := by fun_prop
  let a : TruncPSpinIndex P N → ℝ := fun p ↦ truncCoeff c β P N p σ₁ + truncCoeff c β P N p σ₂
  let G : (TruncPSpinIndex P N → ℝ) → ℝ := fun y ↦ ∏ p : TruncPSpinIndex P N, Real.exp (a p * y p)
  have hG_meas : Measurable G := by fun_prop
  have hG_int : Integrable G (Measure.pi fun _ : TruncPSpinIndex P N ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod fun p ↦ integrable_exp_mul_gaussianReal (a p)
  have heq : (fun ω ↦ Real.exp
      (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω +
        pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₂ ω)) =
      G ∘ proj := by
    ext ω
    simp only [Function.comp_apply, G, ← Real.exp_sum, a, proj]
    congr 1
    rw [pSpinHamiltonian_eq_trunc_sum hP β N σ₁ ω,
      pSpinHamiltonian_eq_trunc_sum hP β N σ₂ ω, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [heq, ← integrable_map_measure hG_meas.aestronglyMeasurable hproj_meas.aemeasurable,
      map_canonDisorderMeasure_trunc]
    exact hG_int
  · rw [heq]
    change ∫ ω, G (proj ω) ∂(canonDisorderMeasure N) = _
    rw [← integral_map hproj_meas.aemeasurable hG_meas.aestronglyMeasurable,
      map_canonDisorderMeasure_trunc]
    dsimp only [G]
    rw [integral_fintype_prod_eq_prod (fun p y ↦ Real.exp (a p * y))]
    have hmgf (p : TruncPSpinIndex P N) :
        ∫ x, Real.exp (a p * x) ∂gaussianReal 0 1 = Real.exp ((a p) ^ 2 / 2) := by
      have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))) (a p)
      simpa [mgf] using hm
    simp_rw [hmgf, ← Real.exp_sum, ← Finset.sum_div]
    congr 1
    have hsum := truncCoeff_sum_sq hc hP β hN σ₁ σ₂
    dsimp only [a]
    rw [hsum]
    ring

private lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  rw [Real.cosh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine x.hasSum_cosh.summable.tsum_le_tsum (fun i ↦ ?_) <|
    NormedSpace.expSeries_summable' (x ^ 2 / 2)
  simp only [div_pow, pow_mul, smul_eq_mul, inv_mul_eq_div, div_div]
  gcongr
  norm_cast
  exact Nat.two_pow_mul_factorial_le_factorial_two_mul _

private lemma integrable_and_integral_exp_quarter_sq_gaussian :
    Integrable (fun z : ℝ ↦ Real.exp (z ^ 2 / 4)) (gaussianReal 0 1) ∧
      ∫ z : ℝ, Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 ≤ 2 := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hv2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hpdf (z : ℝ) :
      gaussianPDFReal 0 1 z * Real.exp (z ^ 2 / 4) = Real.sqrt 2 * gaussianPDFReal 0 2 z := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    have hsq : Real.sqrt (2 * Real.pi * 2) = Real.sqrt (2 * Real.pi) * Real.sqrt 2 :=
      Real.sqrt_mul (by positivity) 2
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * Real.exp (z ^ 2 / 4)
        = Real.sqrt 2 * ((Real.sqrt (2 * Real.pi) * Real.sqrt 2)⁻¹ *
            Real.exp (-z ^ 2 / 2 + z ^ 2 / 4)) := by
          rw [mul_inv, mul_assoc, ← Real.exp_add]; field_simp [hne]
      _ = Real.sqrt 2 * ((Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-z ^ 2 / (2 * 2))) := by
          rw [← hsq]; congr 3; ring
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 hv1,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have heq : (fun x : ℝ ↦ Real.exp (x ^ 2 / 4) * (gaussianPDF 0 1 x).toReal) =
        fun x : ℝ ↦ Real.sqrt 2 * gaussianPDFReal 0 2 x := by
      ext z
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), mul_comm, hpdf z]
    rw [heq]
    exact (integrable_gaussianPDFReal 0 2).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul hv1]
    simp_rw [smul_eq_mul, hpdf, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv2, mul_one]
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)

private lemma gaussian_linearization_quad_bound {N : ℕ} (hN : 1 ≤ N) :
    (1 / (2 : ℝ) ^ (2 * N)) *
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        Real.exp (((N : ℝ) / 4) * (pSpinOverlap σ₁ σ₂) ^ 2) ≤ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let denom : ℝ := Real.sqrt (2 * (N : ℝ))
  have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr (by positivity)
  have hmgf_pair (σ₁ σ₂ : Fin N → Bool) :
      Real.exp (((N : ℝ) / 4) * (pSpinOverlap σ₁ σ₂) ^ 2) =
        ∫ z : ℝ, Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i))
          ∂gaussianReal 0 1 := by
    let t : ℝ := (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) / denom
    have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))) t
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
    have hexp : ((N : ℝ) / 4) * (pSpinOverlap σ₁ σ₂) ^ 2 = t ^ 2 / 2 := by
      have hov : (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
          (N : ℝ) * pSpinOverlap σ₁ σ₂ := by
        rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
        simp only [Function.comp_apply]; field_simp [hNpos.ne']
      dsimp only [t, denom]
      rw [hov, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hNpos.ne']
      ring
    rw [hexp, ← hm]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [t]
    ring_nf
  simp_rw [hmgf_pair]
  have hint_pair (σ₁ σ₂ : Fin N → Bool) :
      Integrable (fun z : ℝ ↦
        Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)))
        (gaussianReal 0 1) := by
    have heq : (fun z : ℝ ↦
        Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i))) =
        fun z : ℝ ↦
          Real.exp (((∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) / denom) * z) := by
      ext z; ring_nf
    rw [heq]
    exact integrable_exp_mul_gaussianReal _
  have hswap : (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      ∫ z : ℝ, Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i))
        ∂gaussianReal 0 1) =
      ∫ z : ℝ, ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i))
        ∂gaussianReal 0 1 := by
    symm
    rw [integral_finsetSum Finset.univ fun σ₁ _ ↦
      integrable_finsetSum Finset.univ fun σ₂ _ ↦ hint_pair σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    exact integral_finsetSum Finset.univ fun σ₂ _ ↦ hint_pair σ₁ σ₂
  rw [hswap, ← integral_const_mul]
  have hinner_eval (z : ℝ) :
      (1 / (2 : ℝ) ^ (2 * N)) *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
      (Real.cosh (z / denom)) ^ N := by
    have hfix (σ₁ : Fin N → Bool) :
        (∑ σ₂ : Fin N → Bool,
          Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i))) =
        (2 * Real.cosh (z / denom)) ^ N := by
      let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
        { toFun := fun σ₂ i ↦ (σ₁ i == σ₂ i)
          invFun := fun τ i ↦ (σ₁ i == τ i)
          left_inv := fun σ₂ ↦ funext fun i ↦ by
            cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [h1, h2]
          right_inv := fun τ ↦ funext fun i ↦ by
            cases h1 : σ₁ i <;> cases h2 : τ i <;> simp [h1, h2] }
      have hbij : (∑ σ₂ : Fin N → Bool,
          Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i))) =
          ∑ τ : Fin N → Bool, Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (τ i)) := by
        calc (∑ σ₂ : Fin N → Bool,
              Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)))
          _ = ∑ σ₂ : Fin N → Bool, Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (e σ₂ i)) := by
              refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
              congr 2
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [e, h1, h2]
          _ = ∑ τ : Fin N → Bool, Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (τ i)) :=
              Equiv.sum_comp e (fun τ ↦ Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (τ i)))
      rw [hbij]
      have h1 (τ : Fin N → Bool) :
          Real.exp ((z / denom) * ∑ i : Fin N, isingSpin (τ i)) =
            ∏ i : Fin N, Real.exp ((z / denom) * isingSpin (τ i)) := by
        rw [Finset.mul_sum, Real.exp_sum]
      have h2 : ∑ b : Bool, Real.exp ((z / denom) * isingSpin b) = 2 * Real.cosh (z / denom) := by
        rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one,
          Real.cosh_eq]
        ring
      simp_rw [h1, ← Fintype.prod_sum fun (_ : Fin N) (b : Bool) ↦
        Real.exp ((z / denom) * isingSpin b), h2]
      simp [Finset.prod_const, Fintype.card_fin]
    simp_rw [hfix]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
      pow_mul]
    have hpow2 : ((2 : ℝ) ^ 2) ^ N ≠ 0 := by positivity
    field_simp [hpow2]
    rw [← pow_mul, ← pow_mul, mul_comm N 2]
  simp_rw [hinner_eval]
  obtain ⟨hint_dom, hint_dom_le⟩ := integrable_and_integral_exp_quarter_sq_gaussian
  have hpt_le (z : ℝ) : (Real.cosh (z / denom)) ^ N ≤ Real.exp (z ^ 2 / 4) := by
    calc (Real.cosh (z / denom)) ^ N ≤ (Real.exp ((z / denom) ^ 2 / 2)) ^ N :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_half_sq _) N
      _ = Real.exp ((N : ℝ) * ((z / denom) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (z ^ 2 / 4) := by
          congr 1; dsimp only [denom]; rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp [hNpos.ne']; ring
  have hint_lhs : Integrable (fun z : ℝ ↦ (Real.cosh (z / denom)) ^ N) (gaussianReal 0 1) := by
    have hmeas : Measurable (fun z : ℝ ↦ (Real.cosh (z / denom)) ^ N) := by fun_prop
    refine hint_dom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le N)]
    exact hpt_le z
  exact (integral_mono hint_lhs hint_dom hpt_le).trans hint_dom_le

private lemma integral_paperPartition_canon {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) (N : ℕ) :
    ∫ ω, paperPartition c (canonDisorderField N) β 0 ω ∂(canonDisorderMeasure N) =
      Real.exp ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1) := by
  have hdis := isStandardGaussianDisorder_canon N
  simp only [paperPartition_def]
  rw [integral_const_mul,
    integral_pSpinPartition (hc.isAdmissiblePSpinWeights_mul_sqrt β) hdis 0,
    Real.cosh_zero, mul_one, ← xi_def, xi_eq_sq_mul_xi0, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by positivity), one_mul]
  congr 1; ring

private lemma second_moment_paperPartition_le {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ : β ^ 2 * xi0 c 1 ≤ 1 / 4) {N : ℕ} (hN : 1 ≤ N) :
    MemLp (paperPartition c (canonDisorderField N) β 0) 2 (canonDisorderMeasure N) ∧
      ∫ ω, (paperPartition c (canonDisorderField N) β 0 ω) ^ 2 ∂(canonDisorderMeasure N) ≤
        2 * (∫ ω, paperPartition c (canonDisorderField N) β 0 ω ∂(canonDisorderMeasure N)) ^ 2 := by
  have hdis := isStandardGaussianDisorder_canon N
  have := hdis.1
  let Z : (PSpinCouplingIndex N → ℝ) → ℝ := paperPartition c (canonDisorderField N) β 0
  have hZ_sq_eq (ω : PSpinCouplingIndex N → ℝ) :
      (Z ω) ^ 2 = (1 / (2 : ℝ) ^ (2 * N)) *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω +
            pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₂ ω) := by
    simp only [Z, paperPartition_def, pSpinPartition_def, zero_mul, add_zero, sq]
    have hpow : (1 / (2 : ℝ) ^ N) * (1 / (2 : ℝ) ^ N) = 1 / (2 : ℝ) ^ (2 * N) := by
      rw [one_div_mul_one_div, ← pow_add, ← two_mul]
    calc ((1 / (2 : ℝ) ^ N) * ∑ σ₁ : Fin N → Bool,
            Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω)) *
          ((1 / (2 : ℝ) ^ N) * ∑ σ₂ : Fin N → Bool,
            Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₂ ω))
      _ = ((1 / (2 : ℝ) ^ N) * (1 / (2 : ℝ) ^ N)) *
            ((∑ σ₁ : Fin N → Bool,
              Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω)) *
            (∑ σ₂ : Fin N → Bool,
              Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N)
                σ₂ ω))) := by
          ring
      _ = (1 / (2 : ℝ) ^ (2 * N)) *
            ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
              Real.exp (pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₁ ω +
                pSpinHamiltonian (scaledPSpinWeight c β) (canonDisorderField N) σ₂ ω) := by
          rw [hpow, Finset.sum_mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_)
          exact (Real.exp_add _ _).symm
  have hint_sq : Integrable (fun ω ↦ (Z ω) ^ 2) (canonDisorderMeasure N) := by
    simp_rw [hZ_sq_eq]
    refine (integrable_finsetSum Finset.univ fun σ₁ _ ↦
      integrable_finsetSum Finset.univ fun σ₂ _ ↦
        (integrable_and_integral_exp_sum_pSpinHamiltonian hc β hN σ₁ σ₂).1).const_mul _
  have hmem : MemLp Z 2 (canonDisorderMeasure N) := by
    rw [memLp_two_iff_integrable_sq (measurable_paperPartition_canon c hc β N).aestronglyMeasurable]
    exact hint_sq
  refine ⟨hmem, ?_⟩
  have hfirst : ∫ ω, Z ω ∂(canonDisorderMeasure N) =
      Real.exp ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1) :=
    integral_paperPartition_canon hc β N
  have hsecond : ∫ ω, (Z ω) ^ 2 ∂(canonDisorderMeasure N) =
      (1 / (2 : ℝ) ^ (2 * N)) *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          Real.exp ((N : ℝ) * β ^ 2 * (xi0 c 1 + xi0 c (pSpinOverlap σ₁ σ₂))) := by
    simp_rw [hZ_sq_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun σ₁ _ ↦
      integrable_finsetSum Finset.univ fun σ₂ _ ↦
        (integrable_and_integral_exp_sum_pSpinHamiltonian hc β hN σ₁ σ₂).1]
    congr 1
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun σ₂ _ ↦
      (integrable_and_integral_exp_sum_pSpinHamiltonian hc β hN σ₁ σ₂).1]
    exact Finset.sum_congr rfl fun σ₂ _ ↦
      (integrable_and_integral_exp_sum_pSpinHamiltonian hc β hN σ₁ σ₂).2
  rw [hsecond, hfirst, ← Real.exp_nat_mul]
  have hfact : ∀ σ₁ σ₂ : Fin N → Bool,
      Real.exp ((N : ℝ) * β ^ 2 * (xi0 c 1 + xi0 c (pSpinOverlap σ₁ σ₂))) =
        Real.exp ((2 : ℕ) * ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1)) *
          Real.exp ((N : ℝ) * β ^ 2 * xi0 c (pSpinOverlap σ₁ σ₂)) := fun σ₁ σ₂ ↦ by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfact, ← Finset.mul_sum]
  have hpull : (1 / (2 : ℝ) ^ (2 * N)) *
      (Real.exp ((2 : ℕ) * ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1)) *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          Real.exp ((N : ℝ) * β ^ 2 * xi0 c (pSpinOverlap σ₁ σ₂))) =
      Real.exp ((2 : ℕ) * ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1)) *
        ((1 / (2 : ℝ) ^ (2 * N)) *
          ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            Real.exp ((N : ℝ) * β ^ 2 * xi0 c (pSpinOverlap σ₁ σ₂))) := by ring
  rw [hpull, mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ₁ _ ↦
    Finset.sum_le_sum fun σ₂ _ ↦ Real.exp_le_exp.mpr ?_) (by positivity)).trans
      (gaussian_linearization_quad_bound hN)
  have hxi := xi0_le_xi0_one_mul_sq hc (abs_pSpinOverlap_le_one σ₁ σ₂)
  calc (N : ℝ) * β ^ 2 * xi0 c (pSpinOverlap σ₁ σ₂)
      ≤ (N : ℝ) * β ^ 2 * (xi0 c 1 * (pSpinOverlap σ₁ σ₂) ^ 2) :=
        mul_le_mul_of_nonneg_left hxi (by positivity)
    _ = (N : ℝ) * (pSpinOverlap σ₁ σ₂) ^ 2 * (β ^ 2 * xi0 c 1) := by ring
    _ ≤ (N : ℝ) * (pSpinOverlap σ₁ σ₂) ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
    _ = ((N : ℝ) / 4) * (pSpinOverlap σ₁ σ₂) ^ 2 := by ring

private lemma paley_zygmund_half_paperPartition {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ : β ^ 2 * xi0 c 1 ≤ 1 / 4) {N : ℕ} (hN : 1 ≤ N) :
    (1 / 8 : ℝ) ≤ (canonDisorderMeasure N).real
      {ω | (1 / 2) * (∫ ω', paperPartition c (canonDisorderField N) β 0 ω'
        ∂(canonDisorderMeasure N)) ≤ paperPartition c (canonDisorderField N) β 0 ω} := by
  let P := canonDisorderMeasure N
  have hdis := isStandardGaussianDisorder_canon N
  have := hdis.1
  let Z := paperPartition c (canonDisorderField N) β 0
  obtain ⟨hmem, h2nd⟩ := second_moment_paperPartition_le hc hβ hN
  have hintZ : Integrable Z P := hmem.integrable one_le_two
  let μZ : ℝ := ∫ ω, Z ω ∂P
  have hμZ_eq : μZ = Real.exp ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1) :=
    integral_paperPartition_canon hc β N
  have hμZ_pos : 0 < μZ := hμZ_eq.symm ▸ Real.exp_pos _
  let A : Set (PSpinCouplingIndex N → ℝ) := {ω | (1 / 2) * μZ ≤ Z ω}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_paperPartition_canon c hc β N)
  have hsplit : μZ = (∫ ω in A, Z ω ∂P) + (∫ ω in Aᶜ, Z ω ∂P) :=
    (integral_add_compl hA_meas hintZ).symm
  have hAc_bound : ∫ ω in Aᶜ, Z ω ∂P ≤ (1 / 2) * μZ := by
    have hle : ∫ ω in Aᶜ, Z ω ∂P ≤ ∫ _ in Aᶜ, ((1 / 2) * μZ) ∂P := by
      refine setIntegral_mono_on hintZ.integrableOn (integrableOn_const (by simp))
        hA_meas.compl fun ω hω ↦ ?_
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hω
      exact hω.le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    have hle1 : P.real Aᶜ ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    exact hle.trans (mul_le_of_le_one_right (by positivity) hle1)
  have hA_int_ge : (1 / 2) * μZ ≤ ∫ ω, A.indicator Z ω ∂P := by
    rw [integral_indicator hA_meas]
    linarith
  let indA : (PSpinCouplingIndex N → ℝ) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hindA_meas : Measurable indA := measurable_const.indicator hA_meas
  have hindA_mem : MemLp indA 2 P :=
    MemLp.of_bound hindA_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ A <;> simp [indA, hω])
  have hdiff_sq_nn : 0 ≤ ∫ ω, (Z ω - (4 * μZ) * indA ω) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp_pt (ω : PSpinCouplingIndex N → ℝ) :
      (Z ω - (4 * μZ) * indA ω) ^ 2 =
        ((Z ω) ^ 2 - 2 * (4 * μZ) * (A.indicator Z ω)) +
          ((4 * μZ) ^ 2 * indA ω) := by
    by_cases hω : ω ∈ A
    · simp [indA, hω]; ring
    · simp [indA, hω]
  have hint_Zsq : Integrable (fun ω ↦ (Z ω) ^ 2) P := hmem.integrable_sq
  have hint_indZ : Integrable (A.indicator Z) P := hintZ.indicator hA_meas
  have hint_indA : Integrable indA P := hindA_mem.integrable one_le_two
  have hint1 : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * (4 * μZ) * (A.indicator Z ω)) P :=
    hint_Zsq.sub (hint_indZ.const_mul (2 * (4 * μZ)))
  have hint2 : Integrable (fun ω ↦ (4 * μZ) ^ 2 * indA ω) P :=
    hint_indA.const_mul ((4 * μZ) ^ 2)
  simp_rw [hexp_pt] at hdiff_sq_nn
  rw [integral_add hint1 hint2,
    integral_sub hint_Zsq (hint_indZ.const_mul (2 * (4 * μZ))),
    integral_const_mul, integral_const_mul] at hdiff_sq_nn
  have hindA_int : ∫ ω, indA ω ∂P = P.real A := by
    simp [indA, integral_indicator hA_meas, Measure.real]
  rw [hindA_int] at hdiff_sq_nn
  have h16 : 0 ≤ μZ ^ 2 * (16 * P.real A - 2) := by
    nlinarith [h2nd, hA_int_ge, sq_nonneg μZ]
  have hpos16 : 0 ≤ 16 * P.real A - 2 :=
    nonneg_of_mul_nonneg_right h16 (sq_pos_of_pos hμZ_pos)
  change (1 / 8 : ℝ) ≤ P.real A
  linarith

private lemma memLp_two_log_paperPartition_canon {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) (N : ℕ) :
    MemLp (fun ω ↦ Real.log (paperPartition c (canonDisorderField N) β 0 ω)) 2
      (canonDisorderMeasure N) := by
  let P := canonDisorderMeasure N
  have hdis := isStandardGaussianDisorder_canon N
  have := hdis.1
  let w := scaledPSpinWeight c β
  have hw := hc.isAdmissiblePSpinWeights_mul_sqrt β
  have hm_sum : MemLp (fun ω ↦ (N : ℝ) * Real.log 2 +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian w (canonDisorderField N) τ ω|) 2 P := by
    have hterm (τ : Fin N → Bool) :
        MemLp (fun ω ↦ |pSpinHamiltonian w (canonDisorderField N) τ ω|) 2 P := by
      have hlaw := hasLaw_pSpinHamiltonian hw hdis τ
      have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
          (gaussianReal 0 (((N : ℝ) * pSpinCovSeries w 1).toNNReal)) :=
        memLp_id_gaussianReal 2
      rw [← hlaw.map_eq] at hm2
      have hmH : MemLp (pSpinHamiltonian w (canonDisorderField N) τ) 2 P := by
        simpa using hm2.comp_of_map hlaw.aemeasurable
      exact hmH.norm
    have hfin : ∀ s : Finset (Fin N → Bool),
        MemLp (fun ω ↦ ∑ τ ∈ s, |pSpinHamiltonian w (canonDisorderField N) τ ω|) 2 P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        convert (hterm a).add ih using 1
        ext ω; simp [Finset.sum_insert ha]
    exact (memLp_const _).add (hfin Finset.univ)
  refine hm_sum.mono
    (Real.measurable_log.comp (measurable_paperPartition_canon c hc β N)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
  have hnn : 0 ≤ (N : ℝ) * Real.log 2 +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian w (canonDisorderField N) τ ω| :=
    add_nonneg hlog2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_le]
  have hZ_eq : Real.log (paperPartition c (canonDisorderField N) β 0 ω) =
      Real.log (pSpinPartition w (canonDisorderField N) 0 ω) - (N : ℝ) * Real.log 2 := by
    rw [paperPartition_def, one_div, Real.log_mul (by positivity) (pSpinPartition_pos _ _ _ _).ne',
      Real.log_inv, Real.log_pow]
    ring
  rw [hZ_eq]
  have hHle (σ : Fin N → Bool) :
      |pSpinHamiltonian w (canonDisorderField N) σ ω| ≤
        ∑ τ : Fin N → Bool, |pSpinHamiltonian w (canonDisorderField N) τ ω| :=
    Finset.single_le_sum (f := fun τ ↦ |pSpinHamiltonian w (canonDisorderField N) τ ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  refine ⟨?_, ?_⟩
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlow : pSpinHamiltonian w (canonDisorderField N) σ₀ ω ≤
        Real.log (pSpinPartition w (canonDisorderField N) 0 ω) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun σ ↦
          Real.exp (pSpinHamiltonian w (canonDisorderField N) σ ω +
            0 * ∑ i : Fin N, isingSpin (σ i)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
          |>.trans_eq' (by simp)))
    linarith [neg_abs_le (pSpinHamiltonian w (canonDisorderField N) σ₀ ω), hHle σ₀]
  · have hupZ : pSpinPartition w (canonDisorderField N) 0 ω ≤
        (2 : ℝ) ^ N * Real.exp (∑ τ, |pSpinHamiltonian w (canonDisorderField N) τ ω|) := by
      simp only [pSpinPartition_def, zero_mul, add_zero]
      exact (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (∑ τ, |pSpinHamiltonian w (canonDisorderField N) τ ω|)) fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hHle σ))).trans_eq
        (by simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool])
    have hup := (Real.log_le_log (pSpinPartition_pos w (canonDisorderField N) 0 ω) hupZ).trans_eq
      ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
        (by rw [Real.log_pow, Real.log_exp]))
    linarith

private lemma eventually_lower_bound_paperFreeEnergy_high_temp {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {β : ℝ} (hβ : β ^ 2 * xi0 c 1 ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2) * β ^ 2 * xi0 c 1 - Real.log 2 / (N : ℝ) - ε ≤
        paperFreeEnergy (canonDisorderMeasure N) c (canonDisorderField N) β 0 := by
  have hev_N : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ (β ^ 2 * xi0 c 1) / ((N : ℝ) * ε ^ 2) < 1 / 8 := by
    have htend0 : Tendsto (fun N : ℕ ↦ (β ^ 2 * xi0 c 1) / ((N : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ε ^ 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε)
      exact tendsto_const_nhds.div_atTop h1
    exact (eventually_ge_atTop 1).and (htend0.eventually (gt_mem_nhds (by norm_num)))
  refine hev_N.mono fun N ⟨hN, hlt⟩ ↦ ?_
  let P := canonDisorderMeasure N
  have hdis := isStandardGaussianDisorder_canon N
  have := hdis.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let Z := paperPartition c (canonDisorderField N) β 0
  let Frand : (PSpinCouplingIndex N → ℝ) → ℝ := fun ω ↦ (1 / (N : ℝ)) * Real.log (Z ω)
  let mN : ℝ := paperFreeEnergy P c (canonDisorderField N) β 0
  have hFrand_mem : MemLp Frand 2 P :=
    (memLp_two_log_paperPartition_canon hc β N).const_mul (1 / (N : ℝ))
  have hFrand_mean : ∫ ω, Frand ω ∂P = mN := by
    simp only [Frand, Z, mN, paperFreeEnergy_def]
    rw [integral_const_mul]
  have hlogZ_meas : Measurable (fun ω ↦ Real.log (Z ω)) :=
    Real.measurable_log.comp (measurable_paperPartition_canon c hc β N)
  have hFrand_meas : Measurable Frand := measurable_const.mul hlogZ_meas
  have hvar : variance Frand P ≤ (β ^ 2 * xi0 c 1) / (N : ℝ) := by
    have hv1 := variance_log_paperPartition_le hc β hN
    have hv2 : variance Frand P = (1 / (N : ℝ)) ^ 2 *
        variance (fun ω ↦ Real.log (Z ω)) P := by
      dsimp only [Frand, Z]
      exact variance_const_mul (1 / (N : ℝ)) _ P
    rw [hv2]
    calc (1 / (N : ℝ)) ^ 2 * variance (fun ω ↦ Real.log (Z ω)) P
        ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * β ^ 2 * xi0 c 1) :=
          mul_le_mul_of_nonneg_left hv1 (sq_nonneg _)
      _ = (β ^ 2 * xi0 c 1) / (N : ℝ) := by
          field_simp [hNpos.ne']
  let B : Set (PSpinCouplingIndex N → ℝ) := {ω | ε < |Frand ω - mN|}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hFrand_meas.sub measurable_const))
  have hB_bound : P.real B ≤ (β ^ 2 * xi0 c 1) / ((N : ℝ) * ε ^ 2) := by
    have hsq_int : Integrable (fun ω ↦ (Frand ω - mN) ^ 2) P :=
      (hFrand_mem.sub (memLp_const mN)).integrable_sq
    have hcheb : ε ^ 2 * P.real B ≤ ∫ ω, (Frand ω - mN) ^ 2 ∂P := by
      have hset : ε ^ 2 * P.real B ≤ ∫ ω in B, (Frand ω - mN) ^ 2 ∂P := by
        have h1 : ∫ _ in B, (ε ^ 2) ∂P ≤ ∫ ω in B, (Frand ω - mN) ^ 2 ∂P := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hsq_int.integrableOn
            hB_meas fun ω hω ↦ ?_
          simp only [B, mem_ofPred_eq] at hω
          rw [← sq_abs (Frand ω - mN)]
          exact pow_le_pow_left₀ hε.le hω.le 2
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact hset.trans (setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
    rw [← hFrand_mean, ← variance_eq_integral hFrand_meas.aemeasurable] at hcheb
    have hmul : ε ^ 2 * P.real B ≤ (β ^ 2 * xi0 c 1) / (N : ℝ) := hcheb.trans hvar
    rw [le_div_iff₀ (mul_pos hNpos (sq_pos_of_pos hε))]
    calc P.real B * ((N : ℝ) * ε ^ 2) = (N : ℝ) * (ε ^ 2 * P.real B) := by ring
      _ ≤ (N : ℝ) * ((β ^ 2 * xi0 c 1) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul hNpos.le
      _ = β ^ 2 * xi0 c 1 := mul_div_cancel₀ _ hNpos.ne'
  let μZ : ℝ := ∫ ω', Z ω' ∂P
  let A : Set (PSpinCouplingIndex N → ℝ) := {ω | (1 / 2) * μZ ≤ Z ω}
  have hPZ : (1 / 8 : ℝ) ≤ P.real A := paley_zygmund_half_paperPartition hc hβ hN
  have hnot_sub : ¬ (A ⊆ B) := fun hsub ↦ by
    have hmono := measureReal_mono (μ := P) hsub
    linarith
  obtain ⟨ω, hωA, hωnB⟩ := Set.not_subset.mp hnot_sub
  simp only [A, mem_ofPred_eq] at hωA
  simp only [B, mem_ofPred_eq, not_lt] at hωnB
  have hμZ_eq : μZ = Real.exp ((1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1) :=
    integral_paperPartition_canon hc β N
  have hμZ_pos : 0 < μZ := hμZ_eq.symm ▸ Real.exp_pos _
  have hZpos : 0 < Z ω := paperPartition_pos c (canonDisorderField N) β 0 ω
  have hlog_ge : -Real.log 2 + (1 / 2) * (N : ℝ) * β ^ 2 * xi0 c 1 ≤ Real.log (Z ω) := by
    have h1 := Real.log_le_log (mul_pos (by norm_num) hμZ_pos) hωA
    rw [hμZ_eq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', one_div, Real.log_inv,
      Real.log_exp] at h1
    linarith
  have hFrand_ge : (1 / 2) * β ^ 2 * xi0 c 1 - Real.log 2 / (N : ℝ) ≤ Frand ω := by
    dsimp only [Frand]
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 1 / (N : ℝ))
    refine hmul.trans' ?_
    field_simp [hNpos.ne']
    linarith
  have hFrand_le : Frand ω ≤ mN + ε := by linarith [(abs_le.mp hωnB).2]
  dsimp only [mN] at hFrand_le
  linarith

/-- **High-temperature zero-field Parisi value**: whenever $\beta^2 \xi_0(1) \le 1/4$, the
limiting free energy $\inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0)$ equals the annealed value
$\frac{1}{2}\beta^2 \xi_0(1)$. -/
theorem paperParisiInf_eq_rsZero_of_high_temp {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ : β ^ 2 * xi0 c 1 ≤ 1 / 4) :
    paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1 := by
  refine le_antisymm ?_ ?_
  · calc paperParisiInf c β 0
        ≤ paperParisiFunctional c β 0 parisiDiracZero :=
          paperParisiInf_le_paperParisiFunctional hc β 0 parisiDiracZero
      _ = Real.log (Real.cosh 0) + (1 / 2) * xi c β 1 :=
          paperParisiFunctional_diracZero hc β 0
      _ = (1 / 2) * β ^ 2 * xi0 c 1 := by
          rw [Real.cosh_zero, Real.log_one, zero_add, xi_eq_sq_mul_xi0]; ring
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have htend_rhs := tendsto_paperFreeEnergy_eq_paperParisiInf.{0} hc β 0
      (fun N ↦ PSpinCouplingIndex N → ℝ) canonDisorderMeasure canonDisorderField
      (fun N _ ↦ isStandardGaussianDisorder_canon N)
    have htend_lhs : Tendsto (fun N : ℕ ↦ (1 / 2) * β ^ 2 * xi0 c 1 - Real.log 2 / (N : ℝ) - ε)
        atTop (𝓝 ((1 / 2) * β ^ 2 * xi0 c 1 - 0 - ε)) := by
      refine (tendsto_const_nhds.sub ?_).sub tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hle := le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (eventually_lower_bound_paperFreeEnergy_high_temp hc hβ hε)
    linarith

/-- Whenever $\beta \ne 0$, $\xi_0(1) > 0$, and $\beta^2 \xi_0(1) \le 1/4$, the Dirac mass
$\delta_0$ is the unique global minimizer of the zero-field Parisi functional. -/
theorem isUniqueMinimizer_parisiDiracZero_of_high_temp {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {β : ℝ} (hβ0 : β ≠ 0) (hxi : 0 < xi0 c 1)
    (hβ : β ^ 2 * xi0 c 1 ≤ 1 / 4) :
    IsUniqueMinimizer (paperParisiFunctional c β 0) parisiDiracZero := by
  obtain ⟨μStar, hmin, huniq⟩ := existsUnique_paperParisiMinimizer hc hβ0 hxi 0
  have hval : paperParisiFunctional c β 0 parisiDiracZero = paperParisiInf c β 0 := by
    rw [paperParisiFunctional_diracZero hc β 0, paperParisiInf_eq_rsZero_of_high_temp hc hβ,
      Real.cosh_zero, Real.log_one, zero_add, xi_eq_sq_mul_xi0]
    ring
  refine ⟨hval, fun ν hν ↦ ?_⟩
  exact (huniq ν hν).trans (huniq parisiDiracZero hval).symm

/-- **High-temperature zero-field replica symmetry**: whenever $\beta \ne 0$, $\xi_0(1) > 0$, and
$\beta^2 \xi_0(1) \le 1/4$, the pair $(\beta, 0)$ lies in the replica-symmetric region
$\mathrm{RS}$. -/
theorem mem_rsRegion_zero_field_of_high_temp {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ0 : β ≠ 0) (hxi : 0 < xi0 c 1) (hβ : β ^ 2 * xi0 c 1 ≤ 1 / 4) :
    (β, 0) ∈ rsRegion c := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [parisiDirac_zero]
  exact isUniqueMinimizer_parisiDiracZero_of_high_temp hc hβ0 hxi hβ

/-- Whenever $\xi_0(1) > 0$, there exists a strictly positive inverse temperature $\beta > 0$
such that $(\beta, 0) \in \mathrm{RS}$ (so $\beta_c > 0$). -/
theorem exists_pos_mem_rsRegion_zero_field {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) :
    ∃ β : ℝ, 0 < β ∧ (β, 0) ∈ rsRegion c := by
  let β : ℝ := 1 / (2 * Real.sqrt (xi0 c 1))
  have hβpos : 0 < β := by positivity
  have hβsq : β ^ 2 * xi0 c 1 ≤ 1 / 4 := by
    dsimp only [β]
    rw [div_pow, mul_pow, Real.sq_sqrt hxi.le]
    have hxi0 : xi0 c 1 ≠ 0 := hxi.ne'
    field_simp [hxi0]
    norm_num
  exact ⟨β, hβpos, mem_rsRegion_zero_field_of_high_temp hc hβpos.ne' hxi hβsq⟩

/-- Continuity of the annealed free-energy identity at a supremum $\beta_c$: if $S \subseteq
\{\beta : \inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0) = \frac{1}{2}\beta^2 \xi_0(1)\}$ is nonempty
and $\mathrm{IsLUB}\ S\ \beta_c$, then $\inf_\mu \mathcal{P}(\mu; \xi_0, \beta_c, 0) =
\frac{1}{2}\beta_c^2 \xi_0(1)$. -/
theorem paperParisiInf_eq_rsZero_of_isLUB {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {S : Set ℝ} (hne : S.Nonempty) {βc : ℝ}
    (hS : ∀ β ∈ S, paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1)
    (hlub : IsLUB S βc) :
    paperParisiInf c βc 0 = (1 / 2) * βc ^ 2 * xi0 c 1 := by
  have hcl : IsClosed {β : ℝ | paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1} :=
    isClosed_eq (continuous_paperParisiInf_zero_field hc) (by fun_prop)
  exact hcl.closure_subset_iff.mpr hS (hlub.mem_closure hne)

end HighTempZeroFieldRS

end Papers.arxiv_2602_04383
