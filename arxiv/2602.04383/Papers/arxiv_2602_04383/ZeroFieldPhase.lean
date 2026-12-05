module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383.
Original paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs
public import Papers.arxiv_2602_04383.HopfLax
public import Papers.arxiv_2602_04383.ReplicaSymmetric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2602_04383.ATInclusion
import Papers.arxiv_2602_04383.HighTempRS
import Papers.arxiv_2602_04383.TwoStepParisi
import Papers.arxiv_2602_04383.ZeroFieldRS
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Zero-Field RS Phase and Second-Order Expansion (`arXiv:2602.04383v1`)

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) three
zero-field structural components of Jean-Christophe Mourrat and Adrien Schertzer, *"On the local
nature of the de Almeida-Thouless line for mixed $p$-spin glasses"*
(`The_generalized_AT-line.tex`, `arXiv:2602.04383v1`):

1. **Zero-field RS phase characterization (`The_generalized_AT-line.tex`, lines 458–479)**:
   At zero external field $h = 0$ (with $\xi_0(1) > 0$), any Dirac Parisi minimizer $\delta_q$
   must have overlap $q = 0$ (`eq_zero_of_mem_rsRegion_zero_field`,
   `parisiMinimizer_zero_field_eq_diracZero_of_mem_rsRegion`), giving the exact free-energy
   characterizations `mem_rsRegion_zero_field_iff`, `rsRegion_inter_pos_zero_field_eq`, and
   `mem_rsRegion_zero_field_iff_tendsto_paperFreeEnergy`.
2. **First and second right-derivatives of $q \mapsto F_{\mathrm{RS}}(q, \beta, 0)$ at $q = 0$
   (`The_generalized_AT-line.tex`, lines 565–577)**:
   Combines the fourth-order lower bound `rsFreeEnergy_sub_zero_ge` with the sixth-order upper
   bound `rsFreeEnergy_sub_zero_le` to establish $\partial_q^+ F_{\mathrm{RS}}(0, \beta) = 0$
   (`hasDerivWithinAt_rsFreeEnergy_zero_field_zero`) and the second-order Taylor limit
   $\frac{F_{\mathrm{RS}}(q, \beta, 0) - F_{\mathrm{RS}}(0, \beta, 0)}{q^2 / 2} \to
   \frac{1}{2}\beta^2\xi_0''(0)(1 - \beta^2\xi_0''(0))$ as $q \to 0^+$
   (`tendsto_secondDiff_rsFreeEnergy_zero_field_zero`,
   `tendsto_secondDiff_rsFreeEnergy_mixedCounterexample_zero`).
3. **Remark 3 (`\label{r.pure.psin}`, lines 273–280)**:
   Degeneracy when $\xi_0''(0) = 2 c_2 = 0$: $\mathrm{AT} \cap \{h = 0\} = \mathbb{R} \times \{0\}
   \ne \mathrm{RS} \cap \{h = 0\}$ (`exists_pos_not_mem_rsRegion_of_c2_eq_zero`,
   `atRegion_inter_zero_field_ne_rsRegion_of_c2_eq_zero`,
   `exists_pureThreeSpin_c2_eq_zero_witness`).
-/

public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Zero-Field RS Phase Characterization (`The_generalized_AT-line.tex`,
  lines 458–479) -/

section ZeroFieldRSCharacterization

/-- At zero external field $h = 0$, if $\xi_0(1) > 0$, $\beta \ne 0$, and $\delta_q$ is the
unique global minimizer of $\mathcal{P}(\cdot; \xi_0, \beta, 0)$, then $q = 0$. -/
theorem eq_zero_of_mem_rsRegion_zero_field {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (huniq : IsUniqueMinimizer (paperParisiFunctional c β 0) (parisiDirac q hq)) :
    q = 0 := by
  have hglobal : ∀ μ : ParisiMeasure,
      paperParisiFunctional c β 0 (parisiDirac q hq) ≤ paperParisiFunctional c β 0 μ :=
    fun μ ↦ huniq.1.trans_le (paperParisiInf_le_paperParisiFunctional hc β 0 μ)
  have hrs_min : IsMinOn (fun r ↦ rsFreeEnergy c r β 0) (Set.Icc 0 1) q := fun r hr ↦ by
    change rsFreeEnergy c q β 0 ≤ rsFreeEnergy c r β 0
    rw [← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq β 0,
      ← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hr β 0]
    exact hglobal (parisiDirac r hr)
  have hq_fp : q ∈ atFixedPoints c β 0 :=
    isMinOn_rsFreeEnergy_mem_atFixedPoints hc hxi hβ 0 hq hrs_min
  have hat_le : atCoeff c q β 0 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨q₂, hq₂, m, hm0, hm1, _, hlt⟩ :=
      not_isMinimizer_parisiDirac_of_one_lt_atCoeff hc hxi hβ 0 hq_fp hgt
    exact absurd hlt (not_lt_of_ge (hglobal (twoAtomParisiMeasure q q₂ hq hq₂ m hm0 hm1)))
  exact parisiDirac_eq_zero_of_atFixedPoints_of_atCoeff_le_one hc hxi hβ hq_fp hat_le

/-- Whenever $\xi_0(1) > 0$ and $(\beta, 0) \in \mathrm{RS}$, we have $\beta \ne 0$ and the
unique Parisi minimizer is $\delta_0$. -/
theorem parisiMinimizer_zero_field_eq_diracZero_of_mem_rsRegion {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) {β : ℝ}
    (hrs : (β, 0) ∈ rsRegion c) :
    β ≠ 0 ∧ parisiMinimizer (scaledPSpinWeight c β) 0 = parisiDiracZero := by
  have hβ : β ≠ 0 := by
    intro hβ0
    subst hβ0
    obtain ⟨q, hq, huniq⟩ := (mem_rsRegion_iff c 0 0).mp hrs
    have hw0 : scaledPSpinWeight c 0 = 0 := funext (scaledPSpinWeight_zero c)
    have hconst : ∀ ζ : ParisiMeasure, paperParisiFunctional c 0 0 ζ = 0 := fun ζ ↦ by
      rw [paperParisiFunctional_def, hw0, parisiFunctional_zero_weights, parisiTerminal_def,
        Real.cosh_zero, mul_one, sub_self]
    have hrange : Set.range (paperParisiFunctional c 0 0) = {0} := by
      ext y
      simp [hconst, eq_comm]
    have hsInf : sInf (Set.range (paperParisiFunctional c 0 0)) = 0 := by
      rw [hrange, csInf_singleton]
    have h0 := huniq.2 parisiDiracZero (by rw [hsInf, hconst])
    have h1 := huniq.2 parisiDiracOne (by rw [hsInf, hconst])
    exact parisiDiracZero_ne_parisiDiracOne (h0.trans h1.symm)
  refine ⟨hβ, ?_⟩
  obtain ⟨q, hq, huniq⟩ := (mem_rsRegion_iff c β 0).mp hrs
  have hq0 : q = 0 := eq_zero_of_mem_rsRegion_zero_field hc hxi hβ hq huniq
  subst hq0
  have hpos : 0 < pSpinCovSeries (scaledPSpinWeight c β) 1 := by
    rw [← xi_def, xi_eq_sq_mul_xi0]
    exact mul_pos (sq_pos_of_ne_zero hβ) hxi
  have hmin : paperParisiFunctional c β 0 parisiDiracZero = paperParisiInf c β 0 := by
    rw [← parisiDirac_zero, paperParisiInf_def]
    exact huniq.1
  symm
  refine parisiMinimizer_unique (hc.isAdmissiblePSpinWeights_mul_sqrt β) hpos 0 ?_
  rw [paperParisiFunctional_def, paperParisiInf_eq_parisiVariationalInf_sub_log_two hc] at hmin
  linarith

/-- Zero-field replica-symmetry characterization (`The_generalized_AT-line.tex`, lines 458–479):
for $\xi_0(1) > 0$ and $\beta \ne 0$, $(\beta, 0) \in \mathrm{RS}$ if and only if
$\inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0) = \frac{1}{2}\beta^2\xi_0(1)$. -/
theorem mem_rsRegion_zero_field_iff {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) :
    (β, 0) ∈ rsRegion c ↔ paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1 := by
  constructor
  · intro hrs
    obtain ⟨q, hq, huniq⟩ := (mem_rsRegion_iff c β 0).mp hrs
    have hq0 : q = 0 := eq_zero_of_mem_rsRegion_zero_field hc hxi hβ hq huniq
    subst hq0
    have hmin : paperParisiFunctional c β 0 parisiDiracZero = paperParisiInf c β 0 := by
      rw [← parisiDirac_zero, paperParisiInf_def]
      exact huniq.1
    rw [← hmin, paperParisiFunctional_diracZero hc β 0, Real.cosh_zero, Real.log_one, zero_add,
      xi_eq_sq_mul_xi0]
    ring
  · intro heq
    rw [mem_rsRegion_iff_exists_attains hc hβ hxi 0]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [parisiDirac_zero, paperParisiFunctional_diracZero hc β 0, Real.cosh_zero, Real.log_one,
      zero_add, xi_eq_sq_mul_xi0, heq]
    ring

/-- Set identity $\mathrm{RS} \cap (\mathbb{R}_+ \times \{0\}) =
\{(\beta, 0) : \beta > 0,\, \inf_\mu \mathcal{P}(\mu; \xi_0, \beta, 0) =
\frac{1}{2}\beta^2\xi_0(1)\}$ (`The_generalized_AT-line.tex`, lines 459–464). -/
theorem rsRegion_inter_pos_zero_field_eq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) :
    rsRegion c ∩ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0} =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0 ∧ paperParisiInf c p.1 0 = (1 / 2) * p.1 ^ 2 * xi0 c 1} := by
  ext ⟨β, h⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hrs, hβ, rfl⟩
    exact ⟨hβ, rfl, (mem_rsRegion_zero_field_iff hc hxi hβ.ne').mp hrs⟩
  · rintro ⟨hβ, rfl, heq⟩
    exact ⟨(mem_rsRegion_zero_field_iff hc hxi hβ.ne').mpr heq, hβ, rfl⟩

/-- Thermodynamic-limit zero-field replica-symmetry characterization
(`The_generalized_AT-line.tex`, lines 459–464): for $\xi_0(1) > 0$ and $\beta \ne 0$,
$(\beta, 0) \in \mathrm{RS}$ if and only if
$\lim_{N \to \infty} F_N(\beta, 0) = \frac{1}{2}\beta^2\xi_0(1)$. -/
theorem mem_rsRegion_zero_field_iff_tendsto_paperFreeEnergy.{u} {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0)
    (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    (β, 0) ∈ rsRegion c ↔
      Tendsto (fun N : ℕ ↦ paperFreeEnergy (P N) c (g N) β 0) atTop
        (𝓝 ((1 / 2) * β ^ 2 * xi0 c 1)) := by
  have htend := tendsto_paperFreeEnergy_eq_paperParisiInf.{u} hc β 0 Ω P g hdis
  rw [mem_rsRegion_zero_field_iff hc hxi hβ]
  exact ⟨fun heq ↦ heq ▸ htend, fun htend' ↦ tendsto_nhds_unique htend htend'⟩

end ZeroFieldRSCharacterization

/-! ### Part 2: First and Second Right-Derivatives of `q ↦ rsFreeEnergy c q β 0` at `q = 0` -/

section ZeroFieldSecondDerivative

/-- Zero-field sixth-order upper bound on
$F_{\mathrm{RS}}(q, \beta, 0) - F_{\mathrm{RS}}(0, \beta, 0)$ for all $q \ge 0$ and
$\beta \in \mathbb{R}$, deduced from `log_cosh_le_sixth_order`. -/
theorem rsFreeEnergy_sub_zero_le {c : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (β : ℝ) :
    rsFreeEnergy c q β 0 - rsFreeEnergy c 0 β 0 ≤
      (1 / 2) * β ^ 2 * (q * xi0Deriv c q - xi0 c q) -
        (1 / 4) * β ^ 4 * (xi0Deriv c q) ^ 2 +
        (1 / 3) * β ^ 6 * (xi0Deriv c q) ^ 3 := by
  let l : ℝ := (1 / 2) * β ^ 2 * xi0Deriv c q
  have hl : 0 ≤ l := mul_nonneg (by positivity) (xi0Deriv_nonneg hq)
  have hint := integral_log_cosh_sqrt_sub_le l hl
  have hsqrt : Real.sqrt (2 * l) = |β| * Real.sqrt (xi0Deriv c q) := by
    have h2l : 2 * l = β ^ 2 * xi0Deriv c q := by dsimp only [l]; ring
    rw [h2l, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  have hint_eq :
      (∫ z, Real.log (Real.cosh (0 + β * Real.sqrt (xi0Deriv c q) * z)) ∂gaussianReal 0 1) =
        ∫ z, Real.log (Real.cosh (Real.sqrt (2 * l) * z)) ∂gaussianReal 0 1 := by
    congr 1
    ext z
    rcases le_or_gt 0 β with hβ | hβ
    · rw [hsqrt, abs_of_nonneg hβ, zero_add, mul_assoc]
    · have heq : 0 + β * Real.sqrt (xi0Deriv c q) * z =
          -(|β| * Real.sqrt (xi0Deriv c q) * z) := by
        rw [abs_of_neg hβ]
        ring
      rw [heq, Real.cosh_neg, hsqrt]
  rw [rsFreeEnergy_def, rsFreeEnergy_zero_right, Real.cosh_zero, Real.log_one, zero_add, hint_eq]
  have halg : -l ^ 2 + (8 / 3) * l ^ 3 =
      -(1 / 4) * β ^ 4 * (xi0Deriv c q) ^ 2 + (1 / 3) * β ^ 6 * (xi0Deriv c q) ^ 3 := by
    dsimp only [l]
    ring
  have hsplit : (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c q - (1 - q) * xi0Deriv c q) -
      (1 / 2) * β ^ 2 * xi0 c 1 =
      -l + (1 / 2) * β ^ 2 * (q * xi0Deriv c q - xi0 c q) := by
    dsimp only [l]
    ring
  linarith

private noncomputable def xi0QuadRem (c : ℕ → ℝ) (P : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range P, ((k + 1 : ℕ) : ℝ) * c (k + 2) * q ^ k

private noncomputable def xi0LinRem (c : ℕ → ℝ) (P : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range P, ((k + 2 : ℕ) : ℝ) * c (k + 2) * q ^ k

private lemma continuous_xi0QuadRem (c : ℕ → ℝ) (P : ℕ) : Continuous (xi0QuadRem c P) := by
  rw [show xi0QuadRem c P =
      fun q ↦ ∑ k ∈ Finset.range P, ((k + 1 : ℕ) : ℝ) * c (k + 2) * q ^ k from rfl]
  fun_prop

private lemma continuous_xi0LinRem (c : ℕ → ℝ) (P : ℕ) : Continuous (xi0LinRem c P) := by
  rw [show xi0LinRem c P =
      fun q ↦ ∑ k ∈ Finset.range P, ((k + 2 : ℕ) : ℝ) * c (k + 2) * q ^ k from rfl]
  fun_prop

private lemma mul_xi0Deriv_sub_xi0_eq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) (q : ℝ) :
    q * xi0Deriv c q - xi0 c q = q ^ 2 * xi0QuadRem c P q := by
  rw [xi0Deriv_eq_sum hc hP q, xi0_eq_sum hc hP q, xi0QuadRem, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma xi0Deriv_eq_mul_xi0LinRem {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) (q : ℝ) :
    xi0Deriv c q = q * xi0LinRem c P q := by
  rw [xi0Deriv_eq_sum hc hP q, xi0LinRem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma xi0QuadRem_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) :
    xi0QuadRem c P 0 = (1 / 2) * xi0SecondDeriv c 0 := by
  rw [xi0SecondDeriv_zero hc]
  rcases Nat.eq_zero_or_pos P with rfl | hP0
  · have hc2 : c 2 = 0 := hP 2 (by omega)
    simp [xi0QuadRem, hc2]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP0.ne'
    simp only [xi0QuadRem, Finset.sum_range_succ', pow_zero, mul_one,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add]
    norm_num
    ring

private lemma xi0LinRem_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) :
    xi0LinRem c P 0 = xi0SecondDeriv c 0 := by
  rw [xi0SecondDeriv_zero hc]
  rcases Nat.eq_zero_or_pos P with rfl | hP0
  · have hc2 : c 2 = 0 := hP 2 (by omega)
    simp [xi0LinRem, hc2]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP0.ne'
    simp only [xi0LinRem, Finset.sum_range_succ', pow_zero, mul_one,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add]
    norm_num

/-- Second-order right-derivative limit of $q \mapsto F_{\mathrm{RS}}(q, \beta, 0)$ at $q = 0$:
$\lim_{q \to 0^+} \frac{F_{\mathrm{RS}}(q, \beta, 0) - F_{\mathrm{RS}}(0, \beta, 0)}{q^2 / 2} =
\frac{1}{2}\beta^2\xi_0''(0)(1 - \beta^2\xi_0''(0))$ (`The_generalized_AT-line.tex`,
line 570). -/
theorem tendsto_secondDiff_rsFreeEnergy_zero_field_zero {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    Tendsto (fun q : ℝ ↦ (rsFreeEnergy c q β 0 - rsFreeEnergy c 0 β 0) / (q ^ 2 / 2))
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * β ^ 2 * xi0SecondDeriv c 0 * (1 - β ^ 2 * xi0SecondDeriv c 0))) := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  let lower : ℝ → ℝ := fun q ↦
    β ^ 2 * xi0QuadRem c P q - (1 / 2) * β ^ 4 * (xi0LinRem c P q) ^ 2
  let upper : ℝ → ℝ := fun q ↦
    lower q + (2 / 3) * β ^ 6 * q * (xi0LinRem c P q) ^ 3
  have hcont_lo : Continuous lower :=
    (continuous_const.mul (continuous_xi0QuadRem c P)).sub
      (continuous_const.mul ((continuous_xi0LinRem c P).pow 2))
  have hcont_hi : Continuous upper :=
    hcont_lo.add ((continuous_const.mul continuous_id).mul ((continuous_xi0LinRem c P).pow 3))
  have hval_lo : lower 0 =
      (1 / 2) * β ^ 2 * xi0SecondDeriv c 0 * (1 - β ^ 2 * xi0SecondDeriv c 0) := by
    dsimp only [lower]
    rw [xi0QuadRem_zero hc hP, xi0LinRem_zero hc hP]
    ring
  have hval_hi : upper 0 =
      (1 / 2) * β ^ 2 * xi0SecondDeriv c 0 * (1 - β ^ 2 * xi0SecondDeriv c 0) := by
    dsimp only [upper]
    rw [hval_lo]
    ring
  have htend_lo : Tendsto lower (𝓝[>] 0)
      (𝓝 ((1 / 2) * β ^ 2 * xi0SecondDeriv c 0 * (1 - β ^ 2 * xi0SecondDeriv c 0))) :=
    hval_lo ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont_lo.continuousAt
  have htend_hi : Tendsto upper (𝓝[>] 0)
      (𝓝 ((1 / 2) * β ^ 2 * xi0SecondDeriv c 0 * (1 - β ^ 2 * xi0SecondDeriv c 0))) :=
    hval_hi ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont_hi.continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi
    (eventually_of_mem self_mem_nhdsWithin fun q (hq : 0 < q) ↦ ?_)
    (eventually_of_mem self_mem_nhdsWithin fun q (hq : 0 < q) ↦ ?_)
  · have hq2_pos : 0 < q ^ 2 / 2 := by positivity
    rw [le_div_iff₀ hq2_pos]
    have hge := rsFreeEnergy_sub_zero_ge (c := c) hq.le β
    have hid : lower q * (q ^ 2 / 2) =
        (1 / 2) * β ^ 2 * (q * xi0Deriv c q - xi0 c q) -
          (1 / 4) * β ^ 4 * (xi0Deriv c q) ^ 2 := by
      dsimp only [lower]
      rw [mul_xi0Deriv_sub_xi0_eq hc hP q, xi0Deriv_eq_mul_xi0LinRem hc hP q]
      ring
    linarith
  · have hq2_pos : 0 < q ^ 2 / 2 := by positivity
    rw [div_le_iff₀ hq2_pos]
    have hle := rsFreeEnergy_sub_zero_le (c := c) hq.le β
    have hid : upper q * (q ^ 2 / 2) =
        (1 / 2) * β ^ 2 * (q * xi0Deriv c q - xi0 c q) -
          (1 / 4) * β ^ 4 * (xi0Deriv c q) ^ 2 +
          (1 / 3) * β ^ 6 * (xi0Deriv c q) ^ 3 := by
      dsimp only [upper, lower]
      rw [mul_xi0Deriv_sub_xi0_eq hc hP q, xi0Deriv_eq_mul_xi0LinRem hc hP q]
      ring
    linarith

/-- First right-derivative $\partial_q^+ F_{\mathrm{RS}}(0, \beta) = 0$ at $q = 0$
(`The_generalized_AT-line.tex`, line 568). -/
theorem hasDerivWithinAt_rsFreeEnergy_zero_field_zero {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    HasDerivWithinAt (fun q : ℝ ↦ rsFreeEnergy c q β 0) 0 (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hset]
  have h2 := tendsto_secondDiff_rsFreeEnergy_zero_field_zero hc β
  have hq2 : Tendsto (fun q : ℝ ↦ q / 2) (𝓝[>] 0) (𝓝 (0 / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.div_const 2)
  have hprod := h2.mul hq2
  rw [zero_div, mul_zero] at hprod
  refine hprod.congr' (eventually_of_mem self_mem_nhdsWithin fun q (hq : 0 < q) ↦ ?_)
  rw [slope_def_field, sub_zero]
  field_simp [hq.ne']

/-- Second right-derivative evaluation for the mixed $p$-spin model
$\xi_0(r) = \frac{1}{2}r^2 + \frac{1}{p}(Cr)^p$ ($p \ge 3$, $C \ge 0$):
$\partial_q^2 F_{\mathrm{RS}}(0, \beta) = \frac{\beta^2}{2}(1 - \beta^2)$
(`The_generalized_AT-line.tex`, line 570). -/
theorem tendsto_secondDiff_rsFreeEnergy_mixedCounterexample_zero {p : ℕ} (hp : 3 ≤ p)
    {C : ℝ} (hC : 0 ≤ C) (β : ℝ) :
    Tendsto (fun q : ℝ ↦
      (rsFreeEnergy (mixedCounterexampleCoeffs p C) q β 0 -
        rsFreeEnergy (mixedCounterexampleCoeffs p C) 0 β 0) / (q ^ 2 / 2))
      (𝓝[>] 0) (𝓝 ((β ^ 2 / 2) * (1 - β ^ 2))) := by
  have hc := isFiniteNonnegPSpinCoeffs_mixedCounterexample hp hC
  have h := tendsto_secondDiff_rsFreeEnergy_zero_field_zero hc β
  rw [xi0SecondDeriv_mixedCounterexample_zero hp hC] at h
  convert h using 2
  ring

end ZeroFieldSecondDerivative

/-! ### Part 3: Remark 3 — Degeneracy When $\xi_0''(0) = 0$ -/

section RemarkThree

private lemma paperParisiInf_zero_le_sqrt {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hlow : 2 * Real.log 2 < β ^ 2 * xi0 c 1) :
    paperParisiInf c β 0 ≤ Real.sqrt (2 * (β ^ 2 * xi0 c 1) * Real.log 2) - Real.log 2 := by
  let w : ℕ → ℝ := scaledPSpinWeight c β
  have hw := hc.isAdmissiblePSpinWeights_mul_sqrt β
  have hlow_w : 2 * Real.log 2 < pSpinCovSeries w 1 := by
    rw [← xi_def, xi_eq_sq_mul_xi0]
    exact hlow
  let Ω : ℕ → Type := fun N ↦ PSpinCouplingIndex N → ℝ
  let P : ∀ N, Measure (Ω N) := fun N ↦
    Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1
  let g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ := fun _ idx ω ↦ ω idx
  have htend := (mixed_pSpin_parisi_formula.{0} hw 0).2.2.1 Ω P g
    fun N _ ↦ isStandardGaussianDisorder_infinitePi N
  rw [paperParisiInf_eq_parisiVariationalInf_sub_log_two hc β 0]
  have h1 : parisiVariationalInf w 0 ≤ Real.sqrt (2 * pSpinCovSeries w 1 * Real.log 2) :=
    le_of_tendsto' htend fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [pSpinFreeEnergy_zero_dim]; exact Real.sqrt_nonneg _
      · exact pSpinFreeEnergy_zero_le_sqrt hN hw hlow_w (isStandardGaussianDisorder_infinitePi N)
  rw [← xi_def, xi_eq_sq_mul_xi0] at h1
  exact sub_le_sub_right h1 (Real.log 2)

private lemma xi0_one_eq_sum_from_three {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hc2 : c 2 = 0) {P : ℕ} (hP : ∀ p : ℕ, P ≤ p → c p = 0) :
    xi0 c 1 = ∑ k ∈ Finset.range (P - 1), c (k + 3) := by
  rw [xi0_eq_sum hc hP 1]
  rcases Nat.eq_zero_or_pos P with rfl | hP0
  · rw [show (0 : ℕ) - 1 = 0 by rfl, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP0.ne'
    simp only [Finset.sum_range_succ', zero_add, one_pow, mul_one, hc2, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_assoc]

/-- **Remark 3 (`\label{r.pure.psin}`, line 279)**: whenever $\xi_0''(0) = 2 c_2 = 0$ and
$\xi_0(1) > 0$, there exists an inverse temperature $\beta > 0$ such that $(\beta, 0) \notin
\mathrm{RS}$. -/
theorem exists_pos_not_mem_rsRegion_of_c2_eq_zero {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hc2 : c 2 = 0) (hxi : 0 < xi0 c 1) :
    ∃ β : ℝ, 0 < β ∧ (β, 0) ∉ rsRegion c := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  let S₃ : ℝ := ∑ k ∈ Finset.range (P - 1), c (k + 3)
  have hS₃_eq : xi0 c 1 = S₃ := xi0_one_eq_sum_from_three hc hc2 hP
  have hS₃_pos : 0 < S₃ := hS₃_eq ▸ hxi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let β : ℝ := Real.sqrt (8 * Real.log 2 / S₃) + 1
  have hβ_pos : 0 < β := by positivity
  refine ⟨β, hβ_pos, fun hrs ↦ ?_⟩
  have hinf_eq : paperParisiInf c β 0 = (1 / 2) * β ^ 2 * xi0 c 1 :=
    (mem_rsRegion_zero_field_iff hc hxi hβ_pos.ne').mp hrs
  have h8 : 8 * Real.log 2 < β ^ 2 * xi0 c 1 := by
    have h1 : Real.sqrt (8 * Real.log 2 / S₃) < β := by dsimp only [β]; linarith
    have h2 : 8 * Real.log 2 / S₃ < β ^ 2 := (Real.sqrt_lt' hβ_pos).mp h1
    have h3 : 8 * Real.log 2 < β ^ 2 * S₃ := (div_lt_iff₀ hS₃_pos).mp h2
    rwa [hS₃_eq]
  have hlow : 2 * Real.log 2 < β ^ 2 * xi0 c 1 := by linarith
  have hinf_le := paperParisiInf_zero_le_sqrt hc hlow
  have hX_pos : 0 < β ^ 2 * xi0 c 1 := by linarith
  have hdiff_pos : 0 < (1 / 4 : ℝ) * (β ^ 2 * xi0 c 1) * (β ^ 2 * xi0 c 1 - 8 * Real.log 2) :=
    mul_pos (by positivity) (sub_pos.mpr h8)
  have hsq :
      2 * (β ^ 2 * xi0 c 1) * Real.log 2 < ((1 / 2 : ℝ) * (β ^ 2 * xi0 c 1)) ^ 2 := by
    have hid : ((1 / 2 : ℝ) * (β ^ 2 * xi0 c 1)) ^ 2 - 2 * (β ^ 2 * xi0 c 1) * Real.log 2 =
        (1 / 4 : ℝ) * (β ^ 2 * xi0 c 1) * (β ^ 2 * xi0 c 1 - 8 * Real.log 2) := by ring
    linarith [hdiff_pos, hid]
  have hsqrt :
      Real.sqrt (2 * (β ^ 2 * xi0 c 1) * Real.log 2) < (1 / 2 : ℝ) * (β ^ 2 * xi0 c 1) :=
    (Real.sqrt_lt' (by positivity)).mpr hsq
  have hlt : (1 / 2) * β ^ 2 * xi0 c 1 < (1 / 2) * β ^ 2 * xi0 c 1 :=
    calc (1 / 2) * β ^ 2 * xi0 c 1
        = paperParisiInf c β 0 := hinf_eq.symm
      _ ≤ Real.sqrt (2 * (β ^ 2 * xi0 c 1) * Real.log 2) - Real.log 2 := hinf_le
      _ < (1 / 2) * (β ^ 2 * xi0 c 1) - Real.log 2 := sub_lt_sub_right hsqrt _
      _ < (1 / 2) * β ^ 2 * xi0 c 1 := by linarith [hlog2_pos]
  exact lt_irrefl _ hlt

/-- **Remark 3 (`\label{r.pure.psin}`, lines 273–280)**: whenever $\xi_0''(0) = 2 c_2 = 0$, we
have $\mathrm{AT} \cap \{h = 0\} = \mathbb{R} \times \{0\} \ne \mathrm{RS} \cap \{h = 0\}$, and in
particular $\mathrm{AT} \not\subset \mathrm{RS}$. -/
theorem atRegion_inter_zero_field_ne_rsRegion_of_c2_eq_zero {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hc2 : c 2 = 0) :
    atRegion c ∩ {p : ℝ × ℝ | p.2 = 0} ≠ rsRegion c ∩ {p : ℝ × ℝ | p.2 = 0} ∧
      ¬ (atRegion c ⊆ rsRegion c) := by
  have hex : ∃ β : ℝ, (β, 0) ∉ rsRegion c := by
    rcases (xi0_nonneg (c := c) zero_le_one).eq_or_lt with hxi0 | hxi
    · refine ⟨1, ?_⟩
      rintro ⟨q, hq, _, huniq⟩
      have hht : (1 : ℝ) ^ 2 * xi0 c 1 ≤ 1 / 4 := by rw [← hxi0, mul_zero]; norm_num
      have hinf0 : paperParisiInf c 1 0 = 0 := by
        rw [paperParisiInf_eq_rsZero_of_high_temp hc hht, ← hxi0, mul_zero]
      have hval0 : paperParisiFunctional c 1 0 parisiDiracZero =
          sInf (Set.range (paperParisiFunctional c 1 0)) := by
        rw [← paperParisiInf_def, hinf0, paperParisiFunctional_diracZero hc 1 0,
          Real.cosh_zero, Real.log_one, zero_add, xi_eq_sq_mul_xi0, ← hxi0, mul_zero, mul_zero]
      have hxi'1 : xi0Deriv c 1 = 0 := by
        obtain ⟨P, hP⟩ := hc.exists_support_bound
        have hsum0 : ∑ k ∈ Finset.range P, c (k + 2) * (1 : ℝ) ^ (k + 2) = 0 := by
          rw [← xi0_eq_sum hc hP 1, ← hxi0]
        have hterm0 : ∀ k ∈ Finset.range P, c (k + 2) = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (hc.nonneg (k + 2)) (by positivity)).mp hsum0
          intro k hk
          simpa using hall k hk
        rw [xi0Deriv_eq_sum hc hP 1]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hterm0 k hk]
      have hq1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hval1 : paperParisiFunctional c 1 0 parisiDiracOne =
          sInf (Set.range (paperParisiFunctional c 1 0)) := by
        rw [← paperParisiInf_def, hinf0, ← parisiDirac_one,
          paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq1 1 0,
          rsFreeEnergy_one, hxi'1]
        simp
      have heq01 : parisiDiracZero = parisiDiracOne :=
        (huniq parisiDiracZero hval0).trans (huniq parisiDiracOne hval1).symm
      rw [← parisiDirac_zero, ← parisiDirac_one] at heq01
      exact zero_ne_one (parisiDirac_inj ⟨le_rfl, zero_le_one⟩ hq1 heq01)
    · obtain ⟨β, _, hnot_rs⟩ := exists_pos_not_mem_rsRegion_of_c2_eq_zero hc hc2 hxi
      exact ⟨β, hnot_rs⟩
  obtain ⟨β, hnot_rs⟩ := hex
  have hat_zero : (β, 0) ∈ atRegion c ∩ {p : ℝ × ℝ | p.2 = 0} := by
    rw [atRegion_inter_zero_field_of_c2_eq_zero hc hc2]
    rfl
  refine ⟨fun heq ↦ ?_, fun hsub ↦ hnot_rs (hsub hat_zero.1)⟩
  have hmem := heq ▸ hat_zero
  exact hnot_rs hmem.1

/-- Non-vacuity witness for Remark 3: the pure $3$-spin model
$\xi_0(r) = r^3$ satisfies `IsFiniteNonnegPSpinCoeffs`, $c_2 = 0$, $\xi_0(1) = 1 > 0$,
$\mathrm{AT} \cap \{h = 0\} \ne \mathrm{RS} \cap \{h = 0\}$, and $\mathrm{AT} \not\subset
\mathrm{RS}$. -/
theorem exists_pureThreeSpin_c2_eq_zero_witness :
    ∃ (c : ℕ → ℝ),
      IsFiniteNonnegPSpinCoeffs c ∧
      c 2 = 0 ∧
      0 < xi0 c 1 ∧
      atRegion c ∩ {p : ℝ × ℝ | p.2 = 0} ≠ rsRegion c ∩ {p : ℝ × ℝ | p.2 = 0} ∧
      ¬ (atRegion c ⊆ rsRegion c) := by
  let c : ℕ → ℝ := Function.update (0 : ℕ → ℝ) 3 1
  have hc : IsFiniteNonnegPSpinCoeffs c := by
    refine ⟨fun p ↦ ?_, fun p hp ↦ ?_, ?_⟩
    · by_cases hp : p = 3
      · subst hp; simp [c]
      · simp [c, hp]
    · simp [c, show p ≠ 3 by omega]
    · refine (Set.finite_singleton 3).subset fun p hp ↦ ?_
      by_contra hne
      have hp3 : p ≠ 3 := by simpa using hne
      exact hp (by simp [c, hp3])
  have hc2 : c 2 = 0 := by simp [c]
  have hxi1 : xi0 c 1 = 1 := by
    rw [xi0_eq_sum hc (P := 4) (fun p hp ↦ by simp [c, show p ≠ 3 by omega]) 1]
    simp [Finset.sum_range_succ, c]
  obtain ⟨hne, hsub⟩ := atRegion_inter_zero_field_ne_rsRegion_of_c2_eq_zero hc hc2
  exact ⟨c, hc, hc2, by linarith, hne, hsub⟩

end RemarkThree

end Papers.arxiv_2602_04383
