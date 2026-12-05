module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyun-Young Park, Si-Hyeon Lee, "Optimal
   Regret Exponents for Bayesian Statistical Decision Problems", arXiv:2606.08895 (v1),
   https://arxiv.org/abs/2606.08895, DOI: https://doi.org/10.1109/LSP.2026.3715442. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08895.RegretHypergraph
public import Papers.arxiv_2606_08895.ChernoffExclusion

/-!
# Main Regret Exponent Theorem and Applications

This module formalizes Section V (integral bounds $C_n, C_n', C_n''$, Equations (26) and (33), and
the proof of Theorem 2), Section IV (Theorem 2, ), Section IV-A
(recovery of Hypothesis Testing Equation (6) and Hypothesis Exclusion Equation (7)), and
Section IV-B (List Hypothesis Testing Equation (15)). Concrete intended-domain non-vacuity
witnesses (including mixed-support, disjoint-support, and non-zero-one loss models) live in
`Papers.arxiv_2606_08895.Examples`.

## Main declarations

- `Papers.arxiv_2606_08895.regretSupportSumIntegral`,
  `Papers.arxiv_2606_08895.regretSupportMinMaxIntegral`,
  `Papers.arxiv_2606_08895.maxMinIncompatibleIntegral`:
  the intermediate integral quantities $C_n$, $C_n'$, and $C_n''$ (`main.tex:301, 314, 339`).
- `Papers.arxiv_2606_08895.minPosRegret_mul_regretSupportMinMaxIntegral_le_optBayesRisk`,
  `Papers.arxiv_2606_08895.optBayesRisk_le_card_mul_maxPosRegret_mul_regretSupportMinMaxIntegral`:
  **Equation (26) (, `main.tex:310`)**:
  $m C_n' \le R_n(P, \eta, \ell^{\mathrm{reg}}) \le |\mathcal{H}| M C_n'$.
- `Papers.arxiv_2606_08895.minPosRegret_mul_maxMinIncompatibleIntegral_le_optBayesRisk`,
  `Papers.arxiv_2606_08895.optBayesRisk_le_card_mul_two_pow_mul_maxPosRegret_mul`:
  **Equation (33) (, `main.tex:335`)**:
  $m C_n'' \le R_n(P, \eta, \ell^{\mathrm{reg}}) \le |\mathcal{H}| 2^{|\mathcal{H}|} M C_n''$.
- `Papers.arxiv_2606_08895.tendsto_rpow_optBayesRisk_regretLoss`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_regretLoss`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_regretLoss_real`,
  `Papers.arxiv_2606_08895.chernoffAffinity_lt_one_of_ne`,
  `Papers.arxiv_2606_08895.chernoffAffinity_lt_one_of_injective`,
  `Papers.arxiv_2606_08895.multChernoffInfo_pos_of_injective`,
  `Papers.arxiv_2606_08895.sInf_multChernoffInfo_minIncompatibleFinsets_pos`,
  `Papers.arxiv_2606_08895.tendsto_optBayesRisk_regretLoss_zero`:
  **Theorem 2 (, `main.tex:229–237`)**:
  $\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell^{\mathrm{reg}}) =
  \min_{T \in \mathcal{T}_\ell} C(\{P_h\}_{h \in T}) > 0$ in $\overline{\mathbb{R}}$
  (unconditionally for both overlapping and disjoint supports), real-valued finite-exponent
  specialization, and exponential decay $R_n(P, \eta, \ell^{\mathrm{reg}}) \to 0$.
- `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_htLoss`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_htLoss_pairs`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_htLoss_real`:
  **Equation (6) (, `main.tex:152, 240–243`)** for Hypothesis Testing.
- `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_heLoss_from_main`:
  recovery of **Equation (7) (, `main.tex:165, 243–246`)** from Theorem 2.
- `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_listHtLoss`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_listHtLoss_real`:
  **Equation (15) (`main.tex:258–260`)** for List Hypothesis Testing.
-/

@[expose] public section

namespace Papers.arxiv_2606_08895

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Section V: Intermediate Integrals $C_n, C_n', C_n''$ and Equations (26) & (33) -/

section SectionVIntegralBounds

variable {H A X : Type*} [MeasurableSpace X]

private lemma mul_sInf_univ_le [Finite A] [Nonempty A] {c : ℝ} (hc : 0 ≤ c)
    {f g : A → ℝ} (hfg : ∀ a, c * f a ≤ g a) :
    c * sInf (f '' Set.univ) ≤ sInf (g '' Set.univ) := by
  refine le_csInf (Set.univ_nonempty.image g) ?_
  rintro _ ⟨a, _, rfl⟩
  exact (mul_le_mul_of_nonneg_left
    (csInf_le (Set.finite_univ.image f).bddBelow ⟨a, Set.mem_univ a, rfl⟩) hc).trans (hfg a)

private lemma sInf_univ_le_mul [Finite A] [Nonempty A] {c : ℝ}
    {f g : A → ℝ} (hfg : ∀ a, f a ≤ c * g a) :
    sInf (f '' Set.univ) ≤ c * sInf (g '' Set.univ) := by
  rcases Set.Nonempty.csInf_mem (Set.univ_nonempty.image g) (Set.finite_univ.image g) with
    ⟨a, _, heq⟩
  rw [← heq]
  exact (csInf_le (Set.finite_univ.image f).bddBelow ⟨a, Set.mem_univ a, rfl⟩).trans (hfg a)

private lemma integrable_of_nonneg_of_le_const_mul_sum_jointDensity [Fintype H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (η : H → ℝ) (n : ℕ) {C : ℝ}
    {F : (Fin n → X) → ℝ} (hF_meas : Measurable F) (hF_nn : ∀ x, 0 ≤ F x)
    (hF_le : ∀ x, F x ≤ C * ∑ h : H, jointDensity P μ η n h x) :
    Integrable F (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ((integrable_finsetSum Finset.univ fun h _ ↦
      integrable_jointDensity P μ η n h).const_mul C).mono'
    hF_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hF_nn x)]
  exact hF_le x

/-- The intermediate integral $C_n := \int_{\mathcal{X}^n} \left(\min_{a \in \mathcal{A}}
\sum_{h \in S_\ell(a)} p(h, x^n)\right) d\mu^{\otimes n}(x^n)$ (`main.tex:301`). -/
noncomputable irreducible_def regretSupportSumIntegral [Fintype H]
    (P : H → Measure X) (μ : Measure X) (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → X,
    sInf ((fun a : A ↦ ∑ h ∈ regretSupportFinset ℓ a, jointDensity P μ η n h x) '' Set.univ)
    ∂Measure.pi fun _ : Fin n ↦ μ

/-- The intermediate integral $C_n' := \int_{\mathcal{X}^n} \left(\min_{a \in \mathcal{A}}
\max_{h \in S_\ell(a)} p(h, x^n)\right) d\mu^{\otimes n}(x^n)$ (`main.tex:314`). -/
noncomputable irreducible_def regretSupportMinMaxIntegral
    (P : H → Measure X) (μ : Measure X) (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → X,
    sInf ((fun a : A ↦ sSup ((fun h : H ↦ jointDensity P μ η n h x) '' regretSupport ℓ a)) ''
      Set.univ)
    ∂Measure.pi fun _ : Fin n ↦ μ

/-- The intermediate maximum-minimum integral
$C_n'' := \max_{T \in \mathcal{T}_\ell} \int_{\mathcal{X}^n} \left(\min_{h \in T} p(h, x^n)\right)
d\mu^{\otimes n}(x^n)$ (`main.tex:339`). -/
noncomputable irreducible_def maxMinIncompatibleIntegral [Fintype H] [Finite A]
    (P : H → Measure X) (μ : Measure X) (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun T : Finset H ↦
      ∫ x : Fin n → X, sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))
        ∂Measure.pi fun _ : Fin n ↦ μ) ''
    (minIncompatibleFinsets ℓ : Set (Finset H)))

private lemma integrable_sInf_sum_regretLoss [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    Integrable (fun x : Fin n → X ↦
        sInf ((fun a : A ↦ ∑ h : H, jointDensity P μ η n h x * regretLoss ℓ h a) '' Set.univ))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hM_nn : 0 ≤ maxPosRegret ℓ :=
    (minPosRegret_pos hinc).le.trans (minPosRegret_le_maxPosRegret hinc)
  refine integrable_of_nonneg_of_le_const_mul_sum_jointDensity P μ η n (C := maxPosRegret ℓ)
    (measurable_sInf_image_set Set.univ fun a _ ↦
      Finset.measurable_sum Finset.univ fun h _ ↦
        (measurable_jointDensity P μ η n h).mul_const _)
    (fun x ↦ Real.sInf_nonneg (by
      rintro _ ⟨a, _, rfl⟩
      exact Finset.sum_nonneg fun h _ ↦
        mul_nonneg (jointDensity_nonneg P μ (hη h) n x) (regretLoss_nonneg ℓ h a)))
    fun x ↦ ?_
  calc
    sInf ((fun a : A ↦ ∑ h : H, jointDensity P μ η n h x * regretLoss ℓ h a) '' Set.univ) ≤
        ∑ h : H, jointDensity P μ η n h x * regretLoss ℓ h a₀ :=
      csInf_le (Set.finite_univ.image _).bddBelow ⟨a₀, Set.mem_univ a₀, rfl⟩
    _ ≤ maxPosRegret ℓ * ∑ h ∈ regretSupportFinset ℓ a₀, jointDensity P μ η n h x :=
      sum_mul_regretLoss_le_maxPosRegret_mul_sum ℓ (fun h ↦ jointDensity_nonneg P μ (hη h) n x) a₀
    _ ≤ maxPosRegret ℓ * ∑ h : H, jointDensity P μ η n h x :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun h ↦ jointDensity_nonneg P μ (hη h) n x) hM_nn

private lemma integrable_sInf_sum_regretSupport [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    (ℓ : H → A → ℝ) (n : ℕ) :
    Integrable (fun x : Fin n → X ↦
        sInf ((fun a : A ↦ ∑ h ∈ regretSupportFinset ℓ a, jointDensity P μ η n h x) '' Set.univ))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine integrable_of_nonneg_of_le_const_mul_sum_jointDensity P μ η n (C := 1)
    (measurable_sInf_image_set Set.univ fun a _ ↦
      Finset.measurable_sum (regretSupportFinset ℓ a) fun h _ ↦
        measurable_jointDensity P μ η n h)
    (fun x ↦ Real.sInf_nonneg (by
      rintro _ ⟨a, _, rfl⟩
      exact Finset.sum_nonneg fun h _ ↦ jointDensity_nonneg P μ (hη h) n x))
    fun x ↦ ?_
  rw [one_mul]
  exact (csInf_le (Set.finite_univ.image _).bddBelow ⟨a₀, Set.mem_univ a₀, rfl⟩).trans
    (Finset.sum_le_univ_sum_of_nonneg fun h ↦ jointDensity_nonneg P μ (hη h) n x)

private lemma integrable_sInf_sSup_regretSupport [Finite H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    Integrable (fun x : Fin n → X ↦
        sInf ((fun a : A ↦ sSup ((fun h : H ↦ jointDensity P μ η n h x) '' regretSupport ℓ a)) ''
          Set.univ))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  cases nonempty_fintype H
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine integrable_of_nonneg_of_le_const_mul_sum_jointDensity P μ η n (C := 1)
    (measurable_sInf_image_set Set.univ fun a _ ↦
      measurable_sSup_image_set (regretSupport ℓ a) fun h _ ↦
        measurable_jointDensity P μ η n h)
    (fun x ↦ Real.sInf_nonneg (by
      rintro _ ⟨a, _, rfl⟩
      exact Real.sSup_nonneg (by
        rintro _ ⟨h, _, rfl⟩; exact jointDensity_nonneg P μ (hη h) n x)))
    fun x ↦ ?_
  rw [one_mul]
  exact (csInf_le (Set.finite_univ.image _).bddBelow ⟨a₀, Set.mem_univ a₀, rfl⟩).trans
    ((sSup_regretSupport_le_sum hinc (fun h ↦ jointDensity_nonneg P μ (hη h) n x) a₀).trans
      (Finset.sum_le_univ_sum_of_nonneg fun h ↦ jointDensity_nonneg P μ (hη h) n x))

/-- **Lower bound $m C_n \le R_n(P, \eta, \ell^{\mathrm{reg}})$ (`main.tex:297`).** -/
theorem minPosRegret_mul_regretSupportSumIntegral_le_optBayesRisk
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    minPosRegret ℓ * regretSupportSumIntegral P μ η ℓ n ≤
      optBayesRisk P η (regretLoss ℓ) n := by
  rw [regretSupportSumIntegral_def,
    optBayesRisk_eq_integral_sInf_sum_jointDensity P μ hdom η (regretLoss ℓ) n,
    ← integral_const_mul]
  refine integral_mono
    ((integrable_sInf_sum_regretSupport P μ hη ℓ n).const_mul (minPosRegret ℓ))
    (integrable_sInf_sum_regretLoss P μ hη hinc n) fun x ↦ ?_
  exact mul_sInf_univ_le (minPosRegret_pos hinc).le fun a ↦
    minPosRegret_mul_sum_le_sum_mul_regretLoss ℓ (fun h ↦ jointDensity_nonneg P μ (hη h) n x) a

/-- **Upper bound $R_n(P, \eta, \ell^{\mathrm{reg}}) \le M C_n$ (`main.tex:297`).** -/
theorem optBayesRisk_le_maxPosRegret_mul_regretSupportSumIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    optBayesRisk P η (regretLoss ℓ) n ≤
      maxPosRegret ℓ * regretSupportSumIntegral P μ η ℓ n := by
  rw [regretSupportSumIntegral_def,
    optBayesRisk_eq_integral_sInf_sum_jointDensity P μ hdom η (regretLoss ℓ) n,
    ← integral_const_mul]
  refine integral_mono
    (integrable_sInf_sum_regretLoss P μ hη hinc n)
    ((integrable_sInf_sum_regretSupport P μ hη ℓ n).const_mul (maxPosRegret ℓ)) fun x ↦ ?_
  exact sInf_univ_le_mul fun a ↦
    sum_mul_regretLoss_le_maxPosRegret_mul_sum ℓ (fun h ↦ jointDensity_nonneg P μ (hη h) n x) a

/-- **Comparison $C_n' \le C_n$ (`main.tex:305`).** -/
theorem regretSupportMinMaxIntegral_le_regretSupportSumIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    regretSupportMinMaxIntegral P μ η ℓ n ≤ regretSupportSumIntegral P μ η ℓ n := by
  rw [regretSupportMinMaxIntegral_def, regretSupportSumIntegral_def]
  refine integral_mono
    (integrable_sInf_sSup_regretSupport P μ hη hinc n)
    (integrable_sInf_sum_regretSupport P μ hη ℓ n) fun x ↦ ?_
  simpa only [one_mul] using mul_sInf_univ_le zero_le_one fun a ↦ by
    rw [one_mul]
    exact sSup_regretSupport_le_sum hinc (fun h ↦ jointDensity_nonneg P μ (hη h) n x) a

/-- **Comparison $C_n \le |\mathcal{H}| C_n'$ (`main.tex:306`).** -/
theorem regretSupportSumIntegral_le_card_mul_regretSupportMinMaxIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    regretSupportSumIntegral P μ η ℓ n ≤
      (Fintype.card H : ℝ) * regretSupportMinMaxIntegral P μ η ℓ n := by
  rw [regretSupportMinMaxIntegral_def, regretSupportSumIntegral_def, ← integral_const_mul]
  refine integral_mono
    (integrable_sInf_sum_regretSupport P μ hη ℓ n)
    ((integrable_sInf_sSup_regretSupport P μ hη hinc n).const_mul (Fintype.card H : ℝ)) fun x ↦ ?_
  exact sInf_univ_le_mul fun a ↦
    sum_regretSupport_le_card_mul_sSup (fun h ↦ jointDensity_nonneg P μ (hη h) n x) a

/-- **Equation (26) lower bound (, `main.tex:310`):
$m C_n' \le R_n(P, \eta, \ell^{\mathrm{reg}})$.** -/
theorem minPosRegret_mul_regretSupportMinMaxIntegral_le_optBayesRisk
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    minPosRegret ℓ * regretSupportMinMaxIntegral P μ η ℓ n ≤
      optBayesRisk P η (regretLoss ℓ) n :=
  (mul_le_mul_of_nonneg_left
    (regretSupportMinMaxIntegral_le_regretSupportSumIntegral P μ hη hinc n)
    (minPosRegret_pos hinc).le).trans
    (minPosRegret_mul_regretSupportSumIntegral_le_optBayesRisk P μ hdom hη hinc n)

/-- **Equation (26) upper bound (, `main.tex:310`):
$R_n(P, \eta, \ell^{\mathrm{reg}}) \le |\mathcal{H}| M C_n'$.** -/
theorem optBayesRisk_le_card_mul_maxPosRegret_mul_regretSupportMinMaxIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    optBayesRisk P η (regretLoss ℓ) n ≤
      (Fintype.card H : ℝ) * maxPosRegret ℓ * regretSupportMinMaxIntegral P μ η ℓ n := by
  have hM_nn : 0 ≤ maxPosRegret ℓ :=
    (minPosRegret_pos hinc).le.trans (minPosRegret_le_maxPosRegret hinc)
  refine (optBayesRisk_le_maxPosRegret_mul_regretSupportSumIntegral P μ hdom hη hinc n).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (regretSupportSumIntegral_le_card_mul_regretSupportMinMaxIntegral P μ hη hinc n) hM_nn).trans
    (le_of_eq (by ring))

/-- **Bottleneck integral representation of $C_n'$ (`main.tex:322`):
$C_n' = \int_{\mathcal{X}^n} \left(\max_{T \in \mathcal{T}_\ell} \min_{h \in T} p(h, x^n)\right)
d\mu^{\otimes n}(x^n)$.** -/
theorem regretSupportMinMaxIntegral_eq_integral_sSup_sInf_minIncompatibleFinsets
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) (μ : Measure X) (η : H → ℝ)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    regretSupportMinMaxIntegral P μ η ℓ n =
      ∫ x : Fin n → X,
        sSup ((fun T : Finset H ↦ sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))) ''
          (minIncompatibleFinsets ℓ : Set (Finset H)))
        ∂Measure.pi fun _ : Fin n ↦ μ := by
  rw [regretSupportMinMaxIntegral_def]; congr 1; ext x
  exact sInf_sSup_regretSupport_eq_sSup_sInf_minIncompatibleFinsets hinc
    (fun h ↦ jointDensity P μ η n h x)

/-- **Lower bound $C_n'' \le C_n'$ (`main.tex:326`).** -/
theorem maxMinIncompatibleIntegral_le_regretSupportMinMaxIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    maxMinIncompatibleIntegral P μ η ℓ n ≤ regretSupportMinMaxIntegral P μ η ℓ n := by
  have hint_rhs : Integrable (fun x : Fin n → X ↦
      sSup ((fun T : Finset H ↦ sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))) ''
        (minIncompatibleFinsets ℓ : Set (Finset H)))) (Measure.pi fun _ : Fin n ↦ μ) := by
    simpa only [sInf_sSup_regretSupport_eq_sSup_sInf_minIncompatibleFinsets hinc] using
      integrable_sInf_sSup_regretSupport P μ hη hinc n
  rw [maxMinIncompatibleIntegral_def,
    regretSupportMinMaxIntegral_eq_integral_sSup_sInf_minIncompatibleFinsets P μ η hinc n]
  refine csSup_le ((Finset.coe_nonempty.mpr (minIncompatibleFinsets_nonempty hinc)).image _) ?_
  rintro _ ⟨T, hT_coe, rfl⟩
  have hT_ne : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two
    (two_le_card_of_mem_minIncompatibleFinsets (Finset.mem_coe.mp hT_coe)))
  exact integral_mono (integrable_sInf_jointDensity P μ hT_ne (fun h _ ↦ hη h) n) hint_rhs
    fun x ↦ le_csSup (Set.toFinite _).bddAbove ⟨T, hT_coe, rfl⟩

/-- **Upper bound $C_n' \le 2^{|\mathcal{H}|} C_n''$ (`main.tex:330–331`).** -/
theorem regretSupportMinMaxIntegral_le_two_pow_mul_maxMinIncompatibleIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    regretSupportMinMaxIntegral P μ η ℓ n ≤
      (2 : ℝ) ^ Fintype.card H * maxMinIncompatibleIntegral P μ η ℓ n := by
  have hint_lhs : Integrable (fun x : Fin n → X ↦
      sSup ((fun T : Finset H ↦ sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))) ''
        (minIncompatibleFinsets ℓ : Set (Finset H)))) (Measure.pi fun _ : Fin n ↦ μ) := by
    simpa only [sInf_sSup_regretSupport_eq_sSup_sInf_minIncompatibleFinsets hinc] using
      integrable_sInf_sSup_regretSupport P μ hη hinc n
  have hT_int (T : Finset H) (hT : T ∈ minIncompatibleFinsets ℓ) :
      Integrable (fun x : Fin n → X ↦ sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H)))
        (Measure.pi fun _ : Fin n ↦ μ) :=
    integrable_sInf_jointDensity P μ
      (Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two
        (two_le_card_of_mem_minIncompatibleFinsets hT))) (fun h _ ↦ hη h) n
  have hC_nn : 0 ≤ maxMinIncompatibleIntegral P μ η ℓ n := by
    rw [maxMinIncompatibleIntegral_def]
    refine Real.sSup_nonneg fun _ ⟨T, _, h⟩ ↦ h ▸
      integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ (fun h _ ↦ hη h) n x
  rw [regretSupportMinMaxIntegral_eq_integral_sSup_sInf_minIncompatibleFinsets P μ η hinc n]
  calc
    (∫ x : Fin n → X,
        sSup ((fun T : Finset H ↦ sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))) ''
          (minIncompatibleFinsets ℓ : Set (Finset H)))
        ∂Measure.pi fun _ : Fin n ↦ μ) ≤
        ∫ x : Fin n → X, (∑ T ∈ minIncompatibleFinsets ℓ,
          sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H)))
          ∂Measure.pi fun _ : Fin n ↦ μ := by
      refine integral_mono hint_lhs (integrable_finsetSum _ hT_int) fun x ↦ ?_
      refine csSup_le ((Finset.coe_nonempty.mpr (minIncompatibleFinsets_nonempty hinc)).image _) ?_
      rintro _ ⟨T, hT_coe, rfl⟩
      exact Finset.single_le_sum
        (f := fun T' : Finset H ↦ sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T' : Set H)))
        (fun T' _ ↦ sInf_jointDensity_nonneg P μ (fun h _ ↦ hη h) n x)
        (Finset.mem_coe.mp hT_coe)
    _ = ∑ T ∈ minIncompatibleFinsets ℓ,
          ∫ x : Fin n → X, sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))
            ∂Measure.pi fun _ : Fin n ↦ μ := integral_finsetSum _ hT_int
    _ ≤ ∑ _T ∈ minIncompatibleFinsets ℓ, maxMinIncompatibleIntegral P μ η ℓ n := by
      refine Finset.sum_le_sum fun T hT ↦ ?_; rw [maxMinIncompatibleIntegral_def]
      exact le_csSup (Set.toFinite _).bddAbove ⟨T, Finset.mem_coe.mpr hT, rfl⟩
    _ = ((minIncompatibleFinsets ℓ).card : ℝ) * maxMinIncompatibleIntegral P μ η ℓ n := by simp
    _ ≤ (2 : ℝ) ^ Fintype.card H * maxMinIncompatibleIntegral P μ η ℓ n := by
      refine mul_le_mul_of_nonneg_right ?_ hC_nn
      have hcard : (minIncompatibleFinsets ℓ).card ≤ 2 ^ Fintype.card H := by
        simpa [Fintype.card_finset] using Finset.card_le_univ (minIncompatibleFinsets ℓ)
      exact_mod_cast hcard

/-- **Equation (33) lower bound (, `main.tex:335`):
$m C_n'' \le R_n(P, \eta, \ell^{\mathrm{reg}})$.** -/
theorem minPosRegret_mul_maxMinIncompatibleIntegral_le_optBayesRisk
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    minPosRegret ℓ * maxMinIncompatibleIntegral P μ η ℓ n ≤
      optBayesRisk P η (regretLoss ℓ) n :=
  (mul_le_mul_of_nonneg_left
    (maxMinIncompatibleIntegral_le_regretSupportMinMaxIntegral P μ hη hinc n)
    (minPosRegret_pos hinc).le).trans
    (minPosRegret_mul_regretSupportMinMaxIntegral_le_optBayesRisk P μ hdom hη hinc n)

/-- **Equation (33) upper bound (, `main.tex:335`):
$R_n(P, \eta, \ell^{\mathrm{reg}}) \le |\mathcal{H}| 2^{|\mathcal{H}|} M C_n''$.** -/
theorem optBayesRisk_le_card_mul_two_pow_mul_maxPosRegret_mul
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) (n : ℕ) :
    optBayesRisk P η (regretLoss ℓ) n ≤
      (Fintype.card H : ℝ) * (2 : ℝ) ^ Fintype.card H * maxPosRegret ℓ *
        maxMinIncompatibleIntegral P μ η ℓ n := by
  have hM_nn : 0 ≤ maxPosRegret ℓ :=
    (minPosRegret_pos hinc).le.trans (minPosRegret_le_maxPosRegret hinc)
  have hHM_nn : 0 ≤ (Fintype.card H : ℝ) * maxPosRegret ℓ := by positivity
  refine (optBayesRisk_le_card_mul_maxPosRegret_mul_regretSupportMinMaxIntegral
    P μ hdom hη hinc n).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (regretSupportMinMaxIntegral_le_two_pow_mul_maxMinIncompatibleIntegral P μ hη hinc n)
    hHM_nn).trans (le_of_eq (by ring))

end SectionVIntegralBounds

/-! ### Section IV & Section V: Theorem 2 -/

section MainTheorem

variable {H A X : Type*} [MeasurableSpace X]

private lemma tendsto_rpow_one_div_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log c / (n : ℝ))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun n ↦ by rw [Real.rpow_def_of_pos hc, div_eq_mul_one_div]

private lemma tendsto_sSup_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ sSup ((fun i ↦ f i n) '' (s : Set ι)))
      atTop (𝓝 (sSup (a '' (s : Set ι)))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, |f i n - a i| < ε := by
    rw [eventually_all_finset]; intro i hi
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hf i hi)) ε hε
  filter_upwards [hev_all] with n hn
  have hs_ne : (s : Set ι).Nonempty := Finset.coe_nonempty.mpr hs
  rw [Real.dist_eq, abs_sub_lt_iff]; constructor
  · rcases Set.Nonempty.csSup_mem (hs_ne.image fun i ↦ f i n) (s.finite_toSet.image _) with
      ⟨i, hi_coe, heq⟩
    have hi : i ∈ s := Finset.mem_coe.mp hi_coe
    linarith [(abs_lt.mp (hn i hi)).2,
      le_csSup (s.finite_toSet.image a).bddAbove ⟨i, hi_coe, rfl⟩]
  · rcases Set.Nonempty.csSup_mem (hs_ne.image a) (s.finite_toSet.image a) with ⟨i, hi_coe, heq⟩
    have hi : i ∈ s := Finset.mem_coe.mp hi_coe
    linarith [(abs_lt.mp (hn i hi)).1,
      le_csSup (s.finite_toSet.image fun j ↦ f j n).bddAbove ⟨i, hi_coe, rfl⟩]

private lemma rpow_sSup_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (hp : 0 ≤ p) :
    (sSup (g '' (s : Set ι))) ^ p = sSup ((fun i ↦ (g i) ^ p) '' (s : Set ι)) := by
  have hs_ne : (s : Set ι).Nonempty := Finset.coe_nonempty.mpr hs
  refine le_antisymm ?_ ?_
  · rcases Set.Nonempty.csSup_mem (hs_ne.image g) (s.finite_toSet.image g) with ⟨i, hi_coe, heq⟩
    rw [← heq]; exact le_csSup (s.finite_toSet.image _).bddAbove ⟨i, hi_coe, rfl⟩
  · refine csSup_le (hs_ne.image _) ?_; rintro _ ⟨i, hi_coe, rfl⟩
    exact Real.rpow_le_rpow (hg i (Finset.mem_coe.mp hi_coe))
      (le_csSup (s.finite_toSet.image g).bddAbove ⟨i, hi_coe, rfl⟩) hp

/-- **Asymptotic $n$-th root of $C_n''$ (`main.tex:355–358`).** -/
theorem tendsto_rpow_maxMinIncompatibleIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) :
    Tendsto (fun n : ℕ ↦ (maxMinIncompatibleIntegral P μ η ℓ n) ^ (1 / (n : ℝ)))
      atTop (𝓝 (sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
  have hT_ne := minIncompatibleFinsets_nonempty hinc
  have hlim : Tendsto (fun n : ℕ ↦
      sSup ((fun T : Finset H ↦
          (∫ x : Fin n → X, sInf ((fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H))
            ∂Measure.pi fun _ : Fin n ↦ μ) ^ (1 / (n : ℝ))) ''
        (minIncompatibleFinsets ℓ : Set (Finset H))))
      atTop (𝓝 (sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
    refine tendsto_sSup_finset hT_ne fun T hT ↦ ?_
    have hne : T.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le Nat.zero_lt_two (two_le_card_of_mem_minIncompatibleFinsets hT))
    exact tendsto_rpow_integral_sInf_jointDensity P μ hne (fun h _ ↦ hdom h) (fun h _ ↦ hη h)
  refine hlim.congr fun n ↦ ?_
  rw [maxMinIncompatibleIntegral_def,
    rpow_sSup_finset hT_ne
      (fun T _ ↦ integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ (fun h _ ↦ (hη h).le) n x)
      (by positivity)]

/-- **Asymptotic $n$-th root of the optimal Bayes regret $R_n(P, \eta, \ell^{\mathrm{reg}})$
(Theorem 2 in affinity form, `main.tex:231–236`).** For any finite-state finite-action Bayesian
decision problem with strictly positive prior $\eta(h) > 0$ and $\ell$-incompatible state space
$\mathcal{H}$,
$\lim_{n \to \infty} R_n(P, \eta, \ell^{\mathrm{reg}})^{1/n} =
\max_{T \in \mathcal{T}_\ell} \mathrm{chernoffAffinity}\, P\, T$. -/
theorem tendsto_rpow_optBayesRisk_regretLoss
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) :
    Tendsto (fun n : ℕ ↦ (optBayesRisk P η (regretLoss ℓ) n) ^ (1 / (n : ℝ)))
      atTop (𝓝 (sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
  let μ := domMeasure P (Finset.univ : Finset H)
  have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
  have hη_nn : ∀ h, 0 ≤ η h := fun h ↦ (hη h).le
  have hC := tendsto_rpow_maxMinIncompatibleIntegral P μ hdom hη hinc
  have hm_pos : 0 < minPosRegret ℓ := minPosRegret_pos hinc
  have hM_pos : 0 < maxPosRegret ℓ := hm_pos.trans_le (minPosRegret_le_maxPosRegret hinc)
  obtain ⟨T₀, hT₀⟩ := minIncompatibleFinsets_nonempty hinc
  have hH_pos : 0 < Fintype.card H :=
    lt_of_lt_of_le Nat.zero_lt_two
      ((two_le_card_of_mem_minIncompatibleFinsets hT₀).trans (Finset.card_le_univ T₀))
  let C_up : ℝ := (Fintype.card H : ℝ) * (2 : ℝ) ^ Fintype.card H * maxPosRegret ℓ
  have hCup_pos : 0 < C_up := by positivity
  have hlow_lim : Tendsto (fun n : ℕ ↦
      (minPosRegret ℓ) ^ (1 / (n : ℝ)) * (maxMinIncompatibleIntegral P μ η ℓ n) ^ (1 / (n : ℝ)))
      atTop (𝓝 (sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
    simpa using (tendsto_rpow_one_div_nat hm_pos).mul hC
  have hup_lim : Tendsto (fun n : ℕ ↦
      C_up ^ (1 / (n : ℝ)) * (maxMinIncompatibleIntegral P μ η ℓ n) ^ (1 / (n : ℝ)))
      atTop (𝓝 (sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
    simpa using (tendsto_rpow_one_div_nat hCup_pos).mul hC
  have hC_nn (n : ℕ) : 0 ≤ maxMinIncompatibleIntegral P μ η ℓ n := by
    rw [maxMinIncompatibleIntegral_def]
    refine Real.sSup_nonneg fun _ ⟨T, _, h⟩ ↦ h ▸
      integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ (fun h _ ↦ hη_nn h) n x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards with n
    rw [← Real.mul_rpow hm_pos.le (hC_nn n)]
    exact Real.rpow_le_rpow (mul_nonneg hm_pos.le (hC_nn n))
      (minPosRegret_mul_maxMinIncompatibleIntegral_le_optBayesRisk P μ hdom hη_nn hinc n)
      (by positivity)
  · filter_upwards with n
    rw [← Real.mul_rpow hCup_pos.le (hC_nn n)]
    exact Real.rpow_le_rpow (optBayesRisk_regretLoss_nonneg P hη_nn ℓ n)
      (optBayesRisk_le_card_mul_two_pow_mul_maxPosRegret_mul P μ hdom hη_nn hinc n)
      (by positivity)

/-- Conversion between the maximum Chernoff affinity $\max_{T \in \mathcal{S}} \alpha(P|_T)$ and
the minimum multivariate Chernoff information $\min_{T \in \mathcal{S}} C(P|_T)$ in
$\overline{\mathbb{R}}$, valid unconditionally even when some or all subsets have
$\alpha(P|_T) = 0$ ($C(P|_T) = \infty$). -/
theorem neg_log_sSup_chernoffAffinity_eq_sInf_multChernoffInfo
    (P : H → Measure X) {𝒮 : Finset (Finset H)} (h𝒮 : 𝒮.Nonempty) :
    -ENNReal.log (ENNReal.ofReal (sSup (chernoffAffinity P '' (𝒮 : Set (Finset H))))) =
      sInf (multChernoffInfo P '' (𝒮 : Set (Finset H))) := by
  have h𝒮_ne : (𝒮 : Set (Finset H)).Nonempty := Finset.coe_nonempty.mpr h𝒮
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨T, hT_coe, rfl⟩
    rw [multChernoffInfo_def, EReal.neg_le_neg_iff]
    exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal
      (le_csSup (𝒮.finite_toSet.image _).bddAbove ⟨T, hT_coe, rfl⟩))
  · rcases Set.Nonempty.csSup_mem (h𝒮_ne.image (chernoffAffinity P))
      (𝒮.finite_toSet.image _) with ⟨T, hT_coe, heq⟩
    rw [← heq, ← multChernoffInfo_def]
    exact sInf_le ⟨T, hT_coe, rfl⟩

/-- When at least one $T \in \mathcal{S}$ has $\mathrm{chernoffAffinity}\, P\, T > 0$, the minimum
multivariate Chernoff information is finite and its real part equals
$-\log \max_{T \in \mathcal{S}} \mathrm{chernoffAffinity}\, P\, T$. -/
theorem toReal_sInf_multChernoffInfo_eq_neg_log_sSup
    (P : H → Measure X) {𝒮 : Finset (Finset H)} (h𝒮 : 𝒮.Nonempty)
    (haff : ∃ T ∈ 𝒮, 0 < chernoffAffinity P T) :
    (sInf (multChernoffInfo P '' (𝒮 : Set (Finset H)))).toReal =
      -Real.log (sSup (chernoffAffinity P '' (𝒮 : Set (Finset H)))) := by
  obtain ⟨T₀, hT₀, hpos⟩ := haff
  have hsup_pos : 0 < sSup (chernoffAffinity P '' (𝒮 : Set (Finset H))) :=
    lt_of_lt_of_le hpos
      (le_csSup (𝒮.finite_toSet.image _).bddAbove ⟨T₀, Finset.mem_coe.mpr hT₀, rfl⟩)
  rw [← neg_log_sSup_chernoffAffinity_eq_sInf_multChernoffInfo P h𝒮,
    ENNReal.log_ofReal_of_pos hsup_pos, ← EReal.coe_neg, EReal.toReal_coe]

/-- **Asymptotic exponential decay rate of $C_n''$ (`main.tex:357`):
$\lim_{n \to \infty} -\frac{1}{n} \log C_n'' =
\min_{T \in \mathcal{T}_\ell} C(\{P_h\}_{h \in T})$ in $\overline{\mathbb{R}}$,
holding unconditionally for both overlapping and disjoint supports.** -/
theorem tendsto_neg_div_log_maxMinIncompatibleIntegral
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h, P h ≪ μ)
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (maxMinIncompatibleIntegral P μ η ℓ n))))
      atTop (𝓝 (sInf (multChernoffInfo P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
  have hT_ne := minIncompatibleFinsets_nonempty hinc
  rw [← neg_log_sSup_chernoffAffinity_eq_sInf_multChernoffInfo P hT_ne]
  refine tendsto_neg_div_log_of_tendsto_rpow (fun n ↦ ?_)
    (tendsto_rpow_maxMinIncompatibleIntegral P μ hdom hη hinc)
  rw [maxMinIncompatibleIntegral_def]
  refine Real.sSup_nonneg fun _ ⟨T, _, h⟩ ↦ h ▸
    integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ (fun h _ ↦ (hη h).le) n x

/-- **Theorem 2 (, `main.tex:229–237`): Optimal Regret Exponent for
Bayesian Statistical Decision Problems.** Let $(\mathcal{H}, \mathcal{A}, \ell, P, \eta)$ be a
finite-state finite-action Bayesian decision problem with strictly positive prior $\eta(h) > 0$,
and suppose that $\mathcal{H}$ is $\ell$-incompatible. Then
$\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell^{\mathrm{reg}}) =
\min_{T \in \mathcal{T}_\ell} C(\{P_h\}_{h \in T})$ in $\overline{\mathbb{R}}$,
holding unconditionally whether some, all, or none of the minimal $\ell$-incompatible subsets have
disjoint supports ($C(P|_T) = \infty$). -/
theorem tendsto_neg_div_log_optBayesRisk_regretLoss
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (optBayesRisk P η (regretLoss ℓ) n))))
      atTop (𝓝 (sInf (multChernoffInfo P '' (minIncompatibleFinsets ℓ : Set (Finset H))))) := by
  have hT_ne := minIncompatibleFinsets_nonempty hinc
  rw [← neg_log_sSup_chernoffAffinity_eq_sInf_multChernoffInfo P hT_ne]
  exact tendsto_neg_div_log_of_tendsto_rpow
    (fun n ↦ optBayesRisk_regretLoss_nonneg P (fun h ↦ (hη h).le) ℓ n)
    (tendsto_rpow_optBayesRisk_regretLoss P hη hinc)

/-- Finite real-valued specialization of Theorem 2 when at least one
minimal $\ell$-incompatible subset $T \in \mathcal{T}_\ell$ has finite multivariate Chernoff
information ($\mathrm{chernoffAffinity}\, P\, T > 0$). Even if other subsets in $\mathcal{T}_\ell$
have disjoint supports ($C(P|_{T'}) = \infty$), the real-valued limit converges to the finite
minimum $(\min_{T \in \mathcal{T}_\ell} C(P|_T)).\mathrm{toReal}$. -/
theorem tendsto_neg_div_log_optBayesRisk_regretLoss_real
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ)
    (haff : ∃ T ∈ minIncompatibleFinsets ℓ, 0 < chernoffAffinity P T) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (optBayesRisk P η (regretLoss ℓ) n))
      atTop (𝓝 (sInf (multChernoffInfo P ''
        (minIncompatibleFinsets ℓ : Set (Finset H)))).toReal) := by
  have hT_ne := minIncompatibleFinsets_nonempty hinc
  obtain ⟨T₀, hT₀, hpos⟩ := haff
  have hsup_pos : 0 < sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))) :=
    lt_of_lt_of_le hpos
      (le_csSup (Set.toFinite _).bddAbove ⟨T₀, Finset.mem_coe.mpr hT₀, rfl⟩)
  rw [toReal_sInf_multChernoffInfo_eq_neg_log_sSup P hT_ne ⟨T₀, hT₀, hpos⟩]
  exact tendsto_neg_div_log_real_of_tendsto_rpow
    (fun n ↦ optBayesRisk_regretLoss_nonneg P (fun h ↦ (hη h).le) ℓ n)
    hsup_pos (tendsto_rpow_optBayesRisk_regretLoss P hη hinc)

/-- Pointwise equality of finite measures from $\mu$-a.e. equality of their Radon–Nikodym densities
under mutual absolute continuity. -/
private lemma eq_of_rnDensity_ae_eq {ν₁ ν₂ μ : Measure X}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [SigmaFinite μ]
    (h₁ : ν₁ ≪ μ) (h₂ : ν₂ ≪ μ) (hae : rnDensity ν₁ μ =ᵐ[μ] rnDensity ν₂ μ) :
    ν₁ = ν₂ := by
  ext S hS
  have hint₁ : ∫ x, S.indicator (fun _ : X ↦ (1 : ℝ)) x ∂ν₁ = (ν₁ S).toReal := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, Measure.real]
  have hint₂ : ∫ x, S.indicator (fun _ : X ↦ (1 : ℝ)) x ∂ν₂ = (ν₂ S).toReal := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, Measure.real]
  have h_eq : (ν₁ S).toReal = (ν₂ S).toReal := by
    rw [← hint₁, ← hint₂, integral_rnDensity_mul h₁, integral_rnDensity_mul h₂]
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp; rw [hx])
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν₁ S),
    ← ENNReal.ofReal_toReal (measure_ne_top ν₂ S), h_eq]

private lemma chernoffPow_zero_right_le_one (p : ℝ) : chernoffPow p 0 ≤ 1 := by
  rw [chernoffPow_def]
  split_ifs <;> norm_num

private lemma prod_le_one_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    nlinarith [hf1 a (Finset.mem_insert_self a t),
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi),
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))]

private lemma chernoffPow_half_le_sqrt (p : ℝ) : chernoffPow p (1 / 2) ≤ Real.sqrt p := by
  rw [chernoffPow_def]
  split_ifs with hp
  · exact Real.sqrt_nonneg p
  · rw [Real.sqrt_eq_rpow]

/-- **Strict upper bound on multivariate Chernoff affinity for distinct distributions.**
If $h_1, h_2 \in T$ satisfy $P_{h_1} \neq P_{h_2}$, then
$\mathrm{chernoffAffinity}\, P\, T < 1$. -/
theorem chernoffAffinity_lt_one_of_ne
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {T : Finset H} {h₁ h₂ : H} (hh₁ : h₁ ∈ T) (hh₂ : h₂ ∈ T) (hne : P h₁ ≠ P h₂) :
    chernoffAffinity P T < 1 := by
  classical
  have hh₁₂ : h₁ ≠ h₂ := fun heq ↦ hne (heq ▸ rfl)
  let μ := domMeasure P T
  have hdom₁ : P h₁ ≪ μ := absolutelyContinuous_domMeasure P hh₁
  have hdom₂ : P h₂ ≪ μ := absolutelyContinuous_domMeasure P hh₂
  let u : X → ℝ := rnDensity (P h₁) μ
  let v : X → ℝ := rnDensity (P h₂) μ
  let sMid : H → ℝ := fun h ↦ if h = h₁ then (1 / 2 : ℝ) else if h = h₂ then (1 / 2 : ℝ) else 0
  have hsMid_h₁ : sMid h₁ = 1 / 2 := by simp [sMid]
  have hsMid_h₂ : sMid h₂ = 1 / 2 := by simp [sMid, hh₁₂.symm]
  have hsMid_other {h : H} (h1 : h ≠ h₁) (h2 : h ≠ h₂) : sMid h = 0 := by simp [sMid, h1, h2]
  have hh₂_erase : h₂ ∈ T.erase h₁ := Finset.mem_erase.mpr ⟨hh₁₂.symm, hh₂⟩
  have hsMid : sMid ∈ simplexOn T := by
    refine ⟨fun h _ ↦ by dsimp [sMid]; split_ifs <;> norm_num,
      fun h hh ↦ hsMid_other (fun heq ↦ hh (heq ▸ hh₁)) (fun heq ↦ hh (heq ▸ hh₂)), ?_⟩
    rw [← Finset.add_sum_erase T sMid hh₁, ← Finset.add_sum_erase (T.erase h₁) sMid hh₂_erase,
      hsMid_h₁, hsMid_h₂]
    have hrest : ∑ h ∈ (T.erase h₁).erase h₂, sMid h = 0 :=
      Finset.sum_eq_zero fun h hh ↦ hsMid_other
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hh)).1
        (Finset.mem_erase.mp hh).1
    rw [hrest]; norm_num
  have hprod_le (x : X) :
      chernoffIntegrand P μ T sMid x ≤ Real.sqrt (u x) * Real.sqrt (v x) := by
    rw [chernoffIntegrand_def,
      ← Finset.mul_prod_erase T (fun h ↦ chernoffPow (rnDensity (P h) μ x) (sMid h)) hh₁,
      ← Finset.mul_prod_erase (T.erase h₁)
        (fun h ↦ chernoffPow (rnDensity (P h) μ x) (sMid h)) hh₂_erase,
      hsMid_h₁, hsMid_h₂]
    have htail :
        (∏ h ∈ (T.erase h₁).erase h₂, chernoffPow (rnDensity (P h) μ x) (sMid h)) ≤ 1 := by
      refine prod_le_one_of_le_one _ (fun h _ ↦ chernoffPow_nonneg _ _) fun h hh ↦ ?_
      rw [hsMid_other (Finset.mem_erase.mp (Finset.mem_of_mem_erase hh)).1
        (Finset.mem_erase.mp hh).1]
      exact chernoffPow_zero_right_le_one _
    have hstep1 :
        chernoffPow (u x) (1 / 2) *
          (chernoffPow (v x) (1 / 2) *
            ∏ h ∈ (T.erase h₁).erase h₂, chernoffPow (rnDensity (P h) μ x) (sMid h)) ≤
        chernoffPow (u x) (1 / 2) * (chernoffPow (v x) (1 / 2) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail (chernoffPow_nonneg _ _))
        (chernoffPow_nonneg _ _)
    rw [mul_one] at hstep1
    exact hstep1.trans (mul_le_mul (chernoffPow_half_le_sqrt (u x))
      (chernoffPow_half_le_sqrt (v x)) (chernoffPow_nonneg _ _) (Real.sqrt_nonneg (u x)))
  let d : X → ℝ := fun x ↦ (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2 / 2
  have hd_nn (x : X) : 0 ≤ d x := by dsimp [d]; positivity
  have hid (x : X) :
      Real.sqrt (u x) * Real.sqrt (v x) + d x = (u x + v x) / 2 := by
    have hu : Real.sqrt (u x) ^ 2 = u x := Real.sq_sqrt (rnDensity_nonneg (P h₁) μ x)
    have hv : Real.sqrt (v x) ^ 2 = v x := Real.sq_sqrt (rnDensity_nonneg (P h₂) μ x)
    dsimp [d]; linarith [sq_sub_sq (Real.sqrt (u x)) (Real.sqrt (v x)),
      sub_sq (Real.sqrt (u x)) (Real.sqrt (v x))]
  have hd_le (x : X) : d x ≤ (u x + v x) / 2 := by
    have hmul_nn : 0 ≤ Real.sqrt (u x) * Real.sqrt (v x) := by positivity
    linarith [hid x]
  have hd_meas : Measurable d :=
    ((((measurable_rnDensity (P h₁) μ).sqrt.sub
      (measurable_rnDensity (P h₂) μ).sqrt).pow_const 2).div_const 2)
  have huv_int : Integrable (fun x ↦ (u x + v x) / 2) μ :=
    ((integrable_rnDensity (P h₁) μ).add (integrable_rnDensity (P h₂) μ)).div_const 2
  have hd_int : Integrable d μ :=
    huv_int.mono' hd_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hd_nn x)]; exact hd_le x)
  have hsum_le (x : X) : chernoffIntegrand P μ T sMid x + d x ≤ (u x + v x) / 2 := by
    linarith [hprod_le x, hid x]
  have hint_uv : (∫ x, (u x + v x) / 2 ∂μ) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add (integrable_rnDensity (P h₁) μ)
      (integrable_rnDensity (P h₂) μ), integral_rnDensity_eq_one hdom₁,
      integral_rnDensity_eq_one hdom₂]
    norm_num
  have hint_sum : chernoffIntegral P T sMid + ∫ x, d x ∂μ ≤ 1 := by
    rw [chernoffIntegral_def, chernoffIntegralWith_def]
    simp_rw [← chernoffIntegrand_def]
    change (∫ x, chernoffIntegrand P μ T sMid x ∂μ) + ∫ x, d x ∂μ ≤ 1
    rw [← hint_uv, ← integral_add (integrable_chernoffIntegrand P μ hsMid) hd_int]
    exact integral_mono ((integrable_chernoffIntegrand P μ hsMid).add hd_int) huv_int hsum_le
  have haff_add : chernoffAffinity P T + ∫ x, d x ∂μ ≤ 1 := by
    linarith [chernoffAffinity_le P hsMid, hint_sum]
  by_contra hnot
  push Not at hnot
  have hint_d_zero : ∫ x, d x ∂μ = 0 :=
    le_antisymm (by linarith) (integral_nonneg hd_nn)
  have hd_ae : d =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hd_nn) hd_int).mp hint_d_zero
  have huv_ae : u =ᵐ[μ] v := by
    filter_upwards [hd_ae] with x hx
    change (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2 / 2 = 0 at hx
    have hsq : (Real.sqrt (u x) - Real.sqrt (v x)) ^ 2 = 0 := by linarith
    have hsqrt : Real.sqrt (u x) = Real.sqrt (v x) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (Real.sqrt_inj (rnDensity_nonneg (P h₁) μ x) (rnDensity_nonneg (P h₂) μ x)).mp hsqrt
  exact hne (eq_of_rnDensity_ae_eq hdom₁ hdom₂ huv_ae)

/-- **Strict upper bound on multivariate Chernoff affinity for an injective family of distributions
on any subset of size at least 2.** -/
theorem chernoffAffinity_lt_one_of_injective
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (hP : Function.Injective P) {T : Finset H} (hT : 2 ≤ T.card) :
    chernoffAffinity P T < 1 := by
  obtain ⟨h₁, h₂, hh₁, hh₂, hne⟩ := Finset.one_lt_card_iff.mp (lt_of_lt_of_le Nat.one_lt_two hT)
  exact chernoffAffinity_lt_one_of_ne P hh₁ hh₂ (fun heq ↦ hne (hP heq))

/-- **Positivity of multivariate Chernoff information for an injective family of distributions on
any subset of size at least 2 (in $\overline{\mathbb{R}}$, holding unconditionally for both
overlapping and disjoint supports).** -/
theorem multChernoffInfo_pos_of_injective
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (hP : Function.Injective P) {T : Finset H} (hT : 2 ≤ T.card) :
    0 < multChernoffInfo P T := by
  have hlt : chernoffAffinity P T < 1 := chernoffAffinity_lt_one_of_injective P hP hT
  rcases (chernoffAffinity_nonneg P T).eq_or_lt with h0 | hpos
  · rw [multChernoffInfo_eq_top_of_chernoffAffinity_eq_zero P h0.symm]
    exact EReal.coe_lt_top 0
  · rw [multChernoffInfo_eq_neg_log_of_pos P hpos, EReal.coe_pos, neg_pos]
    exact Real.log_neg hpos hlt

/-- **Strict positivity of the optimal Bayes regret exponent (`main.tex:231–233`).** For any
Bayesian decision problem with distinct probability distributions $P = (P_h)_{h \in \mathcal{H}}$
such that $\mathcal{H}$ is $\ell$-incompatible, the optimal regret exponent
$\min_{T \in \mathcal{T}_\ell} C(\{P_h\}_{h \in T})$ is strictly positive in
$\overline{\mathbb{R}}$ (holding unconditionally even when some or all minimal
$\ell$-incompatible subsets have disjoint supports). -/
theorem sInf_multChernoffInfo_minIncompatibleFinsets_pos
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (hP : Function.Injective P) {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) :
    0 < sInf (multChernoffInfo P '' (minIncompatibleFinsets ℓ : Set (Finset H))) := by
  have hT_ne := minIncompatibleFinsets_nonempty hinc
  rcases Set.Nonempty.csInf_mem
    ((Finset.coe_nonempty.mpr hT_ne).image (multChernoffInfo P))
    (Set.toFinite _) with ⟨T, hT_coe, heq⟩
  rw [← heq]
  exact multChernoffInfo_pos_of_injective P hP
    (two_le_card_of_mem_minIncompatibleFinsets (Finset.mem_coe.mp hT_coe))

/-- Exponential convergence of optimal Bayes regret to zero from explicit affinity bounds
$\mathrm{chernoffAffinity}\, P\, T < 1$ for all $T \in \mathcal{T}_\ell$. -/
theorem tendsto_optBayesRisk_regretLoss_zero_of_chernoffAffinity_lt_one
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ)
    (haff_lt : ∀ T ∈ minIncompatibleFinsets ℓ, chernoffAffinity P T < 1) :
    Tendsto (fun n : ℕ ↦ optBayesRisk P η (regretLoss ℓ) n) atTop (𝓝 0) := by
  have hT_ne := minIncompatibleFinsets_nonempty hinc
  have hsup_lt : sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))) < 1 := by
    rcases Set.Nonempty.csSup_mem
      ((Finset.coe_nonempty.mpr hT_ne).image (chernoffAffinity P))
      (Set.toFinite _) with ⟨T, hT_coe, heq⟩
    rw [← heq]; exact haff_lt T (Finset.mem_coe.mp hT_coe)
  have hsup_nn : 0 ≤ sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))) :=
    Real.sSup_nonneg (by rintro _ ⟨T, _, rfl⟩; exact chernoffAffinity_nonneg P T)
  let r := (sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))) + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hsup_lt_r : sSup (chernoffAffinity P '' (minIncompatibleFinsets ℓ : Set (Finset H))) < r :=
    by dsimp [r]; linarith
  have hrpow := tendsto_rpow_optBayesRisk_regretLoss P hη hinc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt) ?_ ?_
  · filter_upwards with n; exact optBayesRisk_regretLoss_nonneg P (fun h ↦ (hη h).le) ℓ n
  · filter_upwards [eventually_ge_atTop 1, hrpow.eventually (gt_mem_nhds hsup_lt_r)] with n hn hlt
    have hn_pos : 0 < n := hn
    have hR_nn : 0 ≤ optBayesRisk P η (regretLoss ℓ) n :=
      optBayesRisk_regretLoss_nonneg P (fun h ↦ (hη h).le) ℓ n
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (Real.rpow_nonneg hR_nn _) hlt.le n)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_nn,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]

/-- **Exponential convergence of optimal Bayes regret to zero (Theorem 2, `main.tex:231–233`).**
For any Bayesian decision problem $(\mathcal{H}, \mathcal{A}, \ell, P, \eta)$ with distinct
probability distributions $P = (P_h)_{h \in \mathcal{H}}$ (`Function.Injective P`) and strictly
positive prior $\eta(h) > 0$, if $\mathcal{H}$ is $\ell$-incompatible, then
$\lim_{n \to \infty} R_n(P, \eta, \ell^{\mathrm{reg}}) = 0$. -/
theorem tendsto_optBayesRisk_regretLoss_zero
    [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (hP : Function.Injective P)
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    {ℓ : H → A → ℝ} (hinc : IsIncompatible ℓ Set.univ) :
    Tendsto (fun n : ℕ ↦ optBayesRisk P η (regretLoss ℓ) n) atTop (𝓝 0) :=
  tendsto_optBayesRisk_regretLoss_zero_of_chernoffAffinity_lt_one P hη hinc fun _ hT ↦
    chernoffAffinity_lt_one_of_injective P hP (two_le_card_of_mem_minIncompatibleFinsets hT)

end MainTheorem

/-! ### Section IV-A & IV-B: Recovery of Hypothesis Testing, Hypothesis Exclusion, and List HT -/

section Applications

variable {H X : Type*} [MeasurableSpace X]

/-- Equivalence between minimizing multivariate Chernoff information over $2$-element subsets
$\binom{\mathcal{H}}{2}$ and over ordered distinct pairs $h_1 \neq h_2$ (`main.tex:153, 243`). -/
theorem sInf_multChernoffInfo_powersetCard_two_eq_iInf_ne
    [Fintype H] [DecidableEq H] (P : H → Measure X) :
    sInf (multChernoffInfo P ''
      ((Finset.powersetCard 2 (Finset.univ : Finset H) : Finset (Finset H)) : Set (Finset H))) =
      ⨅ (h₁ : H) (h₂ : H) (_ : h₁ ≠ h₂), multChernoffInfo P {h₁, h₂} := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun h₁ ↦ le_iInf fun h₂ ↦ le_iInf fun hne ↦ sInf_le ?_
    refine ⟨{h₁, h₂}, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair hne⟩), rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨T, hT_coe, rfl⟩
    obtain ⟨h₁, h₂, hne, rfl⟩ := Finset.card_eq_two.mp
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT_coe)).2
    exact iInf_le_of_le h₁ (iInf_le_of_le h₂ (iInf_le_of_le hne le_rfl))

/-- **Section IV-A: Recovery of Hypothesis Testing Error Exponent (Equation (6),
, `main.tex:152, 240–243`).** For any nontrivial finite state space
$\mathcal{H}$ ($|\mathcal{H}| \ge 2$) and strictly positive prior $\eta(h) > 0$,
$\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell_{\mathrm{HT}(\mathcal{H})}) =
\min_{T \in \binom{\mathcal{H}}{2}} C(\{P_h\}_{h \in T})$ in $\overline{\mathbb{R}}$
(unconditionally for both overlapping and disjoint supports). -/
theorem tendsto_neg_div_log_optBayesRisk_htLoss
    [Fintype H] [DecidableEq H] [Nontrivial H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (optBayesRisk P η (htLoss (H := H)) n))))
      atTop (𝓝 (sInf (multChernoffInfo P ''
        ((Finset.powersetCard 2 (Finset.univ : Finset H) : Finset (Finset H)) :
          Set (Finset H))))) := by
  have hinc : IsIncompatible (htLoss (H := H)) Set.univ := by
    rw [← Finset.coe_univ, isIncompatible_htLoss_iff, Finset.card_univ]; exact Fintype.one_lt_card
  have hmain := tendsto_neg_div_log_optBayesRisk_regretLoss P hη hinc
  simpa only [regretLoss_htLoss, minIncompatibleFinsets_htLoss] using hmain

/-- **Equation (6) in literal pairwise form (, `main.tex:153`):**
$\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell_{\mathrm{HT}(\mathcal{H})}) =
\min_{h_1 \neq h_2} C(\{P_{h_1}, P_{h_2}\})$ in $\overline{\mathbb{R}}$. -/
theorem tendsto_neg_div_log_optBayesRisk_htLoss_pairs
    [Fintype H] [DecidableEq H] [Nontrivial H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (optBayesRisk P η (htLoss (H := H)) n))))
      atTop (𝓝 (⨅ (h₁ : H) (h₂ : H) (_ : h₁ ≠ h₂), multChernoffInfo P {h₁, h₂})) := by
  rw [← sInf_multChernoffInfo_powersetCard_two_eq_iInf_ne]
  exact tendsto_neg_div_log_optBayesRisk_htLoss P hη

/-- Finite real-valued specialization of Equation (6) when at least one distinct pair has
positive Chernoff affinity. -/
theorem tendsto_neg_div_log_optBayesRisk_htLoss_real
    [Fintype H] [DecidableEq H] [Nontrivial H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    (haff : ∃ T ∈ Finset.powersetCard 2 (Finset.univ : Finset H), 0 < chernoffAffinity P T) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (optBayesRisk P η (htLoss (H := H)) n))
      atTop (𝓝 (sInf (multChernoffInfo P ''
        ((Finset.powersetCard 2 (Finset.univ : Finset H) : Finset (Finset H)) :
          Set (Finset H)))).toReal) := by
  have hinc : IsIncompatible (htLoss (H := H)) Set.univ := by
    rw [← Finset.coe_univ, isIncompatible_htLoss_iff, Finset.card_univ]; exact Fintype.one_lt_card
  have hmain := tendsto_neg_div_log_optBayesRisk_regretLoss_real P hη hinc (by
    rwa [minIncompatibleFinsets_htLoss])
  simpa only [regretLoss_htLoss, minIncompatibleFinsets_htLoss] using hmain

/-- **Section IV-A: Recovery of Hypothesis Exclusion Error Exponent from Theorem 2
(Equation (7), , `main.tex:165, 243–246`).** -/
theorem tendsto_neg_div_log_optBayesRisk_heLoss_from_main
    [Fintype H] [DecidableEq H] [Nontrivial H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (optBayesRisk P η (heLoss (H := H)) n))))
      atTop (𝓝 (multChernoffInfo P (Finset.univ : Finset H))) := by
  have hinc : IsIncompatible (heLoss (H := H)) Set.univ := by
    rw [← Finset.coe_univ, isIncompatible_heLoss_iff]
  have hmain := tendsto_neg_div_log_optBayesRisk_regretLoss P hη hinc
  simpa only [regretLoss_heLoss, minIncompatibleFinsets_heLoss, Finset.coe_singleton,
    Set.image_singleton, sInf_singleton] using hmain

/-- **Section IV-B: List Hypothesis Testing Error Exponent (Equation (15), `main.tex:258–260`).**
For any finite state space $\mathcal{H}$, list size $1 \le m < |\mathcal{H}|$, and strictly
positive prior $\eta(h) > 0$,
$\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell_{\mathrm{LHT}}) =
\min_{T \in \binom{\mathcal{H}}{m+1}} C(\{P_h\}_{h \in T})$ in $\overline{\mathbb{R}}$
(unconditionally for both overlapping and disjoint supports). -/
theorem tendsto_neg_div_log_optBayesRisk_listHtLoss
    [Fintype H] [DecidableEq H]
    (m : ℕ) (hm1 : 1 ≤ m) (hmlt : m < Fintype.card H)
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (optBayesRisk P η (listHtLoss (H := H) m) n))))
      atTop (𝓝 (sInf (multChernoffInfo P ''
        ((Finset.powersetCard (m + 1) (Finset.univ : Finset H) : Finset (Finset H)) :
          Set (Finset H))))) := by
  have : Nonempty (ListAction H m) := nonempty_listAction hmlt.le
  have hinc : IsIncompatible (listHtLoss (H := H) m) Set.univ := by
    rw [← Finset.coe_univ, isIncompatible_listHtLoss_iff hm1 hmlt, Finset.card_univ]; omega
  have hmain := tendsto_neg_div_log_optBayesRisk_regretLoss P hη hinc
  simpa only [regretLoss_listHtLoss hm1 hmlt.le, minIncompatibleFinsets_listHtLoss hm1 hmlt]
    using hmain

/-- Finite real-valued specialization of Equation (15) when at least one $(m + 1)$-element subset
has positive Chernoff affinity. -/
theorem tendsto_neg_div_log_optBayesRisk_listHtLoss_real
    [Fintype H] [DecidableEq H]
    (m : ℕ) (hm1 : 1 ≤ m) (hmlt : m < Fintype.card H)
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 < η h)
    (haff : ∃ T ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset H),
      0 < chernoffAffinity P T) :
    Tendsto
      (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (optBayesRisk P η (listHtLoss (H := H) m) n))
      atTop (𝓝 (sInf (multChernoffInfo P ''
        ((Finset.powersetCard (m + 1) (Finset.univ : Finset H) : Finset (Finset H)) :
          Set (Finset H)))).toReal) := by
  have : Nonempty (ListAction H m) := nonempty_listAction hmlt.le
  have hinc : IsIncompatible (listHtLoss (H := H) m) Set.univ := by
    rw [← Finset.coe_univ, isIncompatible_listHtLoss_iff hm1 hmlt, Finset.card_univ]; omega
  have hmain := tendsto_neg_div_log_optBayesRisk_regretLoss_real P hη hinc (by
    rwa [minIncompatibleFinsets_listHtLoss hm1 hmlt])
  simpa only [regretLoss_listHtLoss hm1 hmlt.le, minIncompatibleFinsets_listHtLoss hm1 hmlt]
    using hmain

end Applications

end Papers.arxiv_2606_08895
