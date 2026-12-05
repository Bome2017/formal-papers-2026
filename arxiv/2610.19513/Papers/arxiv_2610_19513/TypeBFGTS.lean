module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Qingyue Zhao, Quanquan Gu,
   "High-Probability Regret Bounds for Feel-Good Thompson Sampling", arXiv:2610.19513 (v1),
   https://arxiv.org/abs/2610.19513v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19513.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-Probability Regret Analysis for Type-B Feel-Good Thompson Sampling

This module formalizes the high-probability regret analysis for current-step (Type-B) feel-good
Thompson sampling from Section 4.3, Section 5.2, Appendix A.2, and Appendix B.3–B.4 of
Li, Zhao, and Gu (2026).

## Main declarations

* `Papers.arxiv_2610_19513.ContextualBandit.inv_normConstB_le`
* `Papers.arxiv_2610_19513.ContextualBandit.integral_exp_typeB_martingale_le`
* `Papers.arxiv_2610_19513.ContextualBandit.typeBRoundLoss`
* `Papers.arxiv_2610_19513.ContextualBandit.integral_exp_typeB_round_loss_le`
* `Papers.arxiv_2610_19513.ContextualBandit.typeB_round_loss_high_prob`
* `Papers.arxiv_2610_19513.ContextualBandit.regret_high_prob_typeB_of_bounds`
* `Papers.arxiv_2610_19513.ContextualBandit.regret_high_prob_typeB`

## Source correspondence

* `main.tex` (`arXiv:2610.19513v1`):
  - `\label{lemma:B_Zt}` (Lemma 3): `inv_normConstB_le`.
  - `\label{lemma:B_supermartingle}` (Lemma 4): `integral_exp_typeB_martingale_le`.
  - `\eqref{eq:B_0}`, `\eqref{eq:B_1}` (Section 5.2, Appendix A.2):
    `typeBRoundLoss`, `integral_exp_typeB_round_loss_le`, `typeB_round_loss_high_prob`.
  - `\label{thm:B}` (Theorem 2): `regret_high_prob_typeB_of_bounds`, `regret_high_prob_typeB`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_19513.ContextualBandit

attribute [local instance] ContextualBandit.hp₀_prob ContextualBandit.hℙ_prob

section TypeBAnalysis

variable {𝒳 𝒜 F Ω : Type*} [MeasurableSpace 𝒜] [MeasurableSpace F] [MeasurableSpace Ω]
variable (cb : ContextualBandit 𝒳 𝒜 F Ω)

/-! ### Auxiliary measurability and integrability lemmas -/

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 hsum_int, h2]

private lemma measurable_integral_prod_right {α β : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ] {g : α × β → ℝ}
    (hg : @Measurable (α × β) ℝ (@Prod.instMeasurableSpace α β mα _) _ g) :
    @Measurable α ℝ mα _ (fun a ↦ ∫ b, g (a, b) ∂μ) :=
  (hg.stronglyMeasurable.integral_prod_right').measurable

private lemma measurable_priorBallMean_eval {h : ℝ} (hh_mass : 0 < cb.priorBallMass h)
    (s : Fin cb.T) :
    Measurable[cb.𝒢_fil s] (fun ω ↦ cb.priorBallMean h (cb.x s ω) (cb.a s ω)) := by
  have : IsProbabilityMeasure (cb.condPrior h) := cb.condPrior_isProbabilityMeasure hh_mass
  exact measurable_integral_prod_right (cb.heval_a_meas s)

private lemma measurable_priorBallMean_eval_of_lt {h : ℝ} (hh_mass : 0 < cb.priorBallMass h)
    {s k : Fin cb.T} (hsk : s.1 < k.1) :
    Measurable[cb.ℱ_fil k.1] (fun ω ↦ cb.priorBallMean h (cb.x s ω) (cb.a s ω)) :=
  (cb.measurable_priorBallMean_eval hh_mass s).mono
    ((cb.h𝒢_le_ℱ s).trans (cb.hℱ_mono (s.1 + 1) k.1 hsk)) le_rfl

private lemma measurable_ls_of_lt {s k : Fin cb.T} (hsk : s.1 < k.1) (f : F) :
    Measurable[cb.ℱ_fil k.1] (fun ω ↦ cb.ls s ω f) := by
  simp only [ls_def]
  exact ((cb.measurable_eval_a_of_lt hsk f).sub
    (cb.measurable_eval_a_of_lt hsk cb.fStar)).pow_const 2

private lemma integrable_exp_sum_abs_eps (hsg : cb.IsCondSubgaussianNoise)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n),
      C₀ * |cb.eps s ω|)) cb.ℙ := by
  induction n with
  | zero =>
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Real.exp_zero]
    exact integrable_const 1
  | succ n ih =>
    by_cases hn : n < cb.T
    · let s₀ : Fin cb.T := ⟨n, hn⟩
      have hfilt : Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1) =
          insert s₀ (Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s₀]
        omega
      let X : Ω → ℝ := fun ω ↦ Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n),
        C₀ * |cb.eps s ω|)
      have hX_meas : Measurable[cb.𝒢_fil s₀] X := by
        refine Real.measurable_exp.comp (Finset.measurable_sum _ fun s hs ↦ ?_)
        have hsn : s.1 < s₀.1 := (Finset.mem_filter.mp hs).2
        have hm : Measurable[cb.𝒢_fil s₀] (cb.eps s) :=
          (cb.measurable_eps_of_lt hsn).mono ((cb.hℱ_le_ℋ s₀).trans (cb.hℋ_le_𝒢 s₀)) le_rfl
        have hm_norm : Measurable[cb.𝒢_fil s₀] (fun ω ↦ ‖cb.eps s ω‖) :=
          measurable_norm.comp hm
        exact hm_norm.const_mul C₀
      have hX_nonneg : ∀ ω, 0 ≤ X ω := fun _ ↦ (Real.exp_pos _).le
      have hpos := integral_mul_exp_mul_le_of_condExp_exp_bound (cb.h𝒢_le_mΩ s₀) hC₀
        hX_meas hX_nonneg ih (measurable_const (a := C₀))
        (ae_of_all _ fun _ ↦ by simp [abs_of_nonneg hC₀]) (hsg s₀).1 (hsg s₀).2
      have hneg := integral_mul_exp_mul_le_of_condExp_exp_bound (cb.h𝒢_le_mΩ s₀) hC₀
        hX_meas hX_nonneg ih (measurable_const (a := -C₀))
        (ae_of_all _ fun _ ↦ by simp [abs_of_nonneg hC₀]) (hsg s₀).1 (hsg s₀).2
      have hmeas_succ : AEStronglyMeasurable
          (fun ω ↦ Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1),
            C₀ * |cb.eps s ω|)) cb.ℙ := by
        have hsum_m : Measurable
            (fun ω ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1),
              C₀ * |cb.eps s ω|) :=
          Finset.measurable_sum _ fun s _ ↦
            ((cb.heps_meas s).mono (cb.hℱ_le_mΩ _) le_rfl).norm.const_mul C₀
        exact (Real.measurable_exp.comp hsum_m).aestronglyMeasurable
      refine (hpos.1.add hneg.1).mono hmeas_succ (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (add_nonneg (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le)
          (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le))]
      have hsplit : Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1),
          C₀ * |cb.eps s ω|) = X ω * Real.exp (C₀ * |cb.eps s₀ ω|) := by
        rw [hfilt, Finset.sum_insert (by simp [s₀]), add_comm, Real.exp_add]
      rw [hsplit]
      rcases le_total 0 (cb.eps s₀ ω) with hε | hε
      · rw [abs_of_nonneg hε]
        exact le_add_of_nonneg_right (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le)
      · rw [abs_of_nonpos hε, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le)
    · have hfilt : Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1) =
          Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsT : s.1 < cb.T := s.2
        omega
      simpa only [hfilt] using ih

/-! ### Lemma 3: Lower bound on the Type-B normalizer `Z_t^B` -/

/-- **Lemma 3**: pathwise upper bound on `(Z_t^B)⁻¹` via Donsker–Varadhan
duality applied to the conditional prior `p_0^h = p_0[· | ℱ_h]`. -/
theorem inv_normConstB_le {η lam h : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hh_pos : 0 < h) (hh_mass : 0 < cb.priorBallMass h) (k : Fin cb.T) (ω : Ω) :
    (cb.normConstB η lam k ω)⁻¹ ≤
      (cb.priorBallMass h)⁻¹ *
        Real.exp (∫ f, ((∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
          (-2 * η * cb.eps s ω *
            (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
            η * h ^ 2)) + lam * h) ∂(cb.condPrior h)) := by
  classical
  have : IsProbabilityMeasure (cb.condPrior h) := cb.condPrior_isProbabilityMeasure hh_mass
  let U : F → ℝ := fun f ↦ if f ∈ cb.ℱ then -cb.logWeightB η lam k ω f else 0
  have hU_meas : Measurable U :=
    Measurable.ite cb.hℱ_meas (cb.measurable_logWeightB η lam k ω).neg measurable_const
  let M : ℝ := (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
    (2 * |η| * |cb.eps s ω| * 2 + |η| * 4)) + |lam| * 2
  have hM_nonneg : 0 ≤ M := by
    refine add_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (by positivity)
    positivity
  have hU_bdd : ∀ f, |U f| ≤ M := fun f ↦ by
    dsimp only [U]
    split_ifs with hf
    · rw [abs_neg]
      have hdiff_k : |cb.fg k ω f| ≤ 2 := abs_le.mpr (cb.fg_mem_Icc k ω hf)
      calc |cb.logWeightB η lam k ω f|
          ≤ (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
                |2 * η * cb.eps s ω *
                  (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
                  η * cb.ls s ω f|) + |lam * cb.fg k ω f| := by
              rw [cb.logWeightB_def]
              exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
        _ ≤ M := by
              have hfg_term : |lam * cb.fg k ω f| ≤ |lam| * 2 := by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left hdiff_k (abs_nonneg _)
              refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) hfg_term
              have hdiff := cb.abs_eval_sub_le_two hf (cb.x s ω) (cb.a s ω)
              have hls : |cb.ls s ω f| ≤ 4 := by
                rw [abs_of_nonneg (cb.ls_nonneg s ω f)]
                exact cb.ls_le_four s ω hf
              calc |2 * η * cb.eps s ω *
                    (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
                    η * cb.ls s ω f|
                  ≤ |2 * η * cb.eps s ω *
                      (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω))| +
                      |η * cb.ls s ω f| := abs_sub _ _
                _ = 2 * |η| * |cb.eps s ω| *
                      |cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)| +
                      |η| * |cb.ls s ω f| := by
                    simp only [abs_mul, Nat.abs_ofNat]
                _ ≤ 2 * |η| * |cb.eps s ω| * 2 + |η| * 4 := by gcongr
    · simpa using hM_nonneg
  let ball : Set F := priorBall cb.eval cb.ℱ cb.fStar h
  have hball_meas : MeasurableSet ball := cb.hpriorBall_meas h hh_pos
  have hball_ne0 : cb.p₀ ball ≠ 0 := by
    intro h0
    rw [cb.priorBallMass_def, h0, ENNReal.toReal_zero] at hh_mass
    exact lt_irrefl 0 hh_mass
  have hkl_ne_top : InformationTheory.klDiv (cb.condPrior h) cb.p₀ ≠ ⊤ :=
    klDiv_cond_ne_top_self hball_meas hball_ne0
  have hkl_eq : (InformationTheory.klDiv (cb.condPrior h) cb.p₀).toReal =
      -Real.log (cb.priorBallMass h) :=
    toReal_klDiv_cond_eq_neg_log hball_meas hball_ne0
  have hdv := donsker_varadhan_le (P := cb.condPrior h) (P₀ := cb.p₀) hU_meas hU_bdd hkl_ne_top
  have hp₀_int_eq : ∫ f, Real.exp (-U f) ∂cb.p₀ = cb.normConstB η lam k ω := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ f ∂cb.p₀, f ∈ cb.ℱ := by
      rw [ae_iff]
      exact cb.hp₀_supp
    filter_upwards [hae] with f hf
    simp [U, hf]
  have hcond_int_eq : ∫ f, U f ∂(cb.condPrior h) =
      ∫ f, (-cb.logWeightB η lam k ω f) ∂(cb.condPrior h) := by
    refine integral_congr_ae ?_
    filter_upwards [cb.condPrior_supp hh_pos] with f hf
    simp [U, hf.1]
  rw [hp₀_int_eq, hcond_int_eq, hkl_eq] at hdv
  let rhsFn : F → ℝ := fun f ↦
    (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (-2 * η * cb.eps s ω *
        (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
        η * h ^ 2)) + lam * h
  have hint_U : Integrable (fun f ↦ -cb.logWeightB η lam k ω f) (cb.condPrior h) := by
    refine Integrable.of_bound (cb.measurable_logWeightB η lam k ω).neg.aestronglyMeasurable M ?_
    filter_upwards [cb.condPrior_supp hh_pos] with f hf
    rw [Real.norm_eq_abs]
    simpa [U, hf.1] using hU_bdd f
  have hint_rhs : Integrable rhsFn (cb.condPrior h) := by
    let M' : ℝ := (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (2 * η * |cb.eps s ω| * 2 + η * h ^ 2)) + lam * h
    have hmeas_rhs : Measurable rhsFn := by
      refine (Finset.measurable_sum _ fun s _ ↦ ?_).add measurable_const
      exact (((cb.heval_meas (cb.x s ω) (cb.a s ω)).sub measurable_const).const_mul
        (-2 * η * cb.eps s ω)).add measurable_const
    refine Integrable.of_bound hmeas_rhs.aestronglyMeasurable M' ?_
    filter_upwards [cb.condPrior_supp hh_pos] with f hf
    rw [Real.norm_eq_abs]
    have hdiff_k : |lam * h| ≤ lam * h := (abs_of_pos (mul_pos hlam hh_pos)).le
    calc |rhsFn f|
        ≤ (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
              |-2 * η * cb.eps s ω *
                (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
                η * h ^ 2|) + |lam * h| := by
            dsimp only [rhsFn]
            exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
      _ ≤ M' := by
            refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) hdiff_k
            have hdiff := cb.abs_eval_sub_le_two hf.1 (cb.x s ω) (cb.a s ω)
            calc |-2 * η * cb.eps s ω *
                  (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
                  η * h ^ 2|
                ≤ |-2 * η * cb.eps s ω *
                    (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω))| +
                    |η * h ^ 2| := abs_add_le _ _
              _ = 2 * η * |cb.eps s ω| *
                    |cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)| +
                    η * h ^ 2 := by
                  simp only [abs_mul, abs_neg, Nat.abs_ofNat, abs_of_pos hη,
                    abs_of_nonneg (sq_nonneg h)]
              _ ≤ 2 * η * |cb.eps s ω| * 2 + η * h ^ 2 := by gcongr
  have hint_mono : ∫ f, (-cb.logWeightB η lam k ω f) ∂(cb.condPrior h) ≤
      ∫ f, rhsFn f ∂(cb.condPrior h) := by
    refine integral_mono_ae hint_U hint_rhs ?_
    filter_upwards [cb.condPrior_supp hh_pos] with f hf
    dsimp only [rhsFn]
    rw [cb.logWeightB_def]
    rw [neg_add, ← Finset.sum_neg_distrib]
    refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) ?_
    · have hls : cb.ls s ω f ≤ h ^ 2 := cb.ls_le_sq_of_mem_priorBall hf s ω
      have hmul : η * cb.ls s ω f ≤ η * h ^ 2 := mul_le_mul_of_nonneg_left hls hη.le
      linarith
    · have hfg : -cb.fg k ω f ≤ h := cb.neg_fg_le_of_mem_priorBall hf k ω
      have hmul : lam * (-cb.fg k ω f) ≤ lam * h := mul_le_mul_of_nonneg_left hfg hlam.le
      linarith
  have hexp := Real.exp_le_exp.mpr (hdv.trans (add_le_add_left hint_mono _))
  rw [Real.exp_neg, Real.exp_log (cb.normConstB_pos η lam k ω), Real.exp_add, Real.exp_neg,
    Real.exp_log hh_mass, mul_comm] at hexp
  exact hexp

/-! ### Lemma 4: Supermartingale-type exponential moment bound -/

private lemma integral_exp_typeB_martingale_aux (hsg : cb.IsCondSubgaussianNoise)
    {η γ lam h : ℝ} (hη0 : 0 < η) (hη5 : η ≤ 0.5)
    (hγlam : γ * lam ≤ η - η ^ 2) {fTilde : F} (hfTilde : fTilde ∈ cb.ℱ)
    (hh_pos : 0 < h) (hh_mass : 0 < cb.priorBallMass h) :
    ∀ n : ℕ, n ≤ cb.T →
      Integrable (fun ω ↦ Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n),
        (2 * η * cb.eps s ω *
          (cb.eval fTilde (cb.x s ω) (cb.a s ω) - cb.priorBallMean h (cb.x s ω) (cb.a s ω)) +
          (γ * lam - η) * cb.ls s ω fTilde + η * h ^ 2))) cb.ℙ ∧
      ∫ ω, Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n),
        (2 * η * cb.eps s ω *
          (cb.eval fTilde (cb.x s ω) (cb.a s ω) - cb.priorBallMean h (cb.x s ω) (cb.a s ω)) +
          (γ * lam - η) * cb.ls s ω fTilde + η * h ^ 2)) ∂cb.ℙ ≤
        Real.exp (0.75 * (n : ℝ) * h ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Real.exp_zero, Nat.cast_zero,
      mul_zero, zero_mul]
    exact ⟨integrable_const 1, by simp [probReal_univ]⟩
  | succ n ih =>
    intro hn_succ
    have hn_lt : n < cb.T := Nat.lt_of_succ_le hn_succ
    obtain ⟨ih_int, ih_le⟩ := ih (Nat.le_of_lt hn_lt)
    let s₀ : Fin cb.T := ⟨n, hn_lt⟩
    let term : Fin cb.T → Ω → ℝ := fun s ω ↦
      2 * η * cb.eps s ω *
        (cb.eval fTilde (cb.x s ω) (cb.a s ω) - cb.priorBallMean h (cb.x s ω) (cb.a s ω)) +
        (γ * lam - η) * cb.ls s ω fTilde + η * h ^ 2
    let X_prev : Ω → ℝ := fun ω ↦
      Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n), term s ω)
    let X : Ω → ℝ := fun ω ↦
      X_prev ω * Real.exp ((γ * lam - η) * cb.ls s₀ ω fTilde + η * h ^ 2)
    let U : Ω → ℝ := fun ω ↦
      2 * η * (cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω) -
        cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω))
    have hX_meas : Measurable[cb.𝒢_fil s₀] X := by
      have hm_prev : Measurable[cb.𝒢_fil s₀] X_prev := by
        refine Real.measurable_exp.comp (Finset.measurable_sum _ fun s hs ↦ ?_)
        have hsn : s.1 < s₀.1 := (Finset.mem_filter.mp hs).2
        have hℱ𝒢 : cb.ℱ_fil s₀.1 ≤ cb.𝒢_fil s₀ :=
          (cb.hℱ_le_ℋ s₀).trans (cb.hℋ_le_𝒢 s₀)
        have h1 : Measurable[cb.𝒢_fil s₀] (cb.eps s) :=
          (cb.measurable_eps_of_lt hsn).mono hℱ𝒢 le_rfl
        have h2 : Measurable[cb.𝒢_fil s₀] (fun ω ↦ cb.eval fTilde (cb.x s ω) (cb.a s ω)) :=
          (cb.measurable_eval_a_of_lt hsn fTilde).mono hℱ𝒢 le_rfl
        have h3 : Measurable[cb.𝒢_fil s₀] (fun ω ↦ cb.priorBallMean h (cb.x s ω) (cb.a s ω)) :=
          (cb.measurable_priorBallMean_eval_of_lt hh_mass hsn).mono hℱ𝒢 le_rfl
        have h4 : Measurable[cb.𝒢_fil s₀] (fun ω ↦ cb.ls s ω fTilde) :=
          (cb.measurable_ls_of_lt hsn fTilde).mono hℱ𝒢 le_rfl
        have hc : Measurable[cb.𝒢_fil s₀] (fun _ : Ω ↦ η * h ^ 2) := measurable_const
        exact (((h1.const_mul (2 * η)).fun_mul (h2.fun_sub h3)).fun_add
          (h4.const_mul (γ * lam - η))).fun_add hc
      have hls_s₀ : Measurable[cb.𝒢_fil s₀] (fun ω ↦ cb.ls s₀ ω fTilde) := by
        simp only [ls_def]
        exact ((cb.measurable_eval_a_left s₀ fTilde).sub
          (cb.measurable_eval_a_left s₀ cb.fStar)).pow_const 2
      have hc₀ : Measurable[cb.𝒢_fil s₀] (fun _ : Ω ↦ η * h ^ 2) := measurable_const
      exact hm_prev.mul (Real.measurable_exp.comp
        ((hls_s₀.const_mul (γ * lam - η)).add hc₀))
    have hX_nonneg : ∀ ω, 0 ≤ X ω := fun ω ↦
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hX_int : Integrable X cb.ℙ := by
      let B : ℝ := |γ * lam - η| * 4 + η * h ^ 2
      refine (ih_int.mul_const (Real.exp B)).mono
        (hX_meas.mono (cb.h𝒢_le_mΩ s₀) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hX_nonneg ω),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hls_bdd : (γ * lam - η) * cb.ls s₀ ω fTilde ≤ |γ * lam - η| * 4 := by
        calc (γ * lam - η) * cb.ls s₀ ω fTilde
            ≤ |(γ * lam - η) * cb.ls s₀ ω fTilde| := le_abs_self _
          _ = |γ * lam - η| * cb.ls s₀ ω fTilde := by
              rw [abs_mul, abs_of_nonneg (cb.ls_nonneg s₀ ω fTilde)]
          _ ≤ |γ * lam - η| * 4 :=
              mul_le_mul_of_nonneg_left (cb.ls_le_four s₀ ω hfTilde) (abs_nonneg _)
      dsimp only [B]
      linarith
    have hU_meas : Measurable[cb.𝒢_fil s₀] U :=
      ((cb.measurable_eval_a_left s₀ fTilde).sub
        (cb.measurable_priorBallMean_eval hh_mass s₀)).const_mul (2 * η)
    have hU_bdd : ∀ᵐ ω ∂cb.ℙ, |U ω| ≤ 2 * η * (2 + h) := by
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only [U]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * η)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := cb.abs_eval_sub_le_two hfTilde (cb.x s₀ ω) (cb.a s₀ ω)
      have h2 := cb.abs_priorBallMean_sub_le hh_pos hh_mass (cb.x s₀ ω) (cb.a s₀ ω)
      rw [abs_sub_comm] at h2
      linarith [abs_sub_le (cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω))
        (cb.eval cb.fStar (cb.x s₀ ω) (cb.a s₀ ω))
        (cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω))]
    have hstep := integral_mul_exp_mul_le_of_condExp_exp_bound (cb.h𝒢_le_mΩ s₀)
      (by positivity : 0 ≤ 2 * η * (2 + h)) hX_meas hX_nonneg hX_int hU_meas hU_bdd
      (hsg s₀).1 (hsg s₀).2
    have hrewrite : (fun ω ↦ Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1),
        term s ω)) = fun ω ↦ X ω * Real.exp (U ω * cb.eps s₀ ω) := by
      ext ω
      have hfilt : Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n + 1) =
          insert s₀ (Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s₀]
        omega
      rw [hfilt, Finset.sum_insert (by simp [s₀])]
      dsimp only [X, X_prev, U, term]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hrewrite]
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    have hpt : ∀ ω, X ω * Real.exp (U ω * U ω / 8) ≤ X_prev ω * Real.exp (0.75 * h ^ 2) := by
      intro ω
      dsimp only [X]
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hdiff_sq :
          (cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω) -
            cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω)) ^ 2 ≤
            2 * cb.ls s₀ ω fTilde + 2 * h ^ 2 := by
        have hdecomp : cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω) -
            cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω) =
            (cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω) - cb.eval cb.fStar (cb.x s₀ ω) (cb.a s₀ ω)) -
            (cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω) -
              cb.eval cb.fStar (cb.x s₀ ω) (cb.a s₀ ω)) := by ring
        rw [hdecomp]
        have hsq1 := sub_sq_le_two_mul_sq
          (cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω) - cb.eval cb.fStar (cb.x s₀ ω) (cb.a s₀ ω))
          (cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω) - cb.eval cb.fStar (cb.x s₀ ω) (cb.a s₀ ω))
        have habs := cb.abs_priorBallMean_sub_le hh_pos hh_mass (cb.x s₀ ω) (cb.a s₀ ω)
        have hsq2 : (cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω) -
            cb.eval cb.fStar (cb.x s₀ ω) (cb.a s₀ ω)) ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs]
          gcongr
        rw [cb.ls_def]
        linarith
      have hU_sq : U ω * U ω / 8 ≤ η ^ 2 * cb.ls s₀ ω fTilde + η ^ 2 * h ^ 2 := by
        have hid : U ω * U ω / 8 = (η ^ 2 / 2) *
            (cb.eval fTilde (cb.x s₀ ω) (cb.a s₀ ω) -
              cb.priorBallMean h (cb.x s₀ ω) (cb.a s₀ ω)) ^ 2 := by
          dsimp only [U]
          ring
        rw [hid]
        nlinarith [sq_nonneg η]
      have hls_nonneg : 0 ≤ cb.ls s₀ ω fTilde := cb.ls_nonneg s₀ ω fTilde
      have hcoef_ls : (γ * lam - η + η ^ 2) * cb.ls s₀ ω fTilde ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hls_nonneg
      have hη_quad : η + η ^ 2 ≤ 0.75 := by nlinarith
      have hcoef_h : (η + η ^ 2) * h ^ 2 ≤ 0.75 * h ^ 2 :=
        mul_le_mul_of_nonneg_right hη_quad (sq_nonneg h)
      linarith
    have hrhs_int : Integrable (fun ω ↦ X ω * Real.exp (U ω ^ 2 / 8)) cb.ℙ := by
      refine (ih_int.mul_const (Real.exp (0.75 * h ^ 2))).mono ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact ((hX_meas.mono (cb.h𝒢_le_mΩ s₀) le_rfl).mul
          (((hU_meas.mono (cb.h𝒢_le_mΩ s₀) le_rfl).pow_const 2).div_const 8
            |>.exp)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le),
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        rw [sq]
        exact hpt ω
    have hrhs_int' : Integrable (fun ω ↦ X_prev ω * Real.exp (0.75 * h ^ 2)) cb.ℙ := by
      dsimp only [X_prev]
      exact ih_int.mul_const _
    calc ∫ ω, X ω * Real.exp (U ω ^ 2 / 8) ∂cb.ℙ
        ≤ ∫ ω, X_prev ω * Real.exp (0.75 * h ^ 2) ∂cb.ℙ :=
          integral_mono hrhs_int hrhs_int' fun ω ↦ by
            rw [sq]
            exact hpt ω
      _ = (∫ ω, X_prev ω ∂cb.ℙ) * Real.exp (0.75 * h ^ 2) := integral_mul_const _ _
      _ ≤ Real.exp (0.75 * (n : ℝ) * h ^ 2) * Real.exp (0.75 * h ^ 2) :=
          mul_le_mul_of_nonneg_right ih_le (Real.exp_pos _).le
      _ = Real.exp (0.75 * ((n + 1 : ℕ) : ℝ) * h ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Lemma 4**: exponential moment bound for the centered
Type-B noise martingale evaluated at a fixed hypothesis `fTilde ∈ ℱ`. -/
theorem integral_exp_typeB_martingale_le (hsg : cb.IsCondSubgaussianNoise)
    {η γ lam h : ℝ} (hη0 : 0 < η) (hη5 : η ≤ 0.5)
    (hγlam : γ * lam ≤ η - η ^ 2) {fTilde : F} (hfTilde : fTilde ∈ cb.ℱ)
    (hh_pos : 0 < h) (hh_mass : 0 < cb.priorBallMass h) (k : Fin cb.T) :
    ∫ ω, Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (2 * η * cb.eps s ω *
        (cb.eval fTilde (cb.x s ω) (cb.a s ω) - cb.priorBallMean h (cb.x s ω) (cb.a s ω)) +
        (γ * lam - η) * cb.ls s ω fTilde + η * h ^ 2)) ∂cb.ℙ ≤
      Real.exp (0.75 * (k.1 : ℝ) * h ^ 2) :=
  (cb.integral_exp_typeB_martingale_aux hsg hη0 hη5 hγlam hfTilde hh_pos hh_mass
    k.1 (Nat.le_of_lt k.2)).2

/-! ### Equations `\eqref{eq:B_0}` & `\eqref{eq:B_1}` and single-round quantile bound -/

/-- Decoupling residual loss `Q_t(f) = γ ∑_{s < t} LS_s(f) - FG_t(f)` at round `t = k + 1`
(Section 5.2). -/
noncomputable def typeBRoundLoss (γ : ℝ) (k : Fin cb.T) (ω : Ω) (f : F) : ℝ :=
  γ * (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1), cb.ls s ω f) - cb.fg k ω f

private lemma measurable_typeBRoundLoss (γ : ℝ) (k : Fin cb.T) :
    @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _
      (fun p ↦ cb.typeBRoundLoss γ k p.1 p.2) := by
  unfold typeBRoundLoss
  refine ((Finset.measurable_sum _ fun s hs ↦ ?_).const_mul γ).sub ?_
  · have hsk : s.1 < k.1 := (Finset.mem_filter.mp hs).2
    have h𝒢ℋ : cb.𝒢_fil s ≤ cb.ℋ_fil k :=
      (cb.h𝒢_le_ℱ s).trans ((cb.hℱ_mono (s.1 + 1) k.1 hsk).trans (cb.hℱ_le_ℋ k))
    have h1 : @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _
        (fun p ↦ cb.eval p.2 (cb.x s p.1) (cb.a s p.1)) :=
      (cb.heval_a_meas s).mono (MeasurableSpace.prod_mono h𝒢ℋ le_rfl) le_rfl
    have h2 : @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _
        (fun p ↦ cb.eval cb.fStar (cb.x s p.1) (cb.a s p.1)) :=
      ((cb.heval_fStar_a_meas s).mono h𝒢ℋ le_rfl).comp measurable_fst
    exact (h1.sub h2).pow_const 2
  · exact (cb.hmaxVal_meas k).sub ((cb.heval_fStar_aStar_meas k).comp measurable_fst)

private lemma measurable_typeBRoundLoss_fHat (γ : ℝ) (k : Fin cb.T) :
    Measurable (fun ω ↦ cb.typeBRoundLoss γ k ω (cb.fHat k ω)) := by
  have hp : @Measurable Ω (Ω × F) ‹MeasurableSpace Ω›
      (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) ‹MeasurableSpace F›)
      (fun ω ↦ (ω, cb.fHat k ω)) :=
    Measurable.prodMk (m := ‹MeasurableSpace Ω›)
      (measurable_id'.mono (cb.hℋ_le_mΩ k) le_rfl)
      ((cb.hfHat_meas k).mono (cb.h𝒢_le_mΩ k) le_rfl)
  exact Measurable.comp (mα := ‹MeasurableSpace Ω›)
    (mβ := @Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) ‹MeasurableSpace F›)
    (cb.measurable_typeBRoundLoss γ k) hp

private lemma typeBRoundLoss_le_of_mem {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin cb.T) (ω : Ω)
    {f : F} (hf : f ∈ cb.ℱ) :
    cb.typeBRoundLoss γ k ω f ≤ γ * ((k.1 : ℝ) * 4) + 2 := by
  unfold typeBRoundLoss
  have hsum : ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1), cb.ls s ω f ≤
      (k.1 : ℝ) * 4 := by
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1), cb.ls s ω f
        ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1), (4 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ cb.ls_le_four s ω hf
      _ = ((Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).card : ℝ) * 4 := by simp
      _ ≤ (k.1 : ℝ) * 4 := by
          gcongr
          have hcard : (Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).card ≤ k.1 := by
            have hsub : (Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).image Fin.val ⊆
                Finset.range k.1 := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
            rw [← Finset.card_image_of_injective _ Fin.val_injective]
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k.1)
          exact Nat.cast_le.mpr hcard
  have hfg : -cb.fg k ω f ≤ 2 := by
    linarith [(cb.fg_mem_Icc k ω hf).1]
  nlinarith

private lemma integrable_exp_typeBRoundLoss_fHat {γ lam : ℝ} (hγ0 : 0 < γ) (hlam0 : 0 < lam)
    (k : Fin cb.T) :
    Integrable (fun ω ↦ Real.exp (lam * cb.typeBRoundLoss γ k ω (cb.fHat k ω))) cb.ℙ := by
  let C : ℝ := Real.exp (lam * (γ * ((k.1 : ℝ) * 4) + 2))
  have hmeas : Measurable (fun ω ↦ Real.exp (lam * cb.typeBRoundLoss γ k ω (cb.fHat k ω))) :=
    Real.measurable_exp.comp ((cb.measurable_typeBRoundLoss_fHat γ k).const_mul lam)
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (cb.typeBRoundLoss_le_of_mem hγ0.le k ω (cb.hfHat_mem k ω)) hlam0.le)

/-- **Equations `\eqref{eq:B_0}` & `\eqref{eq:B_1}`**: exponential moment bound for the Type-B
decoupling residual `Q_t(f_t)` at the posterior sample `f_t = fHat k`. -/
theorem integral_exp_typeB_round_loss_le (hsg : cb.IsCondSubgaussianNoise)
    {η γ lam h : ℝ} (hη0 : 0 < η) (hη5 : η ≤ 0.5) (hγ0 : 0 < γ) (hlam0 : 0 < lam)
    (hγlam : γ * lam ≤ η - η ^ 2) (hpost : cb.IsTypeBPosterior η lam)
    (hh_pos : 0 < h) (hh_mass : 0 < cb.priorBallMass h) (k : Fin cb.T) :
    ∫ ω, Real.exp (lam * cb.typeBRoundLoss γ k ω (cb.fHat k ω)) ∂cb.ℙ ≤
      Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h := by
  have : IsProbabilityMeasure (cb.condPrior h) := cb.condPrior_isProbabilityMeasure hh_mass
  let G : Ω → F → ℝ := fun ω f ↦ Real.exp (lam * cb.typeBRoundLoss γ k ω f)
  let C : ℝ := Real.exp (lam * (γ * ((k.1 : ℝ) * 4) + 2))
  have hG_meas : @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _
      (fun p ↦ G p.1 p.2) :=
    Real.measurable_exp.comp ((cb.measurable_typeBRoundLoss γ k).const_mul lam)
  have hG_bdd : ∀ ω, ∀ f ∈ cb.ℱ, |G ω f| ≤ C := fun ω f hf ↦ by
    dsimp only [G, C]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (cb.typeBRoundLoss_le_of_mem hγ0.le k ω hf) hlam0.le)
  have hce := hpost k G C hG_meas hG_bdd
  have hstep1 : ∫ ω, G ω (cb.fHat k ω) ∂cb.ℙ =
      ∫ ω, (∫ f : F, G ω f ∂(cb.posteriorB η lam k ω)) ∂cb.ℙ := by
    rw [← integral_condExp (cb.hℋ_le_mΩ k)]
    exact integral_congr_ae hce
  let num : Ω → F → ℝ := fun ω fTilde ↦
    Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (2 * η * cb.eps s ω *
        (cb.eval fTilde (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
        (γ * lam - η) * cb.ls s ω fTilde))
  have hstep2 : ∀ ω, ∫ f : F, G ω f ∂(cb.posteriorB η lam k ω) =
      (cb.normConstB η lam k ω)⁻¹ * ∫ fTilde : F, num ω fTilde ∂cb.p₀ := fun ω ↦ by
    dsimp only [G]
    rw [cb.posteriorB_def, integral_exp_tilted, div_eq_inv_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun fTilde ↦ ?_)
    dsimp only [num, typeBRoundLoss]
    rw [Pi.add_apply, cb.logWeightB_def]
    congr 1
    have hsum : lam * (γ * ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        cb.ls s ω fTilde) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
          (γ * lam) * cb.ls s ω fTilde := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [mul_sub, add_assoc, ← add_sub_assoc, add_comm (lam * cb.fg k ω fTilde),
      add_sub_cancel_right, hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  let Φ : Ω × F → ℝ := fun p ↦
    Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (2 * η * cb.eps s p.1 *
        (cb.eval p.2 (cb.x s p.1) (cb.a s p.1) - cb.priorBallMean h (cb.x s p.1) (cb.a s p.1)) +
        (γ * lam - η) * cb.ls s p.1 p.2 + η * h ^ 2))
  have hstep3 : ∀ ω, (cb.normConstB η lam k ω)⁻¹ * ∫ fTilde : F, num ω fTilde ∂cb.p₀ ≤
      ((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) * ∫ fTilde : F, Φ (ω, fTilde) ∂cb.p₀ := by
    intro ω
    have hnum_nonneg : 0 ≤ ∫ fTilde : F, num ω fTilde ∂cb.p₀ :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hinv := cb.inv_normConstB_le hη0 hlam0 hh_pos hh_mass k ω
    have hcond_eval : ∫ f, ((∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (-2 * η * cb.eps s ω *
          (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
          η * h ^ 2)) + lam * h) ∂(cb.condPrior h) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
          (-2 * η * cb.eps s ω *
            (cb.priorBallMean h (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
            η * h ^ 2)) + lam * h := by
      have hint_term : ∀ s : Fin cb.T,
          Integrable (fun f ↦ -2 * η * cb.eps s ω *
            (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
            η * h ^ 2) (cb.condPrior h) := fun s ↦ by
        refine Integrable.of_bound
          ((((cb.heval_meas (cb.x s ω) (cb.a s ω)).sub measurable_const).const_mul
            (-2 * η * cb.eps s ω)).add measurable_const).aestronglyMeasurable
          (2 * η * |cb.eps s ω| * 2 + η * h ^ 2) ?_
        filter_upwards [cb.condPrior_supp hh_pos] with f hf
        rw [Real.norm_eq_abs]
        have hdiff := cb.abs_eval_sub_le_two hf.1 (cb.x s ω) (cb.a s ω)
        calc |-2 * η * cb.eps s ω *
              (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
              η * h ^ 2|
            ≤ |-2 * η * cb.eps s ω *
                (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω))| +
                |η * h ^ 2| := abs_add_le _ _
          _ = 2 * η * |cb.eps s ω| *
                |cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)| +
                η * h ^ 2 := by
              simp only [abs_mul, abs_neg, Nat.abs_ofNat, abs_of_pos hη0,
                abs_of_nonneg (sq_nonneg h)]
          _ ≤ 2 * η * |cb.eps s ω| * 2 + η * h ^ 2 := by gcongr
      rw [integral_add (integrable_finset_sum' _ fun s _ ↦ hint_term s) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_finset_sum' _ fun s _ ↦ hint_term s]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hev_int : Integrable (fun f ↦ cb.eval f (cb.x s ω) (cb.a s ω)) (cb.condPrior h) := by
        refine Integrable.of_bound (cb.heval_meas (cb.x s ω) (cb.a s ω)).aestronglyMeasurable 1 ?_
        filter_upwards [cb.condPrior_supp hh_pos] with f hf
        rw [Real.norm_eq_abs, abs_le]
        exact cb.hℱ_bdd f hf.1 (cb.x s ω) (cb.a s ω)
      have hterm1 : Integrable (fun f ↦ -2 * η * cb.eps s ω *
          (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)))
          (cb.condPrior h) :=
        (hev_int.sub (integrable_const _)).const_mul _
      rw [integral_add hterm1 (integrable_const _),
        integral_const_mul, integral_sub hev_int (integrable_const _),
        integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul]
      rfl
    rw [hcond_eval, Real.exp_add] at hinv
    calc (cb.normConstB η lam k ω)⁻¹ * ∫ fTilde : F, num ω fTilde ∂cb.p₀
        ≤ ((cb.priorBallMass h)⁻¹ *
            (Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
              (-2 * η * cb.eps s ω *
                (cb.priorBallMean h (cb.x s ω) (cb.a s ω) -
                  cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
                η * h ^ 2)) * Real.exp (lam * h))) *
            ∫ fTilde : F, num ω fTilde ∂cb.p₀ :=
          mul_le_mul_of_nonneg_right hinv hnum_nonneg
      _ = ((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) *
            (Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
              (-2 * η * cb.eps s ω *
                (cb.priorBallMean h (cb.x s ω) (cb.a s ω) -
                  cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) +
                η * h ^ 2)) * ∫ fTilde : F, num ω fTilde ∂cb.p₀) := by ring
      _ = ((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) * ∫ fTilde : F, Φ (ω, fTilde) ∂cb.p₀ := by
          congr 1
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun fTilde ↦ ?_)
          dsimp only [num, Φ]
          rw [← Real.exp_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
  have hΦ_int : Integrable Φ (cb.ℙ.prod cb.p₀) := by
    have hΦ_meas : Measurable Φ := by
      refine Real.measurable_exp.comp (Finset.measurable_sum _ fun s _ ↦ ?_)
      have h1 : Measurable (fun p : Ω × F ↦ cb.eps s p.1) :=
        ((cb.heps_meas s).mono (cb.hℱ_le_mΩ _) le_rfl).comp measurable_fst
      have h2 : Measurable (fun p : Ω × F ↦ cb.eval p.2 (cb.x s p.1) (cb.a s p.1)) :=
        (cb.heval_a_meas s).mono (MeasurableSpace.prod_mono (cb.h𝒢_le_mΩ s) le_rfl) le_rfl
      have h3 : Measurable (fun p : Ω × F ↦ cb.priorBallMean h (cb.x s p.1) (cb.a s p.1)) :=
        ((cb.measurable_priorBallMean_eval hh_mass s).mono (cb.h𝒢_le_mΩ s) le_rfl).comp
          measurable_fst
      have h4 : Measurable (fun p : Ω × F ↦ cb.ls s p.1 p.2) := by
        have hfStar : Measurable (fun p : Ω × F ↦ cb.eval cb.fStar (cb.x s p.1) (cb.a s p.1)) :=
          ((cb.heval_fStar_a_meas s).mono (cb.h𝒢_le_mΩ s) le_rfl).comp measurable_fst
        exact (h2.sub hfStar).pow_const 2
      have hc : Measurable (fun _ : Ω × F ↦ η * h ^ 2) := measurable_const
      exact (((h1.const_mul (2 * η)).fun_mul (h2.fun_sub h3)).fun_add
        (h4.const_mul (γ * lam - η))).fun_add hc
    let C₀ : ℝ := 2 * η * (2 + h)
    let C₁ : ℝ := (k.1 : ℝ) * (|γ * lam - η| * 4 + η * h ^ 2)
    let dom : Ω → ℝ := fun ω ↦ Real.exp C₁ *
      Real.exp (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1), C₀ * |cb.eps s ω|)
    have hdom_int : Integrable dom cb.ℙ :=
      (cb.integrable_exp_sum_abs_eps hsg (by positivity : 0 ≤ C₀) k.1).const_mul (Real.exp C₁)
    refine (hdom_int.comp_fst (ν := cb.p₀)).mono hΦ_meas.aestronglyMeasurable ?_
    have hae_mem : ∀ᵐ p : Ω × F ∂(cb.ℙ.prod cb.p₀), p.2 ∈ cb.ℱ := by
      rw [ae_iff]
      have hset : {p : Ω × F | ¬ p.2 ∈ cb.ℱ} = (Set.univ : Set Ω) ×ˢ cb.ℱᶜ := by
        ext p
        simp
      rw [hset, Measure.prod_prod, cb.hp₀_supp, mul_zero]
    filter_upwards [hae_mem] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (2 * η * cb.eps s p.1 *
          (cb.eval p.2 (cb.x s p.1) (cb.a s p.1) - cb.priorBallMean h (cb.x s p.1) (cb.a s p.1)) +
          (γ * lam - η) * cb.ls s p.1 p.2 + η * h ^ 2) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
          (C₀ * |cb.eps s p.1| + (|γ * lam - η| * 4 + η * h ^ 2)) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have h1 := cb.abs_eval_sub_le_two hp (cb.x s p.1) (cb.a s p.1)
      have h2 := cb.abs_priorBallMean_sub_le hh_pos hh_mass (cb.x s p.1) (cb.a s p.1)
      rw [abs_sub_comm] at h2
      have hdiff : |cb.eval p.2 (cb.x s p.1) (cb.a s p.1) -
          cb.priorBallMean h (cb.x s p.1) (cb.a s p.1)| ≤ 2 + h := by
        linarith [abs_sub_le (cb.eval p.2 (cb.x s p.1) (cb.a s p.1))
          (cb.eval cb.fStar (cb.x s p.1) (cb.a s p.1))
          (cb.priorBallMean h (cb.x s p.1) (cb.a s p.1))]
      have hnoise : 2 * η * cb.eps s p.1 *
          (cb.eval p.2 (cb.x s p.1) (cb.a s p.1) - cb.priorBallMean h (cb.x s p.1) (cb.a s p.1)) ≤
          C₀ * |cb.eps s p.1| := by
        calc 2 * η * cb.eps s p.1 *
              (cb.eval p.2 (cb.x s p.1) (cb.a s p.1) -
                cb.priorBallMean h (cb.x s p.1) (cb.a s p.1))
            ≤ |2 * η * cb.eps s p.1 *
                (cb.eval p.2 (cb.x s p.1) (cb.a s p.1) -
                  cb.priorBallMean h (cb.x s p.1) (cb.a s p.1))| := le_abs_self _
          _ = 2 * η * |cb.eps s p.1| *
                |cb.eval p.2 (cb.x s p.1) (cb.a s p.1) -
                  cb.priorBallMean h (cb.x s p.1) (cb.a s p.1)| := by
              simp only [abs_mul, Nat.abs_ofNat, abs_of_pos hη0]
          _ ≤ 2 * η * |cb.eps s p.1| * (2 + h) := by gcongr
          _ = C₀ * |cb.eps s p.1| := by dsimp only [C₀]; ring
      have hls_bdd : (γ * lam - η) * cb.ls s p.1 p.2 ≤ |γ * lam - η| * 4 := by
        calc (γ * lam - η) * cb.ls s p.1 p.2
            ≤ |(γ * lam - η) * cb.ls s p.1 p.2| := le_abs_self _
          _ = |γ * lam - η| * cb.ls s p.1 p.2 := by
              rw [abs_mul, abs_of_nonneg (cb.ls_nonneg s p.1 p.2)]
          _ ≤ |γ * lam - η| * 4 :=
              mul_le_mul_of_nonneg_left (cb.ls_le_four s p.1 hp) (abs_nonneg _)
      linarith
    have hcard : ((Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).card : ℝ) ≤ k.1 := by
      have hsub : (Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).image Fin.val ⊆
          Finset.range k.1 := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (Finset.card_range k.1))
    have hrhs_eq : ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (C₀ * |cb.eps s p.1| + (|γ * lam - η| * 4 + η * h ^ 2)) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1), C₀ * |cb.eps s p.1|) +
          ((Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).card : ℝ) *
            (|γ * lam - η| * 4 + η * h ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hconst_le : ((Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)).card : ℝ) *
        (|γ * lam - η| * 4 + η * h ^ 2) ≤ C₁ := by
      dsimp only [C₁]
      gcongr
    linarith
  have houter_int : Integrable (fun ω ↦ ∫ fTilde : F, Φ (ω, fTilde) ∂cb.p₀) cb.ℙ :=
    hΦ_int.integral_prod_left
  have hpost_int : Integrable (fun ω ↦ ∫ f : F, G ω f ∂(cb.posteriorB η lam k ω)) cb.ℙ :=
    integrable_condExp.congr hce
  have hswap : ∫ ω, (∫ fTilde : F, Φ (ω, fTilde) ∂cb.p₀) ∂cb.ℙ =
      ∫ fTilde : F, (∫ ω, Φ (ω, fTilde) ∂cb.ℙ) ∂cb.p₀ :=
    integral_integral_swap hΦ_int
  have hmart_int : Integrable (fun fTilde : F ↦ ∫ ω, Φ (ω, fTilde) ∂cb.ℙ) cb.p₀ :=
    hΦ_int.integral_prod_right
  have hmart_le : ∫ fTilde : F, (∫ ω, Φ (ω, fTilde) ∂cb.ℙ) ∂cb.p₀ ≤
      Real.exp (0.75 * (k.1 : ℝ) * h ^ 2) := by
    calc ∫ fTilde : F, (∫ ω, Φ (ω, fTilde) ∂cb.ℙ) ∂cb.p₀
        ≤ ∫ _fTilde : F, Real.exp (0.75 * (k.1 : ℝ) * h ^ 2) ∂cb.p₀ := by
          refine integral_mono_ae hmart_int (integrable_const _) ?_
          have hae : ∀ᵐ fTilde ∂cb.p₀, fTilde ∈ cb.ℱ := by
            rw [ae_iff]
            exact cb.hp₀_supp
          filter_upwards [hae] with fTilde hfTilde
          dsimp only [Φ]
          exact cb.integral_exp_typeB_martingale_le hsg hη0 hη5 hγlam hfTilde
            hh_pos hh_mass k
      _ = Real.exp (0.75 * (k.1 : ℝ) * h ^ 2) := by simp [probReal_univ]
  calc ∫ ω, Real.exp (lam * cb.typeBRoundLoss γ k ω (cb.fHat k ω)) ∂cb.ℙ
      = ∫ ω, (∫ f : F, G ω f ∂(cb.posteriorB η lam k ω)) ∂cb.ℙ := hstep1
    _ ≤ ∫ ω, (((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) *
          ∫ fTilde : F, Φ (ω, fTilde) ∂cb.p₀) ∂cb.ℙ :=
        integral_mono hpost_int (houter_int.const_mul _) fun ω ↦
          (hstep2 ω).le.trans (hstep3 ω)
    _ = ((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) *
          ∫ ω, (∫ fTilde : F, Φ (ω, fTilde) ∂cb.p₀) ∂cb.ℙ := integral_const_mul _ _
    _ = ((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) *
          ∫ fTilde : F, (∫ ω, Φ (ω, fTilde) ∂cb.ℙ) ∂cb.p₀ := by rw [hswap]
    _ ≤ ((cb.priorBallMass h)⁻¹ * Real.exp (lam * h)) * Real.exp (0.75 * (k.1 : ℝ) * h ^ 2) :=
        mul_le_mul_of_nonneg_left hmart_le (by positivity)
    _ = Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h := by
        rw [Real.exp_add, div_eq_inv_mul]
        ring

/-- Single-round high-probability bound for the Type-B decoupling residual `Q_t(f_t)` at round
`t = k + 1` (Section 5.2, Appendix A.2). -/
theorem typeB_round_loss_high_prob (hsg : cb.IsCondSubgaussianNoise)
    {η γ lam h δ : ℝ} (hη0 : 0 < η) (hη5 : η ≤ 0.5) (hγ0 : 0 < γ) (hlam0 : 0 < lam)
    (hγlam : γ * lam ≤ η - η ^ 2) (hpost : cb.IsTypeBPosterior η lam)
    (hh_pos : 0 < h) (hh_mass : 0 < cb.priorBallMass h)
    (hδ0 : 0 < δ) (k : Fin cb.T) :
    1 - δ / (cb.T : ℝ) ≤
      cb.ℙ.real {ω | cb.typeBRoundLoss γ k ω (cb.fHat k ω) ≤
        h + (0.75 * (k.1 : ℝ) * h ^ 2 + Real.log (1 / cb.priorBallMass h) +
          Real.log ((cb.T : ℝ) / δ)) / lam} := by
  have hT_pos : (0 : ℝ) < (cb.T : ℝ) := Nat.cast_pos.mpr cb.hT
  set Ck : ℝ := h + (0.75 * (k.1 : ℝ) * h ^ 2 + Real.log (1 / cb.priorBallMass h) +
    Real.log ((cb.T : ℝ) / δ)) / lam with hCk_def
  have hexp_Ck : Real.exp (lam * Ck) =
      (Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h) * ((cb.T : ℝ) / δ) := by
    have harg : lam * Ck = (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) +
        Real.log (1 / cb.priorBallMass h) + Real.log ((cb.T : ℝ) / δ) := by
      rw [hCk_def]
      field_simp [hlam0.ne']
      ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log (one_div_pos.mpr hh_mass),
      Real.exp_log (div_pos hT_pos hδ0)]
    ring
  have hint := cb.integrable_exp_typeBRoundLoss_fHat hγ0 hlam0 k
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := cb.ℙ)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * Ck))
  have hsub : {ω | Ck ≤ cb.typeBRoundLoss γ k ω (cb.fHat k ω)} ⊆
      {ω | Real.exp (lam * Ck) ≤ Real.exp (lam * cb.typeBRoundLoss γ k ω (cb.fHat k ω))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam0.le)
  have hexp_le := cb.integral_exp_typeB_round_loss_le hsg hη0 hη5 hγ0 hlam0 hγlam hpost
    hh_pos hh_mass k
  have htail : cb.ℙ.real {ω | Ck ≤ cb.typeBRoundLoss γ k ω (cb.fHat k ω)} ≤ δ / (cb.T : ℝ) := by
    have h1 : Real.exp (lam * Ck) * cb.ℙ.real {ω | Ck ≤ cb.typeBRoundLoss γ k ω (cb.fHat k ω)} ≤
        Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmarkov.trans hexp_le)
    rw [hexp_Ck, mul_assoc] at h1
    have hnum_pos : 0 < Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h :=
      div_pos (Real.exp_pos _) hh_mass
    have h1' : (Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h) *
        (((cb.T : ℝ) / δ) * cb.ℙ.real {ω | Ck ≤ cb.typeBRoundLoss γ k ω (cb.fHat k ω)}) ≤
        (Real.exp (lam * h + 0.75 * (k.1 : ℝ) * h ^ 2) / cb.priorBallMass h) * 1 := by
      simpa only [mul_one] using h1
    have h2 : ((cb.T : ℝ) / δ) *
        cb.ℙ.real {ω | Ck ≤ cb.typeBRoundLoss γ k ω (cb.fHat k ω)} ≤ 1 :=
      le_of_mul_le_mul_left h1' hnum_pos
    rw [div_mul_eq_mul_div, div_le_one hδ0, mul_comm] at h2
    exact (le_div_iff₀ hT_pos).mpr h2
  have hset_meas : MeasurableSet {ω | cb.typeBRoundLoss γ k ω (cb.fHat k ω) ≤ Ck} :=
    (cb.measurable_typeBRoundLoss_fHat γ k) measurableSet_Iic
  have hcompl_sub : {ω | cb.typeBRoundLoss γ k ω (cb.fHat k ω) ≤ Ck}ᶜ ⊆
      {ω | Ck ≤ cb.typeBRoundLoss γ k ω (cb.fHat k ω)} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have hcompl := measureReal_compl hset_meas (μ := cb.ℙ)
  simp only [probReal_univ] at hcompl
  linarith [measureReal_mono hcompl_sub (μ := cb.ℙ)]

/-! ### Theorem 2: High-probability regret bound for Type-B FGTS -/

private lemma sum_fin_val_mul_two (T : ℕ) :
    2 * (∑ k : Fin T, (k.1 : ℝ)) = (T : ℝ) * ((T : ℝ) - 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith

/-- High-probability regret bound for Type-B FGTS parameterized by deterministic upper bounds
`dcTBar` on `dc_T(ℱ)` and `DBar` on `log p_0⁻¹(ℱ_{1/T})` (Section 4.3, Appendix A.2). -/
theorem regret_high_prob_typeB_of_bounds
    {dcTBar DBar η lam δ : ℝ}
    (hdc_pos : 0 < dcTBar) (hdc_le : dcTBar ≤ 8 * (cb.T : ℝ))
    (hdc_bar : IsDecouplingCoeffB cb.eval cb.ℱ cb.fStar cb.T dcTBar)
    (hh_mass : 0 < cb.priorBallMass (1 / (cb.T : ℝ)))
    (hDBar_pos : 0 < DBar)
    (hDBar_ge : Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ))) ≤ DBar)
    (hη : η = 0.5)
    (hlam : lam = max (1 / 4 : ℝ) (Real.sqrt ((cb.T : ℝ) * DBar / dcTBar)))
    (hpost : cb.IsTypeBPosterior η lam)
    (hsg : cb.IsCondSubgaussianNoise)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
      2 * Real.sqrt ((cb.T : ℝ) * dcTBar * DBar) + 3 +
        Real.sqrt ((cb.T : ℝ) * dcTBar / DBar) * Real.log ((cb.T : ℝ) / δ)} := by
  have hT_pos : (0 : ℝ) < (cb.T : ℝ) := Nat.cast_pos.mpr cb.hT
  let h : ℝ := 1 / (cb.T : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hT_pos
  have hlam_ge : (1 / 4 : ℝ) ≤ lam := by
    rw [hlam]
    exact le_max_left _ _
  have hlam0 : 0 < lam := by linarith
  let γ : ℝ := 1 / (4 * lam)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ]
    rw [div_le_one (by positivity)]
    linarith
  have hγlam : γ * lam ≤ η - η ^ 2 := by
    have hprod : γ * lam = 1 / 4 := by
      dsimp only [γ]
      field_simp [hlam0.ne']
    rw [hprod, hη]
    norm_num
  have hη0 : 0 < η := by linarith
  have hη5 : η ≤ 0.5 := by linarith
  let C : Fin cb.T → ℝ := fun k ↦
    h + (0.75 * (k.1 : ℝ) * h ^ 2 + Real.log (1 / cb.priorBallMass h) +
      Real.log ((cb.T : ℝ) / δ)) / lam
  let ℰ : Fin cb.T → Set Ω := fun k ↦ {ω | cb.typeBRoundLoss γ k ω (cb.fHat k ω) ≤ C k}
  have hℰ_meas : ∀ k : Fin cb.T, MeasurableSet (ℰ k) := fun k ↦
    (cb.measurable_typeBRoundLoss_fHat γ k) measurableSet_Iic
  have hℰ_prob : ∀ k : Fin cb.T, 1 - δ / (cb.T : ℝ) ≤ cb.ℙ.real (ℰ k) := fun k ↦
    cb.typeB_round_loss_high_prob hsg hη0 hη5 hγ0 hlam0 hγlam hpost hh_pos hh_mass hδ0 k
  let good : Set Ω := ⋂ k : Fin cb.T, ℰ k
  have hgood_meas : MeasurableSet good := MeasurableSet.iInter hℰ_meas
  have hgood_prob : 1 - δ ≤ cb.ℙ.real good := by
    have hunion : cb.ℙ.real goodᶜ ≤ δ := by
      have hcompl_eq : goodᶜ = ⋃ k : Fin cb.T, (ℰ k)ᶜ := Set.compl_iInter _
      rw [hcompl_eq]
      calc cb.ℙ.real (⋃ k : Fin cb.T, (ℰ k)ᶜ)
          ≤ ∑ k : Fin cb.T, cb.ℙ.real (ℰ k)ᶜ := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k : Fin cb.T, (δ / (cb.T : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hck := measureReal_compl (hℰ_meas k) (μ := cb.ℙ)
            simp only [probReal_univ] at hck
            linarith [hℰ_prob k]
        _ = (cb.T : ℝ) * (δ / (cb.T : ℝ)) := by simp
        _ = δ := mul_div_cancel₀ _ hT_pos.ne'
    have hcg := measureReal_compl hgood_meas (μ := cb.ℙ)
    simp only [probReal_univ] at hcg
    linarith
  let rhs : ℝ := 2 * Real.sqrt ((cb.T : ℝ) * dcTBar * DBar) + 3 +
    Real.sqrt ((cb.T : ℝ) * dcTBar / DBar) * Real.log ((cb.T : ℝ) / δ)
  refine hgood_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  rcases Nat.eq_or_lt_of_le cb.hT with hT1 | hT2
  · have hreg2 : cb.regret ω ≤ 2 := by
      simpa [← hT1] using cb.regret_le_two_mul_T ω
    have hsqrt1 : 0 ≤ 2 * Real.sqrt ((cb.T : ℝ) * dcTBar * DBar) := by positivity
    have hT_ge1 : (1 : ℝ) ≤ (cb.T : ℝ) := by exact_mod_cast cb.hT
    have hlog_nonneg : 0 ≤ Real.log ((cb.T : ℝ) / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hsqrt2 : 0 ≤ Real.sqrt ((cb.T : ℝ) * dcTBar / DBar) * Real.log ((cb.T : ℝ) / δ) := by
      positivity
    linarith
  have hω_all : ∀ k : Fin cb.T, cb.typeBRoundLoss γ k ω (cb.fHat k ω) ≤ C k :=
    Set.mem_iInter.mp hω
  let Z : Fin cb.T → 𝒳 × 𝒜 := fun k ↦ (cb.x k ω, cb.a k ω)
  have hdc_seq := (hdc_bar.2 Z).2 γ hγ0 hγ1 (fun k ↦ cb.fHat k ω) (fun k ↦ cb.hfHat_mem k ω)
  have hreg_sum : cb.regret ω ≤ dcTBar / (4 * γ) + ∑ k : Fin cb.T, C k := by
    rw [cb.regret_eq_sum_sub_fg ω, Finset.sum_sub_distrib]
    have hQ_sum : γ * (∑ k : Fin cb.T, ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        cb.ls s ω (cb.fHat k ω)) - ∑ k : Fin cb.T, cb.fg k ω (cb.fHat k ω) =
        ∑ k : Fin cb.T, cb.typeBRoundLoss γ k ω (cb.fHat k ω) := by
      dsimp only [typeBRoundLoss]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hQ_le : ∑ k : Fin cb.T, cb.typeBRoundLoss γ k ω (cb.fHat k ω) ≤
        ∑ k : Fin cb.T, C k := Finset.sum_le_sum fun k _ ↦ hω_all k
    change ∑ k : Fin cb.T,
        (cb.eval (cb.fHat k ω) (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) ≤
      γ * ∑ k : Fin cb.T, ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        cb.ls s ω (cb.fHat k ω) + dcTBar / (4 * γ) at hdc_seq
    linarith
  have hdc_div : dcTBar / (4 * γ) = dcTBar * lam := by
    dsimp only [γ]
    field_simp [hlam0.ne']
  have hsum_C : ∑ k : Fin cb.T, C k ≤
      3 + ((cb.T : ℝ) / lam) * (DBar + Real.log ((cb.T : ℝ) / δ)) := by
    dsimp only [C]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ _k : Fin cb.T, h = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
      exact mul_one_div_cancel hT_pos.ne'
    have h2 : ∑ k : Fin cb.T, (0.75 * (k.1 : ℝ) * h ^ 2 + Real.log (1 / cb.priorBallMass h) +
        Real.log ((cb.T : ℝ) / δ)) / lam ≤
        2 + ((cb.T : ℝ) / lam) * (DBar + Real.log ((cb.T : ℝ) / δ)) := by
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hquad : ∑ k : Fin cb.T, 0.75 * (k.1 : ℝ) * h ^ 2 / lam ≤ 2 := by
        have hfactor : ∑ k : Fin cb.T, 0.75 * (k.1 : ℝ) * h ^ 2 / lam =
            (0.75 * h ^ 2 / (2 * lam)) * (2 * ∑ k : Fin cb.T, (k.1 : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [hlam0.ne']
        rw [hfactor, sum_fin_val_mul_two]
        have hratio : (0.75 * h ^ 2 / (2 * lam)) * ((cb.T : ℝ) * ((cb.T : ℝ) - 1)) =
            (3 / 8 : ℝ) * (((cb.T : ℝ) - 1) / (cb.T : ℝ)) * lam⁻¹ := by
          dsimp only [h]
          field_simp [hT_pos.ne', hlam0.ne']
          ring
        rw [hratio]
        have hfrac_le : ((cb.T : ℝ) - 1) / (cb.T : ℝ) ≤ 1 := by
          rw [div_le_one hT_pos]
          linarith
        have hinv_le : lam⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ hlam0 (by norm_num)]
          linarith
        nlinarith [div_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ (cb.T : ℝ) by exact_mod_cast cb.hT))
          hT_pos.le, inv_nonneg.mpr hlam0.le]
      have hlog1 : ∑ _k : Fin cb.T, Real.log (1 / cb.priorBallMass h) / lam ≤
          ((cb.T : ℝ) / lam) * DBar := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (cb.T : ℝ) * (Real.log (1 / cb.priorBallMass h) / lam)
            = ((cb.T : ℝ) / lam) * Real.log (1 / cb.priorBallMass h) := by ring
          _ ≤ ((cb.T : ℝ) / lam) * DBar :=
              mul_le_mul_of_nonneg_left hDBar_ge (div_nonneg hT_pos.le hlam0.le)
      have hlog2 : ∑ _k : Fin cb.T, Real.log ((cb.T : ℝ) / δ) / lam =
          ((cb.T : ℝ) / lam) * Real.log ((cb.T : ℝ) / δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith
    linarith
  have hreg_lam : cb.regret ω ≤
      dcTBar * lam + 3 + ((cb.T : ℝ) / lam) * (DBar + Real.log ((cb.T : ℝ) / δ)) := by
    linarith [hreg_sum, hdc_div, hsum_C]
  let r : ℝ := Real.sqrt ((cb.T : ℝ) * DBar / dcTBar)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (cb.T : ℝ) * DBar / dcTBar := Real.sq_sqrt (by positivity)
  have hr_eq : dcTBar * r + 3 + ((cb.T : ℝ) / r) * (DBar + Real.log ((cb.T : ℝ) / δ)) = rhs := by
    have h1 : dcTBar * r = Real.sqrt ((cb.T : ℝ) * dcTBar * DBar) := by
      calc dcTBar * r = Real.sqrt (dcTBar ^ 2) * Real.sqrt ((cb.T : ℝ) * DBar / dcTBar) := by
            rw [Real.sqrt_sq hdc_pos.le]
        _ = Real.sqrt (dcTBar ^ 2 * ((cb.T : ℝ) * DBar / dcTBar)) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = Real.sqrt ((cb.T : ℝ) * dcTBar * DBar) := by
            congr 1
            field_simp [hdc_pos.ne']
    have h2 : ((cb.T : ℝ) / r) * DBar = Real.sqrt ((cb.T : ℝ) * dcTBar * DBar) := by
      have hid : ((cb.T : ℝ) / r) * DBar = dcTBar * r := by
        rw [div_mul_eq_mul_div, div_eq_iff hr_pos.ne']
        calc (cb.T : ℝ) * DBar = dcTBar * r ^ 2 := by
              rw [hr_sq]
              field_simp [hdc_pos.ne']
          _ = dcTBar * r * r := by ring
      rw [hid, h1]
    have h3 : (cb.T : ℝ) / r = Real.sqrt ((cb.T : ℝ) * dcTBar / DBar) := by
      have hsq_eq : ((cb.T : ℝ) / r) ^ 2 =
          (Real.sqrt ((cb.T : ℝ) * dcTBar / DBar)) ^ 2 := by
        rw [div_pow, hr_sq, Real.sq_sqrt (by positivity)]
        field_simp [hdc_pos.ne', hDBar_pos.ne']
      have hnonneg1 : 0 ≤ (cb.T : ℝ) / r := div_nonneg hT_pos.le hr_pos.le
      have hnonneg2 : 0 ≤ Real.sqrt ((cb.T : ℝ) * dcTBar / DBar) := Real.sqrt_nonneg _
      nlinarith
    dsimp only [rhs]
    rw [mul_add, ← add_assoc, h1, h2, h3]
    ring
  rcases le_or_gt (1 / 4 : ℝ) r with hr_ge | hr_lt
  · have hlam_eq : lam = r := by
      rw [hlam, max_eq_right hr_ge]
    rw [hlam_eq] at hreg_lam
    linarith [hreg_lam, hr_eq]
  · have hlam_eq : lam = 1 / 4 := by
      rw [hlam, max_eq_left hr_lt.le]
    rw [hlam_eq] at hreg_lam
    have hT2_real : (2 : ℝ) ≤ (cb.T : ℝ) := by exact_mod_cast hT2
    have hlog_ge : Real.log 2 ≤ Real.log ((cb.T : ℝ) / δ) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hδ0]
      linarith
    have hnum_gt : (cb.T : ℝ) * (1 / 2 : ℝ) < (cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ)) := by
      refine mul_lt_mul_of_pos_left ?_ hT_pos
      linarith [half_lt_log_two]
    have hden_lt : r * (1 / 4 : ℝ) < 1 / 16 := by linarith
    have hden_pos : 0 < r * (1 / 4 : ℝ) := by positivity
    have hnum_pos : 0 < (cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ)) :=
      mul_pos hT_pos (by linarith [half_lt_log_two])
    have hfrac_gt : 8 * (cb.T : ℝ) <
        ((cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ))) / (r * (1 / 4 : ℝ)) := by
      have h1 : 8 * (cb.T : ℝ) = ((cb.T : ℝ) * (1 / 2 : ℝ)) / (1 / 16 : ℝ) := by ring
      rw [h1]
      calc ((cb.T : ℝ) * (1 / 2 : ℝ)) / (1 / 16 : ℝ)
          < ((cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ))) / (1 / 16 : ℝ) :=
            div_lt_div_of_pos_right hnum_gt (by norm_num)
        _ < ((cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ))) / (r * (1 / 4 : ℝ)) :=
            div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
    have hdiff_id : (dcTBar * r + 3 + ((cb.T : ℝ) / r) * (DBar + Real.log ((cb.T : ℝ) / δ))) -
        (dcTBar * (1 / 4 : ℝ) + 3 +
          ((cb.T : ℝ) / (1 / 4 : ℝ)) * (DBar + Real.log ((cb.T : ℝ) / δ))) =
        (1 / 4 - r) *
          (((cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ))) / (r * (1 / 4 : ℝ)) - dcTBar) := by
      field_simp [hr_pos.ne']
      ring
    have hdiff_nonneg : 0 ≤
        (1 / 4 - r) *
          (((cb.T : ℝ) * (DBar + Real.log ((cb.T : ℝ) / δ))) / (r * (1 / 4 : ℝ)) - dcTBar) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [hreg_lam, hr_eq, hdiff_id, hdiff_nonneg]

/-- **Theorem 2**: high-probability regret bound for current-step (Type-B)
feel-good Thompson sampling in terms of the Type-B decoupling coefficient `dc_T(ℱ)` and prior
neighborhood coverage `log p_0⁻¹(ℱ_{1/T})`. -/
theorem regret_high_prob_typeB
    {η lam δ : ℝ}
    (hdc_pos : 0 < decouplingCoeffB cb.eval cb.ℱ cb.fStar cb.T)
    (hh_mass_pos : 0 < cb.priorBallMass (1 / (cb.T : ℝ)))
    (hh_mass_lt_one : cb.priorBallMass (1 / (cb.T : ℝ)) < 1)
    (hη : η = 0.5)
    (hlam : lam = max (1 / 4 : ℝ)
      (Real.sqrt ((cb.T : ℝ) * Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ))) /
        decouplingCoeffB cb.eval cb.ℱ cb.fStar cb.T)))
    (hpost : cb.IsTypeBPosterior η lam)
    (hsg : cb.IsCondSubgaussianNoise)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
      2 * Real.sqrt ((cb.T : ℝ) * decouplingCoeffB cb.eval cb.ℱ cb.fStar cb.T *
        Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ)))) + 3 +
        Real.sqrt ((cb.T : ℝ) * decouplingCoeffB cb.eval cb.ℱ cb.fStar cb.T /
          Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ)))) * Real.log ((cb.T : ℝ) / δ)} :=
  cb.regret_high_prob_typeB_of_bounds hdc_pos
    (decouplingCoeffB_le_eight_mul_T cb.hfStar cb.hℱ_bdd cb.T)
    (isDecouplingCoeffB_self cb.hfStar cb.hℱ_bdd cb.T)
    hh_mass_pos
    (Real.log_pos (one_lt_one_div hh_mass_pos hh_mass_lt_one))
    le_rfl hη hlam hpost hsg hδ0 hδ1

end TypeBAnalysis

end Papers.arxiv_2610_19513.ContextualBandit
