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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Azuma
/-!
# High-Probability Regret Analysis for Type-A Feel-Good Thompson Sampling
Formalization of Sections 4.2, 5.1, and Appendices A.1 and B.1–B.2 of Li, Zhao, and Gu (2026):
* `normConstA_condExp_succ_le`: one-step bound on `Z_{t+1}^A`.
* `condPosteriorLossA`, `integral_normConstA_mul_exp_sum_condPosteriorLossA_le`,
  `sum_condPosteriorLossA_high_prob`: telescoping product and Markov quantile bound on `∑ b_t`.
* `neg_log_normConstA_high_prob`: Donsker–Varadhan bound on `-log Z_{T+1}^A`.
* `regret_typeA_decoupling_high_prob`: decoupling + Azuma bound (`\eqref{eq:overview_A_regret}`).
* `regret_high_prob_typeA_of_bounds`, `regret_high_prob_typeA`: main bounds.
-/
@[expose] public section
open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators
namespace Papers.arxiv_2610_19513.ContextualBandit
attribute [local instance] ContextualBandit.hp₀_prob ContextualBandit.hℙ_prob
section TypeA
variable {𝒳 𝒜 F Ω : Type*} [MeasurableSpace 𝒜] [MeasurableSpace F] [MeasurableSpace Ω]
variable (cb : ContextualBandit 𝒳 𝒜 F Ω)
/-! ### Private measurability, integration, and algebra helpers -/
/-- Joint `(ℱ_{t-1} ∨ σ(x_t)) × ℬ(𝒜)`-measurability of `(ω, f, a) ↦ f(x_t(ω), a)`. -/
abbrev EvalℋMeasurable : Prop :=
  ∀ k : Fin cb.T, @Measurable ((Ω × F) × 𝒜) ℝ
    (@Prod.instMeasurableSpace (Ω × F) 𝒜 (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _) _
    (fun q ↦ cb.eval q.1.2 (cb.x k q.1.1) q.2)
private lemma prod_measurableSpace_mono {α β : Type*} {m₁ m₂ : MeasurableSpace α}
    {n₁ n₂ : MeasurableSpace β} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    @Prod.instMeasurableSpace α β m₁ n₁ ≤ @Prod.instMeasurableSpace α β m₂ n₂ :=
  sup_le ((MeasurableSpace.comap_mono hm).trans le_sup_left)
    ((MeasurableSpace.comap_mono hn).trans le_sup_right)
private lemma sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [← show Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x by rw [← Real.exp_add, add_halves],
    Real.sqrt_mul_self (Real.exp_pos _).le]
private lemma condExp_ae_abs_le (k : ℕ) {g : Ω → ℝ} (hg : Integrable g cb.ℙ) {B : ℝ}
    (hB : ∀ ω, |g ω| ≤ B) : ∀ᵐ ω ∂cb.ℙ, |cb.ℙ[g | cb.ℱ_fil k] ω| ≤ B := by
  have hlo := condExp_mono (m := cb.ℱ_fil k) (integrable_const (-B)) hg
    (ae_of_all _ fun ω ↦ (abs_le.mp (hB ω)).1)
  have hhi := condExp_mono (m := cb.ℱ_fil k) hg (integrable_const B)
    (ae_of_all _ fun ω ↦ (abs_le.mp (hB ω)).2)
  rw [condExp_const (cb.hℱ_le_mΩ k) (-B)] at hlo; rw [condExp_const (cb.hℱ_le_mΩ k) B] at hhi
  filter_upwards [hlo, hhi] with ω h1 h2; exact abs_le.mpr ⟨h1, h2⟩
private noncomputable def prefixRounds (n : ℕ) : Finset (Fin cb.T) :=
  Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n)
private lemma prefixRounds_T_eq_univ : cb.prefixRounds cb.T = Finset.univ := by
  ext; simp [prefixRounds]
private lemma prefixRounds_succ_eq_insert {n : ℕ} (hnT : n < cb.T) :
    cb.prefixRounds (n + 1) = insert ⟨n, hnT⟩ (cb.prefixRounds n) := by
  ext s; simp only [prefixRounds, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Fin.ext_iff]; omega
private lemma measurable_integral_prod_right {α β : Type*} [MeasurableSpace β]
    {m : MeasurableSpace α} (μ : Measure β) [SFinite μ] {g : α → β → ℝ}
    (hg : @Measurable (α × β) ℝ (@Prod.instMeasurableSpace α β m _) _ (fun p ↦ g p.1 p.2)) :
    Measurable[m] (fun a ↦ ∫ b, g a b ∂μ) := (hg.stronglyMeasurable.integral_prod_right').measurable
private lemma integral_finset_sum_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | insert a s ha ih =>
    have h1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi); have ha' := hf a (by simp)
    simp only [Finset.sum_insert ha]; exact ⟨ha'.add h1.1, by rw [integral_add ha' h1.1, h1.2]⟩
private lemma measurable_ls_left (k : Fin cb.T) (f : F) : Measurable[cb.𝒢_fil k] (cb.ls k · f) :=
  ((cb.measurable_eval_a_left k f).sub (cb.heval_fStar_a_meas k)).pow_const 2
private lemma measurable_fg_left (k : Fin cb.T) (f : F) : Measurable[cb.ℋ_fil k] (cb.fg k · f) :=
  (cb.measurable_maxVal_left k f).sub (cb.heval_fStar_aStar_meas k)
private lemma measurable_ls_right (k : Fin cb.T) (ω : Ω) : Measurable (cb.ls k ω) :=
  ((cb.heval_meas (cb.x k ω) (cb.a k ω)).sub measurable_const).pow_const 2
private lemma measurable_fg_right (k : Fin cb.T) (ω : Ω) : Measurable (cb.fg k ω) :=
  (cb.measurable_maxVal_right k ω).sub measurable_const
private lemma measurable_ls_prod (k : Fin cb.T) : Measurable (fun p : Ω × F ↦ cb.ls k p.1 p.2) :=
  (((cb.heval_a_meas k).mono (prod_measurableSpace_mono (cb.h𝒢_le_mΩ k) le_rfl) le_rfl).sub
    (((cb.heval_fStar_a_meas k).mono (cb.h𝒢_le_mΩ k) le_rfl).comp measurable_fst)).pow_const 2
private lemma measurable_fg_prod (k : Fin cb.T) : Measurable (fun p : Ω × F ↦ cb.fg k p.1 p.2) :=
  ((cb.hmaxVal_meas k).mono (prod_measurableSpace_mono (cb.hℋ_le_mΩ k) le_rfl) le_rfl).sub
    (((cb.heval_fStar_aStar_meas k).mono (cb.hℋ_le_mΩ k) le_rfl).comp measurable_fst)
private lemma mul_fg_le_two_abs (k : Fin cb.T) (ω : Ω) {f : F} (hf : f ∈ cb.ℱ) (c : ℝ) :
    c * cb.fg k ω f ≤ 2 * |c| :=
  (le_abs_self _).trans <| by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (cb.fg_mem_Icc k ω hf)) (abs_nonneg _)
private lemma abs_lin_ls_fg_le (c₁ c₂ : ℝ) (k : Fin cb.T) (ω : Ω) {f : F} (hf : f ∈ cb.ℱ) :
    |c₁ * cb.ls k ω f + c₂ * cb.fg k ω f| ≤ |c₁| * 4 + |c₂| * 2 := by
  have h1 : |c₁ * cb.ls k ω f| ≤ |c₁| * 4 := by
    rw [abs_mul, abs_of_nonneg (cb.ls_nonneg k ω f)]
    exact mul_le_mul_of_nonneg_left (cb.ls_le_four k ω hf) (abs_nonneg _)
  have h2 : |c₂ * cb.fg k ω f| ≤ |c₂| * 2 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr (cb.fg_mem_Icc k ω hf)) (abs_nonneg _)
  linarith [abs_add_le (c₁ * cb.ls k ω f) (c₂ * cb.fg k ω f)]
private lemma roundExponentA_abs_le (η lam : ℝ) (k : Fin cb.T) (ω : Ω) {f : F} (hf : f ∈ cb.ℱ) :
    |cb.roundExponentA η lam k ω f| ≤ 2 * |η| * |cb.eps k ω| * 2 + |η| * 4 + |lam| * 2 := by
  have hdiff := cb.abs_eval_sub_le_two hf (cb.x k ω) (cb.a k ω)
  have hls : |cb.ls k ω f| ≤ 4 :=
    (abs_of_nonneg (cb.ls_nonneg k ω f)).trans_le (cb.ls_le_four k ω hf)
  have hfg : |cb.fg k ω f| ≤ 2 := abs_le.mpr (cb.fg_mem_Icc k ω hf)
  set d := cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)
  calc |cb.roundExponentA η lam k ω f|
      ≤ |2 * η * cb.eps k ω * d| + |η * cb.ls k ω f| + |lam * cb.fg k ω f| := by
        change |2 * η * cb.eps k ω * d - η * cb.ls k ω f + lam * cb.fg k ω f| ≤ _
        linarith [abs_add_le (2 * η * cb.eps k ω * d - η * cb.ls k ω f) (lam * cb.fg k ω f),
          abs_sub (2 * η * cb.eps k ω * d) (η * cb.ls k ω f)]
    _ = 2 * |η| * |cb.eps k ω| * |d| + |η| * |cb.ls k ω f| + |lam| * |cb.fg k ω f| := by
        simp only [abs_mul, Nat.abs_ofNat]
    _ ≤ 2 * |η| * |cb.eps k ω| * 2 + |η| * 4 + |lam| * 2 := by gcongr
private lemma measurable_roundExponentA_prod (η lam : ℝ) (s : Fin cb.T) {n : ℕ} (hsn : s.1 < n) :
    @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℱ_fil n) _) _
      (fun p ↦ cb.roundExponentA η lam s p.1 p.2) := by
  have hs_le_ℱ := cb.hℱ_mono (s.1 + 1) n hsn; have hs_le_𝒢 := (cb.h𝒢_le_ℱ s).trans hs_le_ℱ
  have hs_le_ℋ := (cb.hℋ_le_𝒢 s).trans hs_le_𝒢
  have hfst := @measurable_fst Ω F (cb.ℱ_fil n) ‹MeasurableSpace F›
  have hdiff := ((cb.heval_a_meas s).mono (prod_measurableSpace_mono hs_le_𝒢 le_rfl) le_rfl).sub
    (((cb.heval_fStar_a_meas s).mono hs_le_𝒢 le_rfl).comp hfst)
  exact ((((cb.heps_meas s).mono hs_le_ℱ le_rfl).comp hfst |>.const_mul (2 * η)).mul hdiff
    |>.sub ((hdiff.pow_const 2).const_mul η)).add
    (((cb.hmaxVal_meas s).mono (prod_measurableSpace_mono hs_le_ℋ le_rfl) le_rfl).sub
      (((cb.heval_fStar_aStar_meas s).mono hs_le_ℋ le_rfl).comp hfst) |>.const_mul lam)
private lemma measurable_logWeightA_prod (η lam : ℝ) (n : ℕ) :
    @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℱ_fil n) _) _
      (fun p ↦ cb.logWeightA η lam n p.1 p.2) :=
  Finset.measurable_sum _ fun s hs ↦
    cb.measurable_roundExponentA_prod η lam s (Finset.mem_filter.mp hs).2
private lemma measurable_logWeightA_prod_ambient (η lam : ℝ) (n : ℕ) :
    Measurable (fun p : Ω × F ↦ cb.logWeightA η lam n p.1 p.2) :=
  (cb.measurable_logWeightA_prod η lam n).mono
    (prod_measurableSpace_mono (cb.hℱ_le_mΩ n) le_rfl) le_rfl
private lemma measurable_normConstA (η lam : ℝ) (n : ℕ) :
    Measurable[cb.ℱ_fil n] (cb.normConstA η lam n) :=
  measurable_integral_prod_right cb.p₀ (cb.measurable_logWeightA_prod η lam n).exp
private lemma integral_posteriorA_eq_div (η lam : ℝ) (k : Fin cb.T) (ω : Ω) (g : F → ℝ) :
    ∫ f, g f ∂(cb.posteriorA η lam k ω) =
      (∫ f, Real.exp (cb.logWeightA η lam k.1 ω f) * g f ∂cb.p₀) / cb.normConstA η lam k.1 ω := by
  change ∫ f, g f ∂(cb.p₀.tilted fun f ↦ cb.logWeightA η lam k.1 ω f) =
    (∫ f, Real.exp (cb.logWeightA η lam k.1 ω f) * g f ∂cb.p₀) /
      ∫ f, Real.exp (cb.logWeightA η lam k.1 ω f) ∂cb.p₀
  rw [integral_tilted]; simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
private lemma measurable_integral_posteriorA (η lam : ℝ) (k : Fin cb.T) {g : Ω × F → ℝ}
    (hg : Measurable g) : Measurable (fun ω ↦ ∫ f, g (ω, f) ∂(cb.posteriorA η lam k ω)) := by
  simp_rw [cb.integral_posteriorA_eq_div]
  exact ((cb.measurable_logWeightA_prod_ambient η lam k.1).exp.mul
    hg).stronglyMeasurable.integral_prod_right'.measurable.div
    ((cb.measurable_normConstA η lam k.1).mono (cb.hℱ_le_mΩ k.1) le_rfl)
private lemma posteriorA_integrable_and_abs_le_of_bound (η lam : ℝ) (k : Fin cb.T) (ω : Ω)
    {g : F → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ f ∈ cb.ℱ, |g f| ≤ B) :
    Integrable g (cb.posteriorA η lam k ω) ∧ |∫ f, g f ∂(cb.posteriorA η lam k ω)| ≤ B := by
  have _ := cb.posteriorA_isProbabilityMeasure η lam k ω
  have hae : ∀ᵐ f ∂(cb.posteriorA η lam k ω), ‖g f‖ ≤ B := by
    filter_upwards [ae_iff.mpr (cb.posteriorA_supp η lam k ω)] with f hf
    rw [Real.norm_eq_abs]; exact hB f hf
  have hint := Integrable.of_bound hg.aestronglyMeasurable B hae; refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint.norm (integrable_const B) hae).trans_eq (by simp [probReal_univ]))
private lemma integrable_integral_posteriorA_of_bound (η lam : ℝ) (k : Fin cb.T)
    {g : Ω → F → ℝ} (hg_prod : Measurable (fun p : Ω × F ↦ g p.1 p.2))
    (hg_right : ∀ ω, Measurable (g ω)) {B : ℝ} (hB : ∀ ω, ∀ f ∈ cb.ℱ, |g ω f| ≤ B) :
    Integrable (fun ω ↦ ∫ f, g ω f ∂(cb.posteriorA η lam k ω)) cb.ℙ :=
  Integrable.of_bound (cb.measurable_integral_posteriorA η lam k hg_prod).aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le
      (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω (hg_right ω) (hB ω)).2)
private lemma posteriorA_lin_props (η lam c₁ c₂ : ℝ) (k : Fin cb.T) :
    (∀ ω, Integrable (fun f ↦ c₁ * cb.ls k ω f + c₂ * cb.fg k ω f) (cb.posteriorA η lam k ω) ∧
      |∫ f, (c₁ * cb.ls k ω f + c₂ * cb.fg k ω f) ∂(cb.posteriorA η lam k ω)| ≤
        |c₁| * 4 + |c₂| * 2) ∧
    Integrable (fun ω ↦ ∫ f, (c₁ * cb.ls k ω f + c₂ * cb.fg k ω f)
      ∂(cb.posteriorA η lam k ω)) cb.ℙ :=
  ⟨fun ω ↦ cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω
    (((cb.measurable_ls_right k ω).const_mul c₁).add ((cb.measurable_fg_right k ω).const_mul c₂))
    (B := |c₁| * 4 + |c₂| * 2) fun _f hf ↦ cb.abs_lin_ls_fg_le c₁ c₂ k ω hf,
   cb.integrable_integral_posteriorA_of_bound η lam k
    (((cb.measurable_ls_prod k).const_mul c₁).add ((cb.measurable_fg_prod k).const_mul c₂))
    (fun ω ↦ ((cb.measurable_ls_right k ω).const_mul c₁).add
      ((cb.measurable_fg_right k ω).const_mul c₂)) fun ω _f hf ↦ cb.abs_lin_ls_fg_le c₁ c₂ k ω hf⟩
private lemma integrable_integral_posteriorA_exp_fg (η lam r : ℝ) (k : Fin cb.T) :
    Integrable (fun ω ↦ ∫ f, Real.exp (r * cb.fg k ω f) ∂(cb.posteriorA η lam k ω)) cb.ℙ :=
  cb.integrable_integral_posteriorA_of_bound η lam k (((cb.measurable_fg_prod k).const_mul r).exp)
    (fun ω ↦ ((cb.measurable_fg_right k ω).const_mul r).exp) (B := Real.exp (2 * |r|))
    fun ω _f hf ↦ by
      rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]; exact cb.mul_fg_le_two_abs k ω hf r
private lemma condExp_lin_posteriorA (η lam c₁ c₂ : ℝ) (k : Fin cb.T) :
    (fun ω ↦ c₁ * cb.ℙ[fun ω' ↦ ∫ f, cb.ls k ω' f ∂(cb.posteriorA η lam k ω') | cb.ℱ_fil k.1] ω +
      c₂ * cb.ℙ[fun ω' ↦ ∫ f, cb.fg k ω' f ∂(cb.posteriorA η lam k ω') | cb.ℱ_fil k.1] ω) =ᵐ[cb.ℙ]
    cb.ℙ[fun ω' ↦ ∫ f, (c₁ * cb.ls k ω' f + c₂ * cb.fg k ω' f)
      ∂(cb.posteriorA η lam k ω') | cb.ℱ_fil k.1] := by
  let M_ls := fun ω' ↦ ∫ f, cb.ls k ω' f ∂(cb.posteriorA η lam k ω')
  let M_fg := fun ω' ↦ ∫ f, cb.fg k ω' f ∂(cb.posteriorA η lam k ω')
  have hcomb : (fun ω' ↦ c₁ * M_ls ω' + c₂ * M_fg ω') =
      fun ω' ↦ ∫ f, (c₁ * cb.ls k ω' f + c₂ * cb.fg k ω' f) ∂(cb.posteriorA η lam k ω') := by
    ext ω'; dsimp only [M_ls, M_fg]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (((cb.posteriorA_lin_props η lam c₁ 0 k).1 ω').1.congr (ae_of_all _ fun _ ↦ by simp))
      (((cb.posteriorA_lin_props η lam 0 c₂ k).1 ω').1.congr (ae_of_all _ fun _ ↦ by simp))]
  filter_upwards [condExp_smul (m := cb.ℱ_fil k.1) (μ := cb.ℙ) c₁ M_ls,
    condExp_smul (m := cb.ℱ_fil k.1) (μ := cb.ℙ) c₂ M_fg,
    condExp_add ((by simpa only [one_mul, zero_mul, add_zero] using
      (cb.posteriorA_lin_props η lam 1 0 k).2 : Integrable M_ls cb.ℙ).const_mul c₁)
      ((by simpa only [zero_mul, zero_add, one_mul] using
        (cb.posteriorA_lin_props η lam 0 1 k).2 : Integrable M_fg cb.ℙ).const_mul c₂)
      (cb.ℱ_fil k.1)] with ω h1' h2' h3'
  simp only [Pi.smul_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1' h2' h3'
  change cb.ℙ[fun ω' ↦ c₁ * M_ls ω' + c₂ * M_fg ω' | cb.ℱ_fil k.1] ω = _ at h3'
  rw [hcomb] at h3'; linarith
private lemma subgaussian_ext_sum_bounds (hsg : cb.IsCondSubgaussianNoise) {c : ℕ → Ω → ℝ}
    (hc_meas : ∀ k : Fin cb.T, Measurable[cb.𝒢_fil k] (c k.1)) (hc_zero : ∀ k, ¬ k < cb.T → c k = 0)
    {C : ℝ} (hC : 0 < C) (hc_bdd : ∀ k, ∀ᵐ ω ∂cb.ℙ, |c k ω| ≤ C) :
    (∀ n, Integrable (fun ω ↦ Real.exp (1 * ∑ k ∈ Finset.range n,
        c k ω * (if hk : k < cb.T then cb.eps ⟨k, hk⟩ ω else 0))) cb.ℙ ∧
      ∫ ω, Real.exp (1 * ∑ k ∈ Finset.range n,
        c k ω * (if hk : k < cb.T then cb.eps ⟨k, hk⟩ ω else 0)) ∂cb.ℙ ≤
        Real.exp (1 ^ 2 * C ^ 2 * n / 8)) ∧ (∀ {δ : ℝ}, 0 < δ → δ < 1 → 1 - δ ≤ cb.ℙ.real {ω |
      ∑ k ∈ Finset.range cb.T, c k ω * (if hk : k < cb.T then cb.eps ⟨k, hk⟩ ω else 0) ≤
        C * Real.sqrt ((cb.T : ℝ) / 2 * Real.log (1 / δ))}) := by
  let 𝒢 : ℕ → MeasurableSpace Ω := fun s ↦
    if hs : s < cb.T then cb.𝒢_fil ⟨s, hs⟩ else cb.ℱ_fil (s + 1)
  let ε : ℕ → Ω → ℝ := fun s ω ↦ if hs : s < cb.T then cb.eps ⟨s, hs⟩ ω else 0
  have hℱ𝒢 : ∀ s, cb.filtration s ≤ 𝒢 s := fun s ↦ by
    change cb.ℱ_fil s ≤ 𝒢 s; dsimp only [𝒢]; split_ifs with hs
    · exact (cb.hℱ_le_ℋ ⟨s, hs⟩).trans (cb.hℋ_le_𝒢 ⟨s, hs⟩)
    · exact cb.hℱ_mono s (s + 1) (Nat.le_succ s)
  have h𝒢ℱ : ∀ s, 𝒢 s ≤ cb.filtration (s + 1) := fun s ↦ by
    change 𝒢 s ≤ cb.ℱ_fil (s + 1); dsimp only [𝒢]; split_ifs with hs
    · exact cb.h𝒢_le_ℱ ⟨s, hs⟩
    · exact le_refl _
  have hε_meas : ∀ s, Measurable[cb.filtration (s + 1)] (ε s) := fun s ↦ by
    dsimp only [ε]; split_ifs with hs
    · exact cb.heps_meas ⟨s, hs⟩
    · exact measurable_const
  have hε_int : ∀ s t, Integrable (fun ω ↦ Real.exp (t * ε s ω)) cb.ℙ := fun s t ↦ by
    dsimp only [ε]; split_ifs with hs
    · exact (hsg ⟨s, hs⟩).1 t
    · simp
  have hε_sg : ∀ s t,
      cb.ℙ[fun ω ↦ Real.exp (t * ε s ω) | 𝒢 s] ≤ᵐ[cb.ℙ] fun _ ↦ Real.exp (t ^ 2 / 8) := fun s t ↦ by
    dsimp only [ε, 𝒢]; split_ifs with hs
    · exact (hsg ⟨s, hs⟩).2 t
    · rw [condExp_const (cb.hℱ_le_mΩ (s + 1))]; exact ae_of_all _ fun _ ↦ by
        simp only [mul_zero, Real.exp_zero, Real.one_le_exp_iff]; positivity
  have hc_m : ∀ s, Measurable[𝒢 s] (c s) := fun s ↦ by
    by_cases hs : s < cb.T
    · rw [show 𝒢 s = cb.𝒢_fil ⟨s, hs⟩ from dite_eq_left hs]; exact hc_meas ⟨s, hs⟩
    · rw [show 𝒢 s = cb.ℱ_fil (s + 1) from dite_eq_right hs, hc_zero s hs]; exact measurable_const
  exact ⟨fun n ↦ integral_exp_sum_subgaussian_le hℱ𝒢 h𝒢ℱ hε_meas hε_int hε_sg hc_m hC.le hc_bdd n
      (γ := 1), subgaussian_sum_high_prob hℱ𝒢 h𝒢ℱ hε_meas hε_int hε_sg hc_m hC hc_bdd cb.hT⟩

private lemma integrable_exp_logWeightA_left (hsg : cb.IsCondSubgaussianNoise)
    (η lam : ℝ) (hη : 0 < η) (n : ℕ) {f : F} (hf : f ∈ cb.ℱ) :
    Integrable (fun ω ↦ Real.exp (cb.logWeightA η lam n ω f)) cb.ℙ ∧
      ∫ ω, Real.exp (cb.logWeightA η lam n ω f) ∂cb.ℙ ≤
        Real.exp ((16 * η ^ 2 / 8 + 2 * |lam|) * n) := by
  let c : ℕ → Ω → ℝ := fun s ω ↦ if hs : s < cb.T then 2 * η *
    (cb.eval f (cb.x ⟨s, hs⟩ ω) (cb.a ⟨s, hs⟩ ω) -
      cb.eval cb.fStar (cb.x ⟨s, hs⟩ ω) (cb.a ⟨s, hs⟩ ω)) else 0
  have hsubg := (cb.subgaussian_ext_sum_bounds hsg (c := c) (fun s ↦ by
      dsimp only [c]; simp only [Fin.is_lt, ↓reduceDIte]
      exact ((cb.measurable_eval_a_left s f).sub (cb.heval_fStar_a_meas s)).const_mul (2 * η))
    (fun s hs ↦ by ext ω; simp [c, hs]) (C := 4 * η) (by positivity)
    (fun s ↦ ae_of_all _ fun ω ↦ by
      dsimp only [c]; split_ifs with hs
      · have hd := cb.abs_eval_sub_le_two hf (cb.x ⟨s, hs⟩ ω) (cb.a ⟨s, hs⟩ ω)
        rw [abs_mul, abs_mul, Nat.abs_ofNat, abs_of_pos hη]; nlinarith
      · simp only [abs_zero]; positivity)).1 n
  have hle_pt : ∀ ω, Real.exp (cb.logWeightA η lam n ω f) ≤
      Real.exp (2 * |lam| * n) * Real.exp (1 * ∑ s ∈ Finset.range n,
        c s ω * (if hs : s < cb.T then cb.eps ⟨s, hs⟩ ω else 0)) := by
    intro ω; rw [← Real.exp_add, Real.exp_le_exp, one_mul]
    rw [show ∑ s ∈ Finset.range n, c s ω * (if hs : s < cb.T then cb.eps ⟨s, hs⟩ ω else 0) =
        ∑ s ∈ cb.prefixRounds n, 2 * η * cb.eps s ω *
          (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) by
      dsimp only [prefixRounds]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun s ↦ s < cb.T), add_comm,
        Finset.sum_eq_zero fun s hs ↦ by simp [c, (Finset.mem_filter.mp hs).2], zero_add]
      refine Finset.sum_bij (fun s hs ↦ (⟨s, (Finset.mem_filter.mp hs).2⟩ : Fin cb.T))
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩) (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun s hs ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hs).2,
          s.2⟩, rfl⟩) (fun s hs ↦ by simp only [c, (Finset.mem_filter.mp hs).2, ↓reduceDIte]; ring)]
    have hcard : ((cb.prefixRounds n).card : ℝ) ≤ n := Nat.cast_le.mpr
      ((Finset.card_image_of_injective (cb.prefixRounds n) Fin.val_injective).symm.trans_le
        ((Finset.card_le_card fun x hx ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2).trans_eq (Finset.card_range n)))
    have hsum_le : cb.logWeightA η lam n ω f ≤ ∑ s ∈ cb.prefixRounds n,
        (2 * η * cb.eps s ω * (cb.eval f (cb.x s ω) (cb.a s ω) -
          cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) + 2 * |lam|) :=
      Finset.sum_le_sum fun s _ ↦ by
        have hls := mul_nonneg hη.le (cb.ls_nonneg s ω f)
        have hfg := cb.mul_fg_le_two_abs s ω hf lam
        change 2 * η * cb.eps s ω *
            (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
            η * cb.ls s ω f + lam * cb.fg s ω f ≤ _
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    nlinarith [abs_nonneg lam]
  have hint : Integrable (fun ω ↦ Real.exp (cb.logWeightA η lam n ω f)) cb.ℙ :=
    (hsubg.1.const_mul (Real.exp (2 * |lam| * n))).mono
      ((cb.measurable_logWeightA_prod_ambient η lam n).comp
        (measurable_id.prodMk measurable_const)).exp.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          exact hle_pt ω)
  refine ⟨hint, (integral_mono hint (hsubg.1.const_mul _) hle_pt).trans ?_⟩
  rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hsubg.2 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma integrable_exp_logWeightA_prod (hsg : cb.IsCondSubgaussianNoise)
    (η lam : ℝ) (hη : 0 < η) (n : ℕ) :
    Integrable (fun p : Ω × F ↦ Real.exp (cb.logWeightA η lam n p.1 p.2)) (cb.ℙ.prod cb.p₀) := by
  have hae_ℱ : ∀ᵐ f ∂cb.p₀, f ∈ cb.ℱ := ae_iff.mpr cb.hp₀_supp
  rw [integrable_prod_iff' (cb.measurable_logWeightA_prod_ambient η lam n).exp.aestronglyMeasurable]
  refine ⟨?_, Integrable.of_bound ((cb.measurable_logWeightA_prod_ambient η lam n).exp.norm
      |>.stronglyMeasurable.integral_prod_left'.measurable).aestronglyMeasurable
    (Real.exp ((16 * η ^ 2 / 8 + 2 * |lam|) * n)) ?_⟩
  · filter_upwards [hae_ℱ] with f hf; exact (cb.integrable_exp_logWeightA_left hsg η lam hη n hf).1
  · filter_upwards [hae_ℱ] with f hf; have h1 := cb.integrable_exp_logWeightA_left hsg η lam hη n hf
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg (μ := cb.ℙ) fun _ ↦ (Real.exp_pos _).le)]; exact h1.2
private lemma integrable_normConstA (hsg : cb.IsCondSubgaussianNoise)
    (η lam : ℝ) (hη : 0 < η) (n : ℕ) : Integrable (cb.normConstA η lam n) cb.ℙ :=
  (cb.integrable_exp_logWeightA_prod hsg η lam hη n).integral_norm_prod_left.congr
    (ae_of_all _ fun _ ↦ integral_congr_ae
      (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le))
private lemma integrable_exp_logWeightA_mul_of_nonpos (hsg : cb.IsCondSubgaussianNoise)
    (η lam c : ℝ) (hη : 0 < η) (hc : c ≤ 0) (k : Fin cb.T) {f : F} (hf : f ∈ cb.ℱ) :
    Integrable (fun ω ↦ Real.exp (cb.logWeightA η lam k.1 ω f) *
      Real.exp (c * cb.ls k ω f + lam * cb.fg k ω f)) cb.ℙ := by
  refine ((cb.integrable_exp_logWeightA_left hsg η lam hη k.1 hf).1.mul_const
    (Real.exp (2 * |lam|))).mono (((cb.measurable_logWeightA_prod_ambient η lam k.1).comp
      (measurable_id.prodMk measurable_const)).exp.mul
      (((((cb.measurable_ls_left k f).const_mul c).add
        (((cb.measurable_fg_left k f).mono (cb.hℋ_le_𝒢 k) le_rfl).const_mul lam)).exp).mono
        (cb.h𝒢_le_mΩ k) le_rfl)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have hls := mul_nonpos_of_nonpos_of_nonneg hc (cb.ls_nonneg k ω f)
  have hfg := cb.mul_fg_le_two_abs k ω hf lam; linarith
/-! ### Lemma 1: one-step normalizer inequality -/
private lemma integral_exp_roundExponentA_le_of_mem_ℱ (hsg : cb.IsCondSubgaussianNoise)
    (η lam : ℝ) (hη : 0 < η) (hη2 : η ≤ 0.2) (k : Fin cb.T)
    {A : Set Ω} (hA : MeasurableSet[cb.ℱ_fil k.1] A) {f : F} (hf : f ∈ cb.ℱ) :
    ∫ ω in A, Real.exp (cb.logWeightA η lam (k.1 + 1) ω f) ∂cb.ℙ ≤
      ∫ ω in A, Real.exp (cb.logWeightA η lam k.1 ω f) *
        Real.exp (-0.9 * η * cb.ls k ω f + lam * cb.fg k ω f) ∂cb.ℙ := by
  have hA_𝒢 : MeasurableSet[cb.𝒢_fil k] A := cb.hℋ_le_𝒢 k _ (cb.hℱ_le_ℋ k _ hA)
  let X : Ω → ℝ := A.indicator fun ω ↦
    Real.exp (cb.logWeightA η lam k.1 ω f) * Real.exp (-η * cb.ls k ω f + lam * cb.fg k ω f)
  let U : Ω → ℝ := fun ω ↦
    2 * η * (cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω))
  have hX_meas : Measurable[cb.𝒢_fil k] X := (((((cb.measurable_logWeightA_prod η lam k.1).comp
    (@measurable_id Ω (cb.ℱ_fil k.1) |>.prodMk (@measurable_const F Ω _ (cb.ℱ_fil k.1) f))).mono
    ((cb.hℱ_le_ℋ k).trans (cb.hℋ_le_𝒢 k)) le_rfl).exp.mul
    ((((cb.measurable_ls_left k f).const_mul (-η)).add
      (((cb.measurable_fg_left k f).mono (cb.hℋ_le_𝒢 k) le_rfl).const_mul lam)).exp)).indicator
    hA_𝒢)
  have hstep := integral_mul_exp_mul_le_of_condExp_exp_bound (cb.h𝒢_le_mΩ k) (C := 4 * η)
    (by positivity) hX_meas (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ω)
    ((cb.integrable_exp_logWeightA_mul_of_nonpos hsg η lam (-η) hη (by linarith) k hf).indicator
      (cb.h𝒢_le_mΩ k A hA_𝒢))
    (((cb.measurable_eval_a_left k f).sub (cb.heval_fStar_a_meas k)).const_mul (2 * η))
    (ae_of_all _ fun ω ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (cb.abs_eval_sub_le_two hf (cb.x k ω) (cb.a k ω)) (by positivity : 0 ≤ 2 * η)
      rw [abs_mul, abs_mul, Nat.abs_ofNat, abs_of_pos hη]; exact hmul.trans_eq (by ring))
    (hsg k).1 (hsg k).2
  have hsplit : ∀ ω, Real.exp (cb.logWeightA η lam (k.1 + 1) ω f) =
      (Real.exp (cb.logWeightA η lam k.1 ω f) *
        Real.exp (-η * cb.ls k ω f + lam * cb.fg k ω f)) * Real.exp (U ω * cb.eps k ω) := fun ω ↦ by
    have hlog : cb.logWeightA η lam (k.1 + 1) ω f =
        cb.logWeightA η lam k.1 ω f + cb.roundExponentA η lam k ω f := by
      change ∑ s ∈ cb.prefixRounds (k.1 + 1), _ = (∑ s ∈ cb.prefixRounds k.1, _) + _
      rw [cb.prefixRounds_succ_eq_insert k.2, Finset.sum_insert (by simp [prefixRounds]), add_comm]
    have hrea : cb.roundExponentA η lam k ω f =
        U ω * cb.eps k ω - η * cb.ls k ω f + lam * cb.fg k ω f := by
      change 2 * η * cb.eps k ω * (cb.eval f (cb.x k ω) (cb.a k ω) -
        cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) - η * cb.ls k ω f + lam * cb.fg k ω f = _
      dsimp only [U]; ring
    rw [hlog, hrea, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← integral_indicator (cb.hℱ_le_mΩ k.1 A hA),
    show ∫ ω, A.indicator (fun ω ↦ Real.exp (cb.logWeightA η lam (k.1 + 1) ω f)) ω ∂cb.ℙ =
      ∫ ω, X ω * Real.exp (U ω * cb.eps k ω) ∂cb.ℙ from integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only [X]; by_cases hω : ω ∈ A <;> simp [hω, hsplit ω])]
  refine hstep.2.trans ((le_of_eq ?_).trans (setIntegral_mono_ae_restrict
    ((cb.integrable_exp_logWeightA_mul_of_nonpos hsg η lam (η ^ 2 / 2 - η) hη
      (by nlinarith) k hf).integrableOn (s := A))
    ((cb.integrable_exp_logWeightA_mul_of_nonpos hsg η lam (-0.9 * η) hη
      (by nlinarith) k hf).integrableOn (s := A)) (ae_of_all _ fun ω ↦ by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_right
          (by nlinarith : η ^ 2 / 2 - η ≤ -0.9 * η) (cb.ls_nonneg k ω f); linarith)))
  rw [← integral_indicator (cb.hℱ_le_mΩ k.1 A hA)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); by_cases hω : ω ∈ A
  · simp only [X, hω, Set.indicator_of_mem]; rw [mul_assoc, ← Real.exp_add]
    have hU2 : (2 * η * ((fun ω ↦ cb.eval f (cb.x k ω) (cb.a k ω)) -
        fun ω ↦ cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) ω) ^ 2 / 8 = (η ^ 2 / 2) * cb.ls k ω f := by
      change (2 * η * (cb.eval f (cb.x k ω) (cb.a k ω) -
        cb.eval cb.fStar (cb.x k ω) (cb.a k ω))) ^ 2 / 8 = (η ^ 2 / 2) *
        (cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) ^ 2; ring
    rw [hU2]; congr 2; ring
  · simp [X, hω]
private lemma condExp_posteriorA_exp_bound (η lam : ℝ) (hη : 0 < η) (hη2 : η ≤ 0.2)
    (k : Fin cb.T) : cb.ℙ[fun ω ↦ ∫ f, Real.exp (-0.9 * η * cb.ls k ω f + lam * cb.fg k ω f)
        ∂(cb.posteriorA η lam k ω) | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ]
      fun ω ↦ Real.exp (cb.ℙ[fun ω' ↦ ∫ f, (-0.25 * η * cb.ls k ω' f + lam * cb.fg k ω' f)
        ∂(cb.posteriorA η lam k ω') | cb.ℱ_fil k.1] ω + 4 * lam ^ 2) := by
  let P := cb.posteriorA η lam k
  let Φ := fun ω ↦ ∫ f, Real.exp (-0.9 * η * cb.ls k ω f + lam * cb.fg k ω f) ∂(P ω)
  let A_ls := fun ω ↦ ∫ f, Real.exp (-1.8 * η * cb.ls k ω f) ∂(P ω)
  let B_fg := fun ω ↦ ∫ f, Real.exp (2 * lam * cb.fg k ω f) ∂(P ω)
  let M_ls := fun ω ↦ ∫ f, cb.ls k ω f ∂(P ω); let M_fg := fun ω ↦ ∫ f, cb.fg k ω f ∂(P ω)
  have hae_supp : ∀ ω, ∀ᵐ f ∂(P ω), f ∈ cb.ℱ := fun ω ↦ ae_iff.mpr (cb.posteriorA_supp η lam k ω)
  have hΦ_pt : ∀ ω, Φ ω ≤ Real.sqrt (A_ls ω) * Real.sqrt (B_fg ω) := fun ω ↦ by
    have _ := cb.posteriorA_isProbabilityMeasure η lam k ω
    have hU := ((cb.measurable_ls_right k ω).const_mul (-0.9 * η)).exp
    have hV := ((cb.measurable_fg_right k ω).const_mul lam).exp
    rw [show Φ ω = ∫ f, Real.exp (-0.9 * η * cb.ls k ω f) * Real.exp (lam * cb.fg k ω f) ∂(P ω)
        from integral_congr_ae (ae_of_all _ fun f ↦ Real.exp_add _ _),
      show A_ls ω = ∫ f, (Real.exp (-0.9 * η * cb.ls k ω f)) ^ 2 ∂(P ω) from integral_congr_ae
        (ae_of_all _ fun f ↦ by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring),
      show B_fg ω = ∫ f, (Real.exp (lam * cb.fg k ω f)) ^ 2 ∂(P ω) from integral_congr_ae
        (ae_of_all _ fun f ↦ by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)]
    exact (integral_mul_le_sqrt_mul_sqrt (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)
      (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω (hU.pow_const 2) (B := 1)
        fun _f _ ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul, Real.exp_le_one_iff]
          push_cast; nlinarith [cb.ls_nonneg k ω _f]).1
      (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω (hV.pow_const 2)
        (B := Real.exp (4 * |lam|)) fun _f hf ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul, Real.exp_le_exp]
          have hfg := cb.mul_fg_le_two_abs k ω hf lam; push_cast; linarith).1
      (hU.mul hV).aestronglyMeasurable).2
  have hAls_pt : ∀ ω, A_ls ω ≤ 1 - 0.5 * η * M_ls ω := fun ω ↦ by
    have _ := cb.posteriorA_isProbabilityMeasure η lam k ω
    have hint_ls := (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω
      (cb.measurable_ls_right k ω) (B := 4) fun _f hf ↦
        (abs_of_nonneg (cb.ls_nonneg k ω _f)).trans_le (cb.ls_le_four k ω hf)).1
    refine (integral_mono_ae (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω
        (((cb.measurable_ls_right k ω).const_mul (-1.8 * η)).exp) (B := 1) fun _f _ ↦ by
          rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [cb.ls_nonneg k ω _f]).1
        ((integrable_const 1).sub (hint_ls.const_mul (0.5 * η))) (by
          filter_upwards [hae_supp ω] with f hf
          have hexp := exp_le_one_add_add_half_sq_of_nonpos
            (by nlinarith [cb.ls_nonneg k ω f] : -1.8 * η * cb.ls k ω f ≤ 0)
          have hls0 := cb.ls_nonneg k ω f
          have hls2 : (cb.ls k ω f) ^ 2 ≤ 4 * cb.ls k ω f := by nlinarith [cb.ls_le_four k ω hf]
          have hη2' : η ^ 2 ≤ 0.2 * η := by nlinarith
          have hsq : (-1.8 * η * cb.ls k ω f) ^ 2 / 2 ≤ 1.3 * η * cb.ls k ω f := by
            calc (-1.8 * η * cb.ls k ω f) ^ 2 / 2 = 1.62 * η ^ 2 * (cb.ls k ω f) ^ 2 := by ring
              _ ≤ 1.62 * (0.2 * η) * (4 * cb.ls k ω f) := by gcongr
              _ ≤ 1.3 * η * cb.ls k ω f := by nlinarith
          simp only [Pi.sub_apply]; nlinarith [cb.ls_nonneg k ω f])).trans_eq ?_
    simp only [Pi.sub_apply]; rw [integral_sub (integrable_const 1) (hint_ls.const_mul (0.5 * η)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hAls_int : Integrable A_ls cb.ℙ := cb.integrable_integral_posteriorA_of_bound η lam k
    (((cb.measurable_ls_prod k).const_mul (-1.8 * η)).exp)
    (fun ω ↦ ((cb.measurable_ls_right k ω).const_mul (-1.8 * η)).exp) (B := 1) fun ω _f _ ↦ by
      rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [cb.ls_nonneg k ω _f]
  have hMls_int : Integrable M_ls cb.ℙ := by
    simpa only [one_mul, zero_mul, add_zero] using (cb.posteriorA_lin_props η lam 1 0 k).2
  have hMfg_int : Integrable M_fg cb.ℙ := by
    simpa only [zero_mul, zero_add, one_mul] using (cb.posteriorA_lin_props η lam 0 1 k).2
  have hsq_Als : cb.ℙ[fun ω ↦ Real.sqrt (A_ls ω) ^ 2 | cb.ℱ_fil k.1] =ᵐ[cb.ℙ]
      cb.ℙ[A_ls | cb.ℱ_fil k.1] := condExp_congr_ae <| ae_of_all _ fun _ ↦
    Real.sq_sqrt (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hsq_Bfg : cb.ℙ[fun ω ↦ Real.sqrt (B_fg ω) ^ 2 | cb.ℱ_fil k.1] =ᵐ[cb.ℙ]
      cb.ℙ[B_fg | cb.ℱ_fil k.1] := condExp_congr_ae <| ae_of_all _ fun _ ↦
    Real.sq_sqrt (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hcs_ce := condExp_mul_le_sqrt_mul_sqrt (μ := cb.ℙ)
    (fun ω ↦ Real.sqrt_nonneg (A_ls ω)) (fun ω ↦ Real.sqrt_nonneg (B_fg ω))
    (hAls_int.congr (ae_of_all _ fun _ ↦
      (Real.sq_sqrt (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).symm))
    ((cb.integrable_integral_posteriorA_exp_fg η lam (2 * lam) k).congr
      (ae_of_all _ fun _ ↦ (Real.sq_sqrt (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).symm))
    (((cb.measurable_integral_posteriorA η lam k
      (((cb.measurable_ls_prod k).const_mul (-1.8 * η)).exp)).sqrt).mul
      ((cb.measurable_integral_posteriorA η lam k
        (((cb.measurable_fg_prod k).const_mul (2 * lam)).exp)).sqrt)).aestronglyMeasurable
    (m := cb.ℱ_fil k.1)
  have hce_Φ : cb.ℙ[Φ | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ] fun ω ↦
      Real.sqrt (cb.ℙ[A_ls | cb.ℱ_fil k.1] ω) * Real.sqrt (cb.ℙ[B_fg | cb.ℱ_fil k.1] ω) := by
    filter_upwards [condExp_mono (m := cb.ℱ_fil k.1)
        (hcs_ce.1.mono (cb.measurable_integral_posteriorA η lam k
          ((((cb.measurable_ls_prod k).const_mul (-0.9 * η)).add
            ((cb.measurable_fg_prod k).const_mul lam)).exp)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
              Real.norm_of_nonneg (by positivity)]; exact hΦ_pt ω)) hcs_ce.1 (ae_of_all _ hΦ_pt),
      hcs_ce.2, hsq_Als, hsq_Bfg] with ω h1' h2' hsq1' hsq2'
    refine h1'.trans ?_; rwa [hsq1', hsq2'] at h2'
  have hce_Als : cb.ℙ[A_ls | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ]
      fun ω ↦ Real.exp (-0.5 * η * cb.ℙ[M_ls | cb.ℱ_fil k.1] ω) := by
    have h2 := condExp_sub (integrable_const 1) (hMls_int.const_mul (0.5 * η)) (cb.ℱ_fil k.1)
    rw [condExp_const (cb.hℱ_le_mΩ k.1)] at h2
    filter_upwards [condExp_mono (m := cb.ℱ_fil k.1) hAls_int
        ((integrable_const 1).sub (hMls_int.const_mul (0.5 * η))) (ae_of_all _ hAls_pt),
      h2, condExp_smul (m := cb.ℱ_fil k.1) (μ := cb.ℙ) (0.5 * η) M_ls] with ω h1' h2' h3'
    simp only [Pi.sub_apply, Pi.smul_def, Pi.smul_apply, smul_eq_mul] at h2' h3'
    exact (by linarith : cb.ℙ[A_ls | cb.ℱ_fil k.1] ω ≤
      -0.5 * η * cb.ℙ[M_ls | cb.ℱ_fil k.1] ω + 1).trans (Real.add_one_le_exp _)
  have hce_Bfg : cb.ℙ[B_fg | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ]
      fun ω ↦ Real.exp (2 * lam * cb.ℙ[M_fg | cb.ℱ_fil k.1] ω + 8 * lam ^ 2) := by
    let G : Ω → F → ℝ := fun ω ↦ cb.ℱ.indicator (cb.fg k ω)
    have hG_int : ∀ φ : ℝ → ℝ, (fun ω ↦ ∫ f, φ (G ω f) ∂(P ω)) =
        fun ω ↦ ∫ f, φ (cb.fg k ω f) ∂(P ω) := fun φ ↦ funext fun ω ↦
      integral_congr_ae (by filter_upwards [hae_supp ω] with f hf; simp [G, hf])
    have hhoeff := condExp_integral_exp_mul_le_of_mem_Icc (μ := cb.ℙ) (cb.hℱ_le_mΩ k.1)
      P (cb.posteriorA_isProbabilityMeasure η lam k) G (a₀ := -2) (b₀ := 2) (by norm_num)
      (fun ω ↦ (cb.measurable_fg_right k ω).indicator cb.hℱ_meas)
      (fun ω f ↦ by by_cases hf : f ∈ cb.ℱ <;> simp [G, hf, cb.fg_mem_Icc])
      (fun r ↦ (hG_int fun x ↦ Real.exp (r * x)) ▸
        cb.integrable_integral_posteriorA_exp_fg η lam r k)
      ((hG_int (fun x ↦ x)) ▸ hMfg_int) (2 * lam)
    rw [hG_int fun x ↦ Real.exp (2 * lam * x), hG_int (fun x ↦ x)] at hhoeff
    filter_upwards [hhoeff] with ω hω; exact hω.trans_eq (by congr 1; ring)
  filter_upwards [hce_Φ, hce_Als, hce_Bfg,
    cb.condExp_lin_posteriorA η lam (-0.25 * η) lam k] with ω h1 h2 h3 h4
  refine h1.trans ((mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [sqrt_exp, sqrt_exp, ← Real.exp_add, ← h4]; congr 1; ring

/-- **One-step Type-A normalizer supermartingale bound**:
`𝔼[Z_{t+1}^A | ℱ_{t-1}] ≤ Z_t^A * exp (𝔼[𝔼_{f ~ p_t^A}[-0.25 η LS_t(f) + λ FG_t(f)] | ℱ_{t-1}]`
`+ 4 λ^2)` almost surely for `0 < η ≤ 0.2`, `0 < λ`. -/
theorem normConstA_condExp_succ_le (hsg : cb.IsCondSubgaussianNoise)
    {η lam : ℝ} (hη : 0 < η) (hη2 : η ≤ 0.2) (k : Fin cb.T) :
    cb.ℙ[cb.normConstA η lam (k.1 + 1) | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ] fun ω ↦ cb.normConstA η lam k.1 ω *
        Real.exp (cb.ℙ[fun ω' ↦ ∫ f, (-0.25 * η * cb.ls k ω' f + lam * cb.fg k ω' f)
          ∂(cb.posteriorA η lam k ω') | cb.ℱ_fil k.1] ω + 4 * lam ^ 2) := by
  let ψ : Ω × F → ℝ := fun p ↦ Real.exp (-0.9 * η * cb.ls k p.1 p.2 + lam * cb.fg k p.1 p.2)
  have hψ_meas : Measurable ψ :=
    (((cb.measurable_ls_prod k).const_mul (-0.9 * η)).add
      ((cb.measurable_fg_prod k).const_mul lam)).exp
  have hψ_bdd : ∀ ω {f : F}, f ∈ cb.ℱ → ψ (ω, f) ≤ Real.exp (2 * |lam|) := fun ω {f} hf ↦
    Real.exp_le_exp.mpr (by have := cb.mul_fg_le_two_abs k ω hf lam; nlinarith [cb.ls_nonneg k ω f])
  let Φ := fun ω ↦ ∫ f, ψ (ω, f) ∂(cb.posteriorA η lam k ω)
  have hΦ_meas : Measurable Φ := cb.measurable_integral_posteriorA η lam k hψ_meas
  have hΦ_bdd : ∀ ω, ‖Φ ω‖ ≤ Real.exp (2 * |lam|) := fun ω ↦ (Real.norm_eq_abs _).trans_le
    (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω
      (hψ_meas.comp (measurable_const.prodMk measurable_id)) fun _f hf ↦
        (abs_of_nonneg (Real.exp_pos _).le).trans_le (hψ_bdd ω hf)).2
  have hZkΦ_int := (cb.integrable_normConstA hsg η lam hη k.1).mul_bdd
    hΦ_meas.aestronglyMeasurable (ae_of_all _ hΦ_bdd)
  have hstep1 : cb.ℙ[cb.normConstA η lam (k.1 + 1) | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ]
      cb.ℙ[fun ω ↦ cb.normConstA η lam k.1 ω * Φ ω | cb.ℱ_fil k.1] := by
    have hm := cb.hℱ_le_mΩ k.1; have hae_ℱ : ∀ᵐ f ∂cb.p₀, f ∈ cb.ℱ := ae_iff.mpr cb.hp₀_supp
    refine ae_le_of_ae_le_trim
      (ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
        (integrable_condExp.trim hm stronglyMeasurable_condExp) fun A hA _ ↦ ?_)
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
      ← setIntegral_trim hm stronglyMeasurable_condExp hA,
      setIntegral_condExp hm (cb.integrable_normConstA hsg η lam hη (k.1 + 1)) hA,
      setIntegral_condExp hm hZkΦ_int hA]
    have hprodL := (cb.integrable_exp_logWeightA_prod hsg η lam hη (k.1 + 1)).mono_measure
      (Measure.prod_mono (Measure.restrict_le_self (s := A)) le_rfl (ν := cb.p₀))
    have hprodR : Integrable (fun p : Ω × F ↦ Real.exp (cb.logWeightA η lam k.1 p.1 p.2) * ψ p)
        ((cb.ℙ.restrict A).prod cb.p₀) :=
      (((cb.integrable_exp_logWeightA_prod hsg η lam hη k.1).mul_const
        (Real.exp (2 * |lam|))).mono_measure
        (Measure.prod_mono (Measure.restrict_le_self (s := A)) le_rfl (ν := cb.p₀))).mono
        ((cb.measurable_logWeightA_prod_ambient η lam k.1).exp.mul hψ_meas).aestronglyMeasurable
        (ae_iff.mpr (measure_mono_null (s := _) (t := (Prod.snd ⁻¹' cb.ℱ)ᶜ)
          (fun p (hp : ¬ _) (hℱ : p.2 ∈ cb.ℱ) ↦ hp (by
            rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hψ_bdd p.1 hℱ) (Real.exp_pos _).le))
          ((Measure.prod_apply_symm (cb.hℱ_meas.preimage measurable_snd).compl).trans
            ((lintegral_congr_ae (by
              filter_upwards [hae_ℱ] with y hy
              have hemp : ((fun x : Ω ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' cb.ℱ)ᶜ) = ∅ := by
                ext x; simp [hy]
              rw [hemp, measure_empty])).trans lintegral_zero))))
    rw [show ∫ ω in A, cb.normConstA η lam k.1 ω * Φ ω ∂cb.ℙ =
        ∫ f, ∫ ω in A, Real.exp (cb.logWeightA η lam k.1 ω f) * ψ (ω, f) ∂cb.ℙ ∂cb.p₀ by
      simp_rw [fun ω ↦ show cb.normConstA η lam k.1 ω * Φ ω =
          ∫ f, Real.exp (cb.logWeightA η lam k.1 ω f) * ψ (ω, f) ∂cb.p₀ by
        dsimp only [Φ]; rw [cb.integral_posteriorA_eq_div]
        exact mul_div_cancel₀ _ (cb.normConstA_pos η lam k.1 ω).ne']
      exact integral_integral_swap hprodR]
    change ∫ ω in A, (∫ f, Real.exp (cb.logWeightA η lam (k.1 + 1) ω f) ∂cb.p₀) ∂cb.ℙ ≤
      ∫ f, ∫ ω in A, Real.exp (cb.logWeightA η lam k.1 ω f) * ψ (ω, f) ∂cb.ℙ ∂cb.p₀
    rw [integral_integral_swap hprodL]
    refine integral_mono_ae hprodL.integral_prod_right hprodR.integral_prod_right ?_
    filter_upwards [hae_ℱ] with f hf
    exact cb.integral_exp_roundExponentA_le_of_mem_ℱ hsg η lam hη hη2 k hA hf
  filter_upwards [hstep1, condExp_mul_of_aestronglyMeasurable_left
      (cb.measurable_normConstA η lam k.1).stronglyMeasurable.aestronglyMeasurable hZkΦ_int
      (Integrable.of_bound hΦ_meas.aestronglyMeasurable (Real.exp (2 * |lam|))
        (ae_of_all _ hΦ_bdd)),
    cb.condExp_posteriorA_exp_bound η lam hη hη2 k] with ω h1 h2 h3
  exact h1.trans ((le_of_eq h2).trans
    (mul_le_mul_of_nonneg_left h3 (cb.normConstA_pos η lam k.1 ω).le))
/-! ### Telescoping product and Markov quantile bound -/
/-- Conditional expected posterior loss `b_t = 𝔼[𝔼_{f ~ p_t^A}[γ LS_t(f) - FG_t(f)] | ℱ_{t-1}]`
at round `t = k + 1` (`\eqref{eq:overview_A_regret}`). -/
noncomputable def condPosteriorLossA (η lam γ : ℝ) (k : Fin cb.T) (ω : Ω) : ℝ :=
  cb.ℙ[fun ω' ↦ ∫ f, (γ * cb.ls k ω' f - cb.fg k ω' f) ∂(cb.posteriorA η lam k ω') | cb.ℱ_fil k.1] ω
private lemma measurable_sum_condPosteriorLossA (η lam γ : ℝ) (s : Finset (Fin cb.T)) :
    Measurable (fun ω ↦ ∑ k ∈ s, cb.condPosteriorLossA η lam γ k ω) :=
  Finset.measurable_sum _ fun k _ ↦ (stronglyMeasurable_condExp.measurable :
    Measurable[cb.ℱ_fil k.1] (cb.condPosteriorLossA η lam γ k)).mono (cb.hℱ_le_mΩ k.1) le_rfl
private noncomputable def telescopeWeightA (η lam γ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  cb.normConstA η lam n ω * Real.exp (lam * ∑ s ∈ cb.prefixRounds n,
      cb.condPosteriorLossA η lam γ s ω - 4 * (n : ℝ) * lam ^ 2)
private lemma integrable_telescopeWeightA (hsg : cb.IsCondSubgaussianNoise)
    (η lam γ : ℝ) (hη : 0 < η) (n : ℕ) : Integrable (cb.telescopeWeightA η lam γ n) cb.ℙ := by
  let B : ℝ := |lam| * ((cb.prefixRounds n).card : ℝ) * (|γ| * 4 + 2) + 4 * (n : ℝ) * lam ^ 2
  refine (cb.integrable_normConstA hsg η lam hη n).mul_bdd (c := Real.exp B)
    ((((cb.measurable_sum_condPosteriorLossA η lam γ _).const_mul lam).sub
      measurable_const).exp).aestronglyMeasurable ?_
  filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun s (_ : s ∈ cb.prefixRounds n) ↦
    cb.condExp_ae_abs_le s.1 (by simpa only [neg_one_mul, ← sub_eq_add_neg] using
        (cb.posteriorA_lin_props η lam γ (-1) s).2) (fun ω' ↦ by
      simpa only [neg_one_mul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] using
        ((cb.posteriorA_lin_props η lam γ (-1) s).1 ω').2)] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hsum : lam * ∑ s ∈ cb.prefixRounds n, cb.condPosteriorLossA η lam γ s ω ≤
      |lam| * (((cb.prefixRounds n).card : ℝ) * (|γ| * 4 + 2)) := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hω).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))) (abs_nonneg _))
  dsimp only [B]; nlinarith [sq_nonneg lam, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
/-- **Telescoping supermartingale product expectation bound**:
`𝔼[Z_{T+1}^A * exp (λ ∑_{t=1}^T b_t - 4 T λ^2)] ≤ 1` for `0 < η ≤ 0.2` and `γ λ ≤ 0.25 η`. -/
theorem integral_normConstA_mul_exp_sum_condPosteriorLossA_le
    (hsg : cb.IsCondSubgaussianNoise) {η lam γ : ℝ} (hη : 0 < η) (hη2 : η ≤ 0.2)
    (hγlam : γ * lam ≤ 0.25 * η) : ∫ ω, cb.normConstA η lam cb.T ω *
      Real.exp (lam * ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω -
        4 * (cb.T : ℝ) * lam ^ 2) ∂cb.ℙ ≤ 1 := by
  have hind : ∀ n, n ≤ cb.T → ∫ ω, cb.telescopeWeightA η lam γ n ω ∂cb.ℙ ≤ 1 := by
    intro n; induction n with
    | zero => intro _; rw [show cb.telescopeWeightA η lam γ 0 = fun _ ↦ (1 : ℝ) by
        ext; simp [telescopeWeightA, prefixRounds], integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    | succ n ih =>
      intro hnT; let k : Fin cb.T := ⟨n, Nat.lt_of_succ_le hnT⟩
      let E := fun ω ↦ Real.exp (lam * ∑ s ∈ cb.prefixRounds (n + 1),
        cb.condPosteriorLossA η lam γ s ω - 4 * ((n + 1 : ℕ) : ℝ) * lam ^ 2)
      let g₁ := fun ω' ↦
        ∫ f, (-0.25 * η * cb.ls k ω' f + lam * cb.fg k ω' f) ∂(cb.posteriorA η lam k ω')
      let g₂ := fun ω' ↦ ∫ f, (γ * cb.ls k ω' f - cb.fg k ω' f) ∂(cb.posteriorA η lam k ω')
      have hg₂_int : Integrable g₂ cb.ℙ := by
        simpa only [neg_one_mul, ← sub_eq_add_neg] using (cb.posteriorA_lin_props η lam γ (-1) k).2
      have hnonpos : cb.ℙ[fun ω' ↦ g₁ ω' + lam * g₂ ω' | cb.ℱ_fil n] ≤ᵐ[cb.ℙ] 0 := by
        refine condExp_nonpos (ae_of_all _ fun ω' ↦ ?_)
        have hi2 := ((cb.posteriorA_lin_props η lam γ (-1) k).1 ω').1.const_mul lam
        dsimp only [g₁, g₂]; simp only [neg_one_mul, ← sub_eq_add_neg] at hi2
        rw [← integral_const_mul,
          ← integral_add ((cb.posteriorA_lin_props η lam (-0.25 * η) lam k).1 ω').1 hi2]
        refine integral_nonpos fun f ↦ ?_
        have hlin : (-0.25 * η * cb.ls k ω' f + lam * cb.fg k ω' f) +
            lam * (γ * cb.ls k ω' f - cb.fg k ω' f) = (γ * lam - 0.25 * η) * cb.ls k ω' f := by ring
        rw [hlin]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγlam) (cb.ls_nonneg k ω' f)
      have hcomm : cb.telescopeWeightA η lam γ (n + 1) =ᵐ[cb.ℙ]
          fun ω' ↦ E ω' * cb.normConstA η lam (n + 1) ω' :=
        ae_of_all _ fun _ ↦ by dsimp only [telescopeWeightA, E]; ring
      have hpull := condExp_mul_of_aestronglyMeasurable_left (m := cb.ℱ_fil n)
        (((Finset.measurable_sum _ fun s hs ↦
          (stronglyMeasurable_condExp.measurable :
            Measurable[cb.ℱ_fil s.1] (cb.condPosteriorLossA η lam γ s)).mono
            (cb.hℱ_mono s.1 n (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hs).2)) le_rfl).const_mul
          lam).sub measurable_const).exp.stronglyMeasurable.aestronglyMeasurable
        ((cb.integrable_telescopeWeightA hsg η lam γ hη (n + 1)).congr hcomm)
        (cb.integrable_normConstA hsg η lam hη (n + 1))
      have hce_le : cb.ℙ[cb.telescopeWeightA η lam γ (n + 1) | cb.ℱ_fil n] ≤ᵐ[cb.ℙ]
          cb.telescopeWeightA η lam γ n := by
        filter_upwards [condExp_congr_ae hcomm, hpull,
          cb.normConstA_condExp_succ_le (lam := lam) hsg hη hη2 k,
          condExp_smul (m := cb.ℱ_fil n) (μ := cb.ℙ) lam g₂,
          condExp_add (cb.posteriorA_lin_props η lam (-0.25 * η) lam k).2
            (hg₂_int.const_mul lam) (cb.ℱ_fil n), hnonpos] with ω h0 h1 h2 hs ha hn
        simp only [Pi.smul_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply]
          at hs ha hn ⊢
        rw [h0, show cb.ℙ[fun ω' ↦ E ω' * cb.normConstA η lam (n + 1) ω' | cb.ℱ_fil n] ω =
          E ω * cb.ℙ[cb.normConstA η lam (n + 1) | cb.ℱ_fil n] ω from h1, mul_comm (E ω)]
        refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
        dsimp only [telescopeWeightA, E]; rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (cb.normConstA_pos η lam n ω).le
        rw [cb.prefixRounds_succ_eq_insert (Nat.lt_of_succ_le hnT),
          Finset.sum_insert (by simp [prefixRounds])]
        have hle0 : cb.ℙ[g₁ | cb.ℱ_fil n] ω + lam * cb.ℙ[g₂ | cb.ℱ_fil n] ω ≤ 0 := by
          rw [← hs, ← ha]; exact hn
        dsimp only [k, condPosteriorLossA, g₁, g₂] at h2 hle0 ⊢; rw [mul_add]; push_cast; linarith
      exact (integral_condExp (cb.hℱ_le_mΩ n)).symm.trans_le
        ((integral_mono_ae integrable_condExp (cb.integrable_telescopeWeightA hsg η lam γ hη n)
          hce_le).trans (ih (Nat.le_of_succ_le hnT)))
  simpa only [telescopeWeightA, cb.prefixRounds_T_eq_univ] using hind cb.T le_rfl
/-- **High-probability Markov quantile bound on accumulated conditional posterior losses**:
`∑_{t=1}^T b_t ≤ (-log Z_{T+1}^A + log(1/δ)) / λ + 4 T λ` with probability at least `1 - δ`. -/
theorem sum_condPosteriorLossA_high_prob (hsg : cb.IsCondSubgaussianNoise)
    {η lam γ : ℝ} (hη : 0 < η) (hη2 : η ≤ 0.2) (hlam : 0 < lam)
    (hγlam : γ * lam ≤ 0.25 * η) {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ cb.ℙ.real {ω | ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω ≤
      (-Real.log (cb.normConstA η lam cb.T ω) + Real.log (1 / δ)) / lam +
        4 * (cb.T : ℝ) * lam} := by
  let S : Set Ω := {ω | ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω ≤
    (-Real.log (cb.normConstA η lam cb.T ω) + Real.log (1 / δ)) / lam + 4 * (cb.T : ℝ) * lam}
  have hW_exp : ∫ ω, cb.telescopeWeightA η lam γ cb.T ω ∂cb.ℙ ≤ 1 := by
    simpa only [telescopeWeightA, cb.prefixRounds_T_eq_univ] using
      cb.integral_normConstA_mul_exp_sum_condPosteriorLossA_le hsg hη hη2 hγlam
  have hmeas_good : MeasurableSet S := measurableSet_le
    (cb.measurable_sum_condPosteriorLossA η lam γ Finset.univ)
    (((((cb.measurable_normConstA η lam cb.T).mono (cb.hℱ_le_mΩ cb.T) le_rfl).log.neg.add
      measurable_const).div_const lam).add measurable_const)
  have hcompl_sub : Sᶜ ⊆ {ω | 1 / δ ≤ cb.telescopeWeightA η lam γ cb.T ω} := by
    intro ω hω; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have h1 : (-Real.log (cb.normConstA η lam cb.T ω) + Real.log (1 / δ)) / lam <
        ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω - 4 * (cb.T : ℝ) * lam := by linarith
    rw [div_lt_iff₀ hlam] at h1
    have h3 := Real.exp_lt_exp.mpr (by nlinarith [sq lam] :
      Real.log (1 / δ) < Real.log (cb.normConstA η lam cb.T ω) +
        (lam * ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω - 4 * (cb.T : ℝ) * lam ^ 2))
    rw [Real.exp_log (one_div_pos.mpr hδ0), Real.exp_add,
      Real.exp_log (cb.normConstA_pos η lam cb.T ω)] at h3
    simpa only [telescopeWeightA, cb.prefixRounds_T_eq_univ] using h3.le
  have hmul := mul_le_mul_of_nonneg_left ((mul_meas_ge_le_integral_of_nonneg (μ := cb.ℙ)
    (ae_of_all _ fun ω ↦ mul_nonneg (cb.normConstA_pos η lam cb.T ω).le (Real.exp_pos _).le)
    (cb.integrable_telescopeWeightA hsg η lam γ hη cb.T) (1 / δ)).trans hW_exp) hδ0.le
  rw [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul, mul_one] at hmul
  have hcompl := measureReal_compl hmeas_good (μ := cb.ℙ)
  have hle := (measureReal_mono hcompl_sub (μ := cb.ℙ)).trans hmul
  simp only [probReal_univ] at hcompl; linarith
/-! ### Lemma 2: Donsker–Varadhan lower bound on `log Z_{T+1}^A` -/
/-- **High-probability upper bound on `-log Z_{T+1}^A`**:
`-log Z_{T+1}^A ≤ η h sqrt(2 T log(1/δ)) + η T h^2 + λ T h + log(1 / p_0(ℱ_h))`. -/
theorem neg_log_normConstA_high_prob (hsg : cb.IsCondSubgaussianNoise)
    {η lam h : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hh : 0 < h)
    (hh_mass : 0 < cb.priorBallMass h) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | -Real.log (cb.normConstA η lam cb.T ω) ≤
      η * h * Real.sqrt (2 * (cb.T : ℝ) * Real.log (1 / δ)) +
        η * (cb.T : ℝ) * h ^ 2 + lam * (cb.T : ℝ) * h + Real.log (1 / cb.priorBallMass h)} := by
  have _ := cb.condPrior_isProbabilityMeasure hh_mass; have hs_meas := cb.hpriorBall_meas h hh
  have hs_ne0 : cb.p₀ (priorBall cb.eval cb.ℱ cb.fStar h) ≠ 0 := fun h0 ↦ hh_mass.ne'
    (show (cb.p₀ (priorBall cb.eval cb.ℱ cb.fStar h)).toReal = 0 by rw [h0, ENNReal.toReal_zero])
  let Q := cb.condPrior h
  let mDiff := fun k ω ↦
    cb.eval cb.fStar (cb.x k ω) (cb.a k ω) - cb.priorBallMean h (cb.x k ω) (cb.a k ω)
  let c : ℕ → Ω → ℝ := fun k ω ↦ if hk : k < cb.T then mDiff ⟨k, hk⟩ ω else 0
  have hsg_hp := (cb.subgaussian_ext_sum_bounds hsg (c := c) (fun k ↦ by
      dsimp only [c, mDiff]; simp only [Fin.is_lt, ↓reduceDIte]
      exact (cb.heval_fStar_a_meas k).sub (measurable_integral_prod_right Q (cb.heval_a_meas k)))
    (fun k hk ↦ by ext ω; simp [c, hk]) hh (fun k ↦ ae_of_all _ fun ω ↦ by
      dsimp only [c, mDiff]; split_ifs with hk
      · rw [abs_sub_comm]; exact cb.abs_priorBallMean_sub_le hh hh_mass _ _
      · simp [hh.le])).2 hδ0 hδ1
  have hdet : ∀ ω, -Real.log (cb.normConstA η lam cb.T ω) ≤ 2 * η * (∑ k ∈ Finset.range cb.T,
        c k ω * (if hk : k < cb.T then cb.eps ⟨k, hk⟩ ω else 0)) +
        η * (cb.T : ℝ) * h ^ 2 + lam * (cb.T : ℝ) * h + Real.log (1 / cb.priorBallMass h) := by
    intro ω; let U : F → ℝ := cb.ℱ.indicator (fun f ↦ -cb.logWeightA η lam cb.T ω f)
    have hae_ball := cb.condPrior_supp hh
    have hlogW_eq : ∀ f, cb.logWeightA η lam cb.T ω f =
        ∑ s : Fin cb.T, cb.roundExponentA η lam s ω f := fun f ↦ by
      change ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < cb.T), _ = _; simp
    have hdv := donsker_varadhan_le (P := Q) (P₀ := cb.p₀)
      ((cb.measurable_logWeightA η lam cb.T ω).neg.indicator cb.hℱ_meas) (fun f ↦ by
        by_cases hf : f ∈ cb.ℱ
        · simp only [Set.indicator_of_mem hf, Pi.neg_apply, abs_neg]; rw [hlogW_eq f]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ cb.roundExponentA_abs_le η lam s ω hf)
        · simp only [Set.indicator_of_notMem hf, abs_zero]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity) (klDiv_cond_ne_top_self hs_meas hs_ne0)
    have hkl_eq : Real.log (1 / cb.priorBallMass h) = (InformationTheory.klDiv Q cb.p₀).toReal := by
      have h1 : Q = cb.p₀[|priorBall cb.eval cb.ℱ cb.fStar h] := rfl
      have h2 : cb.priorBallMass h = cb.p₀.real (priorBall cb.eval cb.ℱ cb.fStar h) := rfl
      rw [h1, h2, toReal_klDiv_cond_eq_neg_log hs_meas hs_ne0, one_div, Real.log_inv]
    have hdv' : -Real.log (cb.normConstA η lam cb.T ω) ≤
        ∫ f, (-cb.logWeightA η lam cb.T ω f) ∂Q + Real.log (1 / cb.priorBallMass h) := by
      rw [show cb.normConstA η lam cb.T ω = ∫ f, Real.exp (-U f) ∂cb.p₀ from (integral_congr_ae
          (by filter_upwards [ae_iff.mpr cb.hp₀_supp] with f hf; simp [U, hf])).symm,
        show ∫ f, (-cb.logWeightA η lam cb.T ω f) ∂Q = ∫ f, U f ∂Q from (integral_congr_ae
          (by filter_upwards [hae_ball] with f hf; simp [U, hf.1])).symm, hkl_eq]; exact hdv
    have hterm_int : ∀ k : Fin cb.T, Integrable (fun f ↦ -cb.roundExponentA η lam k ω f) Q :=
      fun k ↦ Integrable.of_bound (cb.measurable_roundExponentA η lam k ω).neg.aestronglyMeasurable
        (2 * η * |cb.eps k ω| * 2 + η * 4 + lam * 2) (by
          filter_upwards [hae_ball] with f hf; rw [Real.norm_eq_abs, abs_neg]
          simpa only [abs_of_pos hη, abs_of_pos hlam] using cb.roundExponentA_abs_le η lam k ω hf.1)
    have hsum_int : ∫ f, (-cb.logWeightA η lam cb.T ω f) ∂Q =
        ∑ k : Fin cb.T, ∫ f, (-cb.roundExponentA η lam k ω f) ∂Q := by
      rw [← (integral_finset_sum_mem Finset.univ fun k _ ↦ hterm_int k).2]
      congr 1; ext f; rw [hlogW_eq f, Finset.sum_neg_distrib]
    have hround : ∀ k : Fin cb.T, ∫ f, (-cb.roundExponentA η lam k ω f) ∂Q ≤
        2 * η * (c k.1 ω * (if hk : k.1 < cb.T then cb.eps ⟨k.1, hk⟩ ω else 0)) +
          (η * h ^ 2 + lam * h) := fun k ↦ by
      have hev_int : Integrable (fun f ↦ cb.eval f (cb.x k ω) (cb.a k ω)) Q :=
        Integrable.of_bound (cb.heval_meas (cb.x k ω) (cb.a k ω)).aestronglyMeasurable 1 (by
          filter_upwards [hae_ball] with f hf; rw [Real.norm_eq_abs, abs_le]
          exact cb.hℱ_bdd f hf.1 _ _)
      let R1 := fun f ↦ 2 * η * cb.eps k ω *
        (cb.eval cb.fStar (cb.x k ω) (cb.a k ω) - cb.eval f (cb.x k ω) (cb.a k ω))
      have hR1_int : Integrable R1 Q := ((integrable_const _).sub hev_int).const_mul _
      refine (integral_mono_ae (hterm_int k) (hR1_int.add (integrable_const _)) (by
        filter_upwards [hae_ball] with f hf
        have hls_le := cb.ls_le_sq_of_mem_priorBall hf k ω
        have hfg_le := cb.neg_fg_le_of_mem_priorBall hf k ω
        change -(2 * η * cb.eps k ω * (cb.eval f (cb.x k ω) (cb.a k ω) -
          cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) - η * cb.ls k ω f + lam * cb.fg k ω f) ≤
          R1 f + (η * h ^ 2 + lam * h)
        dsimp only [R1]; nlinarith)).trans_eq ?_
      rw [show (R1 + fun _ ↦ η * h ^ 2 + lam * h) = fun f ↦ R1 f + (η * h ^ 2 + lam * h) from rfl,
        integral_add hR1_int (integrable_const _)]
      simp only [R1, integral_const_mul, integral_sub (integrable_const _) hev_int,
        integral_const, probReal_univ, smul_eq_mul, one_mul, c, Fin.is_lt, ↓reduceDIte]
      change 2 * η * cb.eps k ω * mDiff k ω + (η * h ^ 2 + lam * h) = _; ring
    have hbound_sum : ∑ k : Fin cb.T, ∫ f, (-cb.roundExponentA η lam k ω f) ∂Q ≤
        2 * η * (∑ k ∈ Finset.range cb.T, c k ω * (if hk : k < cb.T then cb.eps ⟨k, hk⟩ ω else 0)) +
          η * (cb.T : ℝ) * h ^ 2 + lam * (cb.T : ℝ) * h :=
      (Finset.sum_le_sum fun k _ ↦ hround k).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]; ring)
    linarith [hdv', hsum_int, hbound_sum]
  refine hsg_hp.trans (measureReal_mono fun ω hω ↦ ?_); simp only [Set.mem_ofPred_eq] at hω ⊢
  have hmul := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 2 * η)
  have hsqrt_eq : 2 * η * (h * Real.sqrt ((cb.T : ℝ) / 2 * Real.log (1 / δ))) =
      η * h * Real.sqrt (2 * (cb.T : ℝ) * Real.log (1 / δ)) := by
    calc 2 * η * (h * Real.sqrt ((cb.T : ℝ) / 2 * Real.log (1 / δ))) =
          η * h * (Real.sqrt 4 * Real.sqrt ((cb.T : ℝ) / 2 * Real.log (1 / δ))) := by
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]; ring
      _ = η * h * Real.sqrt (4 * ((cb.T : ℝ) / 2 * Real.log (1 / δ))) := by
          rw [← Real.sqrt_mul (by norm_num)]
      _ = η * h * Real.sqrt (2 * (cb.T : ℝ) * Real.log (1 / δ)) := by
          congr 2; ring
  linarith [hdet ω]
/-! ### Equation `\eqref{eq:overview_A_regret}`: Type-A decoupling and Azuma–Hoeffding bound -/
private lemma azuma_regret_martingale_high_prob {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | cb.regret ω -
      ∑ k : Fin cb.T, cb.ℙ[fun ω' ↦ cb.eval cb.fStar (cb.x k ω') (cb.aStar k ω') -
        cb.eval cb.fStar (cb.x k ω') (cb.a k ω') | cb.ℱ_fil k.1] ω ≤
      Real.sqrt (32 * (cb.T : ℝ) * Real.log (1 / δ))} := by
  let Δ := fun k ω ↦
    cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)
  have hΔ_meas : ∀ k : Fin cb.T, Measurable[cb.ℱ_fil (k.1 + 1)] (Δ k) := fun k ↦
    ((cb.heval_fStar_aStar_meas k).mono ((cb.hℋ_le_𝒢 k).trans (cb.h𝒢_le_ℱ k)) le_rfl).sub
      ((cb.heval_fStar_a_meas k).mono (cb.h𝒢_le_ℱ k) le_rfl)
  have hΔ_bdd : ∀ (k : Fin cb.T) ω, |Δ k ω| ≤ 2 := fun k ω ↦ by
    have h1 := cb.hℱ_bdd cb.fStar cb.hfStar (cb.x k ω) (cb.aStar k ω)
    have h2 := cb.hℱ_bdd cb.fStar cb.hfStar (cb.x k ω) (cb.a k ω)
    dsimp only [Δ]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hΔ_int : ∀ k : Fin cb.T, Integrable (Δ k) cb.ℙ := fun k ↦
    Integrable.of_bound ((hΔ_meas k).mono (cb.hℱ_le_mΩ (k.1 + 1)) le_rfl).aestronglyMeasurable 2
      (ae_of_all _ (hΔ_bdd k))
  let D := fun k ω ↦ if hk : k < cb.T then Δ ⟨k, hk⟩ ω - cb.ℙ[Δ ⟨k, hk⟩ | cb.ℱ_fil k] ω else 0
  have hD_meas : ∀ k : ℕ, Measurable[cb.filtration (k + 1)] (D k) := fun k ↦ by
    change Measurable[cb.ℱ_fil (k + 1)] (D k); dsimp only [D]; split_ifs with hk
    · exact (hΔ_meas ⟨k, hk⟩).sub
        (stronglyMeasurable_condExp.measurable.mono (cb.hℱ_mono k (k + 1) (Nat.le_succ k)) le_rfl)
    · exact measurable_const
  have hD_mean : ∀ k : ℕ, cb.ℙ[D k | cb.filtration k] =ᵐ[cb.ℙ] 0 := fun k ↦ by
    change cb.ℙ[D k | cb.ℱ_fil k] =ᵐ[cb.ℙ] 0; dsimp only [D]; split_ifs with hk
    · filter_upwards [condExp_sub (hΔ_int ⟨k, hk⟩)
        (integrable_condExp (m := cb.ℱ_fil k) (f := Δ ⟨k, hk⟩)) (cb.ℱ_fil k),
        condExp_condExp_of_le le_rfl (cb.hℱ_le_mΩ k) (f := Δ ⟨k, hk⟩) (μ := cb.ℙ)]
        with ω h1 h2
      simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      change cb.ℙ[fun ω' ↦ Δ ⟨k, hk⟩ ω' - cb.ℙ[Δ ⟨k, hk⟩ | cb.ℱ_fil k] ω' | cb.ℱ_fil k] ω =
        _ at h1
      linarith
    · rw [condExp_const (cb.hℱ_le_mΩ k)]; rfl
  have hD_mem : ∀ k : ℕ, ∀ᵐ ω ∂cb.ℙ, D k ω ∈ Set.Icc (-4 : ℝ) 4 := fun k ↦ by
    dsimp only [D]; split_ifs with hk
    · filter_upwards [cb.condExp_ae_abs_le k (hΔ_int ⟨k, hk⟩) (hΔ_bdd ⟨k, hk⟩)] with ω hce
      have hb := abs_le.mp (hΔ_bdd ⟨k, hk⟩ ω); have hc := abs_le.mp hce
      exact ⟨by linarith, by linarith⟩
    · exact ae_of_all _ fun _ ↦ ⟨by norm_num, by norm_num⟩
  let ε : ℕ → Ω → ℝ := fun k ω ↦ D k ω / 8
  have hexp_eq : ∀ k t, (fun ω ↦ Real.exp (t * ε k ω)) = fun ω ↦ Real.exp ((t / 8) * D k ω) :=
    fun k t ↦ funext fun ω ↦ by dsimp only [ε]; congr 1; ring
  have hazuma := subgaussian_sum_high_prob (fun _ ↦ le_rfl)
    (fun k ↦ cb.filtration.mono (Nat.le_succ k)) (fun k ↦ (hD_meas k).div_const 8)
    (fun k t ↦ (hexp_eq k t) ▸ integrable_exp_mul_of_mem_Icc
      ((hD_meas k).mono (cb.hℱ_le_mΩ (k + 1)) le_rfl).aemeasurable (hD_mem k))
    (fun k t ↦ by
      rw [hexp_eq k t]
      filter_upwards [TauCeti.Probability.condExp_exp_mul_le (mΩ := ‹MeasurableSpace Ω›) (μ := cb.ℙ)
        (cb.filtration.le k) ((hD_meas k).mono (cb.hℱ_le_mΩ (k + 1)) le_rfl).aemeasurable
        (hD_mem k) (hD_mean k) (t / 8)] with ω hω
      refine hω.trans_eq ?_; congr 1
      rw [show (‖(4 : ℝ) - (-4 : ℝ)‖₊ : ℝ) = 8 by rw [coe_nnNorm, Real.norm_eq_abs]; norm_num]
      ring)
    (c := fun _ _ ↦ (8 : ℝ)) (fun _ ↦ measurable_const)
    (by norm_num : (0 : ℝ) < 8) (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num) cb.hT hδ0 hδ1
  refine hazuma.trans (measureReal_mono fun ω hω ↦ ?_); simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum_eq : ∑ k ∈ Finset.range cb.T, 8 * ε k ω =
      cb.regret ω - ∑ k : Fin cb.T, cb.ℙ[Δ k | cb.ℱ_fil k.1] ω := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [show ∀ k : Fin cb.T, 8 * ε k ω = D k.1 ω from fun k ↦ by dsimp only [ε]; ring]
    simp only [D, Fin.is_lt, ↓reduceDIte, Finset.sum_sub_distrib]; rfl
  have hsqrt_eq : 8 * Real.sqrt ((cb.T : ℝ) / 2 * Real.log (1 / δ)) =
      Real.sqrt (32 * (cb.T : ℝ) * Real.log (1 / δ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8), ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  linarith
private lemma measurable_posteriorA_sq_err (heval_ℋ_meas : EvalℋMeasurable cb)
    (η lam : ℝ) (k : Fin cb.T) :
    @Measurable (Ω × 𝒜) ℝ (@Prod.instMeasurableSpace Ω 𝒜 (cb.ℋ_fil k) _) _
      (fun p ↦ ∫ f : F, (cb.eval f (cb.x k p.1) p.2 - cb.eval cb.fStar (cb.x k p.1) p.2) ^ 2
        ∂(cb.posteriorA η lam k p.1)) := by
  let mBase := @Prod.instMeasurableSpace Ω 𝒜 (cb.ℋ_fil k) ‹MeasurableSpace 𝒜›
  let mDom := @Prod.instMeasurableSpace (Ω × 𝒜) F mBase ‹MeasurableSpace F›
  let pOuter : @Measurable ((Ω × 𝒜) × F) (Ω × 𝒜) mDom mBase Prod.fst := measurable_fst
  simp_rw [cb.integral_posteriorA_eq_div]
  have hfst1 := (@measurable_fst Ω 𝒜 (cb.ℋ_fil k) _).comp pOuter
  have hsnd1 := (@measurable_snd Ω 𝒜 (cb.ℋ_fil k) _).comp pOuter
  have hpair_ωf := hfst1.prodMk (measurable_snd : @Measurable ((Ω × 𝒜) × F) F mDom _ Prod.snd)
  have hf_const : @Measurable ((Ω × 𝒜) × F) F mDom _ (fun _ ↦ cb.fStar) := measurable_const
  exact (((((cb.measurable_logWeightA_prod η lam k.1).mono
      (prod_measurableSpace_mono (cb.hℱ_le_ℋ k) le_rfl) le_rfl).comp (mα := mDom) hpair_ωf).exp.mul
      ((((heval_ℋ_meas k).comp (mα := mDom) (hpair_ωf.prodMk hsnd1)).sub
        ((heval_ℋ_meas k).comp (mα := mDom) ((hfst1.prodMk hf_const).prodMk hsnd1))).pow_const
          2)).stronglyMeasurable.integral_prod_right' (ν := cb.p₀)).measurable.div
    (((cb.measurable_normConstA η lam k.1).mono (cb.hℱ_le_ℋ k) le_rfl).comp
      (mα := mBase) (measurable_fst : @Measurable (Ω × 𝒜) Ω mBase (cb.ℋ_fil k) Prod.fst))
private lemma condExp_ℋ_round_regret_le (heval_ℋ_meas : EvalℋMeasurable cb)
    {dc η lam γ : ℝ} (hdc : IsDecouplingCoeffA cb.eval cb.ℱ cb.fStar dc)
    (hpost : cb.IsTypeAPosterior η lam) (hγ : 0 < γ) (k : Fin cb.T) :
    cb.ℙ[fun ω' ↦ cb.eval cb.fStar (cb.x k ω') (cb.aStar k ω') -
      cb.eval cb.fStar (cb.x k ω') (cb.a k ω') | cb.ℋ_fil k] ≤ᵐ[cb.ℙ]
      fun ω ↦ dc / (4 * γ) + γ * cb.ℙ[fun ω' ↦ ∫ f, cb.ls k ω' f ∂(cb.posteriorA η lam k ω') |
        cb.ℋ_fil k] ω - ∫ f, cb.fg k ω f ∂(cb.posteriorA η lam k ω) := by
  obtain ⟨jointLaw, hjoint_prob, hjoint_fst, hjoint_supp, hjoint_ce⟩ := hpost k
  let H := fun ω a ↦ ∫ f : F, (cb.eval f (cb.x k ω) a - cb.eval cb.fStar (cb.x k ω) a) ^ 2
    ∂((jointLaw ω).fst)
  have hH_meas : @Measurable (Ω × 𝒜) ℝ (@Prod.instMeasurableSpace Ω 𝒜 (cb.ℋ_fil k) _) _
      (fun p ↦ H p.1 p.2) := by
    have heq : (fun p : Ω × 𝒜 ↦ H p.1 p.2) = fun p : Ω × 𝒜 ↦
        ∫ f : F, (cb.eval f (cb.x k p.1) p.2 - cb.eval cb.fStar (cb.x k p.1) p.2) ^ 2
          ∂(cb.posteriorA η lam k p.1) := funext fun p ↦ by dsimp only [H]; rw [hjoint_fst p.1]
    rw [heq]; exact cb.measurable_posteriorA_sq_err heval_ℋ_meas η lam k
  let G₁ := fun ω f a ↦ cb.eval f (cb.x k ω) a - cb.eval cb.fStar (cb.x k ω) a - cb.fg k ω f
  let mℋF := @Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) ‹MeasurableSpace F›
  let mDom := @Prod.instMeasurableSpace (Ω × F) 𝒜 mℋF ‹MeasurableSpace 𝒜›
  have hfst_outer : @Measurable ((Ω × F) × 𝒜) (Ω × F) mDom mℋF Prod.fst := measurable_fst
  have hfst_q := (@measurable_fst Ω F (cb.ℋ_fil k) ‹MeasurableSpace F›).comp hfst_outer
  have hsnd_q : @Measurable ((Ω × F) × 𝒜) 𝒜 mDom ‹MeasurableSpace 𝒜› Prod.snd := measurable_snd
  have hf_const : @Measurable ((Ω × F) × 𝒜) F mDom _ (fun _ ↦ cb.fStar) := measurable_const
  have hce₁ := hjoint_ce G₁ 4 (((heval_ℋ_meas k).sub ((heval_ℋ_meas k).comp (mα := mDom)
      ((hfst_q.prodMk hf_const).prodMk hsnd_q))).sub (((cb.hmaxVal_meas k).sub
        ((cb.heval_fStar_aStar_meas k).comp (@measurable_fst Ω F (cb.ℋ_fil k) _))).comp
          (mα := mDom) hfst_outer)) fun ω f hf a _ ↦ by
    have h1 := cb.abs_eval_sub_le_two hf (cb.x k ω) a
    have h2 := abs_le.mpr (cb.fg_mem_Icc k ω hf); dsimp only [G₁]
    linarith [abs_sub (cb.eval f (cb.x k ω) a - cb.eval cb.fStar (cb.x k ω) a) (cb.fg k ω f)]
  have hce₂ := hjoint_ce (fun ω _ a ↦ H ω a) 4 (hH_meas.comp (mα := mDom) (hfst_q.prodMk hsnd_q))
    fun ω _ _ a _ ↦ by
      dsimp only [H]; rw [hjoint_fst ω, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (le_abs_self _).trans (cb.posteriorA_integrable_and_abs_le_of_bound η lam k ω
        (((cb.heval_meas (cb.x k ω) a).sub measurable_const).pow_const 2) (B := 4) fun _f hf ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; have hd := cb.abs_eval_sub_le_two hf (cb.x k ω) a
          have hsq : |cb.eval _f (cb.x k ω) a - cb.eval cb.fStar (cb.x k ω) a| ^ 2 ≤ (2 : ℝ) ^ 2 :=
            by gcongr
          rw [sq_abs] at hsq; simpa only [Pi.sub_apply] using hsq.trans (by norm_num)).2
  rw [show (fun ω' ↦ cb.eval cb.fStar (cb.x k ω') (cb.aStar k ω') -
      cb.eval cb.fStar (cb.x k ω') (cb.a k ω')) = fun ω ↦ G₁ ω (cb.fHat k ω) (cb.a k ω) by
    ext ω; dsimp only [G₁]; exact cb.regret_round_eq k ω,
    ← show (fun ω' ↦ H ω' (cb.a k ω')) = (fun ω' ↦ ∫ f, cb.ls k ω' f ∂(cb.posteriorA η lam k ω'))
      by funext ω'; dsimp only [H]; rw [hjoint_fst ω']; rfl]
  filter_upwards [hce₁, hce₂] with ω h1 h2
  have _ := hjoint_prob ω
  have hdc_ω := hdc.2 γ hγ (cb.x k ω) (jointLaw ω) (hjoint_prob ω)
    (measure_mono_null (Set.compl_subset_compl.mpr (Set.prod_mono_right (Set.subset_univ _)))
      (hjoint_supp ω))
  have hae_joint : ∀ᵐ p ∂(jointLaw ω), p.1 ∈ cb.ℱ := ae_iff.mpr (measure_mono_null (fun p hp ↦ by
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp ⊢
    exact Or.inl hp) (hjoint_supp ω))
  have hi_diff : Integrable
      (fun p : F × 𝒜 ↦ cb.eval p.1 (cb.x k ω) p.2 - cb.eval cb.fStar (cb.x k ω) p.2) (jointLaw ω) :=
    Integrable.of_bound (((heval_ℋ_meas k).comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).sub ((heval_ℋ_meas k).comp ((measurable_const.prodMk measurable_const).prodMk
        measurable_snd))).aestronglyMeasurable 2 (by
      filter_upwards [hae_joint] with p hp; rw [Real.norm_eq_abs]
      exact cb.abs_eval_sub_le_two hp (cb.x k ω) p.2)
  have hi_fg : Integrable (fun p : F × 𝒜 ↦ cb.fg k ω p.1) (jointLaw ω) :=
    Integrable.of_bound ((cb.measurable_fg_right k ω).comp measurable_fst).aestronglyMeasurable 2
      (by filter_upwards [hae_joint] with p hp; rw [Real.norm_eq_abs]
          exact abs_le.mpr (cb.fg_mem_Icc k ω hp))
  rw [show ∫ a : 𝒜, H ω a ∂(jointLaw ω).snd = ∫ p : F × 𝒜, H ω p.2 ∂(jointLaw ω) from
    integral_map measurable_snd.aemeasurable
      (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable] at hdc_ω
  rw [h1, h2, integral_sub hi_diff hi_fg, ← hjoint_fst ω, Measure.fst,
    integral_map measurable_fst.aemeasurable (cb.measurable_fg_right k ω).aestronglyMeasurable]
  dsimp only [H] at hdc_ω ⊢; linarith
private lemma condExp_round_regret_le (heval_ℋ_meas : EvalℋMeasurable cb)
    {dc η lam γ : ℝ} (hdc : IsDecouplingCoeffA cb.eval cb.ℱ cb.fStar dc)
    (hpost : cb.IsTypeAPosterior η lam) (hγ : 0 < γ) (k : Fin cb.T) :
    cb.ℙ[fun ω' ↦ cb.eval cb.fStar (cb.x k ω') (cb.aStar k ω') -
      cb.eval cb.fStar (cb.x k ω') (cb.a k ω') | cb.ℱ_fil k.1] ≤ᵐ[cb.ℙ]
      fun ω ↦ dc / (4 * γ) + cb.condPosteriorLossA η lam γ k ω := by
  let Δ := fun ω' ↦
    cb.eval cb.fStar (cb.x k ω') (cb.aStar k ω') - cb.eval cb.fStar (cb.x k ω') (cb.a k ω')
  let M_ls := fun ω' ↦ ∫ f, cb.ls k ω' f ∂(cb.posteriorA η lam k ω')
  let M_fg := fun ω' ↦ ∫ f, cb.fg k ω' f ∂(cb.posteriorA η lam k ω')
  let ce_ls := cb.ℙ[M_ls | cb.ℋ_fil k]
  have hMfg_int : Integrable M_fg cb.ℙ := by
    simpa only [zero_mul, zero_add, one_mul] using (cb.posteriorA_lin_props η lam 0 1 k).2
  have hce_ls_int : Integrable (fun ω ↦ γ * ce_ls ω) cb.ℙ :=
    (integrable_condExp (m := cb.ℋ_fil k) (f := M_ls)).const_mul γ
  have hℋ_le' : cb.ℙ[Δ | cb.ℋ_fil k] ≤ᵐ[cb.ℙ]
      (fun _ ↦ dc / (4 * γ)) + ((fun ω ↦ γ * ce_ls ω) - M_fg) := by
    filter_upwards [cb.condExp_ℋ_round_regret_le heval_ℋ_meas hdc hpost hγ k] with ω hω
    simpa only [Pi.add_apply, Pi.sub_apply, add_sub_assoc] using hω
  have hlin := cb.condExp_lin_posteriorA η lam γ (-1) k
  simp_rw [neg_one_mul, ← sub_eq_add_neg] at hlin
  filter_upwards [condExp_condExp_of_le (cb.hℱ_le_ℋ k) (cb.hℋ_le_mΩ k) (f := Δ) (μ := cb.ℙ),
    condExp_condExp_of_le (cb.hℱ_le_ℋ k) (cb.hℋ_le_mΩ k) (f := M_ls) (μ := cb.ℙ),
    condExp_mono (m := cb.ℱ_fil k.1) (integrable_condExp (m := cb.ℋ_fil k) (f := Δ))
      ((integrable_const _).add (hce_ls_int.sub hMfg_int)) hℋ_le',
    condExp_add (integrable_const (dc / (4 * γ))) (hce_ls_int.sub hMfg_int) (cb.ℱ_fil k.1),
    condExp_sub hce_ls_int hMfg_int (cb.ℱ_fil k.1),
    condExp_smul (m := cb.ℱ_fil k.1) (μ := cb.ℙ) γ ce_ls, hlin] with ω h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_def, Pi.smul_apply, smul_eq_mul] at h3 h4 h5 h6 h7
  rw [h1, h4, condExp_const (cb.hℱ_le_mΩ k.1), h5,
    show cb.ℙ[fun x ↦ γ * ce_ls x | cb.ℱ_fil k.1] ω = γ * cb.ℙ[ce_ls | cb.ℱ_fil k.1] ω from h6, h2]
    at h3
  simp only [Δ, M_ls, M_fg, condPosteriorLossA] at h3 h7 ⊢; linarith
/-- **Type-A decoupling and Azuma–Hoeffding inequality** (`\eqref{eq:overview_A_regret}`):
`Regret(T) ≤ T * dc / (4 γ) + ∑_{t=1}^T b_t + sqrt(32 T log(1/δ))` with probability `≥ 1 - δ`. -/
theorem regret_typeA_decoupling_high_prob (heval_ℋ_meas : EvalℋMeasurable cb)
    {dc η lam γ : ℝ} (hdc : IsDecouplingCoeffA cb.eval cb.ℱ cb.fStar dc)
    (hpost : cb.IsTypeAPosterior η lam) (hγ : 0 < γ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤ (cb.T : ℝ) * dc / (4 * γ) +
      ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω +
        Real.sqrt (32 * (cb.T : ℝ) * Real.log (1 / δ))} := by
  let Δ := fun k ω ↦
    cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)
  let E₂ : Set Ω := {ω | ∑ k : Fin cb.T, cb.ℙ[Δ k | cb.ℱ_fil k.1] ω ≤
    (cb.T : ℝ) * dc / (4 * γ) + ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω}
  have hI2_ae : ∀ᵐ ω ∂cb.ℙ, ω ∈ E₂ := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      cb.condExp_round_regret_le heval_ℋ_meas hdc hpost hγ k] with ω hω
    exact (Finset.sum_le_sum hω).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  let E₁ : Set Ω := {ω | cb.regret ω - ∑ k : Fin cb.T, cb.ℙ[Δ k | cb.ℱ_fil k.1] ω ≤
      Real.sqrt (32 * (cb.T : ℝ) * Real.log (1 / δ))}
  have hnull : cb.ℙ.real (E₁ \ E₂) = 0 := by
    simp [Measure.real, measure_mono_null (Set.sdiff_subset_compl E₁ E₂) (ae_iff.mp hI2_ae)]
  have hinter : cb.ℙ.real E₁ ≤ cb.ℙ.real (E₁ ∩ E₂) := by
    conv_lhs => rw [← Set.inter_union_sdiff E₁ E₂]
    exact (measureReal_union_le _ _ (μ := cb.ℙ)).trans_eq (by simp [hnull])
  exact (cb.azuma_regret_martingale_high_prob hδ0 hδ1).trans (hinter.trans (measureReal_mono
    fun ω ⟨hω1, hω2⟩ ↦ by simp only [E₁, E₂, Set.mem_ofPred_eq] at hω1 hω2 ⊢; linarith))
/-! ### Theorem 1: high-probability regret bound for Type-A FGTS -/
private lemma typeA_regret_bound_algebra {T dcBar DBar η lam δ : ℝ}
    (hT : 0 < T) (hdcBar : 0 < dcBar) (hDBar : 0 < DBar)
    (hη : η = 0.2) (hlam : lam = Real.sqrt (DBar / (5 * T * dcBar))) :
    T * dcBar / (4 * (0.05 / lam)) + ((η * (1 / T) * Real.sqrt (2 * T * Real.log (1 / δ)) +
        η * T * (1 / T) ^ 2 + lam * T * (1 / T) + DBar + Real.log (1 / δ)) / lam + 4 * T * lam) +
      Real.sqrt (32 * T * Real.log (1 / δ)) = 2 * Real.sqrt (5 * T * dcBar * DBar) +
        4 * Real.sqrt (T * DBar / (5 * dcBar)) +
        (4 * Real.sqrt T + Real.sqrt (dcBar / (5 * DBar))) * Real.sqrt (2 * Real.log (1 / δ)) +
        Real.sqrt (5 * T * dcBar / DBar) * Real.log (1 / δ) +
        Real.sqrt (dcBar / (5 * T * DBar)) + 1 := by
  have hlam_pos : 0 < lam := by rw [hlam]; exact Real.sqrt_pos.mpr (by positivity)
  have h5Tdc : 5 * T * dcBar * lam = Real.sqrt (5 * T * dcBar * DBar) := by
    calc 5 * T * dcBar * lam =
          Real.sqrt ((5 * T * dcBar) ^ 2) * Real.sqrt (DBar / (5 * T * dcBar)) := by
          rw [Real.sqrt_sq (by positivity), hlam]
      _ = Real.sqrt ((5 * T * dcBar) ^ 2 * (DBar / (5 * T * dcBar))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (5 * T * dcBar * DBar) := by
          congr 1; rw [sq, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hterm_h : (η * (1 / T)) / lam = Real.sqrt (dcBar / (5 * T * DBar)) := by
    rw [show η * (1 / T) = 1 / (5 * T) by rw [hη]; field_simp [hT.ne']; norm_num,
      ← Real.sqrt_sq (by positivity : 0 ≤ 1 / (5 * T)), hlam, ← Real.sqrt_div (sq_nonneg _)]
    congr 1; field_simp [hT.ne', hDBar.ne', hdcBar.ne']
  have hDBar_lam : DBar / lam = Real.sqrt (5 * T * dcBar * DBar) := by
    have hsq : lam ^ 2 = DBar / (5 * T * dcBar) := by rw [hlam, Real.sq_sqrt (by positivity)]
    rw [show DBar / lam = 5 * T * dcBar * lam by
      rw [div_eq_iff hlam_pos.ne', mul_assoc, ← sq, hsq]; field_simp [hT.ne', hdcBar.ne'], h5Tdc]
  have h1 : T * dcBar / (4 * (0.05 / lam)) = Real.sqrt (5 * T * dcBar * DBar) := by
    rw [show 4 * (0.05 / lam) = (5 * lam)⁻¹ by field_simp [hlam_pos.ne']; norm_num,
      div_inv_eq_mul, show T * dcBar * (5 * lam) = 5 * T * dcBar * lam by ring, h5Tdc]
  have h2 : 4 * T * lam = 4 * Real.sqrt (T * DBar / (5 * dcBar)) := by
    calc 4 * T * lam = 4 * (Real.sqrt (T ^ 2) * Real.sqrt (DBar / (5 * T * dcBar))) := by
          rw [Real.sqrt_sq hT.le, hlam]; ring
      _ = 4 * Real.sqrt (T ^ 2 * (DBar / (5 * T * dcBar))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = 4 * Real.sqrt (T * DBar / (5 * dcBar)) := by
          congr 2; field_simp [hT.ne', hdcBar.ne']
  have h3 : Real.sqrt (32 * T * Real.log (1 / δ)) =
      4 * Real.sqrt T * Real.sqrt (2 * Real.log (1 / δ)) := by
    rw [show 32 * T * Real.log (1 / δ) = (4 ^ 2 * T) * (2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h4 : (η * (1 / T) * Real.sqrt (2 * T * Real.log (1 / δ))) / lam =
      Real.sqrt (dcBar / (5 * DBar)) * Real.sqrt (2 * Real.log (1 / δ)) := by
    rw [mul_div_right_comm, hterm_h, show 2 * T * Real.log (1 / δ) = T * (2 * Real.log (1 / δ))
      by ring, Real.sqrt_mul hT.le, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp [hT.ne', hDBar.ne']
  have h5 : Real.log (1 / δ) / lam = Real.sqrt (5 * T * dcBar / DBar) * Real.log (1 / δ) := by
    rw [div_eq_mul_inv, mul_comm, hlam, ← Real.sqrt_inv, inv_div]
  have h6 : (η * T * (1 / T) ^ 2) / lam = Real.sqrt (dcBar / (5 * T * DBar)) := by
    rw [show η * T * (1 / T) ^ 2 = η * (1 / T) by field_simp [hT.ne'], hterm_h]
  have h7 : (lam * T * (1 / T)) / lam = 1 := by field_simp [hlam_pos.ne', hT.ne']
  simp only [add_div, h1, h2, h3, h4, h5, h6, h7, hDBar_lam]; ring
/-- **High-probability regret bound for Type-A FGTS under deterministic complexity upper bounds**:
given upper bounds `dcBar > 0` on the Type-A decoupling coefficient and `DBar > 0` on
`log(1 / p_0(ℱ_{1/T}))`, tuning `η = 0.2` and `λ = sqrt(DBar / (5 T dcBar))` yields the
high-probability regret bound with probability at least `1 - 3 δ` for `δ ∈ (0, 1/3)`. -/
theorem regret_high_prob_typeA_of_bounds (hsg : cb.IsCondSubgaussianNoise)
    (heval_ℋ_meas : EvalℋMeasurable cb) {dcBar DBar η lam δ : ℝ} (hdcBar : 0 < dcBar)
    (hdc : IsDecouplingCoeffA cb.eval cb.ℱ cb.fStar dcBar)
    (hmass_pos : 0 < cb.priorBallMass (1 / (cb.T : ℝ))) (hDBar : 0 < DBar)
    (hDBar_ge : Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ))) ≤ DBar) (hη : η = 0.2)
    (hlam : lam = Real.sqrt (DBar / (5 * (cb.T : ℝ) * dcBar))) (hpost : cb.IsTypeAPosterior η lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) : 1 - 3 * δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
      2 * Real.sqrt (5 * (cb.T : ℝ) * dcBar * DBar) +
      4 * Real.sqrt ((cb.T : ℝ) * DBar / (5 * dcBar)) +
      (4 * Real.sqrt (cb.T : ℝ) + Real.sqrt (dcBar / (5 * DBar))) * Real.sqrt (2 * Real.log (1 / δ))
      + Real.sqrt (5 * (cb.T : ℝ) * dcBar / DBar) * Real.log (1 / δ)
      + Real.sqrt (dcBar / (5 * (cb.T : ℝ) * DBar)) + 1} := by
  have hT_pos : (0 : ℝ) < (cb.T : ℝ) := Nat.cast_pos.mpr cb.hT
  have hlam_pos : 0 < lam := by rw [hlam]; exact Real.sqrt_pos.mpr (by positivity)
  let h : ℝ := 1 / (cb.T : ℝ); let γ : ℝ := 0.05 / lam
  have hγlam : γ * lam ≤ 0.25 * η := by
    have h1 : γ * lam = 0.05 := div_mul_cancel₀ 0.05 hlam_pos.ne'; linarith
  let E₁ : Set Ω := {ω | cb.regret ω ≤ (cb.T : ℝ) * dcBar / (4 * γ) +
    ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω +
      Real.sqrt (32 * (cb.T : ℝ) * Real.log (1 / δ))}
  let E₂ : Set Ω := {ω | ∑ k : Fin cb.T, cb.condPosteriorLossA η lam γ k ω ≤
    (-Real.log (cb.normConstA η lam cb.T ω) + Real.log (1 / δ)) / lam + 4 * (cb.T : ℝ) * lam}
  let E₃ : Set Ω := {ω | -Real.log (cb.normConstA η lam cb.T ω) ≤
    η * h * Real.sqrt (2 * (cb.T : ℝ) * Real.log (1 / δ)) + η * (cb.T : ℝ) * h ^ 2 +
      lam * (cb.T : ℝ) * h + Real.log (1 / cb.priorBallMass h)}
  have hlogZ_meas : Measurable (fun ω ↦ -Real.log (cb.normConstA η lam cb.T ω)) :=
    ((cb.measurable_normConstA η lam cb.T).mono (cb.hℱ_le_mΩ cb.T) le_rfl).log.neg
  have hE₁ : MeasurableSet E₁ := measurableSet_le (Finset.measurable_sum _ fun k _ ↦
      ((cb.heval_fStar_aStar_meas k).mono ((cb.hℋ_le_𝒢 k).trans ((cb.h𝒢_le_ℱ k).trans
        (cb.hℱ_le_mΩ (k.1 + 1)))) le_rfl).sub ((cb.heval_fStar_a_meas k).mono
        ((cb.h𝒢_le_ℱ k).trans (cb.hℱ_le_mΩ (k.1 + 1))) le_rfl))
    ((measurable_const.add (cb.measurable_sum_condPosteriorLossA η lam γ Finset.univ)).add
      measurable_const)
  have hE₂ : MeasurableSet E₂ := measurableSet_le (cb.measurable_sum_condPosteriorLossA η lam γ
    Finset.univ) (((hlogZ_meas.add measurable_const).div_const lam).add measurable_const)
  have hE₃ : MeasurableSet E₃ := measurableSet_le hlogZ_meas measurable_const
  have hcompl_le : ∀ {S : Set Ω}, MeasurableSet S → 1 - δ ≤ cb.ℙ.real S → cb.ℙ.real Sᶜ ≤ δ :=
    fun hm hS ↦ by have hc := measureReal_compl hm (μ := cb.ℙ); simp at hc; linarith
  have hc1 := hcompl_le hE₁ (cb.regret_typeA_decoupling_high_prob heval_ℋ_meas hdc hpost
    (div_pos (by norm_num) hlam_pos) hδ0 (by linarith))
  have hc2 := hcompl_le hE₂ (cb.sum_condPosteriorLossA_high_prob hsg (by linarith) (by linarith)
    hlam_pos hγlam hδ0)
  have hc3 := hcompl_le hE₃ (cb.neg_log_normConstA_high_prob hsg (by linarith) hlam_pos
    (one_div_pos.mpr hT_pos) hmass_pos hδ0 (by linarith))
  have hinter3 : 1 - 3 * δ ≤ cb.ℙ.real (E₁ ∩ (E₂ ∩ E₃)) := by
    have hc := measureReal_compl (hE₁.inter (hE₂.inter hE₃)) (μ := cb.ℙ); simp at hc
    linarith [measureReal_union_le E₁ᶜ (E₂ᶜ ∪ E₃ᶜ) (μ := cb.ℙ),
      measureReal_union_le E₂ᶜ E₃ᶜ (μ := cb.ℙ)]
  refine hinter3.trans (measureReal_mono fun ω ⟨hω1, hω2, hω3⟩ ↦ ?_)
  simp only [E₁, E₂, E₃, h, γ, Set.mem_ofPred_eq] at hω1 hω2 hω3 ⊢
  have hmul_inv := mul_le_mul_of_nonneg_right (by linarith [hω3, hDBar_ge] :
      -Real.log (cb.normConstA η lam cb.T ω) + Real.log (1 / δ) ≤
        η * (1 / (cb.T : ℝ)) * Real.sqrt (2 * (cb.T : ℝ) * Real.log (1 / δ)) +
        η * (cb.T : ℝ) * (1 / (cb.T : ℝ)) ^ 2 + lam * (cb.T : ℝ) * (1 / (cb.T : ℝ)) +
        DBar + Real.log (1 / δ))
    (inv_nonneg.mpr hlam_pos.le)
  have h_alg := typeA_regret_bound_algebra hT_pos hdcBar hDBar hη hlam (δ := δ)
  simp only [div_eq_mul_inv] at hω1 hω2 hmul_inv h_alg ⊢; linarith
/-- **High-probability regret bound for Type-A FGTS**: with probability
`≥ 1 - 3 δ` (`δ ∈ (0, 1/3)`), `η = 0.2`, `λ = sqrt(log(1/p_0(ℱ_{1/T})) / (5 T dc))`. -/
theorem regret_high_prob_typeA (hsg : cb.IsCondSubgaussianNoise)
    (heval_ℋ_meas : EvalℋMeasurable cb)
    (hne_dc : {dc : ℝ | IsDecouplingCoeffA cb.eval cb.ℱ cb.fStar dc}.Nonempty)
    (hdc_pos : 0 < decouplingCoeffA cb.eval cb.ℱ cb.fStar)
    (hmass_pos : 0 < cb.priorBallMass (1 / (cb.T : ℝ)))
    (hmass_lt : cb.priorBallMass (1 / (cb.T : ℝ)) < 1) {η lam δ : ℝ} (hη : η = 0.2)
    (hlam : lam = Real.sqrt (Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ))) /
      (5 * (cb.T : ℝ) * decouplingCoeffA cb.eval cb.ℱ cb.fStar)))
    (hpost : cb.IsTypeAPosterior η lam) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    1 - 3 * δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
      2 * Real.sqrt (5 * (cb.T : ℝ) * decouplingCoeffA cb.eval cb.ℱ cb.fStar *
        Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ)))) +
      4 * Real.sqrt ((cb.T : ℝ) * Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ))) /
        (5 * decouplingCoeffA cb.eval cb.ℱ cb.fStar)) +
      (4 * Real.sqrt (cb.T : ℝ) + Real.sqrt (decouplingCoeffA cb.eval cb.ℱ cb.fStar /
        (5 * Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ)))))) * Real.sqrt (2 * Real.log (1 / δ))
      + Real.sqrt (5 * (cb.T : ℝ) * decouplingCoeffA cb.eval cb.ℱ cb.fStar /
        Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ)))) * Real.log (1 / δ) +
      Real.sqrt (decouplingCoeffA cb.eval cb.ℱ cb.fStar /
        (5 * (cb.T : ℝ) * Real.log (1 / cb.priorBallMass (1 / (cb.T : ℝ))))) + 1} :=
  cb.regret_high_prob_typeA_of_bounds hsg heval_ℋ_meas hdc_pos (isDecouplingCoeffA_self hne_dc)
    hmass_pos (Real.log_pos (one_lt_one_div hmass_pos hmass_lt)) le_rfl hη hlam hpost hδ0 hδ1
end TypeA
end Papers.arxiv_2610_19513.ContextualBandit
