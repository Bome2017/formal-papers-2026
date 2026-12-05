module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.CoxBlockSplitting
public import Papers.arxiv_2603_27718.CoxPartialLikelihoodBounds
public import Papers.arxiv_2603_27718.CoxScoreInfoKernel
public import Papers.arxiv_2603_27718.CoxScoreLindeberg
public import Papers.arxiv_2603_27718.CoxScoreUStat
public import Papers.arxiv_2603_27718.PlugInAsymptotics
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2603_27718.GaussianWeakConvergence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Chebyshev

/-!
# Cox Observed Information Convergence and Studentized Block PIT

This module proves observed information convergence `b⁻¹ I_b(β*)[v] →_P I_∞(β*)[v]` and grounded
Studentized block Cox partial-likelihood CLT and uniform probability integral transform convergence
for Section 7 (`secSynthetic`, `examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`,
lines 682–716; note line 711 prints product index `l` with `\mathscr{R}_j`) of H. S. Battey and
N. Reid, *Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard
Lean axioms:

* `tendstoInMeasure_coxInfoQuadForm_of_isCoxPHLaw`: full-sample convergence in probability
  `(b n)⁻¹ I_{b n}(β*)[v] →_P I_∞(β*)[v]`.
* `tendstoInMeasure_blockCoxInfoQuadForm_of_isCoxPHLaw`: within-block convergence in probability
  `(b n)⁻¹ I_{j_n}(β*)[v] →_P I_∞(β*)[v]` under random equal-block splitting.
* `tendstoInDistribution_blockCoxScore_studentized_of_isCoxPHLaw`: Studentized block score CLT
  `I_{j_n}(β*)⁻¹/² ⟨S_{j_n}(β*), v⟩ →_d N(0, 1)` and uniform PIT convergence
  `Φ(I_{j_n}(β*)⁻¹/² ⟨S_{j_n}(β*), v⟩) →_d Uniform(0, 1)`.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Observed information convergence and Studentized block PIT -/

section ObservedInfoConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

private lemma map_pi_comp_asymp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x : Fin n → α ↦ fun i ↦ f (x i)) =
      Measure.pi fun _ : Fin n ↦ μ.map f := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hm : Measurable (fun x : Fin n → α ↦ fun i ↦ f (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin n → α ↦ fun i ↦ f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ f ⁻¹' s i := by ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hf (hs i)).symm

private lemma L_prob_le_of_coxPH {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {β_star v : E} {C τ ε K_lip C_rem η : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C)
    (hτ_pos : 0 < τ) (hε : 0 < ε) (hc_pos : 0 < Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) *
      Real.exp (-(‖β_star‖ * C)))
    (hK_eq : K_lip = (8 * (‖v‖ * C) ^ 2 + 4 * (‖v‖ * C) + 2) /
      (Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C))))
    (hC_eq : C_rem = 4 * ((2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 0) ^ 2 +
      (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 1) ^ 2 +
      (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 2) ^ 2))
    {b : ℕ} (hb1 : 1 ≤ b)
    (hspec : dist (12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2) 0 < η / 3) :
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    let I_τ : ℝ := ∫ x in Ioc (0 : ℝ) τ, (coxAsympRiskTwo μ_Z β_star β_star v x -
      (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)
    let g_fn : ℝ → ℝ := fun x ↦ if 0 ≤ x ∧ x ≤ τ then
      coxAsympRiskTwo μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x -
        (coxAsympRiskOne μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x) ^ 2
      else 0
    (Measure.pi fun _ : Fin b ↦ ν).real {X : Fin b → ℝ × E |
        ε / 6 ≤ |(b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (X i).1 - I_τ|} ≤ η / 3 := by
  intro ν I_τ g_fn
  set M : ℝ := ‖v‖ * C
  have hM_nn : 0 ≤ M := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_b : Measure (Fin b → ℝ × E) := Measure.pi fun _ ↦ ν
  let g_cent : ℝ × E → ℝ := fun q ↦ g_fn q.1 - I_τ
  let L_err : (Fin b → ℝ × E) → ℝ := fun X ↦ |(b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (X i).1 - I_τ|
  have hg_cont : Continuous (fun x : ℝ ↦
      coxAsympRiskTwo μ_Z β_star β_star v (max x 0) /
          coxAsympRiskZero μ_Z β_star β_star (max x 0) -
        (coxAsympRiskOne μ_Z β_star β_star v (max x 0) /
          coxAsympRiskZero μ_Z β_star β_star (max x 0)) ^ 2) :=
    (((continuous_coxAsympRiskTwo hC β_star β_star v).div
      (continuous_coxAsympRiskZero hC β_star β_star)
      fun x hx ↦ (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx).2.ne').sub
      (((continuous_coxAsympRiskOne hC β_star β_star v).div
        (continuous_coxAsympRiskZero hC β_star β_star)
        fun x hx ↦
          (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx).2.ne').pow 2)).comp_continuous
      (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hg_fn_meas : Measurable g_fn := by
    have heq : g_fn = fun x : ℝ ↦ if 0 ≤ x ∧ x ≤ τ then
        coxAsympRiskTwo μ_Z β_star β_star v (max x 0) /
            coxAsympRiskZero μ_Z β_star β_star (max x 0) -
          (coxAsympRiskOne μ_Z β_star β_star v (max x 0) /
            coxAsympRiskZero μ_Z β_star β_star (max x 0)) ^ 2 else 0 := by
      ext x; dsimp only [g_fn]; split_ifs with h
      · simp [max_eq_left h.1]
      · rfl
    rw [heq]
    exact Measurable.ite
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))
      hg_cont.measurable measurable_const
  have hg_bdd_pt : ∀ x : ℝ, |g_fn x| ≤ 2 * M ^ 2 := fun x ↦ by
    dsimp only [g_fn]; split_ifs with h
    · have hs0_pos : 0 < coxAsympRiskZero μ_Z β_star β_star x :=
        (coxAsympRiskZero_pos_of_nonneg hC β_star β_star h.1).2
      have heq_div : coxAsympRiskTwo μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x -
          (coxAsympRiskOne μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x) ^ 2 =
          (coxAsympRiskTwo μ_Z β_star β_star v x -
            (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) /
          coxAsympRiskZero μ_Z β_star β_star x := by
        field_simp [hs0_pos.ne']
      obtain ⟨hnn, _⟩ := coxAsympInfo_integrand_nonneg_and_le hC β_star β_star v h.1
      rw [heq_div, abs_of_nonneg (div_nonneg hnn hs0_pos.le), div_le_iff₀ hs0_pos]
      have hs2_le : coxAsympRiskTwo μ_Z β_star β_star v x ≤
          M ^ 2 * coxAsympRiskZero μ_Z β_star β_star x := by
        rw [coxAsympRiskTwo_def, coxAsympRiskZero_def, ← integral_const_mul]
        have hm2 : Measurable (fun z : E ↦
            Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z *
              inner ℝ v z ^ 2) :=
          ((Real.continuous_exp.measurable.comp
            ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
            measurable_coxRelativeRisk_score).mul
            ((continuous_const.inner continuous_id).measurable.pow_const 2)
        have hint2 : Integrable (fun z : E ↦
            Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z *
              inner ℝ v z ^ 2) μ_Z := by
          refine Integrable.of_bound hm2.aestronglyMeasurable
            (Real.exp (‖β_star‖ * C) * M ^ 2) (hC.mono fun z hz ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (mul_pos (Real.exp_pos _) (coxRelativeRisk_pos β_star z)), abs_pow]
          have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos _ _).le h.1))
          exact mul_le_mul ((mul_le_of_le_one_left (coxRelativeRisk_pos _ _).le hexp1).trans
            (coxRelativeRisk_le_exp_of_norm_le β_star z hz))
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
              (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) 2) (by positivity) (Real.exp_pos _).le
        refine integral_mono_ae hint2
          ((integrable_coxExpWeight hC β_star β_star h.1).const_mul (M ^ 2))
          (hC.mono fun z hz ↦ ?_)
        have h1 : inner ℝ v z ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
            (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) 2
        calc Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z *
              inner ℝ v z ^ 2
            ≤ Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z * M ^ 2 :=
              mul_le_mul_of_nonneg_left h1
                (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos _ _).le)
          _ = M ^ 2 * (Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z) := by
              ring
      have hs1_nn : 0 ≤ (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 /
          coxAsympRiskZero μ_Z β_star β_star x := div_nonneg (sq_nonneg _) hs0_pos.le
      calc coxAsympRiskTwo μ_Z β_star β_star v x -
            (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x
          ≤ coxAsympRiskTwo μ_Z β_star β_star v x := sub_le_self _ hs1_nn
        _ ≤ M ^ 2 * coxAsympRiskZero μ_Z β_star β_star x := hs2_le
        _ ≤ 2 * M ^ 2 * coxAsympRiskZero μ_Z β_star β_star x := by
            nlinarith [hs0_pos, sq_nonneg M]
    · rw [abs_zero]; positivity
  have hg_int_ν : Integrable (fun q : ℝ × E ↦ g_fn q.1) ν :=
    Integrable.of_bound (hg_fn_meas.comp measurable_fst).aestronglyMeasurable
      (2 * M ^ 2)
      (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hg_bdd_pt q.1)
  have hE_g : ∫ q : ℝ × E, g_fn q.1 ∂ν = I_τ := by
    rw [integral_coxExpSwap (f := fun q : ℝ × E ↦ g_fn q.1) β_star
      (hg_fn_meas.comp measurable_fst) hg_int_ν]
    have hinner : ∀ z : E, ∫ e : ℝ, g_fn e ∂(expMeasure (coxRelativeRisk β_star z)) =
        ∫ x in Ioc (0 : ℝ) τ, coxRelativeRisk β_star z *
          Real.exp (-(coxRelativeRisk β_star z * x)) * g_fn x := fun z ↦ by
      rw [integral_expMeasure_eq_integral_Ioi (coxRelativeRisk_pos β_star z)]
      have hinter : Ioi (0 : ℝ) ∩ Iic τ = Ioc (0 : ℝ) τ := Ioi_inter_Iic
      rw [← hinter, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      dsimp only [g_fn]; by_cases hle : x ≤ τ <;> simp [hx.le, hle]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
    have hF_int := integrable_coxExpProd_Ioc hC β_star (a := τ)
      (M := 2 * M ^ 2)
      (h := fun _ x ↦ g_fn x) (hg_fn_meas.comp measurable_snd)
      fun _ _ x _ ↦ hg_bdd_pt x
    rw [integral_integral_swap hF_int]; dsimp only [I_τ]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have heq : (fun z : E ↦ coxRelativeRisk β_star z * Real.exp (-(coxRelativeRisk β_star z * x)) *
        g_fn x) = fun z ↦ (Real.exp (-(coxRelativeRisk β_star z * x)) *
        coxRelativeRisk β_star z) * g_fn x := by ext z; ring
    rw [heq, integral_mul_const, ← coxAsympRiskZero_def]
    dsimp only [g_fn]; simp only [hx.1.le, hx.2, and_self, ↓reduceIte]
    have hne0 : coxAsympRiskZero μ_Z β_star β_star x ≠ 0 :=
      (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1.le).2.ne'
    field_simp [hne0]
  have hI_le : |I_τ| ≤ 2 * M ^ 2 := by
    have h1 : |I_τ| = |∫ q : ℝ × E, g_fn q.1 ∂ν| := by rw [hE_g]
    rw [h1]
    have hconst : (∫ _ : ℝ × E, 2 * M ^ 2 ∂ν) = 2 * M ^ 2 := by
      rw [integral_const, probReal_univ, one_smul]
    calc |∫ q, g_fn q.1 ∂ν| ≤ ∫ q, |g_fn q.1| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _q : ℝ × E, (2 * M ^ 2) ∂ν :=
          integral_mono hg_int_ν.abs (integrable_const _) fun q ↦ hg_bdd_pt q.1
      _ = 2 * M ^ 2 := hconst
  have hg_cent_le : ∀ q : ℝ × E, |g_cent q| ≤ 4 * M ^ 2 := fun q ↦ by
    dsimp only [g_cent]
    linarith [abs_sub (g_fn q.1) I_τ, hg_bdd_pt q.1]
  have hL_eq : L_err = fun X : Fin b → ℝ × E ↦ |(b : ℝ)⁻¹ * ∑ i : Fin b, g_cent (X i)| := by
    ext X; dsimp only [L_err, g_cent]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
  have hL_meas : Measurable L_err := by
    rw [hL_eq]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hg_fn_meas.comp (measurable_fst.comp (measurable_pi_apply i))).sub measurable_const)).norm
  have hL_sq_int : Integrable (fun X ↦ ‖L_err X‖ ^ 2) P_b := by
    refine Integrable.of_bound (hL_meas.norm.pow_const 2).aestronglyMeasurable
      ((4 * M ^ 2) ^ 2) (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, hL_eq, abs_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hb_pos)]
    refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hb_pos.le) (abs_nonneg _)) ?_ 2
    calc (b : ℝ)⁻¹ * |∑ i : Fin b, g_cent (X i)|
        ≤ (b : ℝ)⁻¹ * ∑ _i : Fin b, (4 * M ^ 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hg_cent_le (X i))) (inv_nonneg.mpr hb_pos.le)
      _ = 4 * M ^ 2 := by simp [hb_pos.ne']
  have hcent_int : ∀ i j : Fin b, Integrable (fun X : Fin b → ℝ × E ↦ g_cent (X i) * g_cent (X j))
      P_b := fun i j ↦
    Integrable.of_bound (((hg_fn_meas.comp (measurable_fst.comp (measurable_pi_apply i))).sub
      measurable_const).mul ((hg_fn_meas.comp (measurable_fst.comp (measurable_pi_apply j))).sub
      measurable_const)).aestronglyMeasurable ((4 * M ^ 2) ^ 2)
      (Filter.Eventually.of_forall fun X ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hg_cent_le (X i)) (hg_cent_le (X j)) (abs_nonneg _) (by positivity))
  have hE_cent : ∫ p : ℝ × E, g_cent p ∂ν = 0 := by
    dsimp only [g_cent]
    rw [integral_sub hg_int_ν (integrable_const I_τ), integral_const, probReal_univ, one_smul,
      hE_g, sub_self]
  have hint_L_sq : ∫ X, ‖L_err X‖ ^ 2 ∂P_b ≤ (4 * M ^ 2) ^ 2 / (b : ℝ) := by
    have hexp : (fun X : Fin b → ℝ × E ↦ ‖L_err X‖ ^ 2) = fun X ↦
        (b : ℝ)⁻¹ ^ 2 * ∑ i : Fin b, ∑ j : Fin b, g_cent (X i) * g_cent (X j) := by
      ext X
      have hL_X : L_err X = |(b : ℝ)⁻¹ * ∑ i : Fin b, g_cent (X i)| := congrFun hL_eq X
      rw [Real.norm_eq_abs, sq_abs, hL_X, sq_abs, mul_pow, sq (∑ i : Fin b, g_cent (X i)),
        Finset.sum_mul_sum]
    rw [hexp, integral_const_mul, integral_finset_sum_asymp _ fun i _ ↦
      integrable_finset_sum_asymp _ fun j _ ↦ hcent_int i j]
    calc (b : ℝ)⁻¹ ^ 2 * ∑ i : Fin b, ∫ X, (∑ j : Fin b, g_cent (X i) * g_cent (X j)) ∂P_b
        = (b : ℝ)⁻¹ ^ 2 * ∑ i : Fin b, ∑ j : Fin b, ∫ X, g_cent (X i) * g_cent (X j) ∂P_b :=
          congrArg ((b : ℝ)⁻¹ ^ 2 * ·)
            (Finset.sum_congr rfl fun i _ ↦ integral_finset_sum_asymp _ fun j _ ↦ hcent_int i j)
      _ ≤ (b : ℝ)⁻¹ ^ 2 * ∑ _i : Fin b, (4 * M ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have hdiag : ∑ j : Fin b, ∫ X, g_cent (X i) * g_cent (X j) ∂P_b =
              ∫ X, g_cent (X i) * g_cent (X i) ∂P_b := by
            refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
              (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
            refine integral_pi_update_zero_asymp
              (Filter.Eventually.of_forall fun (_ : ℝ × E) ↦ mem_univ _)
              (hcent_int i j) j fun X _ ↦ ?_
            have hupd : (fun y : ℝ × E ↦
                g_cent (Function.update X j y i) * g_cent (Function.update X j y j)) =
                fun y ↦ g_cent (X i) * g_cent y := by
              ext y; rw [Function.update_of_ne hji.symm, Function.update_self]
            rw [hupd, integral_const_mul, hE_cent, mul_zero]
          rw [hdiag]
          have hconst : (∫ _ : Fin b → ℝ × E, (4 * M ^ 2) ^ 2 ∂P_b) = (4 * M ^ 2) ^ 2 := by
            rw [integral_const, probReal_univ, one_smul]
          refine (integral_mono (hcent_int i i) (integrable_const _) fun X ↦ ?_).trans_eq hconst
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_cent_le (X i)) 2
      _ = (4 * M ^ 2) ^ 2 / (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hb_pos.ne']
  have hr : P_b.real {X | ε / 6 ≤ L_err X} ≤ (∫ X, ‖L_err X‖ ^ 2 ∂P_b) / (ε / 6) ^ 2 := by
    have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hL_sq_int
      (by positivity : (0 : ℝ) < ε / 6)
    have hr0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
      at hr0
    have hset : {X | ε / 6 ≤ L_err X} = {ω | ε / 6 ≤ ‖L_err ω‖} := by
      ext X; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, hL_eq, abs_abs]
    rw [Measure.real, hset]; exact hr0
  have hC_nn2 : 0 ≤ C_rem := by rw [hC_eq]; positivity
  have hspec_nn : 0 ≤ 12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2 :=
    div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg K_lip)) hC_nn2)
      hb_pos.le) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hspec_nn] at hspec
  have h1 : 1 ≤ K_lip := by
    rw [hK_eq, one_le_div hc_pos]
    have he1 : Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le hτ_pos.le))
    have he2 : Real.exp (-(‖β_star‖ * C)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) hC_nn))
    have hprod : Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C)) ≤ 1 := by
      simpa using mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one
    linarith [sq_nonneg M, hM_nn]
  have h2 : (4 * M ^ 2) ^ 2 ≤ C_rem := by
    have hexp1 : 1 ≤ Real.exp (‖β_star‖ * C) :=
      Real.one_le_exp (mul_nonneg (norm_nonneg _) hC_nn)
    have hexp_sq : 1 ≤ (Real.exp (‖β_star‖ * C)) ^ 2 := one_le_pow₀ hexp1
    have ht2 : 4 * M ^ 4 ≤ (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 2) ^ 2 := by
      have heq : (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 2) ^ 2 =
          (Real.exp (‖β_star‖ * C)) ^ 2 * (4 * M ^ 4) := by
        dsimp only [M]; ring
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) hexp_sq
    have ht2' : (4 * M ^ 2) ^ 2 ≤ 4 * (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 2) ^ 2 := by
      have h16 : (4 * M ^ 2) ^ 2 = 4 * (4 * M ^ 4) := by ring
      linarith
    rw [hC_eq]
    have t0_nn : 0 ≤ (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 0) ^ 2 := sq_nonneg _
    have t1_nn : 0 ≤ (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 1) ^ 2 := sq_nonneg _
    linarith
  have hle_num : 4 * (4 * M ^ 2) ^ 2 ≤ 12 * K_lip ^ 2 * C_rem := by
    calc 4 * (4 * M ^ 2) ^ 2 ≤ 4 * C_rem := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 12 * 1 ^ 2 * C_rem := by nlinarith
      _ ≤ 12 * K_lip ^ 2 * C_rem :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1 2) (by positivity))
            hC_nn2
  have hle_tot : (4 * M ^ 2) ^ 2 / (b : ℝ) / (ε / 6) ^ 2 ≤
      12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2 := by
    have heq1 : (4 * M ^ 2) ^ 2 / (b : ℝ) / (ε / 6) ^ 2 =
        (4 * (4 * M ^ 2) ^ 2) / (b : ℝ) / (ε / 3) ^ 2 := by ring_nf
    rw [heq1]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle_num hb_pos.le) (sq_nonneg _)
  exact hr.trans ((div_le_div_of_nonneg_right hint_L_sq (sq_nonneg _)).trans
    (hle_tot.trans hspec.le))

private lemma Q_prob_le_of_coxPH {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {β_star v : E} {C ε K_lip C_rem η : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C)
    (hε : 0 < ε) (hK_pos : 0 < K_lip)
    (hC_eq : C_rem = 4 * ((2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 0) ^ 2 +
      (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 1) ^ 2 +
      (2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ 2) ^ 2))
    {g_k : ℕ → ℝ × E → ℝ × E → ℝ}
    (hg_meas : ∀ k ∈ ({0, 1, 2} : Finset ℕ), Measurable (Function.uncurry (g_k k)))
    (hg_bdd : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ p ∈ {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C},
      ∀ q ∈ {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C},
      |g_k k p q| ≤ 2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ k)
    (hg_zero : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ p ∈ {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C},
      ∫ q, g_k k p q ∂((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) = 0)
    {b : ℕ} (hb1 : 1 ≤ b)
    (hspec : dist (12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2) 0 < η / 3) :
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    let D_k : ℕ → (Fin b → ℝ × E) → Fin b → ℝ := fun k X i ↦
      (b : ℝ)⁻¹ * ∑ j : Fin b, g_k k (X i) (X j)
    let Q_err : (Fin b → ℝ × E) → ℝ := fun X ↦
      K_lip * (b : ℝ)⁻¹ * ∑ i : Fin b, (|D_k 0 X i| + |D_k 1 X i| + |D_k 2 X i|)
    (Measure.pi fun _ : Fin b ↦ ν).real {X | ε / 6 ≤ Q_err X} ≤ η / 3 := by
  intro ν D_k Q_err
  let S : Set (ℝ × E) := {p | 0 < p.1 ∧ ‖p.2‖ ≤ C}
  have hS_ae : ∀ᵐ p ∂ν, p ∈ S := ae_pos_and_norm_le_coxExpSwap hC β_star
  set M : ℝ := ‖v‖ * C
  set M_k : ℕ → ℝ := fun k ↦ 2 * Real.exp (‖β_star‖ * C) * M ^ k
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_b : Measure (Fin b → ℝ × E) := Measure.pi fun _ ↦ ν
  have hD_res : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ i : Fin b,
      Integrable (fun X ↦ (D_k k X i) ^ 2) P_b ∧
        ∫ X, (D_k k X i) ^ 2 ∂P_b ≤ 4 * M_k k ^ 2 / (b : ℝ) := fun k hk i ↦
    integrable_and_integral_sq_avg_le hb1 hS_ae
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (pow_nonneg (mul_nonneg (norm_nonneg v) hC_nn) _))
      (hg_meas k hk) (hg_bdd k hk) (hg_zero k hk) i
  have hQ_meas : Measurable Q_err := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_eval₂_asymp (hg_meas 0 (by simp)) i j)).norm).add
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_eval₂_asymp (hg_meas 1 (by simp)) i j)).norm)).add
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_eval₂_asymp (hg_meas 2 (by simp)) i j)).norm))
  have hQ_sq_int : Integrable (fun X ↦ ‖Q_err X‖ ^ 2) P_b := by
    refine Integrable.of_bound (hQ_meas.norm.pow_const 2).aestronglyMeasurable
      ((K_lip * (M_k 0 + M_k 1 + M_k 2)) ^ 2) ((ae_pi_mem_of_ae hS_ae b).mono fun X hX ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hD_le : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ i : Fin b, |D_k k X i| ≤ M_k k := fun k hk i ↦ by
      dsimp only [D_k]; rw [abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
      calc (b : ℝ)⁻¹ * |∑ j : Fin b, g_k k (X i) (X j)|
          ≤ (b : ℝ)⁻¹ * ∑ _j : Fin b, M_k k := mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
              hg_bdd k hk _ (hX i) _ (hX j))) (inv_nonneg.mpr hb_pos.le)
        _ = M_k k := by simp [hb_pos.ne']
    dsimp only [Q_err]
    rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    calc (b : ℝ)⁻¹ * |∑ i : Fin b, (|D_k 0 X i| + |D_k 1 X i| + |D_k 2 X i|)|
        ≤ (b : ℝ)⁻¹ * ∑ _i : Fin b, (M_k 0 + M_k 1 + M_k 2) := mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (by positivity)]
            exact add_le_add (add_le_add (hD_le 0 (by simp) i) (hD_le 1 (by simp) i))
              (hD_le 2 (by simp) i)))
          (inv_nonneg.mpr hb_pos.le)
      _ = M_k 0 + M_k 1 + M_k 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
  have hcheb :=
    TauCeti.meas_ge_le_integral_norm_sq_div_sq hQ_sq_int (by positivity : (0 : ℝ) < ε / 6)
  have hint_Q_sq : ∫ X, ‖Q_err X‖ ^ 2 ∂P_b ≤ 3 * K_lip ^ 2 * C_rem / (b : ℝ) := by
    have hterm_int : ∀ i : Fin b,
        Integrable (fun X ↦ (D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2) P_b := fun i ↦
      ((hD_res 0 (by simp) i).1.add (hD_res 1 (by simp) i).1).add (hD_res 2 (by simp) i).1
    have hdom_int : Integrable (fun X ↦
        3 * K_lip ^ 2 * (b : ℝ)⁻¹ *
          ∑ i : Fin b, ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2)) P_b :=
      (integrable_finset_sum_asymp Finset.univ fun i _ ↦ hterm_int i).const_mul _
    have hpt : ∀ X : Fin b → ℝ × E, ‖Q_err X‖ ^ 2 ≤
        3 * K_lip ^ 2 * (b : ℝ)⁻¹ *
          ∑ i : Fin b, ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2) := by
      intro X
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [Q_err]
      set s : Fin b → ℝ := fun i ↦ |D_k 0 X i| + |D_k 1 X i| + |D_k 2 X i|
      have hs_sq : (∑ i : Fin b, s i) ^ 2 ≤ (b : ℝ) * ∑ i : Fin b, (s i) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin b))) (f := s)
      have hsi_sq : ∀ i : Fin b, (s i) ^ 2 ≤
          3 * ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2) := fun i ↦ by
        dsimp only [s]
        nlinarith [sq_nonneg (|D_k 0 X i| - |D_k 1 X i|), sq_nonneg (|D_k 1 X i| - |D_k 2 X i|),
          sq_nonneg (|D_k 0 X i| - |D_k 2 X i|), sq_abs (D_k 0 X i), sq_abs (D_k 1 X i),
          sq_abs (D_k 2 X i)]
      calc (K_lip * (b : ℝ)⁻¹ * ∑ i : Fin b, s i) ^ 2
          = K_lip ^ 2 * (b : ℝ)⁻¹ ^ 2 * (∑ i : Fin b, s i) ^ 2 := by ring
        _ ≤ K_lip ^ 2 * (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * ∑ i : Fin b, (s i) ^ 2) :=
            mul_le_mul_of_nonneg_left hs_sq (by positivity)
        _ ≤ K_lip ^ 2 * (b : ℝ)⁻¹ ^ 2 *
              ((b : ℝ) * ∑ i : Fin b, 3 * ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 +
                (D_k 2 X i) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hsi_sq i) hb_pos.le) (by positivity)
        _ = 3 * K_lip ^ 2 * (b : ℝ)⁻¹ *
              ∑ i : Fin b, ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2) := by
            rw [← Finset.mul_sum]; field_simp [hb_pos.ne']
    calc ∫ X, ‖Q_err X‖ ^ 2 ∂P_b
        ≤ ∫ X, 3 * K_lip ^ 2 * (b : ℝ)⁻¹ *
            ∑ i : Fin b, ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2) ∂P_b :=
          integral_mono hQ_sq_int hdom_int hpt
      _ = 3 * K_lip ^ 2 * (b : ℝ)⁻¹ *
            ∑ i : Fin b, ∫ X, ((D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 + (D_k 2 X i) ^ 2) ∂P_b := by
          rw [integral_const_mul, integral_finset_sum_asymp _ fun i _ ↦ hterm_int i]
      _ ≤ 3 * K_lip ^ 2 * (b : ℝ)⁻¹ *
            ∑ _i : Fin b, (4 * M_k 0 ^ 2 / (b : ℝ) + 4 * M_k 1 ^ 2 / (b : ℝ) +
              4 * M_k 2 ^ 2 / (b : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            have h01 := (hD_res 0 (by simp) i).1.add (hD_res 1 (by simp) i).1
            have ha1 := integral_add h01 (hD_res 2 (by simp) i).1
            have ha2 := integral_add (hD_res 0 (by simp) i).1 (hD_res 1 (by simp) i).1
            have hle_sum : (∫ X, (D_k 0 X i) ^ 2 + (D_k 1 X i) ^ 2 ∂P_b) +
                ∫ X, (D_k 2 X i) ^ 2 ∂P_b ≤
                4 * M_k 0 ^ 2 / (b : ℝ) + 4 * M_k 1 ^ 2 / (b : ℝ) + 4 * M_k 2 ^ 2 / (b : ℝ) :=
              add_le_add (ha2.trans_le (add_le_add (hD_res 0 (by simp) i).2
                (hD_res 1 (by simp) i).2)) (hD_res 2 (by simp) i).2
            exact ha1.trans_le hle_sum) (by positivity)
      _ = 3 * K_lip ^ 2 * C_rem / (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC_eq]
          dsimp only [M_k]
          field_simp [hb_pos.ne']
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
    at hr
  have hset : {X | ε / 6 ≤ Q_err X} = {ω | ε / 6 ≤ ‖Q_err ω‖} := by
    ext X
    have hQ_nn : 0 ≤ Q_err X := by
      dsimp only [Q_err]
      exact mul_nonneg (mul_nonneg hK_pos.le (inv_nonneg.mpr hb_pos.le))
        (Finset.sum_nonneg fun i _ ↦ by positivity)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg hQ_nn]
  rw [Measure.real, hset]
  have hC_nn2 : 0 ≤ C_rem := by rw [hC_eq]; positivity
  have hspec_nn : 0 ≤ 12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2 :=
    div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg K_lip)) hC_nn2)
      hb_pos.le) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hspec_nn] at hspec
  refine hr.trans ((div_le_div_of_nonneg_right hint_Q_sq (sq_nonneg _)).trans ?_)
  have hle_eq : 3 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 6) ^ 2 =
      12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2 := by ring
  rw [hle_eq]
  exact hspec.le

private lemma coxRiskUStatKernel_props {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {β_star v : E} {C τ : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) :
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    let S : Set (ℝ × E) := {p | 0 < p.1 ∧ ‖p.2‖ ≤ C}
    let g_k : ℕ → ℝ × E → ℝ × E → ℝ := fun k p q ↦
      if 0 ≤ p.1 ∧ p.1 ≤ τ then
        (if p.1 ≤ q.1 then coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k else 0) -
          ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * p.1)) *
            coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z
      else 0
    (∀ k ∈ ({0, 1, 2} : Finset ℕ), Measurable (Function.uncurry (g_k k))) ∧
    (∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ p ∈ S, ∀ q ∈ S,
      |g_k k p q| ≤ 2 * Real.exp (‖β_star‖ * C) * (‖v‖ * C) ^ k) ∧
    (∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ p ∈ S, ∫ q, g_k k p q ∂ν = 0) := by
  intro ν S g_k
  set M : ℝ := ‖v‖ * C
  have hs_rel : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∀ {x : ℝ},
      (∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) *
          coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z) =
        match k with
        | 0 => coxAsympRiskZero μ_Z β_star β_star x
        | 1 => coxAsympRiskOne μ_Z β_star β_star v x
        | _ => coxAsympRiskTwo μ_Z β_star β_star v x := fun k hk x ↦ by
    rcases k with _ | _ | _ | k
    · simp [coxAsympRiskZero_def]
    · simp [coxAsympRiskOne_def]
    · rw [coxAsympRiskTwo_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [pow_two]; ring
    · simp at hk
  have hs_bdd : ∀ (k : ℕ) {x : ℝ} (hx : 0 ≤ x),
      |∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) *
          coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z| ≤
        Real.exp (‖β_star‖ * C) * M ^ k := by
    intro k x hx
    have hint_k : Integrable (fun z : E ↦
        Real.exp (-(coxRelativeRisk β_star z * x)) *
          coxRelativeRisk β_star z * (inner ℝ v z) ^ k) μ_Z := by
      have hm_k : Measurable (fun z : E ↦
          Real.exp (-(coxRelativeRisk β_star z * x)) *
            coxRelativeRisk β_star z * (inner ℝ v z) ^ k) :=
        ((Real.continuous_exp.measurable.comp
          ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
          measurable_coxRelativeRisk_score).mul
          ((continuous_const.inner continuous_id).measurable.pow_const k)
      refine Integrable.of_bound hm_k.aestronglyMeasurable
        (Real.exp (‖β_star‖ * C) * M ^ k) (hC.mono fun z hz ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos (Real.exp_pos _) (coxRelativeRisk_pos β_star z)), abs_pow]
      have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
      exact mul_le_mul ((mul_le_of_le_one_left (coxRelativeRisk_pos β_star z).le hexp1).trans
        (coxRelativeRisk_le_exp_of_norm_le β_star z hz))
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
          (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) k)
        (by positivity) (Real.exp_pos _).le
    calc |∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) *
            coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z|
        ≤ ∫ z : E, |Real.exp (-(coxRelativeRisk β_star z * x)) *
            coxRelativeRisk β_star z * (inner ℝ v z) ^ k| ∂μ_Z := abs_integral_le_integral_abs
      _ ≤ ∫ _z : E, (Real.exp (‖β_star‖ * C) * M ^ k) ∂μ_Z := by
          refine integral_mono_ae hint_k.abs (integrable_const _) ?_
          filter_upwards [hC] with z hz
          rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (coxRelativeRisk_pos β_star z)),
            abs_pow]
          have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
          exact mul_le_mul ((mul_le_of_le_one_left (coxRelativeRisk_pos β_star z).le hexp1).trans
            (coxRelativeRisk_le_exp_of_norm_le β_star z hz))
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v z).trans
              (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) k)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (‖β_star‖ * C) * M ^ k := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hcont_k : Continuous (fun x : ℝ ↦
        ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * max x 0)) *
          coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z) := by
      rcases k with _ | _ | _ | k
      · exact ((continuous_coxAsympRiskZero hC β_star β_star).comp_continuous
          (continuous_id.max continuous_const) fun x ↦ le_max_right x 0).congr
          fun x ↦ (hs_rel 0 (by simp)).symm
      · exact ((continuous_coxAsympRiskOne hC β_star β_star v).comp_continuous
          (continuous_id.max continuous_const) fun x ↦ le_max_right x 0).congr
          fun x ↦ (hs_rel 1 (by simp)).symm
      · exact ((continuous_coxAsympRiskTwo hC β_star β_star v).comp_continuous
          (continuous_id.max continuous_const) fun x ↦ le_max_right x 0).congr
          fun x ↦ (hs_rel 2 (by simp)).symm
      · simp at hk
    have heq : Function.uncurry (g_k k) = fun pq : (ℝ × E) × (ℝ × E) ↦
        if 0 ≤ pq.1.1 ∧ pq.1.1 ≤ τ then
          (if pq.1.1 ≤ pq.2.1 then coxRelativeRisk β_star pq.2.2 * (inner ℝ v pq.2.2) ^ k else 0) -
            (∫ z : E, Real.exp (-(coxRelativeRisk β_star z * max pq.1.1 0)) *
              coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z)
        else 0 := by
      ext ⟨⟨x, _⟩, q⟩; dsimp only [Function.uncurry, g_k]
      by_cases h : 0 ≤ x ∧ x ≤ τ
      · simp only [h, max_eq_left h.1]
      · simp only [h, ↓reduceIte]
    rw [heq]
    exact Measurable.ite
      ((measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const))
      ((Measurable.ite
        (measurableSet_le (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
        ((measurable_coxRelativeRisk_score.comp (measurable_snd.comp measurable_snd)).mul
          (((continuous_const.inner continuous_id).measurable.comp
            (measurable_snd.comp measurable_snd)).pow_const k))
        measurable_const).sub (hcont_k.measurable.comp (measurable_fst.comp measurable_fst)))
      measurable_const
  · intro k _ p hS_p q hq
    have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg v) (le_trans (norm_nonneg p.2) hS_p.2)
    dsimp only [g_k]; split_ifs with h1 h2
    · have ha : |coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k| ≤
          Real.exp (‖β_star‖ * C) * M ^ k := by
        rw [abs_mul, abs_of_pos (coxRelativeRisk_pos β_star q.2), abs_pow]
        exact mul_le_mul (coxRelativeRisk_le_exp_of_norm_le β_star q.2 hq.2)
          (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm v q.2).trans
            (mul_le_mul_of_nonneg_left hq.2 (norm_nonneg v))) k)
          (by positivity) (Real.exp_pos _).le
      have hb_le := hs_bdd k h1.1
      have hsub := abs_sub (coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k)
        (∫ z : E, Real.exp (-(coxRelativeRisk β_star z * p.1)) *
          coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z)
      linarith
    · rw [zero_sub, abs_neg]
      have hb_le := hs_bdd k h1.1
      have hnn : (0 : ℝ) ≤ Real.exp (‖β_star‖ * C) * M ^ k :=
        mul_nonneg (Real.exp_pos _).le (pow_nonneg hM_nn k)
      linarith
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (pow_nonneg hM_nn k)
  · intro k _ p _; dsimp only [g_k]; split_ifs with h
    · exact integral_coxRiskKDev_eq_zero hC β_star v k h.1
    · simp

private lemma tendstoInMeasure_coxWeightedInfo_canonical
    {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star v : E} (hph : IsCoxPHLaw μ μ₀ β_star) :
    let μ_Z := μ.map Prod.snd
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun b : ℕ ↦ (Measure.pi fun _ : Fin b ↦ ν).real {X : Fin b → ℝ × E | ε ≤
        |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
            (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) -
          coxAsympInfo μ β_star β_star v|}) atTop (𝓝 0) := by
  intro μ_Z ν ε hε
  have hprob_μ : IsProbabilityMeasure μ := ((isCoxPHLaw_def μ μ₀ β_star).mp hph).1
  have _ : IsProbabilityMeasure μ_Z :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_μ
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let S : Set (ℝ × E) := {p | 0 < p.1 ∧ ‖p.2‖ ≤ C}
  have hS_ae : ∀ᵐ p ∂ν, p ∈ S := ae_pos_and_norm_le_coxExpSwap hC β_star
  set r₀ : ℝ := Real.exp (-(‖β_star‖ * C))
  set M : ℝ := ‖v‖ * C
  have hM_nn : 0 ≤ M := by positivity
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlim_I := tendsto_integral_sq_coxMartingaleTerm_atTop hph v
  have hlim_tail : Tendsto (fun τ : ℝ ↦ (4 * M ^ 2 * Real.exp (-(r₀ * τ))) / (ε / 3))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ -(r₀ * τ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (Real.exp_pos _) tendsto_id)
    simpa [div_eq_mul_inv] using
      ((Real.tendsto_exp_atBot.comp h1).const_mul (4 * M ^ 2)).mul_const (ε / 3)⁻¹
  obtain ⟨τ, hτ_pos, hI_close, htail_lt⟩ : ∃ τ : ℝ, 0 < τ ∧
      |(∫ x in Ioc (0 : ℝ) τ, (coxAsympRiskTwo μ_Z β_star β_star v x -
          (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)) -
        coxAsympInfo μ β_star β_star v| < ε / 3 ∧
      (4 * M ^ 2 * Real.exp (-(r₀ * τ))) / (ε / 3) < η / 3 := by
    have ev1 : ∀ᶠ τ : ℝ in atTop, 0 < τ := eventually_gt_atTop (0 : ℝ)
    have ev2 : ∀ᶠ τ : ℝ in atTop,
        dist (∫ p : ℝ × E, (coxMartingaleTerm μ_Z β_star v τ p) ^ 2 ∂ν)
          (coxAsympInfo μ β_star β_star v) < ε / 3 := by
      have hlim_seq : ∀ n : ℕ, ∃ M_τ : ℝ, ∀ τ ≥ M_τ,
          dist (∫ p : ℝ × E, (coxMartingaleTerm μ_Z β_star v τ p) ^ 2 ∂ν)
            (coxAsympInfo μ β_star β_star v) < (ε / 3) := fun _ ↦
        Filter.eventually_atTop.mp (hlim_I.eventually (Metric.ball_mem_nhds _ (by positivity)))
      obtain ⟨M_τ, hM_τ⟩ := hlim_seq 0
      exact Filter.eventually_atTop.mpr ⟨M_τ, hM_τ⟩
    have ev3 : ∀ᶠ τ : ℝ in atTop, (4 * M ^ 2 * Real.exp (-(r₀ * τ))) / (ε / 3) < η / 3 :=
      hlim_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3))
    obtain ⟨τ, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
    rw [integral_sq_coxMartingaleTerm_eq hph v h1.le, Real.dist_eq] at h2
    exact ⟨τ, h1, h2, h3⟩
  set c_τ : ℝ := Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C))
  have hc_pos : 0 < c_τ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  set K_lip : ℝ := (8 * M ^ 2 + 4 * M + 2) / c_τ
  have hK_pos : 0 < K_lip := by positivity
  let g_k : ℕ → ℝ × E → ℝ × E → ℝ := fun k p q ↦
    if 0 ≤ p.1 ∧ p.1 ≤ τ then
      (if p.1 ≤ q.1 then coxRelativeRisk β_star q.2 * (inner ℝ v q.2) ^ k else 0) -
        ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * p.1)) *
          coxRelativeRisk β_star z * (inner ℝ v z) ^ k ∂μ_Z
    else 0
  obtain ⟨hg_meas, hg_bdd, hg_zero⟩ := coxRiskUStatKernel_props (v := v) (τ := τ) hC
  set M_k : ℕ → ℝ := fun k ↦ 2 * Real.exp (‖β_star‖ * C) * M ^ k
  set C_rem : ℝ := 4 * (M_k 0 ^ 2 + M_k 1 ^ 2 + M_k 2 ^ 2)
  have hB_lim : Tendsto (fun b : ℕ ↦
      12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℕ ↦ (12 * K_lip ^ 2 * C_rem / (ε / 3) ^ 2) * ((b : ℝ))⁻¹)
        atTop (𝓝 0) := by
      rw [← mul_zero (12 * K_lip ^ 2 * C_rem / (ε / 3) ^ 2)]
      exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    have heq : (fun b : ℕ ↦ 12 * K_lip ^ 2 * C_rem / (b : ℝ) / (ε / 3) ^ 2) =
        fun b : ℕ ↦ (12 * K_lip ^ 2 * C_rem / (ε / 3) ^ 2) * ((b : ℝ))⁻¹ := by
      ext b; ring
    rw [heq]; exact h1
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hB_lim) (η / 3) (by positivity)
  refine ⟨max N₀ 1, fun b hb ↦ ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right N₀ 1) hb
  have hbN0 : N₀ ≤ b := le_trans (le_max_left N₀ 1) hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_b := Measure.pi fun _ : Fin b ↦ ν
  let err_b : (Fin b → ℝ × E) → ℝ := fun X ↦
    |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
        (fun k ↦ (X k).1) -
      ∫ x in Ioc (0 : ℝ) τ, (coxAsympRiskTwo μ_Z β_star β_star v x -
        (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)|
  let tail_b : (Fin b → ℝ × E) → ℝ := fun X ↦
    (b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) ((Ioi τ).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)
  have hdecomp_ae : ∀ᵐ X ∂P_b,
      |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
          (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) -
        coxAsympInfo μ β_star β_star v| ≤
      err_b X + |tail_b X| + ε / 3 := by
    filter_upwards [ae_pi_mem_of_ae hS_ae b] with X hX
    have hsplit_info : coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) =
        coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
          (fun k ↦ inner ℝ (X k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1))
          (fun k ↦ (X k).1) +
        coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
          (fun k ↦ inner ℝ (X k).2 v) ((Ioi τ).indicator (fun _ ↦ 1))
          (fun k ↦ (X k).1) := by
      rw [coxWeightedInfo_def, coxWeightedInfo_def, coxWeightedInfo_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_mul]; congr 1
      by_cases hle : (X i).1 ≤ τ
      · simp [(hX i).1.le, hle, mem_Icc, mem_Ioi]
      · simp [hle, not_le.mp hle, mem_Icc, mem_Ioi]
    dsimp only [err_b, tail_b]
    rw [hsplit_info, mul_add]
    set A := (b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)
    set B := (b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) ((Ioi τ).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)
    set I_τ := ∫ x in Ioc (0 : ℝ) τ, (coxAsympRiskTwo μ_Z β_star β_star v x -
      (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)
    set I_inf := coxAsympInfo μ β_star β_star v
    have htri1 := abs_add_le ((A - I_τ) + (I_τ - I_inf)) B
    have htri2 := abs_add_le (A - I_τ) (I_τ - I_inf)
    have heq : (A + B) - I_inf = ((A - I_τ) + (I_τ - I_inf)) + B := by ring
    rw [heq]; linarith
  have hprob_split : P_b.real {X | ε ≤ |(b : ℝ)⁻¹ *
      coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) -
      coxAsympInfo μ β_star β_star v|} ≤
      P_b.real {X | ε / 3 ≤ err_b X} + P_b.real {X | ε / 3 ≤ |tail_b X|} := by
    have hsub : ∀ᵐ X ∂P_b, X ∈ {X | ε ≤ |(b : ℝ)⁻¹ *
        coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
          (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) -
        coxAsympInfo μ β_star β_star v|} →
        X ∈ {X | ε / 3 ≤ err_b X} ∪ {X | ε / 3 ≤ |tail_b X|} := by
      filter_upwards [hdecomp_ae] with X hX hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hmem ⊢
      by_contra hnot; push Not at hnot; linarith
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (measureReal_union_le _ _)
  let D_k : ℕ → (Fin b → ℝ × E) → Fin b → ℝ := fun k X i ↦
    (b : ℝ)⁻¹ * ∑ j : Fin b, g_k k (X i) (X j)
  let Q_err : (Fin b → ℝ × E) → ℝ := fun X ↦
    K_lip * (b : ℝ)⁻¹ * ∑ i : Fin b, (|D_k 0 X i| + |D_k 1 X i| + |D_k 2 X i|)
  let g_fn : ℝ → ℝ := fun x ↦
    if 0 ≤ x ∧ x ≤ τ then
      coxAsympRiskTwo μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x -
        (coxAsympRiskOne μ_Z β_star β_star v x / coxAsympRiskZero μ_Z β_star β_star x) ^ 2
    else 0
  let I_τ : ℝ := ∫ x in Ioc (0 : ℝ) τ, (coxAsympRiskTwo μ_Z β_star β_star v x -
    (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)
  let L_err : (Fin b → ℝ × E) → ℝ := fun X ↦ |(b : ℝ)⁻¹ * ∑ i : Fin b, g_fn (X i).1 - I_τ|
  have herr_le : ∀ᵐ X ∂P_b, err_b X ≤ Q_err X + L_err X :=
    (ae_pi_mem_of_ae hS_ae b).mono fun X hX ↦
      err_le_of_coxPH hC_nn hC hτ_pos hc_pos rfl hb1 hX
  have herr_prob : P_b.real {X | ε / 3 ≤ err_b X} ≤
      P_b.real {X | ε / 6 ≤ Q_err X} + P_b.real {X | ε / 6 ≤ L_err X} := by
    have hsub : ∀ᵐ X ∂P_b, X ∈ {X | ε / 3 ≤ err_b X} →
        X ∈ {X | ε / 6 ≤ Q_err X} ∪ {X | ε / 6 ≤ L_err X} := by
      filter_upwards [herr_le] with X hX hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hmem ⊢
      by_contra hnot; push Not at hnot; linarith
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (measureReal_union_le _ _)
  have hQ_prob : P_b.real {X | ε / 6 ≤ Q_err X} ≤ η / 3 :=
    Q_prob_le_of_coxPH hC_nn hC hε hK_pos rfl hg_meas hg_bdd hg_zero hb1 (hN₀ b hbN0)
  have hL_prob : P_b.real {X | ε / 6 ≤ L_err X} ≤ η / 3 :=
    L_prob_le_of_coxPH hC_nn hC hτ_pos hε hc_pos rfl rfl hb1 (hN₀ b hbN0)
  have htail_prob : P_b.real {X | ε / 3 ≤ |tail_b X|} < η / 3 :=
    tail_prob_le_of_coxPH hC_nn hC hτ_pos hε htail_lt hb1
  rw [Real.dist_eq, sub_zero]
  have hnonneg : 0 ≤ P_b.real {X | ε ≤ |(b : ℝ)⁻¹ *
      coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) -
      coxAsympInfo μ β_star β_star v|} := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hnonneg]
  have hstep1 : P_b.real {X | ε ≤ |(b : ℝ)⁻¹ *
      coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) -
      coxAsympInfo μ β_star β_star v|} ≤
      P_b.real {X | ε / 6 ≤ Q_err X} + P_b.real {X | ε / 6 ≤ L_err X} +
        P_b.real {X | ε / 3 ≤ |tail_b X|} :=
    hprob_split.trans (add_le_add herr_prob le_rfl)
  linarith

private lemma coxInfoQuadForm_prob_eq_canonical
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true) (b : ℕ)
    {obs : Ω → Fin b → ℝ × Bool × E}
    (hobs : HasLaw obs (Measure.pi fun _ : Fin b ↦ μ) P) (ε : ℝ) :
    let μ' : Measure (ℝ × E) := μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)
    let ν : Measure (ℝ × E) := ((μ'.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap
    let I_inf : ℝ := coxAsympInfo μ' β_star β_star v
    P.real {ω | ε ≤ |(b : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs ω k).1)
        (fun k ↦ (obs ω k).2.1) (fun k ↦ (obs ω k).2.2) β_star v - I_inf|} =
      (Measure.pi fun _ : Fin b ↦ ν).real {X : Fin b → ℝ × E | ε ≤
        |(b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
            (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) - I_inf|} := by
  intro μ' ν I_inf
  let proj : ℝ × Bool × E → ℝ × E := fun x ↦ (x.1, x.2.2)
  have hproj_meas : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hprob' : IsProbabilityMeasure μ' := ((isCoxPHLaw_def μ' μ₀ β_star).mp hph).1
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp hprob'
  have hlam_meas : Measurable (cumHazardFun μ₀) := by
    have heq : cumHazardFun μ₀ = fun t ↦ -Real.log (survivalFun μ₀ t) :=
      funext fun t ↦ cumHazardFun_def μ₀ t
    rw [heq]; exact (Real.measurable_log.comp (antitone_survivalFun μ₀).measurable).neg
  let ψ : ℝ × Bool × E → ℝ × E := fun x ↦ (cumHazardFun μ₀ x.1, x.2.2)
  have hψ_meas : Measurable ψ :=
    (hlam_meas.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hmap_ψ : μ.map ψ = ν := by
    have h1 : Measurable (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) :=
      (hlam_meas.comp measurable_fst).prodMk measurable_snd
    have hcomp : ψ = (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) ∘ proj := rfl
    rw [hcomp, ← Measure.map_map h1 hproj_meas]
    exact map_cumHazardFun_prod_of_isCoxPHLaw h₀ hph
  have hobs' : HasLaw (fun ω k ↦ proj (obs ω k)) (Measure.pi fun _ : Fin b ↦ μ') P := by
    have hm : Measurable (fun f : Fin b → ℝ × Bool × E ↦ fun k ↦ proj (f k)) :=
      measurable_pi_iff.mpr fun k ↦ hproj_meas.comp (measurable_pi_apply k)
    refine ⟨hm.comp_aemeasurable hobs.aemeasurable, ?_⟩
    change P.map ((fun f : Fin b → ℝ × Bool × E ↦ fun k ↦ proj (f k)) ∘ obs) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hobs.aemeasurable, hobs.map_eq]
    exact map_pi_comp_asymp hproj_meas b
  have hord := ae_order_iff_cumHazardFun_pi h₀ hph hobs'
  have hunc : ∀ᵐ ω ∂P, ∀ k : Fin b, (obs ω k).2.1 = true :=
    ae_of_ae_map hobs.aemeasurable (by
      rw [hobs.map_eq]
      exact ae_pi_mem_of_ae (S := {x : ℝ × Bool × E | x.2.1 = true}) huncens b)
  let G : (Fin b → ℝ × E) → ℝ := fun X ↦
    (b : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1)
  have hG_meas : Measurable G :=
    (measurable_coxWeightedInfo_pi b β_star v measurable_const).const_mul _
  have hΦ_meas : Measurable (fun f : Fin b → ℝ × Bool × E ↦ fun k ↦ ψ (f k)) :=
    measurable_pi_iff.mpr fun k ↦ hψ_meas.comp (measurable_pi_apply k)
  have hΦ_law : HasLaw (fun ω k ↦ ψ (obs ω k)) (Measure.pi fun _ : Fin b ↦ ν) P := by
    refine ⟨hΦ_meas.comp_aemeasurable hobs.aemeasurable, ?_⟩
    change P.map ((fun f : Fin b → ℝ × Bool × E ↦ fun k ↦ ψ (f k)) ∘ obs) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hobs.aemeasurable,
      hobs.map_eq, map_pi_comp_asymp hψ_meas b, hmap_ψ]
  have hae_set : ({ω | ε ≤ |(b : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs ω k).1)
      (fun k ↦ (obs ω k).2.1) (fun k ↦ (obs ω k).2.2) β_star v - I_inf|} : Set Ω) =ᵐ[P]
      (fun ω k ↦ ψ (obs ω k)) ⁻¹' {X : Fin b → ℝ × E | ε ≤ |G X - I_inf|} := by
    filter_upwards [hord, hunc] with ω hω_ord hω_unc
    simp only [mem_ofPred_eq, mem_preimage]
    have hδ : (fun k ↦ (obs ω k).2.1) = fun _ ↦ true := funext hω_unc
    rw [hδ, coxInfoQuadForm_congr_order hω_ord, ← coxWeightedInfo_one_eq_coxInfoQuadForm]
  have hmset : MeasurableSet {X : Fin b → ℝ × E | ε ≤ |G X - I_inf|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hG_meas.sub measurable_const))
  have hmeas_eq : P {ω | ε ≤ |(b : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs ω k).1)
      (fun k ↦ (obs ω k).2.1) (fun k ↦ (obs ω k).2.2) β_star v - I_inf|} =
      (Measure.pi fun _ : Fin b ↦ ν) {X : Fin b → ℝ × E | ε ≤ |G X - I_inf|} := by
    rw [measure_congr hae_set, ← Measure.map_apply_of_aemeasurable hΦ_law.aemeasurable hmset,
      hΦ_law.map_eq]
  exact congrArg ENNReal.toReal hmeas_eq

/-- Convergence in probability of the normalized Cox observed information quadratic form
`b⁻¹ I_b(β*)[v] →_P I_∞(β*)[v]` for i.i.d. uncensored proportional-hazards survival data under
`IsBaselineSurvival` and `IsCoxPHLaw` (Section 7, `secSynthetic`, `examplePH`, `eqPartialLik`). -/
theorem tendstoInMeasure_coxInfoQuadForm_of_isCoxPHLaw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    {obs : (n : ℕ) → Ω n → Fin (b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (b n) ↦ μ) (P n)) :
    let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤
        |(b n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star v - I_inf|}) atTop (𝓝 0) := by
  intro I_inf ε hε
  rw [show (fun n : ℕ ↦ (P n).real {ω | ε ≤ |(b n : ℝ)⁻¹ * coxInfoQuadForm
      (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)
      β_star v - I_inf|}) = fun n : ℕ ↦ (Measure.pi fun _ : Fin (b n) ↦
      (((μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)).map Prod.snd) ⊗ₘ
        coxExpKernel β_star).map Prod.swap).real {X : Fin (b n) → ℝ × E | ε ≤
      |(b n : ℝ)⁻¹ * coxWeightedInfo (fun k ↦ coxRelativeRisk β_star (X k).2)
        (fun k ↦ inner ℝ (X k).2 v) (fun _ ↦ 1) (fun k ↦ (X k).1) - I_inf|} from
    funext fun n ↦ coxInfoQuadForm_prob_eq_canonical h₀ hph huncens (b n) (hobs n) ε]
  exact (tendstoInMeasure_coxWeightedInfo_canonical (v := v) hph ε hε).comp hb

/-- Convergence in probability of the within-block observed information quadratic form
`(b n)⁻¹ I_{j_n}(β*)[v] →_P I_∞(β*)[v]` under random equal-block splitting (Section 7,
`secSynthetic`, `examplePH`, `eqPartialLik`). -/
theorem tendstoInMeasure_blockCoxInfoQuadForm_of_isCoxPHLaw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    {m b : ℕ → ℕ} (hb : Tendsto b atTop atTop) (j : (n : ℕ) → Fin (m n))
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (m n * b n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (Fin (m n * b n)))]
    {obs : (n : ℕ) → Ω n → Fin (m n * b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (m n * b n) ↦ μ) (P n))
    {π : (n : ℕ) → Ω n → Equiv.Perm (Fin (m n * b n))}
    (hπ : ∀ n, AEMeasurable (π n) (P n))
    (hindep : ∀ n, IndepFun (π n) (obs n) (P n)) :
    let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤
        |(b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star v - I_inf|})
        atTop (𝓝 0) := by
  have hproj_meas : Measurable (fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp
      ((isCoxPHLaw_def _ μ₀ β_star).mp hph).1
  have hblk_law : ∀ n, HasLaw (fun ω k ↦ obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k))
      (Measure.pi fun _ : Fin (b n) ↦ μ) (P n) := fun n ↦
    (measurePreserving_eval _ (j n)).hasLaw.comp
      (hasLaw_blockObs_of_random_split (hobs n) (hπ n) (hindep n))
  simp_rw [blockCoxInfoQuadForm_apply]
  exact tendstoInMeasure_coxInfoQuadForm_of_isCoxPHLaw h₀ hph huncens hb hblk_law

private lemma coxInfoQuadForm_meas_and_eq
    [SecondCountableTopology E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (m b : ℕ) (j : Fin m)
    [MeasurableSpace (Equiv.Perm (Fin (m * b)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m * b)))]
    {obs : Ω → Fin (m * b) → ℝ × Bool × E}
    (hobs : HasLaw obs (Measure.pi fun _ : Fin (m * b) ↦ μ) P)
    {π : Ω → Equiv.Perm (Fin (m * b))}
    (hπ : AEMeasurable π P) (hindep : IndepFun π obs P) :
    let I_j : Ω → ℝ := fun ω ↦
      blockCoxInfoQuadForm m b (π ω) (fun i ↦ (obs ω i).1)
        (fun i ↦ (obs ω i).2.1) (fun i ↦ (obs ω i).2.2) j β_star v
    let U_j : Ω → ℝ := fun ω ↦
      inner ℝ (blockCoxScore m b (π ω) (fun i ↦ (obs ω i).1)
        (fun i ↦ (obs ω i).2.1) (fun i ↦ (obs ω i).2.2) j β_star) v
    AEMeasurable I_j P ∧
    AEMeasurable (fun ω ↦ (√(I_j ω))⁻¹ * U_j ω) P ∧
    (0 < b → ∀ ω, 0 ≤ I_j ω ∧
      ∀ I_inf : ℝ, 0 < I_inf →
        (√(I_j ω))⁻¹ * U_j ω =
          ((√(I_inf * (b : ℝ)))⁻¹ * U_j ω) / √(((b : ℝ)⁻¹ * I_j ω) / I_inf)) := by
  intro I_j U_j
  have hproj_meas : Measurable (fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp
      ((isCoxPHLaw_def _ μ₀ β_star).mp hph).1
  have hblk_law := (measurePreserving_eval _ j).hasLaw.comp
    (hasLaw_blockObs_of_random_split hobs hπ hindep)
  have hmI : Measurable (fun x : Fin b → ℝ × Bool × E ↦
      coxInfoQuadForm (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β_star v) :=
    measurable_coxInfoQuadForm b β_star v
  have hmU : Measurable (fun x : Fin b → ℝ × Bool × E ↦
      inner ℝ (coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β_star) v) :=
    (continuous_id.inner continuous_const).measurable.comp (measurable_coxScore b β_star)
  refine ⟨(hmI.comp_aemeasurable hblk_law.aemeasurable).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Function.comp_apply, Function.eval, I_j, blockCoxInfoQuadForm_apply]),
    ((hmI.sqrt.inv.mul hmU).comp_aemeasurable hblk_law.aemeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, Function.eval, I_j, U_j, blockCoxInfoQuadForm_apply,
          blockCoxScore_apply, Pi.mul_apply, Pi.inv_apply]),
    fun hb ω ↦ ?_⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨by
    dsimp only [I_j]; rw [blockCoxInfoQuadForm_apply]; exact coxInfoQuadForm_nonneg _ _ _ _ _,
    fun I_inf hI_pos ↦ ?_⟩
  have h_mul : (I_inf * (b : ℝ)) * (((b : ℝ)⁻¹ * I_j ω) / I_inf) = I_j ω := by
    field_simp [hb_pos.ne', hI_pos.ne']
  have hsqrt_eq : √(I_j ω) = √(I_inf * (b : ℝ)) * √(((b : ℝ)⁻¹ * I_j ω) / I_inf) := by
    calc √(I_j ω) = √((I_inf * (b : ℝ)) * (((b : ℝ)⁻¹ * I_j ω) / I_inf)) := by rw [h_mul]
      _ = √(I_inf * (b : ℝ)) * √(((b : ℝ)⁻¹ * I_j ω) / I_inf) :=
          Real.sqrt_mul (mul_nonneg hI_pos.le hb_pos.le) _
  rw [hsqrt_eq, mul_inv, div_eq_mul_inv]; ring

private lemma tendstoInMeasure_coxInfoRatio_sqrt_sub_one
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ihat_n : (n : ℕ) → Ω n → ℝ} {I_inf : ℝ} (hI_pos : 0 < I_inf)
    (hIhat_nn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ Ihat_n n ω)
    (hinfo_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Ihat_n n ω - I_inf|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |√(Ihat_n n ω / I_inf) - 1|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hinfo_prob (ε * I_inf) (mul_pos hε hI_pos))
  filter_upwards [hIhat_nn] with n hn
  refine measureReal_mono (fun ω hmem ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hmem ⊢
  have hsqrt_le : |√(Ihat_n n ω / I_inf) - 1| ≤ |Ihat_n n ω / I_inf - 1| := by
    have h1 : |√(Ihat_n n ω / I_inf) - 1| * (√(Ihat_n n ω / I_inf) + 1) =
        |Ihat_n n ω / I_inf - 1| := by
      rw [← abs_of_pos (by positivity : 0 < √(Ihat_n n ω / I_inf) + 1), ← abs_mul]
      congr 1; nlinarith [Real.sq_sqrt (div_nonneg (hn ω) hI_pos.le)]
    nlinarith [abs_nonneg (√(Ihat_n n ω / I_inf) - 1), Real.sqrt_nonneg (Ihat_n n ω / I_inf)]
  have hmul_eq : |Ihat_n n ω / I_inf - 1| * I_inf = |Ihat_n n ω - I_inf| := by
    calc |Ihat_n n ω / I_inf - 1| * I_inf
        = |Ihat_n n ω / I_inf - 1| * |I_inf| := by rw [abs_of_pos hI_pos]
      _ = |(Ihat_n n ω / I_inf - 1) * I_inf| := (abs_mul _ _).symm
      _ = |Ihat_n n ω - I_inf| := by rw [sub_mul, div_mul_cancel₀ _ hI_pos.ne', one_mul]
  exact (mul_le_mul_of_nonneg_right (hmem.trans hsqrt_le) hI_pos.le).trans_eq hmul_eq

omit [OpensMeasurableSpace E] in
/-- Grounded Studentized block Cox partial-likelihood CLT and uniform probability integral
transform convergence: `I_{j_n}(β*)⁻¹/² ⟨S_{j_n}(β*), v⟩ →_d N(0, 1)` and
`Φ(I_{j_n}(β*)⁻¹/² ⟨S_{j_n}(β*), v⟩) →_d Uniform(0, 1)` (Section 7, `secSynthetic`,
`examplePH`, `eqPartialLik`). -/
theorem tendstoInDistribution_blockCoxScore_studentized_of_isCoxPHLaw
    [SecondCountableTopology E] [BorelSpace E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnonconst : ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {m b : ℕ → ℕ} (hb : Tendsto b atTop atTop) (j : (n : ℕ) → Fin (m n))
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (m n * b n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (Fin (m n * b n)))]
    {obs : (n : ℕ) → Ω n → Fin (m n * b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (m n * b n) ↦ μ) (P n))
    {π : (n : ℕ) → Ω n → Equiv.Perm (Fin (m n * b n))}
    (hπ : ∀ n, AEMeasurable (π n) (P n))
    (hindep : ∀ n, IndepFun (π n) (obs n) (P n)) :
    let T_stud : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      (√(blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star v))⁻¹ *
        inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star) v
    TendstoInDistribution T_stud atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω ↦ cdf (gaussianReal 0 1) (T_stud n ω))
      atTop (id : ℝ → ℝ) P (uniformMeasure 0 1) := by
  intro T_stud
  let proj : ℝ × Bool × E → ℝ × E := fun x ↦ (x.1, x.2.2)
  have hproj_meas : Measurable proj :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp
      ((isCoxPHLaw_def _ μ₀ β_star).mp hph).1
  set I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
  have hI_pos : 0 < I_inf := by
    rw [coxAsympInfo_pos_iff hph β_star v]
    have hmap_snd : (μ.map proj).map Prod.snd = μ.map fun x : ℝ × Bool × E ↦ x.2.2 := by
      rw [Measure.map_map measurable_snd hproj_meas]; rfl
    rwa [hmap_snd]
  have hclt := (tendstoInDistribution_blockCoxScore_of_isCoxPHLaw h₀ hph huncens hnonconst hb j
    hobs hπ hindep).1
  have hinfo_prob :=
    tendstoInMeasure_blockCoxInfoQuadForm_of_isCoxPHLaw (v := v) h₀ hph huncens hb j hobs hπ hindep
  have hprep := fun n ↦ coxInfoQuadForm_meas_and_eq hph (m n) (b n) (j n)
    (hobs n) (hπ n) (hindep n) (v := v)
  let X_n : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (√(I_inf * (b n : ℝ)))⁻¹ *
      inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
        (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star) v
  let Ihat_n : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
      (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star v
  let S_n : (n : ℕ) → Ω n → ℝ := fun n ω ↦ √(Ihat_n n ω / I_inf)
  have hS_aem : ∀ n, AEMeasurable (S_n n) (P n) := fun n ↦
    (((hprep n).1.const_mul _).div_const _).sqrt
  have hIhat_nn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ Ihat_n n ω :=
    (hb.eventually (eventually_ge_atTop 1)).mono fun n hn ω ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ((hprep n).2.2 hn ω).1
  have hS_lim := tendstoInMeasure_coxInfoRatio_sqrt_sub_one hI_pos hIhat_nn hinfo_prob
  have hZ1 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rw [hv1]; exact HasLaw.id
  have hslut := tendstoInDistribution_div_gaussianReal_std zero_lt_one hclt
    hZ1 (HasLaw.id (μ := gaussianReal 0 1)) hS_aem hS_lim
  have hT_eq : ∀ᶠ n in atTop, T_stud n =ᵐ[P n] fun ω ↦ X_n n ω / S_n n ω := by
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    exact Filter.Eventually.of_forall fun ω ↦ ((hprep n).2.2 hn ω).2 I_inf hI_pos
  have hT_dist : TendstoInDistribution T_stud atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine ⟨fun n ↦ (hprep n).2.1, aemeasurable_id, ?_⟩
    exact hslut.tendsto.congr'
      (by
        filter_upwards [hT_eq] with n hn
        exact Subtype.ext (Measure.map_congr hn).symm)
  exact ⟨hT_dist, tendstoInDistribution_cdf_gaussianReal_uniformMeasure
    (HasLaw.id (μ := gaussianReal 0 1)) hT_dist⟩

end ObservedInfoConvergence
end Papers.arxiv_2603_27718
