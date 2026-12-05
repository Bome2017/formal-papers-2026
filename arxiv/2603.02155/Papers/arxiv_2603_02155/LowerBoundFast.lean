module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02155.AuxiliaryLemmas
public import Papers.arxiv_2603_02155.HypercubeSeparation
public import Papers.arxiv_2603_02155.UniformPrior
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minimax Regret Lower Bound in the High-Regularization Regime (Section 5 & Appendix B.2)

This module formalizes Theorem 5.3 and Appendix B.2 (Step 2) of
`arXiv:2603.02155v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_02155.clampCube`,
  `Papers.arxiv_2603_02155.measurable_integral_trajMeasure_gaussian`,
  `Papers.arxiv_2603_02155.abs_integral_trajMeasure_gaussian_le`: coordinatewise cube clamping
  and measurable Gaussian trajectory expectations.
- `Papers.arxiv_2603_02155.step_assouad_subOptGap_ge`,
  `Papers.arxiv_2603_02155.step_fastCubePrior_subOptGap_ge`: per-round Assouad + Jensen and
  uniform cube-prior lower bounds.
- `Papers.arxiv_2603_02155.c_fast`, `Papers.arxiv_2603_02155.thm_lowerbound_fast`,
  `Papers.arxiv_2603_02155.thm_lowerbound_fast_very_high_reg`,
  `Papers.arxiv_2603_02155.thm_lowerbound_fast_unbounded`: Theorem 5.3 across $[0, 1]$-bounded
  ($1 \le \eta \le \sqrt{T / K}$ and $0 < \eta \le 1$, $T \ge 4 K$) and general Gaussian regimes.
- `Papers.arxiv_2603_02155.not_forall_eta_fast_lower_bound_bounded`: $[0, 1]$-bounded small-$\eta$
  counterexample.

## Source correspondence

- Theorem 5.3 (`\label{thm:lowerbound-fast}`, `main.tex:456-458`) and Appendix B.2 (Step 2,
  `main.tex:958-993`):
  `step_assouad_subOptGap_ge`, `step_fastCubePrior_subOptGap_ge`, `c_fast`, `thm_lowerbound_fast`,
  `thm_lowerbound_fast_very_high_reg`, `thm_lowerbound_fast_unbounded`.

## Formalization Notes

- For $0 < \eta < 4 \log 2$, the proof's choice $\alpha = 2 \eta^{-1} \log 2 > 1 / 2$ exits $[0, 1]$
  and `constBanditAlg` achieves expected regret $\le \eta T / 8$
  (`not_forall_eta_fast_lower_bound_bounded`). Restricting $[0, 1]$-bounded bandits to
  $1 \le \eta \le \sqrt{T / K}$ (`thm_lowerbound_fast`), or taking $0 < \eta \le 1, T \ge 4 K$
  (`thm_lowerbound_fast_very_high_reg`), repairs the bound. See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Coordinatewise cube clamping and measurable trajectory expectations -/

/-- Coordinatewise projection of $u : S \to \mathbb{R}$ onto $[-\alpha, \alpha]^S$. -/
def clampCube {S : Type*} (α : ℝ) (u : S → ℝ) : S → ℝ := fun i ↦ min (max (u i) (-α)) α

lemma clampCube_def {S : Type*} (α : ℝ) (u : S → ℝ) :
    clampCube α u = fun i ↦ min (max (u i) (-α)) α := by rfl

@[simp]
lemma clampCube_apply {S : Type*} (α : ℝ) (u : S → ℝ) (i : S) :
    clampCube α u i = min (max (u i) (-α)) α := by rfl

/-- When $\alpha \ge 0$, every coordinate of `clampCube α u` lies in $[-\alpha, \alpha]$. -/
theorem clampCube_mem_Icc {S : Type*} {α : ℝ} (hα : 0 ≤ α) (u : S → ℝ) (i : S) :
    clampCube α u i ∈ Set.Icc (-α) α :=
  ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

/-- `clampCube α` fixes every vector $u \in [-\alpha, \alpha]^S$. -/
@[simp]
theorem clampCube_of_mem_Icc {S : Type*} {α : ℝ} {u : S → ℝ}
    (hu : ∀ i : S, u i ∈ Set.Icc (-α) α) : clampCube α u = u := by
  funext i; rw [clampCube_apply, max_eq_left (hu i).1, min_eq_left (hu i).2]

private lemma measurable_clampCube {S : Type*} (α : ℝ) :
    Measurable (clampCube α : (S → ℝ) → (S → ℝ)) :=
  Measurable.of_eval fun i ↦ ((measurable_pi_apply i).max measurable_const).min measurable_const

private lemma integrable_of_measurable_bdd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable (max B 0)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hB ω).trans (le_max_left B 0))

private lemma abs_integral_le_max_of_bdd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) : |∫ ω, f ω ∂μ| ≤ max B 0 := by
  have hint := integrable_of_measurable_bdd μ hf.norm fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact (hB ω).trans (le_max_left B 0)
  refine (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm f).trans ?_)
  exact (integral_mono hint (integrable_const _) fun ω ↦ by
    rw [Real.norm_eq_abs]; exact (hB ω).trans (le_max_left B 0)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

/-- Uniform absolute-value bound for expectations of bounded jointly measurable functionals under
parameter-dependent Gaussian bandit trajectory measures. -/
theorem abs_integral_trajMeasure_gaussian_le {S A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (rOf : (S → ℝ) → A → ℝ) (alg : BanditAlg A) (s : ℕ)
    {F : ((S → ℝ) × Hist A s) → ℝ} (hF_meas : Measurable F) {B : ℝ}
    (hF_bdd : ∀ u h, |F (u, h)| ≤ B) (u : S → ℝ) :
    |∫ h, F (u, h) ∂(trajMeasure (gaussianBanditEnv (rOf u)) alg s)| ≤ max B 0 :=
  abs_integral_le_max_of_bdd _ (hF_meas.comp (measurable_const.prodMk measurable_id)) (hF_bdd u)

/-- Measurability of $u \mapsto \int F(u, h)\,d\mathbb{P}_{r(u), \mathrm{alg}}^{(s)}(h)$ for any
measurable reward family $u \mapsto r(u)$ and bounded jointly measurable trajectory functional. -/
theorem measurable_integral_trajMeasure_gaussian {S A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {rOf : (S → ℝ) → A → ℝ}
    (hrOf : ∀ a : A, Measurable (fun u : S → ℝ ↦ rOf u a)) (alg : BanditAlg A) :
    ∀ (s : ℕ) {F : ((S → ℝ) × Hist A s) → ℝ} (_ : Measurable F)
      (_ : ∃ B : ℝ, ∀ u h, |F (u, h)| ≤ B),
      Measurable (fun u : S → ℝ ↦
        ∫ h, F (u, h) ∂(trajMeasure (gaussianBanditEnv (rOf u)) alg s))
  | 0, F, hF_meas, _ => by
      have hcongr : (fun u : S → ℝ ↦
          ∫ h, F (u, h) ∂(trajMeasure (gaussianBanditEnv (rOf u)) alg 0)) =
          fun u ↦ F (u, Fin.elim0) := funext fun u ↦ by
        have hconst : (fun h : Hist A 0 ↦ F (u, h)) = fun _ ↦ F (u, Fin.elim0) :=
          funext fun h ↦ congrArg (fun x ↦ F (u, x)) (funext fun i ↦ i.elim0)
        rw [hconst, integral_const, probReal_univ, one_smul]
      rw [hcongr]; exact hF_meas.comp (measurable_id.prodMk measurable_const)
  | s + 1, F, hF_meas, ⟨B, hF_bdd⟩ => by
      let G : ((S → ℝ) × Hist A s) → ℝ := fun p ↦
        ∫ z, F (p.1, histSnocEquiv A s (p.2, z))
          ∂(stepKernel (gaussianBanditEnv (rOf p.1)) alg s p.2)
      have hstep_eq : ∀ u : S → ℝ,
          ∫ ω, F (u, ω) ∂(trajMeasure (gaussianBanditEnv (rOf u)) alg (s + 1)) =
            ∫ h, G (u, h) ∂(trajMeasure (gaussianBanditEnv (rOf u)) alg s) := fun u ↦ by
        have hm_u : Measurable (fun ω : Hist A (s + 1) ↦ F (u, ω)) :=
          hF_meas.comp (measurable_const.prodMk measurable_id)
        have hint_u : Integrable (fun p : Hist A s × (A × ℝ) ↦ F (u, histSnocEquiv A s p))
            ((trajMeasure (gaussianBanditEnv (rOf u)) alg s) ⊗ₘ
              (stepKernel (gaussianBanditEnv (rOf u)) alg s)) :=
          integrable_of_measurable_bdd _
            (hm_u.comp (histSnocEquiv A s).measurable) fun _ ↦ hF_bdd u _
        rw [trajMeasure_succ, integral_map (histSnocEquiv A s).measurable.aemeasurable
          hm_u.aestronglyMeasurable, Measure.integral_compProd hint_u]
      have hG_bdd : ∀ u h, |G (u, h)| ≤ max B 0 := fun u h ↦ by
        have : IsProbabilityMeasure (stepKernel (gaussianBanditEnv (rOf u)) alg s h) :=
          IsMarkovKernel.isProbabilityMeasure h
        exact abs_integral_le_max_of_bdd _ (hF_meas.comp (measurable_const.prodMk
          ((histSnocEquiv A s).measurable.comp (measurable_const.prodMk measurable_id))))
          fun _ ↦ hF_bdd u _
      have hG_eq : G = fun p : (S → ℝ) × Hist A s ↦
          ∑ a : A, (alg.policy s p.2 a).toReal *
            ∫ z, F (p.1, histSnocEquiv A s (p.2, (a, z + rOf p.1 a))) ∂(gaussianReal 0 1) := by
        funext p
        have hm_z : Measurable (fun z : A × ℝ ↦ F (p.1, histSnocEquiv A s (p.2, z))) :=
          hF_meas.comp (measurable_const.prodMk
            ((histSnocEquiv A s).measurable.comp (measurable_const.prodMk measurable_id)))
        have hint_a : ∀ a : A, Integrable (fun y : ℝ ↦ F (p.1, histSnocEquiv A s (p.2, (a, y))))
            ((gaussianBanditEnv (rOf p.1)).rewardLaw a) := fun a ↦
          integrable_of_measurable_bdd _
            (hm_z.comp (measurable_const.prodMk measurable_id)) fun _ ↦ hF_bdd p.1 _
        dsimp only [G]
        rw [integral_stepKernel (gaussianBanditEnv (rOf p.1)) alg s p.2 hm_z hint_a]
        refine Finset.sum_congr rfl fun a _ ↦ congrArg ((alg.policy s p.2 a).toReal * ·) ?_
        have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ z + rOf p.1 a) =
            gaussianReal (rOf p.1 a) 1 := by
          simpa using gaussianReal_map_add_const (μ := 0) (v := 1) (rOf p.1 a)
        let ga : ℝ → ℝ := fun y ↦ F (p.1, histSnocEquiv A s (p.2, (a, y)))
        have hga : Measurable ga := hm_z.comp (measurable_const.prodMk measurable_id)
        change ∫ y, ga y ∂((gaussianBanditEnv (rOf p.1)).rewardLaw a) =
          ∫ z, ga (z + rOf p.1 a) ∂(gaussianReal 0 1)
        rw [gaussianBanditEnv_rewardLaw, ← hmap,
          integral_map (measurable_add_const _).aemeasurable hga.aestronglyMeasurable]
      have hG_meas : Measurable G := by
        rw [hG_eq]
        refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
        have hpol : Measurable (fun p : (S → ℝ) × Hist A s ↦ (alg.policy s p.2 a).toReal) :=
          ENNReal.measurable_toReal.comp ((alg.measurable_policy s a).comp measurable_snd)
        have hΦ : Measurable (fun q : ((S → ℝ) × Hist A s) × ℝ ↦
            F (q.1.1, histSnocEquiv A s (q.1.2, (a, q.2 + rOf q.1.1 a)))) := by
          have hu : Measurable (fun q : ((S → ℝ) × Hist A s) × ℝ ↦ q.1.1) :=
            measurable_fst.comp measurable_fst
          have hh : Measurable (fun q : ((S → ℝ) × Hist A s) × ℝ ↦ q.1.2) :=
            measurable_snd.comp measurable_fst
          exact hF_meas.comp (hu.prodMk ((histSnocEquiv A s).measurable.comp
            (hh.prodMk (measurable_const.prodMk (measurable_snd.add ((hrOf a).comp hu))))))
        exact hpol.mul hΦ.stronglyMeasurable.integral_prod_right'.measurable
      simp_rw [hstep_eq]
      exact measurable_integral_trajMeasure_gaussian hrOf alg s hG_meas ⟨max B 0, hG_bdd⟩

private lemma measurable_fastBaseReward_clampCube {A : Type*} [DecidableEq A]
    (S : Finset A) (α : ℝ) (a : A) :
    Measurable (fun u : S → ℝ ↦ fastBaseReward S α (clampCube α u) a) := by
  by_cases ha : a ∈ S
  · simp_rw [fastBaseReward_of_mem S α _ ha]
    exact measurable_const.add ((measurable_pi_apply (⟨a, ha⟩ : S)).comp (measurable_clampCube α))
  · simp_rw [fastBaseReward_of_notMem S α _ ha]; exact measurable_const

private lemma measurable_subOptGap_param {S A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {rOf : (S → ℝ) → A → ℝ}
    (hrOf : ∀ a : A, Measurable (fun u : S → ℝ ↦ rOf u a)) {η : ℝ} (hη : 0 < η)
    (πref : PMF A) (alg : BanditAlg A) (s : ℕ) :
    Measurable (fun p : (S → ℝ) × Hist A s ↦ subOptGap (rOf p.1) η πref (alg.policy s p.2)) := by
  have hrew : (fun p : (S → ℝ) × Hist A s ↦ subOptGap (rOf p.1) η πref (alg.policy s p.2)) =
      fun p ↦ subOptGap 0 η πref (alg.policy s p.2) +
        (η⁻¹ * Real.log (gibbsPartition πref η (rOf p.1)) -
          klObjective 0 η πref (gibbsPolicy πref η 0)) -
        ∑ a : A, (alg.policy s p.2 a).toReal * rOf p.1 a := funext fun p ↦ by
    rw [subOptGap_def, subOptGap_def, klObjective_gibbsPolicy (rOf p.1) hη πref,
      klObjective_def (rOf p.1) η πref (alg.policy s p.2),
      klObjective_def 0 η πref (alg.policy s p.2)]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]; ring
  rw [hrew]
  have hmZ : Measurable (fun p : (S → ℝ) × Hist A s ↦ gibbsPartition πref η (rOf p.1)) := by
    simp_rw [gibbsPartition_def]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul ((hrOf a).comp measurable_fst)))
  have hm_lin : Measurable (fun p : (S → ℝ) × Hist A s ↦
      ∑ a : A, (alg.policy s p.2 a).toReal * rOf p.1 a) :=
    Finset.measurable_sum Finset.univ fun a _ ↦
      (ENNReal.measurable_toReal.comp ((alg.measurable_policy s a).comp measurable_snd)).mul
        ((hrOf a).comp measurable_fst)
  exact (((measurable_subOptGap_policy 0 η πref alg s).comp measurable_snd).add
    ((measurable_const.mul (Real.measurable_log.comp hmZ)).sub measurable_const)).sub hm_lin

private lemma abs_subOptGap_fastBaseReward_clampCube_le {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] (S : Finset A)
    {η α : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (u : S → ℝ) (π : PMF A) :
    |subOptGap (fastBaseReward S α (clampCube α u)) η (PMF.uniformFintype A) π| ≤
      2 * α + η⁻¹ * Real.log (Fintype.card A : ℝ) := by
  let r := fastBaseReward S α (clampCube α u)
  let πref := PMF.uniformFintype A
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : π.support ⊆ πref.support := by
    rw [PMF.support_uniformFintype]; exact Set.subset_univ _
  rw [abs_of_nonneg (subOptGap_nonneg r hη hsub), subOptGap_def,
    klObjective_gibbsPolicy r hη πref, klObjective_def]
  have hr_mem : ∀ a : A, r a ∈ Set.Icc (1 / 2 - α) (1 / 2 + α) := fun a ↦ by
    by_cases ha : a ∈ S
    · have hc := clampCube_mem_Icc hα u ⟨a, ha⟩
      simp only [r, fastBaseReward_of_mem S α _ ha, Set.mem_Icc]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · simp only [r, fastBaseReward_of_notMem S α _ ha, Set.mem_Icc]; exact ⟨by linarith, le_rfl⟩
  have hZ_le : gibbsPartition πref η r ≤ Real.exp (η * (1 / 2 + α)) := by
    rw [gibbsPartition_def]
    exact (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr_mem a).2 hη.le))
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul])
  have hopt_le : η⁻¹ * Real.log (gibbsPartition πref η r) ≤ 1 / 2 + α :=
    (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (gibbsPartition_pos πref η r) hZ_le).trans_eq (Real.log_exp _))
      (inv_nonneg.mpr hη.le)).trans_eq (inv_mul_cancel_left₀ hη.ne' _)
  have hrew_ge : 1 / 2 - α ≤ ∑ a : A, (π a).toReal * r a :=
    (show 1 / 2 - α = ∑ a : A, (π a).toReal * (1 / 2 - α) by
      rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]).trans_le
      (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hr_mem a).1 ENNReal.toReal_nonneg)
  have hkl_le : (klDiv π.toMeasure πref.toMeasure).toReal ≤ Real.log (Fintype.card A : ℝ) := by
    rw [toReal_klDiv_pmf_eq_sum hsub]
    refine (Finset.sum_le_sum (g := fun a ↦ (π a).toReal * Real.log (Fintype.card A : ℝ))
      fun a _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul])
    by_cases hpa : π a = 0
    · simp [hpa]
    · have hp_pos : 0 < (π a).toReal := ENNReal.toReal_pos hpa (π.apply_ne_top a)
      have hp_le1 : (π a).toReal ≤ 1 := by
        linarith [sum_toReal_pmf π, Finset.single_le_sum (f := fun b ↦ (π b).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)]
      have href : (πref a).toReal = (Fintype.card A : ℝ)⁻¹ := by
        rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [href, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos hp_pos hK_pos) (by nlinarith)) hp_pos.le
  linarith [mul_le_mul_of_nonneg_left hkl_le (inv_nonneg.mpr hη.le)]

private lemma measurable_and_bdd_step_fastBaseReward {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] (S : Finset A)
    {η α : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (alg : BanditAlg A) (s : ℕ) :
    let g : (S → ℝ) → ℝ := fun u ↦
      ∫ h, subOptGap (fastBaseReward S α (clampCube α u)) η (PMF.uniformFintype A) (alg.policy s h)
        ∂(trajMeasure (gaussianBanditEnv (fastBaseReward S α (clampCube α u))) alg s)
    Measurable g ∧ ∃ B : ℝ, ∀ u : S → ℝ, |g u| ≤ B := by
  intro g
  let rOf : (S → ℝ) → A → ℝ := fun u ↦ fastBaseReward S α (clampCube α u)
  let F : ((S → ℝ) × Hist A s) → ℝ :=
    fun p ↦ subOptGap (rOf p.1) η (PMF.uniformFintype A) (alg.policy s p.2)
  have hrOf := measurable_fastBaseReward_clampCube S α
  have hF_meas := measurable_subOptGap_param hrOf hη (PMF.uniformFintype A) alg s
  let B : ℝ := 2 * α + η⁻¹ * Real.log (Fintype.card A : ℝ)
  have hF_bdd : ∀ u h, |F (u, h)| ≤ B := fun u h ↦
    abs_subOptGap_fastBaseReward_clampCube_le S hη hα u (alg.policy s h)
  exact ⟨measurable_integral_trajMeasure_gaussian hrOf alg s hF_meas ⟨B, hF_bdd⟩,
    max B 0, abs_integral_trajMeasure_gaussian_le rOf alg s hF_meas hF_bdd⟩

/-! ### Per-round Assouad + Jensen and uniform cube-prior lower bounds -/

/-- Per-round Assouad + Jensen lower bound at a fixed shift vector $x \in [-\alpha + \delta,
\alpha - \delta]^S$: averaging the round-$(s+1)$ expected suboptimality gap uniformly over hypercube
perturbations $\mu \in \mathrm{Bool}^S$ incurs at least
$\frac{1}{96 \exp(2\eta\alpha)} \eta \delta^2 \exp(-2 s \delta^2 / |S|)$. -/
theorem step_assouad_subOptGap_ge {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {S : Finset A}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card A)
    (hS3 : Fintype.card A ≤ 3 * S.card) {x : S → ℝ} {η α δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hδα : δ ≤ α) (hx : ∀ i : S, |x i| ≤ α - δ)
    (alg : BanditAlg A) (s : ℕ) :
    ((1 / (96 * Real.exp (2 * η * α))) * (η * δ ^ 2) *
        Real.exp (-(2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ)))) ≤
      (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ μ : S → Bool,
          ∫ h, subOptGap (fastHardReward S x α δ μ) η (PMF.uniformFintype A) (alg.policy s h)
            ∂(trajMeasure (gaussianBanditEnv (fastHardReward S x α δ μ)) alg s) := by
  let K : ℝ := Fintype.card A
  let V : ℝ := Fintype.card (S → Bool)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS1
  let r : (S → Bool) → A → ℝ := fastHardReward S x α δ
  let P : (S → Bool) → Measure (Hist A s) := fun ν ↦ trajMeasure (gaussianBanditEnv (r ν)) alg s
  let c : ℝ := (η * δ ^ 2) / (4 * K * Real.exp (2 * η * α))
  have hassouad := assouad_lemma (S := S) (P := P) (r := r)
    (L := fun (p : PMF A) (rw : A → ℝ) ↦ subOptGap rw η (PMF.uniformFintype A) p)
    (hatπ := alg.policy s) (c := c) (by dsimp [c]; positivity)
    (fun ν ↦ measurable_subOptGap_policy (r ν) η (PMF.uniformFintype A) alg s)
    (fun ν ↦ integrable_subOptGap_policy (r ν) η (PMF.uniformFintype A) alg s (P ν))
    (fun μ lam p ↦ (le_of_eq (by dsimp [c, K]; ring)).trans
      (fast_hypercube_subOptGap_add_ge hS2 hη hδ hδα hx μ lam p))
    (fun μ lam _ ↦ klDiv_trajMeasure_gaussian_ne_top (r μ) (r lam) alg s)
  let Ntot : ℝ := (S.card : ℝ) * V
  have hNtot_pos : 0 < Ntot := mul_pos hS_pos hV_pos
  let d : S × (S → Bool) → ℝ := fun q ↦
    (klDiv (P q.2) (P (Function.update q.2 q.1 (!q.2 q.1)))).toReal
  have hjensen := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset (S × (S → Bool)))) (w := fun _ ↦ 1 / Ntot) (p := fun q ↦ -d q)
    (fun _ _ ↦ by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul]
      dsimp [Ntot, V]; push_cast; exact mul_one_div_cancel hNtot_pos.ne')
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hd_sum_le : (∑ q : S × (S → Bool), d q) ≤ V * (2 * (s : ℝ) * δ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact (Finset.sum_le_sum fun μ _ ↦
      sum_flip_toReal_klDiv_trajMeasure_fastHardReward_le S x α δ μ alg s).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hexp_arg : -(2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ)) ≤
      (1 / Ntot) * ∑ q : S × (S → Bool), -d q := by
    rw [Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_left hd_sum_le (by positivity)).trans_eq ?_
    dsimp [Ntot]; field_simp [hS_pos.ne', hV_pos.ne']
  have hexp_sum_ge : Ntot * Real.exp (-(2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ))) ≤
      ∑ j : S, ∑ μ : S → Bool, Real.exp (-d (j, μ)) := by
    have h1 := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_arg).trans hjensen) hNtot_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hNtot_pos.ne', one_mul, Fintype.sum_prod_type] at h1
  have hSK : K ≤ 3 * (S.card : ℝ) := by dsimp [K]; exact_mod_cast hS3
  have hcoeff_le : (1 / (96 * Real.exp (2 * η * α))) * (η * δ ^ 2) ≤ (c / (8 * V)) * Ntot := by
    have hrew : (c / (8 * V)) * Ntot =
        ((S.card : ℝ) / (32 * K * Real.exp (2 * η * α))) * (η * δ ^ 2) := by
      dsimp [c, Ntot]; field_simp [hK_pos.ne', hV_pos.ne', (Real.exp_pos (2 * η * α)).ne']; ring
    rw [hrew]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.exp_pos (2 * η * α)]
  refine (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hexp_sum_ge (by dsimp [c]; positivity)).trans hassouad

/-- Per-round continuous uniform Bayes prior lower bound: whenever $\sqrt{|S| / (s + 1)} \le \alpha$
and $\eta > 0$, integrating the round-$(s+1)$ expected suboptimality gap over
$u \sim \mathrm{fastCubePrior}(S, \alpha)$ yields at least
$\frac{\mathrm{e}^{-2}}{1152 \exp(2\eta\alpha)} \frac{\eta |A|}{s + 1}$. -/
theorem step_fastCubePrior_subOptGap_ge {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {S : Finset A}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card A)
    (hS3 : Fintype.card A ≤ 3 * S.card) {η α : ℝ} (hη : 0 < η)
    (alg : BanditAlg A) {s : ℕ}
    (hsα : Real.sqrt ((S.card : ℝ) / ((s : ℝ) + 1)) ≤ α) :
    ((Real.exp (-2) / (1152 * Real.exp (2 * η * α))) *
        (η * (Fintype.card A : ℝ) / ((s : ℝ) + 1))) ≤
      ∫ u, (∫ h, subOptGap (fastBaseReward S α (clampCube α u)) η (PMF.uniformFintype A)
          (alg.policy s h)
        ∂(trajMeasure (gaussianBanditEnv (fastBaseReward S α (clampCube α u))) alg s))
        ∂(fastCubePrior S α) := by
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS1
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  let δmax : ℝ := Real.sqrt ((S.card : ℝ) / ((s : ℝ) + 1))
  have hδmax_pos : 0 < δmax := Real.sqrt_pos.mpr (div_pos hS_pos hs1_pos)
  obtain ⟨N, δ, hN, hδ_pos, hα_eq, hδ_lo, hδ_hi⟩ := exists_fastShiftPrior_step hδmax_pos hsα
  obtain ⟨hg_meas, hg_bdd⟩ :=
    measurable_and_bdd_step_fastBaseReward S hη (hδmax_pos.trans_le hsα).le alg s
  refine le_integral_fastCubePrior_of_avg_shift_ge hδ_pos hN hα_eq hg_meas hg_bdd fun x hx ↦ ?_
  have hshift_eq : ∀ μ : S → Bool,
      fastBaseReward S α (clampCube α (fun i ↦ x i + if μ i then δ else -δ)) =
        fastHardReward S x α δ μ := fun μ ↦ by
    have hmem : ∀ i : S, (x i + if μ i then δ else -δ) ∈ Set.Icc (-α) α := fun i ↦ by
      rcases abs_le.mp (hx i) with ⟨hlo, hhi⟩
      cases μ i <;> simp <;> constructor <;> linarith
    rw [clampCube_of_mem_Icc hmem, ← fastHardReward_eq_fastBaseReward]
  simp_rw [hshift_eq]
  refine le_trans ?_ (step_assouad_subOptGap_ge hS1 hS2 hS3 hη hδ_pos (hδ_hi.trans hsα) hx alg s)
  have hδmax_sq : δmax ^ 2 = (S.card : ℝ) / ((s : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hδ_sq_le : δ ^ 2 ≤ (S.card : ℝ) / ((s : ℝ) + 1) :=
    (pow_le_pow_left₀ hδ_pos.le hδ_hi 2).trans_eq hδmax_sq
  have hδ_sq_ge : (Fintype.card A : ℝ) / (12 * ((s : ℝ) + 1)) ≤ δ ^ 2 := by
    have hSK : (Fintype.card A : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hS3
    have h1 : (S.card : ℝ) / (4 * ((s : ℝ) + 1)) ≤ δ ^ 2 :=
      (le_of_eq (by rw [div_pow, hδmax_sq]; field_simp [hs1_pos.ne']; ring)).trans
        (pow_le_pow_left₀ (by positivity) hδ_lo 2)
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hexp_ge : Real.exp (-2) ≤ Real.exp (-(2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [div_le_iff₀ hS_pos]
    have h1 := mul_le_mul_of_nonneg_left hδ_sq_le (show 0 ≤ 2 * (s : ℝ) by positivity)
    have h2 : 2 * (s : ℝ) * ((S.card : ℝ) / ((s : ℝ) + 1)) ≤ 2 * (S.card : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hs1_pos]; nlinarith
    exact h1.trans h2
  calc (Real.exp (-2) / (1152 * Real.exp (2 * η * α))) *
          (η * (Fintype.card A : ℝ) / ((s : ℝ) + 1))
      = (1 / (96 * Real.exp (2 * η * α))) *
          (η * ((Fintype.card A : ℝ) / (12 * ((s : ℝ) + 1)))) * Real.exp (-2) := by
        field_simp [(Real.exp_pos (2 * η * α)).ne', hs1_pos.ne']; ring
    _ ≤ (1 / (96 * Real.exp (2 * η * α))) * (η * δ ^ 2) *
          Real.exp (-(2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_sq_ge hη.le) (by positivity))
          hexp_ge (Real.exp_nonneg _) (by positivity)

/-! ### Harmonic tail lower bound and Theorem 5.3 -/

private lemma log_div_le_sum_Icc_inv {m T : ℕ} (hm : 1 ≤ m) (hmT : m ≤ T) :
    Real.log (((T : ℝ) + 1) / (m : ℝ)) ≤ ∑ t ∈ Finset.Icc m T, (1 : ℝ) / (t : ℝ) := by
  induction T with
  | zero => omega
  | succ n ih =>
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hstep : Real.log (((n + 1 : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
          (by push_cast; field_simp [hn1_pos.ne']; ring)
      rcases Nat.of_le_succ hmT with hmn | rfl
      · have hins : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have hmul : (((n + 1 : ℕ) : ℝ) + 1) / (m : ℝ) =
            (((n : ℝ) + 1) / (m : ℝ)) * ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm_pos.ne', hn1_pos.ne']
        rw [hmul, Real.log_mul (by positivity) (by positivity)]
        linarith [ih hmn]
      · simp only [Finset.Icc_self, Finset.sum_singleton]; exact hstep

/-- Universal positive constant $c_{\mathrm{fast}} = \mathrm{e}^{-3} / 5760$ in the
high-regularization minimax regret lower bounds. -/
noncomputable def c_fast : ℝ := Real.exp (-3) / 5760

lemma c_fast_def : c_fast = Real.exp (-3) / 5760 := by rfl

/-- Strict positivity of `c_fast`. -/
theorem c_fast_pos : 0 < c_fast := by rw [c_fast_def]; positivity

private lemma fifth_log_le_log_div_three {R : ℝ} (hR : 4 ≤ R) :
    (1 / 5 : ℝ) * Real.log R ≤ Real.log (R / 3) := by
  have hR_pos : 0 < R := by linarith
  have hpow4 : (3 : ℝ) ^ 5 ≤ R ^ 4 :=
    (show (3 : ℝ) ^ 5 ≤ 4 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR 4)
  have hpow5 : R ≤ (R / 3) ^ 5 := by
    rw [div_pow, le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hpow4 hR_pos.le).trans_eq (by ring)
  have hlog := (Real.log_le_log hR_pos hpow5).trans_eq (Real.log_pow (R / 3) 5)
  push_cast at hlog; linarith

private lemma exists_fastBaseReward_cubePrior_regret_ge {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T m₀ : ℕ} {η α : ℝ} (hK : 2 ≤ Fintype.card A) (hη : 0 < η) (hα : 0 < α)
    (h2ηα : 2 * η * α ≤ 1) (hm₀1 : 1 ≤ m₀) (hm₀T : m₀ ≤ T)
    (hm₀_cal : (Fintype.card A : ℝ) / (2 * α ^ 2) ≤ (m₀ : ℝ)) (alg : BanditAlg A) :
    ∃ (S : Finset A) (u : S → ℝ), (∀ i : S, u i ∈ Set.Icc (-α) α) ∧
      ((Real.exp (-3) / 1152) *
          (η * (Fintype.card A : ℝ) * Real.log (((T : ℝ) + 1) / (m₀ : ℝ)))) ≤
        expectedRegret (gaussianBanditEnv (fastBaseReward S α u)) η
          (PMF.uniformFintype A) alg T := by
  obtain ⟨S, -, hS1, hS2, hS3⟩ := exists_active_finset_half hK
  let g : ℕ → (S → ℝ) → ℝ := fun s u ↦
    ∫ h, subOptGap (fastBaseReward S α (clampCube α u)) η (PMF.uniformFintype A) (alg.policy s h)
      ∂(trajMeasure (gaussianBanditEnv (fastBaseReward S α (clampCube α u))) alg s)
  have hg_int : ∀ s : ℕ, Integrable (g s) (fastCubePrior S α) := fun s ↦ by
    obtain ⟨hm, hbdd⟩ := measurable_and_bdd_step_fastBaseReward S hη hα.le alg s
    exact integrable_fastCubePrior_of_bounded hα hm hbdd
  have hg_nn : ∀ (s : ℕ) (u : S → ℝ), 0 ≤ g s u := fun s u ↦
    integral_nonneg fun _ ↦ subOptGap_nonneg _ hη (by
      rw [PMF.support_uniformFintype]; exact Set.subset_univ _)
  let G : (S → ℝ) → ℝ := fun u ↦ ∑ s ∈ Finset.range T, g s u
  have hG_int : Integrable G (fastCubePrior S α) :=
    integrable_finsetSum (Finset.range T) fun s _ ↦ hg_int s
  have hsub_Ico : Finset.Ico (m₀ - 1) T ⊆ Finset.range T := fun _ hs ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
  have hsum_ge_Ico : (∑ s ∈ Finset.Ico (m₀ - 1) T, ∫ u, g s u ∂(fastCubePrior S α)) ≤
      ∫ u, G u ∂(fastCubePrior S α) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun s _ _ ↦
      integral_nonneg (hg_nn s)).trans_eq
        (integral_finsetSum (Finset.range T) fun s _ ↦ hg_int s).symm
  let C : ℝ := (Real.exp (-3) / 1152) * (η * (Fintype.card A : ℝ))
  have hexp_α : Real.exp (-3) / 1152 ≤ Real.exp (-2) / (1152 * Real.exp (2 * η * α)) := by
    rw [show Real.exp (-3) = Real.exp (-2) / Real.exp 1 by
      rw [← Real.exp_sub]; congr 1; norm_num, div_div, mul_comm (1152 : ℝ)]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2ηα) (by norm_num))
  have hstep_lb : ∀ s ∈ Finset.Ico (m₀ - 1) T,
      C * (1 / ((s : ℝ) + 1)) ≤ ∫ u, g s u ∂(fastCubePrior S α) := fun s hs ↦ by
    have hms : (m₀ : ℝ) ≤ (s : ℝ) + 1 := by
      exact_mod_cast (show m₀ ≤ s + 1 by have := (Finset.mem_Ico.mp hs).1; omega)
    have hS_le : (S.card : ℝ) ≤ (Fintype.card A : ℝ) / 2 := by
      linarith [show 2 * (S.card : ℝ) ≤ Fintype.card A by exact_mod_cast hS2]
    have hquot : (S.card : ℝ) / ((s : ℝ) + 1) ≤ α ^ 2 :=
      (div_le_div₀ (by positivity) hS_le (Nat.cast_pos.mpr hm₀1) hms).trans (by
        rw [div_div, div_le_iff₀ (by positivity)]
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * α ^ 2)).mp hm₀_cal])
    have hsα : Real.sqrt ((S.card : ℝ) / ((s : ℝ) + 1)) ≤ α :=
      (Real.sqrt_le_sqrt hquot).trans_eq (Real.sqrt_sq hα.le)
    refine (le_of_eq (by dsimp [C]; ring)).trans ((mul_le_mul_of_nonneg_right hexp_α
      (show 0 ≤ η * (Fintype.card A : ℝ) / ((s : ℝ) + 1) by positivity)).trans
        (step_fastCubePrior_subOptGap_ge hS1 hS2 hS3 hη alg hsα))
  have hbij : (∑ s ∈ Finset.Ico (m₀ - 1) T, (1 : ℝ) / ((s : ℝ) + 1)) =
      ∑ t ∈ Finset.Icc m₀ T, (1 : ℝ) / (t : ℝ) :=
    Finset.sum_bij (fun s _ ↦ s + 1)
      (fun _ hs ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Ico.mp hs).1; omega, by have := (Finset.mem_Ico.mp hs).2; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ ⟨t - 1, Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Icc.mp ht).1; omega, by have := (Finset.mem_Icc.mp ht).2; omega⟩,
        by have := (Finset.mem_Icc.mp ht).1; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)
  have hG_lb : C * Real.log (((T : ℝ) + 1) / (m₀ : ℝ)) ≤ ∫ u, G u ∂(fastCubePrior S α) :=
    (mul_le_mul_of_nonneg_left (log_div_le_sum_Icc_inv hm₀1 hm₀T)
      (by dsimp [C]; positivity)).trans
      ((by rw [← hbij, Finset.mul_sum] :
        C * ∑ t ∈ Finset.Icc m₀ T, (1 : ℝ) / (t : ℝ) = _).trans_le
        ((Finset.sum_le_sum hstep_lb).trans hsum_ge_Ico))
  obtain ⟨u, hu_mem, hu_ge⟩ := exists_mem_Icc_ge_integral_fastCubePrior hα hG_int
  refine ⟨S, u, hu_mem, ?_⟩
  rw [expectedRegret_eq_sum_step, ← show G u = _ from Finset.sum_congr rfl fun s _ ↦ by
    simp only [g, clampCube_of_mem_Icc hu_mem, gaussianBanditEnv_mean]]
  exact (le_of_eq (by dsimp [C]; ring)).trans (hG_lb.trans hu_ge)

private lemma exists_fastHardReward_const_regret_ge {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : ℕ} {η : ℝ} (hK : 2 ≤ Fintype.card A) (hT1 : 1 ≤ T) (hη : 0 < η)
    (hηT : η ≤ Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ))) (alg : BanditAlg A) :
    ∃ (S : Finset A) (δ : ℝ) (μ : S → Bool),
      0 < δ ∧ δ = (1 / 2) * Real.sqrt ((S.card : ℝ) / (T : ℝ)) ∧
        (Real.exp (-3 / 2) / 1152) * (η * (Fintype.card A : ℝ)) ≤
          expectedRegret (gaussianBanditEnv (fastHardReward S 0 δ δ μ)) η
            (PMF.uniformFintype A) alg T := by
  obtain ⟨S, -, hS1, hS2, hS3⟩ := exists_active_finset_half hK
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := (1 / 2) * Real.sqrt ((S.card : ℝ) / (T : ℝ))
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hS_pos hT_pos))
  have h2ηδ : 2 * η * δ ≤ 1 := by
    have hSK : 2 * (S.card : ℝ) ≤ Fintype.card A := by exact_mod_cast hS2
    have hprod : 2 * η * δ ≤ Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ)) *
        Real.sqrt ((S.card : ℝ) / (T : ℝ)) := by
      dsimp [δ]; rw [show 2 * η * (1 / 2 * Real.sqrt ((S.card : ℝ) / (T : ℝ))) =
        η * Real.sqrt ((S.card : ℝ) / (T : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hηT (Real.sqrt_nonneg _)
    refine hprod.trans ((Real.sqrt_mul (by positivity) _).symm.trans_le
      ((Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one))
    rw [div_mul_div_comm, mul_comm (T : ℝ), div_le_one (by positivity)]; nlinarith
  let V : ℝ := Fintype.card (S → Bool)
  have hV_pos : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hstep : ∀ s ∈ Finset.range T,
      ((1 / (96 * Real.exp 1)) * (η * δ ^ 2) * Real.exp (-1 / 2)) ≤ (1 / V) * ∑ μ : S → Bool,
        ∫ h, subOptGap (fastHardReward S 0 δ δ μ) η (PMF.uniformFintype A) (alg.policy s h)
          ∂(trajMeasure (gaussianBanditEnv (fastHardReward S 0 δ δ μ)) alg s) := fun s hs ↦ by
    have hs_le : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Finset.mem_range.mp hs).le
    have hδ_sq : δ ^ 2 = (1 / 4) * ((S.card : ℝ) / (T : ℝ)) := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp_s : Real.exp (-1 / 2) ≤ Real.exp (-(2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ))) := by
      refine Real.exp_le_exp.mpr (by
        have h1 : 2 * (s : ℝ) * δ ^ 2 / (S.card : ℝ) ≤ 1 / 2 := by
          rw [hδ_sq, div_le_iff₀ hS_pos]
          have h2 : (s : ℝ) * ((S.card : ℝ) / (T : ℝ)) ≤ S.card := by
            rw [mul_div_assoc', div_le_iff₀ hT_pos]; nlinarith
          linarith
        linarith)
    have hexp_α : 1 / (96 * Real.exp 1) ≤ 1 / (96 * Real.exp (2 * η * δ)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2ηδ) (by norm_num))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp_α (by positivity))
      hexp_s (Real.exp_nonneg _) (by positivity)).trans
      (step_assouad_subOptGap_ge hS1 hS2 hS3 hη hδ_pos le_rfl (fun _ ↦ by simp) alg s)
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at hsum
  have hrhs_eq : (∑ x : S → Bool, ∑ s ∈ Finset.range T,
      ∫ h, subOptGap (fastHardReward S 0 δ δ x) η (PMF.uniformFintype A) (alg.policy s h)
        ∂(trajMeasure (gaussianBanditEnv (fastHardReward S 0 δ δ x)) alg s)) =
      ∑ μ : S → Bool, expectedRegret (gaussianBanditEnv (fastHardReward S 0 δ δ μ)) η
        (PMF.uniformFintype A) alg T := Finset.sum_congr rfl fun μ _ ↦ by
    rw [expectedRegret_eq_sum_step]; simp only [gaussianBanditEnv_mean]
  rw [hrhs_eq] at hsum
  have hTδ_ge : (Real.exp (-3 / 2) / 1152) * (η * (Fintype.card A : ℝ)) ≤
      (T : ℝ) * ((1 / (96 * Real.exp 1)) * (η * δ ^ 2) * Real.exp (-1 / 2)) := by
    have hSK : (Fintype.card A : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hS3
    have hTδ_sq : (Fintype.card A : ℝ) / 12 ≤ (T : ℝ) * δ ^ 2 := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt (by positivity), show (T : ℝ) *
        ((1 / 2) ^ 2 * ((S.card : ℝ) / (T : ℝ))) = (S.card : ℝ) / 4 by
          field_simp [hT_pos.ne']; ring]; linarith
    rw [show Real.exp (-3 / 2) = Real.exp (-1 / 2) / Real.exp 1 by
      rw [← Real.exp_sub]; congr 1; norm_num]
    exact (le_of_eq (by field_simp [(Real.exp_pos 1).ne']; ring)).trans
      ((mul_le_mul_of_nonneg_left hTδ_sq (show 0 ≤ (1 / (96 * Real.exp 1)) *
        Real.exp (-1 / 2) * η by positivity)).trans_eq (by ring))
  have havg_ge := hTδ_ge.trans hsum
  by_contra hno; push Not at hno
  have hsum_lt : (∑ μ : S → Bool, expectedRegret (gaussianBanditEnv (fastHardReward S 0 δ δ μ)) η
      (PMF.uniformFintype A) alg T) <
      V * ((Real.exp (-3 / 2) / 1152) * (η * (Fintype.card A : ℝ))) :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun μ _ ↦
      hno S δ μ hδ_pos rfl).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hdiv_lt := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hV_pos)
  rw [← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul] at hdiv_lt; linarith

private lemma exists_fast_lowerbound_core {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℕ} {η : ℝ}
    (hK : 2 ≤ Fintype.card A) (hη0 : 0 < η) (hηK : 1 ≤ η ^ 2 * (Fintype.card A : ℝ))
    (hηT : η ≤ Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ))) (alg : BanditAlg A) :
    ∃ r : A → ℝ, (1 ≤ η → ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) ∧
      c_fast * (η * (Fintype.card A : ℝ) *
          Real.log ((T : ℝ) / (η ^ 2 * (Fintype.card A : ℝ)))) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  classical
  let K : ℝ := Fintype.card A
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hη2K_le_T : η ^ 2 * K ≤ (T : ℝ) := (le_div_iff₀ hK_pos).mp
    ((pow_le_pow_left₀ hη0.le hηT 2).trans_eq
      (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg T) hK_pos.le)))
  have hT1 : 1 ≤ T := by exact_mod_cast (hηK.trans hη2K_le_T)
  let R : ℝ := (T : ℝ) / (η ^ 2 * K)
  by_cases hcase : 4 * (η ^ 2 * K) ≤ (T : ℝ)
  · let α : ℝ := (2 * η)⁻¹
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have h2ηα : 2 * η * α ≤ 1 := by dsimp [α]; field_simp [hη0.ne']; exact le_rfl
    let m₀ : ℕ := Nat.ceil (2 * (η ^ 2 * K))
    have hm₀1 : 1 ≤ m₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    have hm₀_le_3 : (m₀ : ℝ) ≤ 3 * (η ^ 2 * K) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (η ^ 2 * K) by positivity)]
    have hm₀T : m₀ ≤ T := by exact_mod_cast (show (m₀ : ℝ) ≤ T by linarith)
    have hm₀_cal : K / (2 * α ^ 2) ≤ (m₀ : ℝ) := by
      rw [show K / (2 * α ^ 2) = 2 * (η ^ 2 * K) by dsimp [α]; field_simp [hη0.ne']]
      exact Nat.le_ceil _
    obtain ⟨S, u, hu_mem, hreg_ge⟩ :=
      exists_fastBaseReward_cubePrior_regret_ge hK hη0 hα_pos h2ηα hm₀1 hm₀T hm₀_cal alg
    refine ⟨fastBaseReward S α u, fun hη1 ↦ fastBaseReward_mem_Icc hα_pos.le ?_ hu_mem, ?_⟩
    · dsimp [α]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    · have hquot : R / 3 ≤ ((T : ℝ) + 1) / (m₀ : ℝ) :=
        (le_of_eq (by dsimp [R]; ring)).trans
          (div_le_div₀ (by positivity) (by linarith) (Nat.cast_pos.mpr hm₀1) hm₀_le_3)
      have hlog_ge : (1 / 5 : ℝ) * Real.log R ≤ Real.log (((T : ℝ) + 1) / (m₀ : ℝ)) :=
        (fifth_log_le_log_div_three ((le_div_iff₀ (by positivity)).mpr hcase)).trans
          (Real.log_le_log (show 0 < R / 3 by dsimp [R]; positivity) hquot)
      exact (le_of_eq (by rw [c_fast_def]; ring)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ η * K by positivity))
        (show 0 ≤ Real.exp (-3) / 1152 by positivity)).trans hreg_ge)
  · push Not at hcase
    obtain ⟨S, δ, μ, hδ_pos, hδ_eq, hreg_ge⟩ :=
      exists_fastHardReward_const_regret_ge hK hT1 hη0 hηT alg
    refine ⟨fastHardReward S 0 δ δ μ, fun hη1 ↦ ?_, ?_⟩
    · have hS_le_K : (S.card : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Finset.card_le_univ S
      have hK_le_T : K ≤ (T : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right (show 1 ≤ η ^ 2 by nlinarith) hK_pos.le]
      have hdiv_le1 : (S.card : ℝ) / (T : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hT1)).mpr (hS_le_K.trans hK_le_T)
      have hδ_le_half : δ ≤ 1 / 2 := by
        rw [hδ_eq]; linarith [(Real.sqrt_le_sqrt hdiv_le1).trans_eq Real.sqrt_one]
      exact fastHardReward_mem_Icc hδ_pos.le le_rfl hδ_le_half (fun _ ↦ by simp) μ
    · have hR_lt4 : R < 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hlog_le3 : Real.log R ≤ 3 :=
        (Real.log_le_sub_one_of_pos (by dsimp [R]; positivity)).trans (by linarith)
      have hc_le : c_fast * 3 ≤ Real.exp (-3 / 2) / 1152 := by
        rw [c_fast_def, show (Real.exp (-3) / 5760) * 3 = Real.exp (-3) / 1920 by ring]
        exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)).trans
          (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) (by norm_num))
      exact ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_le3 (by positivity)) c_fast_pos.le).trans_eq
          (by ring)).trans ((mul_le_mul_of_nonneg_right hc_le (by positivity)).trans hreg_ge)

/-- Minimax expected regret lower bound in the high-regularization regime on $[0, 1]$-bounded
bandits: for any finite action set $A$ with $K = |A| \ge 2$, $1 \le \eta \le \sqrt{T / K}$, and
online bandit algorithm `alg`, there exists $r : A \to [0, 1]$ on which `alg` incurs expected
KL-regularized regret at least $c_{\mathrm{fast}} \, \eta K \log(T / (\eta^2 K))$. -/
theorem thm_lowerbound_fast {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} {η : ℝ} (hK : 2 ≤ Fintype.card A)
    (hη1 : 1 ≤ η) (hηT : η ≤ Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ)))
    (alg : BanditAlg A) :
    ∃ r : A → ℝ, (∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) ∧
      c_fast * (η * (Fintype.card A : ℝ) *
          Real.log ((T : ℝ) / (η ^ 2 * (Fintype.card A : ℝ)))) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  have hK2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hK
  have hηK : 1 ≤ η ^ 2 * (Fintype.card A : ℝ) := by nlinarith [show 1 ≤ η ^ 2 by nlinarith]
  obtain ⟨r, hmem, hreg⟩ := exists_fast_lowerbound_core hK (by linarith) hηK hηT alg
  exact ⟨r, hmem hη1, hreg⟩

/-- Companion $[0, 1]$-bounded minimax regret lower bound in the very-high-regularization regime
($0 < \eta \le 1$ and $T \ge 4 K$): setting $\alpha = 1 / 2$ yields a $[0, 1]$-valued reward
instance on which `alg` incurs expected regret at least
$c_{\mathrm{fast}} \, \eta K \log(T / K)$. -/
theorem thm_lowerbound_fast_very_high_reg {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℕ} {η : ℝ}
    (hK : 2 ≤ Fintype.card A) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hTK : 4 * Fintype.card A ≤ T) (alg : BanditAlg A) :
    ∃ r : A → ℝ, (∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) ∧
      c_fast * (η * (Fintype.card A : ℝ) * Real.log ((T : ℝ) / (Fintype.card A : ℝ))) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  classical
  let K : ℝ := Fintype.card A
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  let m₀ : ℕ := 2 * Fintype.card A
  have hm₀_cal : K / (2 * (1 / 2 : ℝ) ^ 2) ≤ (m₀ : ℝ) := by
    dsimp [K, m₀]; push_cast; norm_num; linarith
  obtain ⟨S, u, hu_mem, hreg_ge⟩ :=
    exists_fastBaseReward_cubePrior_regret_ge (T := T) (m₀ := m₀) hK hη0
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) (by omega) (by omega) hm₀_cal alg
  refine ⟨fastBaseReward S (1 / 2) u, fastBaseReward_mem_Icc (by norm_num) le_rfl hu_mem, ?_⟩
  let R : ℝ := (T : ℝ) / K
  have hR4 : 4 ≤ R := (le_div_iff₀ hK_pos).mpr (by dsimp [K]; exact_mod_cast hTK)
  have hquot : R / 3 ≤ ((T : ℝ) + 1) / (m₀ : ℝ) := (by linarith : R / 3 ≤ R / 2).trans (by
    dsimp [R, K, m₀]; push_cast; rw [div_div, mul_comm (Fintype.card A : ℝ) 2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hlog_ge : (1 / 5 : ℝ) * Real.log R ≤ Real.log (((T : ℝ) + 1) / (m₀ : ℝ)) :=
    (fifth_log_le_log_div_three hR4).trans (Real.log_le_log (by linarith) hquot)
  exact (le_of_eq (by rw [c_fast_def]; ring)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ η * K by positivity))
    (show 0 ≤ Real.exp (-3) / 1152 by positivity)).trans hreg_ge)

/-- Unbounded shifted-Gaussian minimax regret lower bound in the high-regularization regime:
without restricting mean rewards to $[0, 1]$, for any $K = |A| \ge 2$, $\eta > 0$ with
$1 \le \eta^2 K$ and $\eta \le \sqrt{T / K}$, and online bandit algorithm `alg`, there exists
$r : A \to \mathbb{R}$ on which `alg` incurs expected regret at least
$c_{\mathrm{fast}} \, \eta K \log(T / (\eta^2 K))$. -/
theorem thm_lowerbound_fast_unbounded {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} {η : ℝ} (hK : 2 ≤ Fintype.card A)
    (hη0 : 0 < η) (hηK : 1 ≤ η ^ 2 * (Fintype.card A : ℝ))
    (hηT : η ≤ Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ))) (alg : BanditAlg A) :
    ∃ r : A → ℝ,
      c_fast * (η * (Fintype.card A : ℝ) *
          Real.log ((T : ℝ) / (η ^ 2 * (Fintype.card A : ℝ)))) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  obtain ⟨r, -, hreg⟩ := exists_fast_lowerbound_core hK hη0 hηK hηT alg
  exact ⟨r, hreg⟩

/-! ### Small-$\eta$ counterexample on $[0, 1]$-bounded bandits -/

/-- For every constant $c > 0$, arm count $K \ge 2$, and horizon $T \ge 1$, there exist
$0 < \eta \le \sqrt{T / K}$ and a non-adaptive algorithm `alg` on `Fin K` whose expected regret on
*every* $[0, 1]$-bounded bandit environment `env` is strictly smaller than
$c \, \eta K \log(T / (\eta^2 K))$. -/
theorem not_forall_eta_fast_lower_bound_bounded (c : ℝ) (hc : 0 < c) (K : ℕ) [NeZero K]
    (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (η : ℝ) (alg : BanditAlg (Fin K)),
      0 < η ∧ η ≤ Real.sqrt ((T : ℝ) / (K : ℝ)) ∧
        ∀ env : BanditEnv (Fin K), env.IsBounded →
          expectedRegret env η (PMF.uniformFintype (Fin K)) alg T <
            c * (η * (K : ℝ) * Real.log ((T : ℝ) / (η ^ 2 * (K : ℝ)))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let M : ℝ := (T : ℝ) / (8 * c * (K : ℝ)) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let η : ℝ := Real.sqrt ((T : ℝ) / (K : ℝ)) * Real.exp (-M / 2)
  have hη_pos : 0 < η := mul_pos (Real.sqrt_pos.mpr (div_pos hT_pos hK_pos)) (Real.exp_pos _)
  have hη_le : η ≤ Real.sqrt ((T : ℝ) / (K : ℝ)) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
      (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  refine ⟨η, constBanditAlg (PMF.uniformFintype (Fin K)), hη_pos, hη_le, fun env hbdd ↦ ?_⟩
  have hreg_le := expectedRegret_constBanditAlg_le_eta_mul_T_div_eight env hη_pos
    (PMF.uniformFintype (Fin K)) hbdd T
  have hη_sq : η ^ 2 * (K : ℝ) = (T : ℝ) * Real.exp (-M) := by
    dsimp [η]; rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
      show -M / 2 + -M / 2 = -M by ring]; field_simp [hK_pos.ne']
  have hratio : (T : ℝ) / (η ^ 2 * (K : ℝ)) = Real.exp M := by
    rw [hη_sq, Real.exp_neg]; field_simp [hT_pos.ne', (Real.exp_pos M).ne']
  rw [hratio, Real.log_exp, show c * (η * (K : ℝ) * M) = η * (T : ℝ) / 8 + c * η * (K : ℝ) by
    dsimp [M]; field_simp [hc.ne', hK_pos.ne']]
  linarith [show 0 < c * η * (K : ℝ) by positivity]

end Papers.arxiv_2603_02155
