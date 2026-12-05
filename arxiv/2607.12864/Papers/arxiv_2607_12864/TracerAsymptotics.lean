module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.MutationProportions
public import Papers.arxiv_2607_12864.TracerWellPosedness
public import Papers.arxiv_2607_12864.WeakSelection

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Tracer Dynamics Asymptotics and Extinction

Wild-type vanishing $u^*_0(T, x) = 0$, inductive mutant bound (`Lemma 7.14`), $T = 0$ erratum
counterexample, and global well-posedness plus uniform extinction
$\|u^*(T, \cdot)\|_{L_\infty(\mathbb{R}; \ell_1)} \to 0$ (`Theorem 2.7`, `arXiv:2607.12864`),
proved under standard Lean axioms.

## Main declarations

* `tracer_zero_eq_zero`, `tracer_mutant_le_of_pos`, `tracer_mutant_le_of_pointwise`,
  `tracer_mutant_le_init_ae`, `lemma_7_14_zero_time_counterexample`: wild-type vanishing,
  inductive mutant bounds, and $T = 0$ counterexample.
* `norm_continuousTracerSolution_le`, `tendsto_continuousTracerSolution_zero`,
  `tracer_dynamics_no_gene_surfing`: $\ell_1$ bound, extinction limits, and `Theorem 2.7`.
* `tracer_dynamics_no_gene_surfing_foutelEtheridge`, `tracer_dynamics_no_gene_surfing_example`:
  joint non-vacuity witnesses.

## Source correspondence

* `main.tex`: `\label{Paper02_prop_pop_with_mutations_die_out}`
  (`(7.80)`) and `\label{Paper02_thm_tracer_dynamics_no_gene_surfing}`.

## Formalization notes

* `Lemma 7.14` (`(7.80)`) asserts the bound for all $T \ge 0$ and $x \in \mathbb{R}$, whereas
  Assumption 4(iii) gives $0 \le f_k \le \hat{\pi}_k f_0$ only $\lambda$-a.e. At $T = 0$, `(7.80)`
  holds $\lambda$-a.e. (`tracer_mutant_le_init_ae`), everywhere under pointwise control
  (`tracer_mutant_le_of_pointwise`), and fails on a null set
  (`lemma_7_14_zero_time_counterexample`); for $T > 0$ it holds unconditionally
  (`tracer_mutant_le_of_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Feynman–Kac Potential and Tracer Influx Helpers -/

private abbrev tracerPot (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (k : ℕ) (t x : ℝ) : ℝ :=
  s k * (1 - μ) * qPos.eval ‖continuousMildSolution m s qPos qNeg μ f t x‖ -
    qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f t x‖

private lemma meas_bc_prod_tracer :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ brownianCoord p.1 p.2) :=
  (continuous_eval.comp (continuous_snd.prodMk
    (continuous_real_toNNReal.comp continuous_fst))).measurable

private lemma contOn_tracerPot {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsInitialProfile f) (k : ℕ) :
    ContinuousOn (Function.uncurry (tracerPot m s qPos qNeg μ f k)) (Ioi (0 : ℝ) ×ˢ univ) :=
  let hc := (continuousMildSolution_contDiff_norm hm hmono.fitness hmono.poly
    (Ioo_subset_Icc_self hmono.mu_mem) hf).continuousOn
  (continuousOn_const.mul (qPos.continuous.comp_continuousOn hc)).sub
    (qNeg.continuous.comp_continuousOn hc)

private lemma abs_tracerPot_le {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) (k : ℕ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    |tracerPot m s qPos qNeg μ f k t y| ≤ birthMax qPos := by
  have hmem : ‖continuousMildSolution m s qPos qNeg μ f t y‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf ht y⟩
  have hqp := hmono.poly.eval_nonneg_pos _ hmem.1; have hqn := hmono.poly.eval_nonneg_neg _ hmem.1
  have hqn_le := (hmono.le_on_Icc _ hmem).trans (eval_le_birthMax qPos hmem)
  have h1m := sub_nonneg.mpr hmono.mu_mem.2.le
  have ht_nn := mul_nonneg (mul_nonneg (hmono.fitness.nonneg k) h1m) hqp
  have ht_le := (mul_le_mul ((mul_le_of_le_one_left h1m (hmono.fitness.le_one k)).trans
    (by linarith [hmono.mu_mem.1])) (eval_le_birthMax qPos hmem) hqp zero_le_one).trans_eq
    (one_mul _)
  exact abs_le.mpr ⟨by dsimp [tracerPot]; linarith, by dsimp [tracerPot]; linarith⟩

private lemma abs_setInt_tracerPot_le {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) (k : ℕ) {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (ω : C(ℝ≥0, ℝ)) :
    |∫ τ in Icc (0 : ℝ) t, tracerPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)| ≤
      birthMax qPos * T := by
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := birthMax qPos) measure_Ico_lt_top
    fun τ hτ ↦ Real.norm_eq_abs _ ▸
      abs_tracerPot_le hm hmono hf k (sub_pos.mpr (hτ.2.trans_le ht.2)) _).trans ?_
  rw [Real.volume_real_Ico_of_le ht.1, sub_zero]
  exact mul_le_mul_of_nonneg_left ht.2 hmono.birthMax_pos.le

private lemma integrable_tracerInit {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f g : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) (hg_sm : StronglyMeasurable g)
    (hg_lp : MemLp g ⊤ volume) (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun ω : C(ℝ≥0, ℝ) ↦ g (brownianCoord T ω) k * exp (∫ t in Icc (0 : ℝ) T,
      tracerPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω))) (brownianMeasure m x) := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  let FG : C(ℝ≥0, ℝ) → ℝ → ℝ := fun ω τ ↦
    U.indicator (Function.uncurry (tracerPot m s qPos qNeg μ f k)) (T - τ, brownianCoord τ ω)
  have hFG : Measurable (Function.uncurry FG) :=
    (measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ)
      (contOn_tracerPot hm hmono hf.initial k)).comp ((measurable_const.sub measurable_snd).prodMk
        (meas_bc_prod_tracer.comp (measurable_snd.prodMk measurable_fst)))
  have hexp_m : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ exp (∫ t in Icc (0 : ℝ) T,
      tracerPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω))) := by
    suffices h : (fun ω : C(ℝ≥0, ℝ) ↦ exp (∫ t in Icc (0 : ℝ) T, tracerPot m s qPos qNeg μ f k
        (T - t) (brownianCoord t ω))) = fun ω ↦ exp (∫ t in Icc (0 : ℝ) T, FG ω t) from
      h ▸ (measurable_setIntegral_Icc measurable_const measurable_const hFG).exp
    ext ω; congr 1; rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦ by
      dsimp [FG]; rw [indicator_of_mem (⟨mem_Ioi.mpr (sub_pos.mpr hτ.2), trivial⟩ : _ ∈ U)]; rfl
  have hqmp := quasiMeasurePreserving_brownianCoord hm hT x
  have hgk : AEStronglyMeasurable (fun y : ℝ ↦ g y k) volume :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_stronglyMeasurable
      hg_sm).aestronglyMeasurable
  refine (integrable_const ((eLpNorm g ⊤ volume).toReal * exp (birthMax qPos * T))).mono'
    ((hgk.comp_quasiMeasurePreserving hqmp).mul hexp_m.aestronglyMeasurable)
    ((hqmp.ae ((ae_norm_le_eLpNorm_toReal hg_lp).mono fun y hy ↦
      (abs_apply_le_norm_lp_one (g y) k).trans hy)).mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul hω (exp_le_exp.mpr ((le_abs_self _).trans
    (abs_setInt_tracerPot_le hm hmono hf k ⟨hT.le, le_rfl⟩ ω))) (exp_pos _).le
    ENNReal.toReal_nonneg

private lemma integrable_tracerSrcProd {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) (k : ℕ) (T x : ℝ) :
    Integrable (Function.uncurry fun (t : ℝ) (ω : C(ℝ≥0, ℝ)) ↦
      (s k * μ * continuousTracerSolution m s qPos qNeg μ f fStar (T - t)
          (brownianCoord t ω) k *
        qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖) *
        exp (∫ τ in Icc (0 : ℝ) t,
          tracerPot m s qPos qNeg μ f (k + 1) (T - τ) (brownianCoord τ ω)))
      ((volume.restrict (Icc (0 : ℝ) T)).prod (brownianMeasure m x)) := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ; have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let src : ℝ → ℝ → ℝ := fun t y ↦ s k * μ *
    continuousTracerSolution m s qPos qNeg μ f fStar t y k *
    qPos.eval ‖continuousMildSolution m s qPos qNeg μ f t y‖
  have hsrc_c : ContinuousOn (Function.uncurry src) U :=
    (continuousOn_const.mul ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn
      (continuousTracerSolution_continuousOn hm hmono hf))).mul
      (qPos.continuous.comp_continuousOn (continuousMildSolution_continuousOn hm hmono.fitness
        hmono.poly (Ioo_subset_Icc_self hmono.mu_mem) hf.controlled.initial).norm)
  let FG : (ℝ × C(ℝ≥0, ℝ)) → ℝ → ℝ := fun p τ ↦
    U.indicator (Function.uncurry (tracerPot m s qPos qNeg μ f (k + 1)))
      (T - τ, brownianCoord τ p.2)
  have hFG : Measurable (Function.uncurry FG) :=
    (measurable_indicator_of_continuousOn_isOpen hU
      (contOn_tracerPot hm hmono hf.controlled.initial (k + 1))).comp
      ((measurable_const.sub measurable_snd).prodMk
        (meas_bc_prod_tracer.comp (measurable_snd.prodMk measurable_fst.snd)))
  have hsurr : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ U.indicator (Function.uncurry src)
      (T - p.1, brownianCoord p.1 p.2) * exp (∫ τ in Icc (0 : ℝ) p.1, FG p τ)) :=
    ((measurable_indicator_of_continuousOn_isOpen hU hsrc_c).comp
      ((measurable_const.sub measurable_fst).prodMk meas_bc_prod_tracer)).mul
      (measurable_setIntegral_Icc measurable_const measurable_fst hFG).exp
  have : Fact (volume (Icc (0 : ℝ) T) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hae_Ico : ∀ᵐ p : ℝ × C(ℝ≥0, ℝ)
      ∂((volume.restrict (Icc (0 : ℝ) T)).prod (brownianMeasure m x)), p.1 ∈ Ico (0 : ℝ) T := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc,
      ← Measure.restrict_univ (μ := brownianMeasure m x), Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ico.prod .univ)).mono fun _ hp ↦ hp.1
  refine (integrable_const (birthMax qPos * exp (birthMax qPos * T))).mono'
    (hsurr.aestronglyMeasurable.congr (hae_Ico.mono fun p hp ↦ ?_))
    (hae_Ico.mono fun ⟨t, ω⟩ hp ↦ ?_)
  · dsimp only [src]; rw [indicator_of_mem (⟨mem_Ioi.mpr (sub_pos.mpr hp.2), trivial⟩ : _ ∈ U)]
    refine congrArg (_ * exp ·) (setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_)
    dsimp [FG]
    rw [indicator_of_mem (⟨mem_Ioi.mpr (sub_pos.mpr (hτ.2.trans_lt hp.2)), trivial⟩ : _ ∈ U)]
    rfl
  · have hTt : 0 < T - t := sub_pos.mpr hp.2
    have hmem : ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖ ∈
        Icc (0 : ℝ) 1 :=
      ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf.controlled hTt _⟩
    have hle := continuousTracerSolution_le_total hm hmono hf k hTt.le (brownianCoord t ω)
    have hqp := hmono.poly.eval_nonneg_pos _ hmem.1
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hmono.fitness.nonneg k)
        hmono.mu_mem.1.le) hle.1) hqp)]
    exact mul_le_mul ((mul_le_mul ((mul_le_mul ((mul_le_of_le_one_left hmono.mu_mem.1.le
      (hmono.fitness.le_one k)).trans hmono.mu_mem.2.le) (hle.2.trans ((apply_le_norm_lp_one
        _ k).trans hmem.2)) hle.1 zero_le_one).trans_eq (one_mul 1))
      (eval_le_birthMax qPos hmem) hqp zero_le_one).trans_eq (one_mul _)) (exp_le_exp.mpr
      ((le_abs_self _).trans (abs_setInt_tracerPot_le hm hmono hf.controlled (k + 1)
        ⟨hp.1, hp.2.le⟩ ω))) (exp_pos _).le hmono.birthMax_pos.le

private lemma exp_tracerPot_le {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) (k : ℕ) {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc (0 : ℝ) T) (ω : C(ℝ≥0, ℝ)) :
    exp (∫ τ in Icc (0 : ℝ) t, tracerPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)) ≤
      exp (-t * (birthMin qPos * (1 - s k) * (1 - μ))) *
        exp (∫ τ in Icc (0 : ℝ) t, netGrowthRate qPos qNeg μ
          ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖) := by
  have hμ := Ioo_subset_Icc_self hmono.mu_mem; let aMin := birthMin qPos * (1 - s k) * (1 - μ)
  have hcomp : ContinuousOn (Function.uncurry (tracerPot m s qPos qNeg μ f k) ∘
      fun τ : ℝ ↦ (T - τ, ω τ.toNNReal)) (Ico (0 : ℝ) t) :=
    (contOn_tracerPot hm hmono hf.initial k).comp (by fun_prop)
      fun τ hτ ↦ ⟨mem_Ioi.mpr (sub_pos.mpr (hτ.2.trans_le ht.2)), trivial⟩
  have hIco : IntegrableOn (fun τ : ℝ ↦
      tracerPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω)) (Ico (0 : ℝ) t) volume :=
    (integrableOn_const (C := birthMax qPos) measure_Ico_lt_top.ne).mono'
      ((hcomp.congr fun _ _ ↦ rfl).aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ Real.norm_eq_abs _ ▸
        abs_tracerPot_le hm hmono hf k (sub_pos.mpr (hτ.2.trans_le ht.2)) _)
  have hint_0 := integrableOn_netGrowth_fkPot hm hmono.fitness hmono.poly hμ hf.initial hT ht ω
  have hc_min : IntegrableOn (fun _ : ℝ ↦ aMin) (Icc (0 : ℝ) t) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hae : ∀ᵐ τ : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
      tracerPot m s qPos qNeg μ f k (T - τ) (brownianCoord τ ω) ≤
        (fun τ ↦ netGrowthRate qPos qNeg μ
          ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ - aMin) τ := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    refine (ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ ?_
    have hq_ge := mul_le_mul_of_nonneg_right (birthMin_le_eval qPos ⟨norm_nonneg _,
      continuousMildSolution_norm_le_one hm hmono hf (sub_pos.mpr (hτ.2.trans_le ht.2))
        (brownianCoord τ ω)⟩)
      (mul_nonneg (sub_nonneg.mpr (hmono.fitness.le_one k)) (sub_nonneg.mpr hμ.2))
    dsimp only [tracerPot, aMin]; rw [netGrowthRate_apply]; linarith
  have hi := integral_mono_ae (hIco.congr_set_ae Ico_ae_eq_Icc.symm) (hint_0.sub hc_min) hae
  rw [Pi.sub_def, integral_sub hint_0 hc_min, setIntegral_const,
    Real.volume_real_Icc_of_le ht.1, sub_zero, smul_eq_mul] at hi
  rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

private lemma tracer_influx_bound {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) {W : ℝ → ℝ}
    (hW_c : Continuous W) (hW_nn : ∀ S > 0, 0 ≤ W S)
    (hup : ∀ S > 0, ∀ y : ℝ, continuousTracerSolution m s qPos qNeg μ f fStar S y k ≤
      W S * continuousMildSolution m s qPos qNeg μ f S y 0) :
    (∫ ω, (∫ t in Icc (0 : ℝ) T, (s k * μ * continuousTracerSolution m s qPos qNeg μ f fStar
        (T - t) (brownianCoord t ω) k *
        qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖) *
        exp (∫ τ in Icc (0 : ℝ) t, tracerPot m s qPos qNeg μ f (k + 1) (T - τ)
          (brownianCoord τ ω))) ∂brownianMeasure m x) ≤
      (∫ t in Icc (0 : ℝ) T, s k * μ * birthMax qPos * W (T - t) *
        exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ)))) *
        continuousMildSolution m s qPos qNeg μ f T x 0 := by
  have hs := hmono.fitness; have hq := hmono.poly; have hμ := Ioo_subset_Icc_self hmono.mu_mem
  have hfi := hf.controlled.initial; let u := continuousMildSolution m s qPos qNeg μ f
  have hint_prod := integrable_tracerSrcProd hm hmono hf k T x
  rw [← integral_integral_swap hint_prod, ← integral_mul_const]
  let aMin := birthMin qPos * (1 - s (k + 1)) * (1 - μ)
  have hc_up : Continuous (fun t : ℝ ↦ (s k * μ * birthMax qPos * W (T - t) *
      exp (-t * aMin)) * u T x 0) := by fun_prop
  have hae_Ico : ∀ᵐ t : ℝ ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ico (0 : ℝ) T := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ico
  refine integral_mono_ae hint_prod.integral_prod_left hc_up.integrableOn_Icc
    ((hae_Ico.and hint_prod.prod_right_ae).mono fun t ⟨ht, hint_src⟩ ↦ ?_)
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  have hu0_eq : u T x 0 = ∫ ω, u (T - t) (brownianCoord t ω) 0 * exp (∫ τ in Icc (0 : ℝ) t,
      netGrowthRate qPos qNeg μ ‖u (T - τ) (brownianCoord τ ω)‖) ∂brownianMeasure m x :=
    (feynman_kac_u_zero hm hs hq hμ hfi hT.le ⟨ht.1, ht.2.le⟩ x).trans
      (integral_congr_ae (.of_forall fun _ ↦ congrArg₂ (· * ·) rfl (congrArg exp
        (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [netGrowthRate_apply]))))
  have hint_u0 := integrable_bdd_exp_netGrowth hm hs hq hμ hfi hT ht x
    ((continuousMildSolution_contDiff_coord hm hs hq hμ hfi 0).contDiff_space
      (T - t) hTt).continuous zero_le_one fun y ↦ (abs_apply_le_norm_lp_one _ 0).trans
      (continuousMildSolution_norm_le_one hm hmono hf.controlled hTt y)
  dsimp only; rw [hu0_eq, ← integral_const_mul]
  refine integral_mono_ae hint_src (hint_u0.const_mul _) (.of_forall fun ω ↦ ?_)
  let y := brownianCoord t ω
  have hmem : ‖u (T - t) y‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf.controlled hTt y⟩
  have hsk := mul_nonneg (hs.nonneg k) hμ.1
  have hWu0 := mul_nonneg (hW_nn (T - t) hTt)
    (continuousMildSolution_nonneg hm hs hq hμ hfi hTt.le y 0)
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hup (T - t) hTt y) hsk)
    (eval_le_birthMax qPos hmem) (hq.eval_nonneg_pos _ hmem.1) (mul_nonneg hsk hWu0))
    (exp_tracerPot_le hm hmono hf.controlled (k + 1) hT ⟨ht.1, ht.2.le⟩ ω) (exp_pos _).le
    (mul_nonneg (mul_nonneg hsk hWu0) hmono.birthMax_pos.le)).trans_eq
    (by dsimp only [u, y, aMin]; ring)

private lemma tracer_init_le {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (∫ ω, fStar (brownianCoord T ω) k * exp (∫ t in Icc (0 : ℝ) T,
        tracerPot m s qPos qNeg μ f k (T - t) (brownianCoord t ω)) ∂brownianMeasure m x) ≤
      piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) *
        continuousMildSolution m s qPos qNeg μ f T x 0 :=
  (integral_mono_ae (integrable_tracerInit hm hmono hf.controlled hf.stronglyMeasurable_star
      hf.memLp_top_star k hT x) (integrable_tracerInit hm hmono hf.controlled
      hf.controlled.initial.stronglyMeasurable hf.controlled.initial.memLp_top k hT x)
    (.of_forall fun _ ↦ mul_le_mul_of_nonneg_right (hf.le_total _ k) (exp_pos _).le)).trans
    (fkInit_le_piHat_mul hm hmono hf.controlled hpi hratio hk hT x)

/-! ### 2. Wild-Type Vanishing and Inductive Mutant Upper Bound (`Lemma 7.14`) -/

/-- Wild-type tracer vanishing: if $f^*_0 \equiv 0$, then $u^*_0(T, x) = 0$ for every
$T \ge 0$ and $x \in \mathbb{R}$. -/
theorem tracer_zero_eq_zero {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) (hf0 : ∀ x : ℝ, fStar x 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    continuousTracerSolution m s qPos qNeg μ f fStar T x 0 = 0 := by
  rw [feynman_kac_tracer hm hmono hf 0 hT x]; simp [hf0]

/-- Sharp inductive upper bound on $u^*_k(T, x)$ relative to $u_0(T, x)$ for all $k \ge 1$,
$T > 0$, and $x \in \mathbb{R}$. -/
theorem tracer_mutant_le_of_pos {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) (hf0 : ∀ x : ℝ, fStar x 0 = 0)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    continuousTracerSolution m s qPos qNeg μ f fStar T x k ≤
      (piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) +
        upperErrorCoord s qPos μ piHat k T) * continuousMildSolution m s qPos qNeg μ f T x 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  have hs := hmono.fitness; have hq := hmono.poly; have hμ := Ioo_subset_Icc_self hmono.mu_mem
  have hfi := hf.controlled.initial
  induction n generalizing T x with
  | zero =>
    rw [zero_add, feynman_kac_tracer hm hmono hf 1 hT.le x, ite_eq_left_iff.mpr (absurd le_rfl),
      upperErrorCoord_one, add_zero, (integral_congr_ae (.of_forall fun ω ↦
        (setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
          rw [tracer_zero_eq_zero hm hmono hf hf0 (sub_nonneg.mpr ht.2) (brownianCoord t ω),
            mul_zero, zero_mul, zero_mul]).trans (integral_zero _ _))).trans
        (integral_zero _ _), add_zero]
    exact tracer_init_le hm hmono hf hpi hratio le_rfl hT x
  | succ k ih =>
    let m1 := k + 1; have hm1 : 1 ≤ m1 := Nat.le_add_left 1 k
    rw [feynman_kac_tracer hm hmono hf (m1 + 1) hT.le x,
      ite_eq_left_iff.mpr (absurd (Nat.le_add_left 1 m1)), Nat.add_sub_cancel]
    let W : ℝ → ℝ := fun S ↦ piHat m1 * exp (-S * birthMin qPos * (1 - s m1) * (1 - μ)) +
      upperErrorCoord s qPos μ piHat m1 S
    have hc_err := continuous_upperErrorCoord s qPos μ piHat m1
    have hsrc := tracer_influx_bound hm hmono hf m1 hT x (by dsimp only [W]; fun_prop)
      (fun S hS ↦ add_nonneg (mul_nonneg (hpi m1) (exp_pos _).le)
        (upperErrorCoord_nonneg hs hmono.birthMax_pos.le hμ.1 hpi m1 hS.le))
      fun _ hS y ↦ ih hS y
    have hint_err : (∫ t in Icc (0 : ℝ) T, s m1 * μ * birthMax qPos * W (T - t) *
          exp (-t * (birthMin qPos * (1 - s (m1 + 1)) * (1 - μ)))) ≤
        upperErrorCoord s qPos μ piHat (m1 + 1) T := by
      refine le_trans (le_of_eq ?_) (upperErrorCoord_conv_step hmono hpi hm1 hT.le)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (by fun_prop : Continuous _).integrableOn_Icc
        (by fun_prop : Continuous _).integrableOn_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_; dsimp only [W]
      simp only [sub_eq_add_neg, exp_add, mul_assoc, neg_mul]; ring
    linarith [tracer_init_le hm hmono hf hpi hratio (Nat.le_add_left 1 m1) hT x,
      hsrc.trans (mul_le_mul_of_nonneg_right hint_err
        (continuousMildSolution_nonneg hm hs hq hμ hfi hT.le x 0))]

private lemma tracer_mutant_le_zero_at {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    {k : ℕ} {x : ℝ} (hx : f x k ≤ piHat k * f x 0) :
    continuousTracerSolution m s qPos qNeg μ f fStar 0 x k ≤
      (piHat k * exp (-0 * birthMin qPos * (1 - s k) * (1 - μ)) +
        upperErrorCoord s qPos μ piHat k 0) * continuousMildSolution m s qPos qNeg μ f 0 x 0 := by
  have hμ := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.controlled.initial
  rw [continuousTracerSolution_zero hm hmono hf x,
    continuousMildSolution_zero hm hmono.fitness hmono.poly hμ hfi x]
  refine ((hf.le_total x k).trans hx).trans (mul_le_mul_of_nonneg_right ?_ (hfi.nonneg x 0))
  simpa using upperErrorCoord_nonneg hmono.fitness hmono.birthMax_pos.le hμ.1 hpi k le_rfl

/-- Pointwise variant of the inductive mutant bound for all $T \ge 0$ and $x \in \mathbb{R}$. -/
theorem tracer_mutant_le_of_pointwise {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) (hf0 : ∀ x : ℝ, fStar x 0 = 0)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hpw : ∀ j : ℕ, 1 ≤ j → ∀ y : ℝ, f y j ≤ piHat j * f y 0)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    continuousTracerSolution m s qPos qNeg μ f fStar T x k ≤
      (piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) +
        upperErrorCoord s qPos μ piHat k T) * continuousMildSolution m s qPos qNeg μ f T x 0 :=
  hT.eq_or_lt.elim (fun h0 ↦ h0 ▸ tracer_mutant_le_zero_at hm hmono hf hpi (hpw k hk x))
    fun hT_pos ↦ tracer_mutant_le_of_pos hm hmono hf hf0 hpi
      (fun j hj ↦ Eventually.of_forall (hpw j hj)) hk hT_pos x

/-- Initial-time a.e. case of the inductive mutant bound at $T = 0$. -/
theorem tracer_mutant_le_init_ae {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f fStar : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsTracerInitialPair f fStar) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ x : ℝ ∂volume, continuousTracerSolution m s qPos qNeg μ f fStar 0 x k ≤
      (piHat k * exp (-0 * birthMin qPos * (1 - s k) * (1 - μ)) +
          upperErrorCoord s qPos μ piHat k 0) * continuousMildSolution m s qPos qNeg μ f 0 x 0 :=
  (hratio k hk).mono fun _ hx ↦ tracer_mutant_le_zero_at hm hmono hf hpi hx

/-! ### 3. Counterexample at $T = 0$ Under a.e. Ratio Control (`Lemma 7.14`) -/

/-- Counterexample showing the inductive mutant upper bound can fail at $T = 0$ on a
Lebesgue-null set when initial ratio control holds only $\lambda$-a.e. -/
theorem lemma_7_14_zero_time_counterexample :
    let m : ℝ := 1
    let s : ℕ → ℝ := geometricFitnessSeq (1 / 2)
    let qPos : Polynomial ℝ := foutelEtheridgeBirthPoly 1 0
    let qNeg : Polynomial ℝ := foutelEtheridgeDeathPoly 1 0
    let μ : ℝ := 1 / 2
    let f : ℝ → ℓ¹(ℕ, ℝ) := fun x ↦
      exampleInitialProfile x + if x = 5 then lp.single 1 1 1 else 0
    let fStar : ℝ → ℓ¹(ℕ, ℝ) := fun x ↦ if x = 5 then lp.single 1 1 1 else 0
    let piHat : ℓ¹(ℕ, ℝ) := lp.single 1 1 (1 / 2)
    0 < m ∧ IsMonostableReaction s qPos qNeg μ ∧ IsTracerInitialPair f fStar ∧
      (∀ x : ℝ, fStar x 0 = 0) ∧ IsNonnegSeq piHat ∧
      (∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, 0 ≤ f y j ∧ f y j ≤ piHat j * f y 0) ∧
      (piHat 1 * exp (-0 * birthMin qPos * (1 - s 1) * (1 - μ)) +
          upperErrorCoord s qPos μ piHat 1 0) *
        continuousMildSolution m s qPos qNeg μ f 0 5 0 <
      continuousTracerSolution m s qPos qNeg μ f fStar 0 5 1 := by
  intro m s qPos qNeg μ f fStar piHat
  have hmono : IsMonostableReaction s qPos qNeg μ := isMonostableReaction_foutelEtheridge
    zero_lt_one le_rfl (by dsimp [μ]; norm_num) (isFitnessSeq_geometricFitnessSeq (by norm_num))
    (strictAnti_geometricFitnessSeq (by norm_num))
  have hf_ex := isControlledInitialProfile_exampleInitialProfile
  have hfStar_ae0 : fStar =ᵐ[volume] 0 :=
    (Measure.ae_ne volume (5 : ℝ)).mono fun x hx ↦ by simp [fStar, hx]
  have hfStar_sm : StronglyMeasurable fStar :=
    (by ext x k; by_cases hx : x = 5 <;> simp [fStar, hx] :
      fStar = ({(5 : ℝ)} : Set ℝ).indicator fun _ ↦ lp.single 1 1 (1 : ℝ)) ▸
      stronglyMeasurable_const.indicator (measurableSet_singleton 5)
  have hfStar_lp : MemLp fStar ⊤ volume := memLp_top_of_bound hfStar_sm.aestronglyMeasurable 0
    (hfStar_ae0.mono fun x hx ↦ by rw [hx, Pi.zero_apply, norm_zero])
  have hfStar_cont : ∃ N : Set ℝ, volume N = 0 ∧ ∀ x ∈ univ \ N, ContinuousAt fStar x :=
    ⟨{5}, measure_singleton 5, fun x hx ↦ (continuousAt_const (y := (0 : ℓ¹(ℕ, ℝ)))).congr <| by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx.2] with y hy
      simp [fStar, show y ≠ 5 by simpa using hy]⟩
  have hfStar_nn (x : ℝ) : IsNonnegSeq (fStar x) := fun k ↦ by
    by_cases hx : x = 5 <;> simp [fStar, hx, lp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have hfStar0 (x : ℝ) : fStar x 0 = 0 := by dsimp only [fStar]; split_ifs <;> simp
  have hf_ae_ex : f =ᵐ[volume] exampleInitialProfile := hfStar_ae0.mono fun x hx ↦ by
    change exampleInitialProfile x + fStar x = _; rw [hx, Pi.zero_apply, add_zero]
  have hf_init : IsInitialProfile f := by
    obtain ⟨N₁, hN₁, hc₁⟩ := hf_ex.initial.ae_continuous; obtain ⟨N₂, hN₂, hc₂⟩ := hfStar_cont
    refine ⟨fun x ↦ (hf_ex.initial.nonneg x).add (hfStar_nn x),
      hf_ex.initial.stronglyMeasurable.add hfStar_sm, ⟨N₁ ∪ N₂, measure_union_null hN₁ hN₂,
        fun x hx ↦ (hc₁ x ⟨trivial, fun h ↦ hx.2 (.inl h)⟩).add
          (hc₂ x ⟨trivial, fun h ↦ hx.2 (.inr h)⟩)⟩,
      hf_ex.initial.memLp_top.add hfStar_lp,
      ⟨∅, measure_empty, fun ε hε ↦ ⟨2, fun k hk x _ ↦ ?_⟩⟩⟩
    have h0 (j : ℕ) : f x (j + k) = 0 := by
      change exampleInitialProfile x (j + k) + fStar x (j + k) = 0
      rw [exampleInitialProfile_def]; dsimp only [fStar]; rw [Set.indicator_apply]; split_ifs
      · simp [show k ≠ 0 by omega, show j + k ≠ 1 by omega]
      · simp [show k ≠ 0 by omega, show j + k ≠ 1 by omega]
      · simp [show j + k ≠ 1 by omega]
      · simp
    simpa [h0] using hε
  have hpi : IsNonnegSeq piHat := fun j ↦ by
    dsimp only [piHat]; simp only [lp.single_apply, Pi.single_apply]; split_ifs <;> norm_num
  have hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, 0 ≤ f y j ∧ f y j ≤ piHat j * f y 0 := by
    intro j hj; filter_upwards [hf_ae_ex] with y hy; refine ⟨hf_init.nonneg y j, ?_⟩
    rw [congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z j) hy, congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z 0) hy,
      exampleInitialProfile_def]
    by_cases hyI : y ∈ Icc (-1 : ℝ) 0
    · simp only [Set.indicator_of_mem hyI, lp.coeFn_add, Pi.add_apply, lp.single_apply,
        Pi.single_apply, piHat]
      by_cases hj1 : j = 1 <;> [subst hj1; simp [hj1, show j ≠ 0 by omega]]; norm_num
    · simp [hyI]
  have hf_pos : {x : ℝ | 0 < f x 0} = {x : ℝ | 0 < exampleInitialProfile x 0} := by
    ext x; change 0 < exampleInitialProfile x 0 + fStar x 0 ↔ _; rw [hfStar0 x, add_zero]; rfl
  have hf_pair : IsTracerInitialPair f fStar :=
    ⟨⟨hf_init, (eLpNorm_congr_ae hf_ae_ex).symm ▸ hf_ex.eLpNorm_le_one,
      hf_pos ▸ hf_ex.pos_wild_type, ⟨piHat, hpi, hratio⟩⟩, hfStar_nn, hfStar_sm, hfStar_lp,
      hfStar_cont, fun x k ↦ by
        change fStar x k ≤ exampleInitialProfile x k + fStar x k
        linarith [hf_ex.initial.nonneg x k]⟩
  refine ⟨zero_lt_one, hmono, hf_pair, hfStar0, hpi, hratio, ?_⟩
  rw [continuousTracerSolution_zero zero_lt_one hmono hf_pair 5,
    continuousMildSolution_zero zero_lt_one hmono.fitness hmono.poly
      (Ioo_subset_Icc_self hmono.mu_mem) hf_init 5,
    show f 5 0 = 0 from by
      change exampleInitialProfile 5 0 + fStar 5 0 = 0
      simp [hfStar0, exampleInitialProfile_def, show (5 : ℝ) ∉ Icc (-1 : ℝ) 0 by norm_num],
    mul_zero, show fStar 5 1 = 1 by simp [fStar, lp.single_apply]]; exact zero_lt_one

/-! ### 4. Global Well-Posedness and Uniform Tracer Extinction (`Theorem 2.7`) -/

/-- Uniform $\ell_1$-norm decay bound on `continuousTracerSolution` for $T > 0$ when
$f^*_0 \equiv 0$. -/
theorem norm_continuousTracerSolution_le {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ}
    {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (hf0 : ∀ x : ℝ, fStar x 0 = 0)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ‖continuousTracerSolution m s qPos qNeg μ f fStar T x‖ ≤
      ‖piHat‖ * exp (-T * birthMin qPos * (1 - s 1) * (1 - μ)) +
        ‖upperErrorSeq s qPos μ piHat T‖ := by
  let uStar := continuousTracerSolution m s qPos qNeg μ f fStar
  have huStar_nn := continuousTracerSolution_nonneg hm hmono hf hT.le x
  rw [huStar_nn.norm_eq_tsum]; refine Real.tsum_le_of_sum_range_le huStar_nn fun N ↦ ?_
  rcases N with _ | N
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · rw [Finset.sum_range_succ', tracer_zero_eq_zero hm hmono hf hf0 hT.le x, add_zero]
    have hshift {w : ℕ → ℝ} (hw : Summable w) (hnn : ∀ j, 0 ≤ w j) :
        (∑ k ∈ Finset.range N, w (k + 1)) ≤ ∑' j, w j := by
      linarith [Finset.sum_range_succ' w N,
        hw.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ hnn k, hnn 0]
    have hterm (k : ℕ) : uStar T x (k + 1) ≤ piHat (k + 1) *
        exp (-T * birthMin qPos * (1 - s 1) * (1 - μ)) +
        upperErrorSeq s qPos μ piHat T (k + 1) := by
      have hexp : exp (-T * birthMin qPos * (1 - s (k + 1)) * (1 - μ)) ≤
          exp (-T * birthMin qPos * (1 - s 1) * (1 - μ)) := exp_le_exp.mpr <| by
        have := sub_le_sub_left (hmono.fitness.antitone (Nat.le_add_left 1 k)) 1
        have := mul_nonneg (mul_nonneg hT.le hmono.birthMin_pos.le)
          (sub_nonneg.mpr hmono.mu_mem.2.le); nlinarith
      rw [upperErrorSeq_apply hmono.fitness]
      exact (tracer_mutant_le_of_pos hm hmono hf hf0 hpi hratio (Nat.le_add_left 1 k) hT x).trans
        ((mul_le_of_le_one_right (add_nonneg (mul_nonneg (hpi _) (exp_pos _).le)
          (upperErrorCoord_nonneg hmono.fitness hmono.birthMax_pos.le hmono.mu_mem.1.le hpi _
            hT.le)) ((apply_le_norm_lp_one _ 0).trans
          (continuousMildSolution_norm_le_one hm hmono hf.controlled hT x))).trans
          (add_le_add (mul_le_mul_of_nonneg_left hexp (hpi _)) le_rfl))
    have herr_nn := isNonnegSeq_upperErrorSeq hmono hpi hT.le
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (hpi.norm_eq_tsum ▸ hshift (summable_lp_one piHat) hpi) (exp_pos _).le)
      (herr_nn.norm_eq_tsum ▸ hshift (summable_lp_one _) herr_nn)

/-- Uniform extinction in $L_\infty(\mathbb{R}; \ell_1)$ and uniform pointwise $\ell_1$ norm of
`continuousTracerSolution` when $f^*_0 \equiv 0$. -/
theorem tendsto_continuousTracerSolution_zero {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ}
    {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar)
    (hf0 : ∀ x : ℝ, fStar x 0 = 0) :
    let uStar := continuousTracerSolution m s qPos qNeg μ f fStar
    Tendsto (fun T : ℝ ↦ (eLpNorm (uStar T) ⊤ volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦ ‖uStar T x‖) '' univ)) atTop (𝓝 0) := by
  intro uStar; obtain ⟨piHat, hpi, hratio0⟩ := hf.controlled.ratio_control
  let B : ℝ → ℝ := fun T ↦ ‖piHat‖ * exp (-T * birthMin qPos * (1 - s 1) * (1 - μ)) +
    ‖upperErrorSeq s qPos μ piHat T‖
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun T : ℝ ↦ exp (-T * birthMin qPos * (1 - s 1) * (1 - μ)))
        atTop (𝓝 0) := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_id.atTop_mul_const (mul_pos (mul_pos hmono.birthMin_pos
        (hmono.one_sub_s_pos le_rfl)) (sub_pos.mpr hmono.mu_mem.2))))).congr fun _ ↦
      congrArg exp (by dsimp; ring)
    simpa [B] using ((tendsto_const_nhds (x := ‖piHat‖)).mul hexp0).add
      (tendsto_norm_upperErrorSeq_zero hmono hpi)
  have hpt {T : ℝ} (hT : 0 < T) (x : ℝ) : ‖uStar T x‖ ≤ B T :=
    norm_continuousTracerSolution_le hm hmono hf hf0 hpi
      (fun j hj ↦ (hratio0 j hj).mono fun _ h ↦ h.2) hT x
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_) hB0,
    squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (norm_nonneg (uStar T 0)).trans
      (le_csSup ⟨B T, by rintro _ ⟨x, _, rfl⟩; exact hpt hT x⟩ ⟨0, mem_univ 0, rfl⟩))
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ csSup_le
        ⟨‖uStar T 0‖, 0, mem_univ 0, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; exact hpt hT x)) hB0⟩
  have hu_meas : AEStronglyMeasurable (uStar T) volume :=
    ((continuousTracerSolution_continuousOn hm hmono hf).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨hT, mem_univ x⟩).stronglyMeasurable
        |>.aestronglyMeasurable
  rw [eLpNorm_exponent_top hu_meas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall (hpt hT)))).trans_eq (ENNReal.toReal_ofReal (by dsimp [B]; positivity))

/-- Global existence, uniqueness (on $[0, \infty) \times \mathbb{R}$ among continuous tracer mild
solutions and on $(0, \infty) \times \mathbb{R}$ among continuous bounded tracer mild solutions),
$\mathscr{C}^{1,2}$ parabolic regularity, comparison $0 \le u^*_k \le u_k$, and uniform
extinction as $T \to \infty$ for initially mutant-only tracer populations ($f^*_0 \equiv 0$). -/
theorem tracer_dynamics_no_gene_surfing {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ}
    {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) :
    let u := continuousMildSolution m s qPos qNeg μ f
    ∃ uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      IsContinuousTracerSolution m s qPos qNeg μ f fStar uStar ∧
      IsTracerMildSolution m s qPos qNeg μ fStar u uStar ∧
      ContinuousOn (Function.uncurry uStar) (Ioi (0 : ℝ) ×ˢ univ) ∧
      (∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (uStar t) ⊤ volume) < ⊤) ∧
      (∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ uStar t x k)) ∧
      (∀ k : ℕ, ∀ T ≥ 0, ∀ x : ℝ, 0 ≤ uStar T x k ∧ uStar T x k ≤ u T x k) ∧
      (∀ wStar : ℝ → ℝ → ℓ¹(ℕ, ℝ),
        IsContinuousTracerSolution m s qPos qNeg μ f fStar wStar →
          ∀ T ≥ 0, ∀ x : ℝ, wStar T x = uStar T x) ∧
      (∀ wStar : ℝ → ℝ → ℓ¹(ℕ, ℝ),
        IsTracerMildSolution m s qPos qNeg μ fStar u wStar →
        ContinuousOn (Function.uncurry wStar) (Ioi (0 : ℝ) ×ˢ univ) →
        (∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (wStar t) ⊤ volume) < ⊤) →
        ∀ t > 0, ∀ x : ℝ, wStar t x = uStar t x) ∧
      ((∀ x : ℝ, fStar x 0 = 0) →
        Tendsto (fun T : ℝ ↦ (eLpNorm (uStar T) ⊤ volume).toReal) atTop (𝓝 0) ∧
        Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦ ‖uStar T x‖) '' univ)) atTop (𝓝 0)) := by
  obtain ⟨_, _, _, _, _, _, hv_uniq⟩ := existsUnique_continuousTracerSolution hm hmono hf
  exact ⟨continuousTracerSolution m s qPos qNeg μ f fStar,
    continuousTracerSolution_spec hm hmono hf,
    continuousTracerSolution_isTracerMildSolution hm hmono hf,
    continuousTracerSolution_continuousOn hm hmono hf,
    fun _ ↦ continuousTracerSolution_iSup_eLpNorm_lt_top hm hmono hf,
    continuousTracerSolution_contDiff_coord hm hmono hf,
    fun k _ ↦ continuousTracerSolution_le_total hm hmono hf k,
    fun _ hw T hT x ↦ (hv_uniq _ hw T hT x).trans
      (hv_uniq _ (continuousTracerSolution_spec hm hmono hf) T hT x).symm,
    fun _ ↦ eq_continuousTracerSolution_on_pos hm hmono hf,
    tendsto_continuousTracerSolution_zero hm hmono hf⟩

/-- Joint non-vacuity instantiation of tracer extinction in the Foutel-Rodier–Etheridge regime on
`(exampleInitialProfile, exampleTracerProfile)` with multiplicative fitness `geometricFitnessSeq`,
where `exampleTracerProfile ≠ 0` and `exampleTracerProfile · 0 ≡ 0`. -/
theorem tracer_dynamics_no_gene_surfing_foutelEtheridge {m r B μ sParam : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B) (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hs : sParam ∈ Ioo (0 : ℝ) 1) :
    let uStar := continuousTracerSolution m (geometricFitnessSeq sParam)
      (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ
      exampleInitialProfile exampleTracerProfile
    IsMonostableReaction (geometricFitnessSeq sParam)
        (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ ∧
      IsTracerInitialPair exampleInitialProfile exampleTracerProfile ∧
      (∃ x : ℝ, exampleTracerProfile x ≠ 0) ∧ (∀ x : ℝ, exampleTracerProfile x 0 = 0) ∧
      Tendsto (fun T : ℝ ↦ (eLpNorm (uStar T) ⊤ volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦ ‖uStar T x‖) '' univ)) atTop (𝓝 0) :=
  let hmono := isMonostableReaction_foutelEtheridge hr hB hμ
    (isFitnessSeq_geometricFitnessSeq hs) (strictAnti_geometricFitnessSeq hs)
  ⟨hmono, isTracerInitialPair_example, exists_exampleTracerProfile_ne_zero,
    exampleTracerProfile_zero_coord, tendsto_continuousTracerSolution_zero hm hmono
      isTracerInitialPair_example exampleTracerProfile_zero_coord⟩

/-- Concrete zero-hypothesis witness of tracer extinction on a mutant-only tracer profile. -/
theorem tracer_dynamics_no_gene_surfing_example :
    let uStar := continuousTracerSolution 1 (geometricFitnessSeq (1 / 2))
      (foutelEtheridgeBirthPoly 1 1) (foutelEtheridgeDeathPoly 1 1) (1 / 2)
      exampleInitialProfile exampleTracerProfile
    IsMonostableReaction (geometricFitnessSeq (1 / 2))
        (foutelEtheridgeBirthPoly 1 1) (foutelEtheridgeDeathPoly 1 1) (1 / 2) ∧
      IsTracerInitialPair exampleInitialProfile exampleTracerProfile ∧
      (∃ x : ℝ, exampleTracerProfile x ≠ 0) ∧ (∀ x : ℝ, exampleTracerProfile x 0 = 0) ∧
      Tendsto (fun T : ℝ ↦ (eLpNorm (uStar T) ⊤ volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦ ‖uStar T x‖) '' univ)) atTop (𝓝 0) :=
  tracer_dynamics_no_gene_surfing_foutelEtheridge zero_lt_one zero_lt_one zero_le_one
    (by norm_num) (by norm_num)

end Papers.arxiv_2607_12864
