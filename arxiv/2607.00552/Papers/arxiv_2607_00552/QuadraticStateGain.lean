module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_00552.StateFrequency

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# State-Quadratic $L_2$-$L_2$-Gain Bounds via Association Transform

This module formalizes Section 2 of Birgit Hillebrecht, *"$\mathcal{L}_2$-$\mathcal{L}_2$-gain
bounds for quadratic output systems"* (`arXiv:2607.00552v2`, `Hil26.tex:97-215`), proved under
standard Lean axioms:

* $L_2$ and $L_1$ regularity of `quadStateOutput` (`quadStateOutput_memTimeL2`,
  `integrableOn_quadStateOutput_apply`).
* **Lemma 1** (`lem:assoc`, `\eqref{eq:assoc_trafo}`, `\eqref{eq:assoc_trafo_y}`,
  `Hil26.tex:131-140`): association transform identities for `quadKernel` (`assoc_quadKernel`)
  and `quadStateOutput` (`assoc_quadStateOutput`), plus $L_1$ regularity of `quadStateOutput`.
* **Lemma 2** (`lem:y-twonorm-bound-Y-onenorm`, `Hil26.tex:157-164`): output $L_2$-norm bound
  by the bivariate frequency-domain $L_1$-norm (`timeL2NormSq_quadStateOutput_le_freqL1Norm`).
* **Theorem 1** (`thm:central`, `Hil26.tex:118-128`): verbatim state-quadratic $L_2$-$L_2$-gain
  bound in squared (`timeL2NormSq_quadStateOutput_le_sum_sSup`) and unsquared
  (`timeL2Norm_quadStateOutput_le`) form, together with uniform boundedness of the bivariate
  transfer fiber integrals (`bddAbove_range_integral_vecNormSq_bivarTransferQuad`).
* Auxiliary spectral and semidefinite specializations of Theorem 1 (`symmMatrixAbs`, `absMvec`,
  `integral_vecNormSq_bivarTransferQuad_le_abs`,
  `sSup_integral_vecNormSq_bivarTransferQuad_eq_of_semidef`,
  `timeL2Norm_quadStateOutput_le_of_semidef`) showing that when each $M_i$ is positive or
  negative semidefinite, the supremum over $\Omega \in \mathbb{R}$ is attained at $\Omega = 0$
  (used to evaluate the Section 7 example $M = I_3$).
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped Matrix

namespace Papers.arxiv_2607_00552

/-! ### Private Analytical Helpers -/

private lemma pred_sum_finset {α ι E : Type*} [AddCommMonoid E] {P : (α → E) → Prop}
    (h0 : P (fun _ ↦ 0)) (hadd : ∀ {f g}, P f → P g → P (fun x ↦ f x + g x))
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, P (f i)) :
    P (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact hadd (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : α ↦ ∑ i ∈ s, f i x) :=
  pred_sum_finset (P := Continuous) continuous_const Continuous.add s hf

private lemma aestronglyMeasurable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  pred_sum_finset (P := fun g ↦ AEStronglyMeasurable g μ)
    aestronglyMeasurable_const AEStronglyMeasurable.add s hf

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  pred_sum_finset (P := fun g ↦ Integrable g μ) (integrable_zero α E μ) Integrable.add s hf

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma aestronglyMeasurable_pi_fin {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Finite ι] [NormedField 𝕜] {f : α → ι → 𝕜}
    (hf : ∀ i : ι, AEStronglyMeasurable (fun x ↦ f x i) μ) : AEStronglyMeasurable f μ := by
  classical
  have := Fintype.ofFinite ι
  rw [show f = fun x ↦ ∑ i : ι, Pi.single (M := fun _ : ι ↦ 𝕜) i (f x i) from
    funext fun x ↦ funext fun j ↦ by simp [Pi.single_apply]]
  refine aestronglyMeasurable_sum_finset Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (Pi.single (M := fun _ : ι ↦ 𝕜) i) :=
    continuous_pi fun j ↦ by
      by_cases hij : j = i
      · subst hij
        rw [show (fun a : 𝕜 ↦ Pi.single (M := fun _ : ι ↦ 𝕜) j a j) = id by ext a; simp]
        exact continuous_id
      · simpa [Pi.single_apply, hij] using continuous_const
  exact hcont.comp_aestronglyMeasurable (hf i)

private lemma continuous_vecNormSq {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Continuous (vecNormSq : (ι → 𝕜) → ℝ) := by
  rw [show (vecNormSq : (ι → 𝕜) → ℝ) = fun v ↦ ∑ i : ι, ‖v i‖ ^ 2 from funext vecNormSq_def]
  exact continuous_sum_finset Finset.univ fun i _ ↦ (continuous_apply i).norm.pow 2

private lemma continuous_vecNorm {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Continuous (vecNorm : (ι → 𝕜) → ℝ) := by
  rw [show (vecNorm : (ι → 𝕜) → ℝ) = fun v ↦ Real.sqrt (vecNormSq v) from funext vecNorm_def]
  exact Real.continuous_sqrt.comp continuous_vecNormSq

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {φ ψ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 ≤ φ t) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hφm : AEStronglyMeasurable φ μ) (hψm : AEStronglyMeasurable ψ μ)
    (hφ2 : Integrable (fun t ↦ φ t ^ 2) μ) (hψ2 : Integrable (fun t ↦ ψ t ^ 2) μ) :
    ∫ t, φ t * ψ t ∂μ ≤ Real.sqrt (∫ t, φ t ^ 2 ∂μ) * Real.sqrt (∫ t, ψ t ^ 2 ∂μ) := by
  have hφp : MemLp φ (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq_norm hφm]
    exact hφ2.congr (.of_forall fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hφ0 t)])
  have hψp : MemLp ψ (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq_norm hψm]
    exact hψ2.congr (.of_forall fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ0 t)])
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using
    integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
      Real.HolderConjugate.two_two (.of_forall hφ0) (.of_forall hψ0) hφp hψp

private lemma norm_integral_mul_le_sqrt {a b : ℝ → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    ‖∫ t : ℝ, a t * b t‖ ≤
      Real.sqrt (∫ t : ℝ, ‖a t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖b t‖ ^ 2) := by
  have ha2 := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hb2 := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_congr_ae (.of_forall fun t ↦ norm_mul (a t) (b t))]
  exact integral_mul_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha.aestronglyMeasurable.norm hb.aestronglyMeasurable.norm ha2 hb2

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume := by
  rw [show (fun τ : ℝ ↦ t - τ) = (fun x : ℝ ↦ t + x) ∘ (fun τ : ℝ ↦ -τ) from
    funext fun τ ↦ sub_eq_add_neg t τ]
  exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)

private lemma ae_comp_sub_left {α : Type*} {f g : ℝ → α} (h : f =ᵐ[volume] g) (Ω : ℝ) :
    ∀ᵐ ω : ℝ, f (Ω - ω) = g (Ω - ω) :=
  (measurePreserving_sub_left_real Ω).quasiMeasurePreserving.ae_eq_comp h

private lemma memLp_comp_sub_left {f : ℝ → ℂ} (hf : MemLp f 2 volume) (Ω : ℝ) :
    MemLp (fun ω : ℝ ↦ f (Ω - ω)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_sub_left_real Ω)

private lemma quasiMeasurePreserving_sub_prod :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume := by
  have hshear : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) :=
      (measurable_fst.sub measurable_snd).prodMk measurable_snd
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
    exact lintegral_congr fun τ ↦ (measurePreserving_sub_right volume τ).measure_preimage
      (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  exact Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving

private lemma norm_sq_Lp_eq_integral (h : Lp (α := ℝ) ℂ 2 volume) :
    ‖h‖ ^ 2 = ∫ x : ℝ, ‖h x‖ ^ 2 := by
  have hre : ‖h‖ ^ 2 = RCLike.re (inner ℂ h h) := (inner_self_eq_norm_sq (𝕜 := ℂ) h).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner h h)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (h x))

private lemma integrable_mul_of_memLp_two {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t : ℝ ↦ f t * g t) volume := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ((hf2.add hg2).div_const 2).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  rw [norm_mul]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]

private lemma integrable_exp_mul_of_memLp_two {f g : ℝ → ℂ} (Ω : ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) * (f t * g t)) volume := by
  refine (integrable_mul_of_memLp_two hf hg).norm.mono' ?_ (.of_forall fun t ↦ ?_)
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · rw [norm_mul, Complex.norm_exp]; simp

private lemma aestronglyMeasurable_causalL2Fourier {d : Type*} [Fintype d]
    {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    AEStronglyMeasurable (fun ω : ℝ ↦ causalL2Fourier f hf (Complex.I * (ω : ℂ))) volume := by
  refine aestronglyMeasurable_pi_fin fun i ↦ ?_
  have hm := MeasureTheory.Lp.aestronglyMeasurable
    (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _))
  refine (hm.const_mul (Real.sqrt (2 * Real.pi) : ℂ)).congr (.of_forall fun ω ↦ ?_)
  have him : (Complex.I * (ω : ℂ)).im = ω := by simp
  simp [causalL2Fourier_def, him]

private lemma integrable_causalL2Fourier_vecNormSq {d : Type*} [Fintype d]
    {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    Integrable (fun ω : ℝ ↦ vecNormSq (causalL2Fourier f hf (Complex.I * (ω : ℂ)))) volume := by
  simp_rw [vecNormSq_def]
  refine integrable_sum_finset Finset.univ fun i _ ↦ ?_
  let g := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)
  have hg : Integrable (fun ω : ℝ ↦ ‖g ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (MeasureTheory.Lp.aestronglyMeasurable g)).mp
      (MeasureTheory.Lp.memLp g)
  refine (hg.const_mul (2 * Real.pi)).congr (.of_forall fun ω ↦ ?_)
  have him : (Complex.I * (ω : ℂ)).im = ω := by simp
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp only [causalL2Fourier_def, him, g, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h2pi_nn]

private lemma plancherel_mul_exp {f g : ℝ → ℝ}
    (hf_c : ∀ t < 0, f t = 0) (hf2 : MemLp (fun t : ℝ ↦ (f t : ℂ)) 2 volume)
    (hg2 : MemLp (fun t : ℝ ↦ (g t : ℂ)) 2 volume) (Ω : ℝ) :
    (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((f t : ℂ) * (g t : ℂ))) =
      ∫ ω : ℝ,
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ (hf2.toLp _) : ℝ → ℂ) ω *
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ (hg2.toLp _) : ℝ → ℂ) (Ω - ω) := by
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
  let fLp := hf2.toLp (fun t : ℝ ↦ (f t : ℂ))
  let gLp := hg2.toLp (fun t : ℝ ↦ (g t : ℂ))
  let F := U fLp
  let G := U gLp
  set e : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ))
  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t ↦ by rw [Complex.norm_exp]; simp
  have hLHS_univ : (∫ t in Set.Ici (0 : ℝ), e t * ((f t : ℂ) * (g t : ℂ))) =
      ∫ t : ℝ, e t * ((f t : ℂ) * (g t : ℂ)) := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : 0 ≤ t
    · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
    · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), hf_c t (lt_of_not_ge ht)]
  rw [hLHS_univ]
  set LHS := ∫ t : ℝ, e t * ((f t : ℂ) * (g t : ℂ))
  set RHS := ∫ ω : ℝ, (F ω : ℂ) * (G (Ω - ω) : ℂ)
  have hg_sq := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
  have hF_norm : ∫ ω : ℝ, ‖F ω‖ ^ 2 = ∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2 := by
    rw [← norm_sq_Lp_eq_integral F, MeasureTheory.Lp.norm_bochnerPlancherelEquiv,
      norm_sq_Lp_eq_integral fLp]
    exact integral_congr_ae (hf2.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  let gN : ℕ → ℝ → ℂ := fun N t ↦ if |t| ≤ (N : ℝ) then (g t : ℂ) else 0
  let hN : ℕ → ℝ → ℂ := fun N t ↦ Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) * gN N t
  have hnorm_ep : ∀ t : ℝ, ‖Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp]; simp
  have hgN_meas : ∀ N : ℕ, AEStronglyMeasurable (gN N) volume := fun N ↦
    (hg2.aestronglyMeasurable.indicator (measurableSet_Icc (a := -(N : ℝ)) (b := (N : ℝ)))).congr
      (.of_forall fun t ↦ by
        by_cases ht : |t| ≤ (N : ℝ)
        · rw [Set.indicator_of_mem (abs_le.mp ht)]; simp [gN, ht]
        · rw [Set.indicator_of_notMem (fun h ↦ ht (abs_le.mpr h))]; simp [gN, ht])
  have hgN_int : ∀ N : ℕ, Integrable (gN N) volume := fun N ↦ by
    have h1 : Integrable (Set.indicator (Set.Icc (-(N : ℝ)) (N : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)))
        volume := (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine (h1.add hg_sq).mono' (hgN_meas N) (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases ht : |t| ≤ (N : ℝ)
    · rw [Set.indicator_of_mem (abs_le.mp ht)]; simp only [gN, ht, ↓reduceIte]
      nlinarith [sq_nonneg (‖(g t : ℂ)‖ - 1)]
    · rw [Set.indicator_of_notMem (fun h ↦ ht (abs_le.mpr h))]; simp only [gN, ht, ↓reduceIte,
        norm_zero, zero_add]; exact sq_nonneg _
  have hgN2 : ∀ N : ℕ, MemLp (gN N) 2 volume := fun N ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hgN_meas N)]
    refine hg_sq.mono' ((hgN_meas N).norm.pow 2) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht : |t| ≤ (N : ℝ) <;> simp [gN, ht, sq_nonneg]
  have hhN_meas : ∀ N : ℕ, AEStronglyMeasurable (hN N) volume := fun N ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul (hgN_meas N)
  have hhN_int : ∀ N : ℕ, Integrable (hN N) volume := fun N ↦
    (hgN_int N).norm.mono' (hhN_meas N) (.of_forall fun t ↦ by simp [hN, hnorm_ep t])
  have hhN2 : ∀ N : ℕ, MemLp (hN N) 2 volume := fun N ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hhN_meas N)]
    exact ((memLp_two_iff_integrable_sq_norm (hgN_meas N)).mp (hgN2 N)).congr
      (.of_forall fun t ↦ by simp [hN, hnorm_ep t])
  have hbound : ∀ N : ℕ, ‖LHS - RHS‖ ≤
      2 * Real.sqrt (∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2) *
        Real.sqrt (∫ t : ℝ, ‖(g t : ℂ) - gN N t‖ ^ 2) := fun N ↦ by
    let gNLp := (hgN2 N).toLp (gN N)
    let hNLp := (hhN2 N).toLp (hN N)
    have hcg : ∀ t, starRingEnd ℂ (gN N t) = gN N t := fun t ↦ by
      by_cases ht : |t| ≤ (N : ℝ) <;> simp [gN, ht]
    have hfour_pt : ∀ ω : ℝ,
        starRingEnd ℂ (MeasureTheory.bochnerFourier (hN N) ω) =
          MeasureTheory.bochnerFourier (gN N) (Ω - ω) := fun ω ↦ by
      rw [MeasureTheory.bochnerFourier_apply, MeasureTheory.bochnerFourier_apply,
        Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
      congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [hN, smul_eq_mul, map_mul, ← Complex.exp_conj, hcg]
      rw [← mul_assoc, ← Complex.exp_add]; congr 2
      simp only [RCLike.inner_apply, conj_trivial, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hae_hN := (hhN_int N).coeFn_bochnerPlancherelEquiv_toLp (hhN2 N)
    have hae_gN := ae_comp_sub_left ((hgN_int N).coeFn_bochnerPlancherelEquiv_toLp (hgN2 N)) Ω
    have hN_eq : (∫ t : ℝ, e t * ((f t : ℂ) * gN N t)) =
        ∫ ω : ℝ, (F ω : ℂ) * (U gNLp : ℝ → ℂ) (Ω - ω) := by
      have h1 : inner ℂ hNLp fLp = ∫ t : ℝ, e t * ((f t : ℂ) * gN N t) := by
        rw [L2.inner_def]
        refine integral_congr_ae (((hhN2 N).coeFn_toLp.and hf2.coeFn_toLp).mono
          fun t ⟨ht1, ht2⟩ ↦ ?_)
        dsimp only; rw [RCLike.inner_apply', ht1, ht2]
        simp only [hN, map_mul, ← Complex.exp_conj, hcg, Complex.conj_I, Complex.conj_ofReal, e]
        rw [show -Complex.I * (Ω : ℂ) * (t : ℂ) = -(Complex.I * (Ω : ℂ)) * (t : ℂ) by ring]; ring
      have h2 : inner ℂ (U hNLp) F = ∫ ω : ℝ, (F ω : ℂ) * (U gNLp : ℝ → ℂ) (Ω - ω) := by
        rw [L2.inner_def]
        refine integral_congr_ae ((hae_hN.and hae_gN).mono fun ω ⟨h1', h2'⟩ ↦ ?_)
        dsimp only; rw [RCLike.inner_apply', h1', hfour_pt ω, ← h2']; ring
      rw [← h1, ← MeasureTheory.Lp.inner_bochnerPlancherelEquiv hNLp fLp, h2]
    have hG_sub := memLp_comp_sub_left (MeasureTheory.Lp.memLp G) Ω
    have hUN_sub := memLp_comp_sub_left (MeasureTheory.Lp.memLp (U gNLp)) Ω
    have hdiff_time : ‖LHS - ∫ t : ℝ, e t * ((f t : ℂ) * gN N t)‖ ≤
        Real.sqrt (∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2) *
          Real.sqrt (∫ t : ℝ, ‖(g t : ℂ) - gN N t‖ ^ 2) := by
      rw [← integral_sub (integrable_exp_mul_of_memLp_two Ω hf2 hg2)
        (integrable_exp_mul_of_memLp_two Ω hf2 (hgN2 N))]
      have hef2 : MemLp (fun t : ℝ ↦ e t * (f t : ℂ)) 2 volume := by
        have hm : AEStronglyMeasurable (fun t : ℝ ↦ e t * (f t : ℂ)) volume :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
            hf2.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hm]
        exact ((memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2).congr
          (.of_forall fun t ↦ by simp [he_norm t])
      rw [show (fun t : ℝ ↦ e t * ((f t : ℂ) * (g t : ℂ)) - e t * ((f t : ℂ) * gN N t)) =
          fun t : ℝ ↦ (e t * (f t : ℂ)) * ((g t : ℂ) - gN N t) by ext t; ring]
      refine (norm_integral_mul_le_sqrt hef2 (hg2.sub (hgN2 N))).trans_eq ?_
      congr 2; exact integral_congr_ae (.of_forall fun t ↦ by simp [he_norm t])
    have hdiff_freq : ‖RHS - ∫ ω : ℝ, (F ω : ℂ) * (U gNLp : ℝ → ℂ) (Ω - ω)‖ ≤
        Real.sqrt (∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2) *
          Real.sqrt (∫ t : ℝ, ‖(g t : ℂ) - gN N t‖ ^ 2) := by
      rw [← integral_sub (integrable_mul_of_memLp_two (MeasureTheory.Lp.memLp F) hG_sub)
        (integrable_mul_of_memLp_two (MeasureTheory.Lp.memLp F) hUN_sub),
        show (fun ω : ℝ ↦ (F ω : ℂ) * (G (Ω - ω) : ℂ) - (F ω : ℂ) * (U gNLp : ℝ → ℂ) (Ω - ω)) =
          fun ω : ℝ ↦ (F ω : ℂ) * ((G (Ω - ω) : ℂ) - (U gNLp : ℝ → ℂ) (Ω - ω)) by ext ω; ring]
      refine (norm_integral_mul_le_sqrt (MeasureTheory.Lp.memLp F) (hG_sub.sub hUN_sub)).trans_eq ?_
      rw [hF_norm]; congr 2
      have hUsub_ae : ∀ᵐ ω : ℝ, (G (Ω - ω) : ℂ) - (U gNLp : ℝ → ℂ) (Ω - ω) =
          (U (gLp - gNLp) : ℝ → ℂ) (Ω - ω) := by
        rw [map_sub U gLp gNLp]
        exact (ae_comp_sub_left (Lp.coeFn_sub G (U gNLp)) Ω).mono fun ω hω ↦ hω.symm
      have hstep : (∫ a : ℝ, ‖((fun ω ↦ (G (Ω - ω) : ℂ)) -
            fun ω ↦ (U gNLp : ℝ → ℂ) (Ω - ω)) a‖ ^ 2) =
          ∫ ω : ℝ, ‖(U (gLp - gNLp) : ℝ → ℂ) (Ω - ω)‖ ^ 2 :=
        integral_congr_ae (hUsub_ae.mono fun ω hω ↦ by dsimp only [Pi.sub_apply]; rw [hω])
      rw [hstep, integral_sub_left_eq_self (fun ω : ℝ ↦ ‖(U (gLp - gNLp) : ℝ → ℂ) ω‖ ^ 2) volume Ω,
        ← norm_sq_Lp_eq_integral (U (gLp - gNLp)), MeasureTheory.Lp.norm_bochnerPlancherelEquiv,
        norm_sq_Lp_eq_integral (gLp - gNLp)]
      exact integral_congr_ae
        (((Lp.coeFn_sub gLp gNLp).and (hg2.coeFn_toLp.and (hgN2 N).coeFn_toLp)).mono
          fun t ⟨hs, hgt, hgNt⟩ ↦ by dsimp only; rw [hs, Pi.sub_apply, hgt, hgNt])
    calc ‖LHS - RHS‖
        = ‖(LHS - ∫ t : ℝ, e t * ((f t : ℂ) * gN N t)) -
            (RHS - ∫ ω : ℝ, (F ω : ℂ) * (U gNLp : ℝ → ℂ) (Ω - ω))‖ := by
            congr 1; rw [hN_eq]; ring
      _ ≤ ‖LHS - ∫ t : ℝ, e t * ((f t : ℂ) * gN N t)‖ +
          ‖RHS - ∫ ω : ℝ, (F ω : ℂ) * (U gNLp : ℝ → ℂ) (Ω - ω)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt (∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2) *
            Real.sqrt (∫ t : ℝ, ‖(g t : ℂ) - gN N t‖ ^ 2) := by linarith
  have htend_sq : Tendsto (fun N : ℕ ↦ ∫ t : ℝ, ‖(g t : ℂ) - gN N t‖ ^ 2) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ ‖(g t : ℂ)‖ ^ 2)
      (fun N ↦ ((hg2.aestronglyMeasurable.sub (hgN_meas N)).norm.pow 2)) hg_sq
      (fun N ↦ .of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases ht : |t| ≤ (N : ℝ) <;> simp [gN, ht, sq_nonneg])
      (.of_forall fun t ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |t|) fun N hN ↦ by
        simp [gN, (Nat.le_ceil |t|).trans (Nat.cast_le.mpr hN)])
  have htend_rhs : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt (∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2) *
      Real.sqrt (∫ t : ℝ, ‖(g t : ℂ) - gN N t‖ ^ 2)) atTop (nhds 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp htend_sq).const_mul
      (2 * Real.sqrt (∫ t : ℝ, ‖(f t : ℂ)‖ ^ 2))
    simpa [Real.sqrt_zero] using h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hbound))

private lemma integrable_frobNormSq_stateTransferMat_imag {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    Integrable (fun ω : ℝ ↦ frobNormSq (stateTransferMat A B (Complex.I * (ω : ℂ)))) volume := by
  let f : ℝ → (n × m) → ℝ := fun t ij ↦
    if 0 ≤ t then ((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) ij.1 ij.2 else 0
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcont : Continuous (fun t : ℝ ↦ fun ij : n × m ↦
        ((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) ij.1 ij.2) :=
      continuous_pi fun ij ↦ continuous_exp_smul_mul_entry A (1 : Matrix n n ℝ) B ij.1 ij.2
    exact (hcont.aestronglyMeasurable.indicator (measurableSet_Ici (a := (0 : ℝ)))).congr
      (.of_forall fun t ↦ funext fun ij ↦ by by_cases ht : 0 ≤ t <;> simp [f, ht])
  have hf_int_sq : IntegrableOn (fun t : ℝ ↦ vecNormSq (f t)) (Set.Ici 0) volume := by
    obtain ⟨K, α, _, hα, hF⟩ := exists_exp_decay_frobNorm_mul hA (1 : Matrix n n ℝ) B
    refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici (by positivity : 0 < 2 * α)).const_mul
      (K ^ 2)) ((continuous_vecNormSq (ι := n × m) (𝕜 := ℝ)).comp_aestronglyMeasurable
      hf_meas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h0 : 0 ≤ t := Set.mem_Ici.mp ht
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _),
      show vecNormSq (f t) = frobNormSq ((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) by
        simp [vecNormSq_def, frobNormSq_def, Fintype.sum_prod_type, f, h0], ← sq_frobNorm]
    calc frobNorm ((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) ^ 2
        ≤ (K * Real.exp (-α * t)) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) (hF t h0) 2
      _ = K ^ 2 * Real.exp (-(2 * α) * t) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hf_mem : MemTimeL2 f :=
    memTimeL2_iff.mpr ⟨fun t ht ↦ funext fun ij ↦ by simp [f, not_le.mpr ht], hf_meas, hf_int_sq⟩
  have hf_int : ∀ ij : n × m, IntegrableOn (fun t : ℝ ↦ f t ij) (Set.Ici 0) volume := fun ij ↦
    (integrableOn_exp_smul_mul_entry hA (1 : Matrix n n ℝ) B ij.1 ij.2).congr_fun
      (fun t ht ↦ by simp [f, Set.mem_Ici.mp ht]) measurableSet_Ici
  refine (integrable_causalL2Fourier_vecNormSq hf_mem).congr ?_
  filter_upwards [causalL2Fourier_ae_eq_laplaceAxis hf_mem hf_int] with ω hω
  rw [hω, vecNormSq_def, frobNormSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 2; rw [laplaceAxis_apply]
  have h1 : (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
      (f t (a, b) : ℂ)) =
      ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) a b : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by simp [f, Set.mem_Ici.mp ht]
  rw [h1, laplaceAxis_exp_smul_mul_entry hA (1 : Matrix n n ℝ) B ω a b]; simp

private lemma continuous_bivarTransferQuad_imag {n m p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Ω : ℝ) (i : p) :
    Continuous (fun ω : ℝ ↦
      bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i) := by
  have hG1 := continuous_stateTransferMat_imag hA B
  have hG2 : Continuous (fun ω : ℝ ↦
      stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ))) := by
    rw [show (fun ω : ℝ ↦ stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ))) =
        fun ω : ℝ ↦ stateTransferMat A B (Complex.I * ((Ω - ω : ℝ) : ℂ)) from
      funext fun ω ↦ by congr 1; push_cast; ring]
    exact hG1.comp (continuous_const.sub continuous_id)
  refine continuous_pi fun jk ↦ ?_
  simp only [bivarTransferQuad_def, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  exact continuous_sum_finset Finset.univ fun ab _ ↦ continuous_const.mul
    (((continuous_apply jk.1).comp ((continuous_apply ab.1).comp hG1)).mul
      ((continuous_apply jk.2).comp ((continuous_apply ab.2).comp hG2)))

private lemma vecNormSq_bivarTransferQuad_le {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (s₁ s₂ : ℂ) (i : p) :
    vecNormSq (bivarTransferQuad A B Mvec s₁ s₂ i) ≤
      frobNormSq (stateTransferMat A B s₂) * frobNormSq (vtf (Mvec i)) *
        frobNormSq (stateTransferMat A B s₁) := by
  rw [bivarTransferQuad_row_eq_vec, ← frobNormSq_eq_vecNormSq_vec, ← sq_frobNorm]
  have h1 := frobNorm_mul_le
    ((stateTransferMat A B s₂)ᵀ * (vtf (Mvec i)).map Complex.ofReal) (stateTransferMat A B s₁)
  have h2 := frobNorm_mul_le (stateTransferMat A B s₂)ᵀ ((vtf (Mvec i)).map Complex.ofReal)
  rw [show frobNorm (stateTransferMat A B s₂)ᵀ = frobNorm (stateTransferMat A B s₂) by
      rw [frobNorm_def, frobNorm_def, frobNormSq_transpose],
    show frobNorm ((vtf (Mvec i)).map Complex.ofReal) = frobNorm (vtf (Mvec i)) by
      rw [frobNorm_def, frobNorm_def]; congr 1; simp [frobNormSq_def]] at h2
  have hle := h1.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))
  simpa only [mul_pow, sq_frobNorm] using pow_le_pow_left₀ (frobNorm_nonneg _) hle 2

private lemma integrable_vecNormSq_bivarTransferQuad {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (Ω : ℝ) (i : p) :
    Integrable (fun ω : ℝ ↦ vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)) volume := by
  obtain ⟨CG, _, hCG⟩ := exists_bound_frobNorm_stateTransferMat_imag hA B
  refine ((integrable_frobNormSq_stateTransferMat_imag hA B).const_mul
      (CG ^ 2 * frobNormSq (vtf (Mvec i)))).mono'
    ((continuous_vecNormSq (ι := m × m) (𝕜 := ℂ)).comp
      (continuous_bivarTransferQuad_imag hA B Mvec Ω i)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
  have hCG2 : frobNormSq (stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ))) ≤
      CG ^ 2 := by
    rw [show Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) = Complex.I * ((Ω - ω : ℝ) : ℂ) by
      push_cast; ring, ← sq_frobNorm]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (hCG (Ω - ω)) 2
  exact (vecNormSq_bivarTransferQuad_le A B Mvec _ _ i).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCG2 (frobNormSq_nonneg _)) (frobNormSq_nonneg _))

private lemma integrable_prod_vecNormSq_causalL2Fourier {m : Type*} [Fintype m]
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    Integrable (fun p : ℝ × ℝ ↦ vecNormSq (causalL2Fourier u hu (Complex.I * (p.2 : ℂ))) *
      vecNormSq (causalL2Fourier u hu (Complex.I * ((p.1 - p.2 : ℝ) : ℂ))))
      (volume.prod volume) := by
  have hintU := integrable_causalL2Fourier_vecNormSq hu
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      vecNormSq (causalL2Fourier u hu (Complex.I * (p.2 : ℂ))) *
        vecNormSq (causalL2Fourier u hu (Complex.I * ((p.1 - p.2 : ℝ) : ℂ))))
      (volume.prod volume) :=
    (hintU.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hintU.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod)
  rw [integrable_prod_iff' hmeas]
  refine ⟨.of_forall fun ω ↦ by simpa using (hintU.comp_sub_right ω).const_mul _, ?_⟩
  rw [show (fun ω : ℝ ↦ ∫ Ω : ℝ, ‖vecNormSq (causalL2Fourier u hu (Complex.I * (ω : ℂ))) *
      vecNormSq (causalL2Fourier u hu (Complex.I * ((Ω - ω : ℝ) : ℂ)))‖) =
      fun ω : ℝ ↦ vecNormSq (causalL2Fourier u hu (Complex.I * (ω : ℂ))) *
        freqL2NormSq (causalL2Fourier u hu) from funext fun ω ↦ by
    rw [integral_congr_ae (.of_forall fun Ω ↦
        Real.norm_of_nonneg (mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))),
      integral_const_mul, integral_sub_right_eq_self
        (fun τ : ℝ ↦ vecNormSq (causalL2Fourier u hu (Complex.I * (τ : ℂ)))) ω, freqL2NormSq_def]]
  exact hintU.mul_const _

private lemma isSymm_of_posSemidef_or_neg {n : Type*} {M : Matrix n n ℝ}
    (hM : M.PosSemidef ∨ (-M).PosSemidef) : M.IsSymm := by
  rcases hM with hpos | hneg
  · exact Matrix.isHermitian_iff_isSymm.mp hpos.1
  · have h := congrArg Neg.neg hneg.1
    rw [Matrix.conjTranspose_neg, neg_neg, neg_neg] at h
    exact Matrix.isHermitian_iff_isSymm.mp h

/-! ### 1. Regularity of the State-Quadratic Output (`Hil26.tex:99-140`) -/

/-- **$L_2$ regularity of the state-quadratic output** (`\eqref{eq:base}`, `Hil26.tex:99-128`):
for Hurwitz $A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$, the output
$y_{\mathcal{M}}(t) = \mathcal{M}(x(t) \otimes x(t))$ belongs to
$L_2([0, \infty), \mathbb{R}^p)$. -/
theorem quadStateOutput_memTimeL2 {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    MemTimeL2 (quadStateOutput A B Mvec u) := by
  have hx2 := causalState_memTimeL2 hA B hu
  have hxinf := causalState_memTimeLinf hA B hu
  set Cx := timeLinfNorm (causalState A B u)
  have hcausal : ∀ t < 0, quadStateOutput A B Mvec u t = 0 := fun t ht ↦ funext fun i ↦ by
    simp [quadStateOutput_def, hx2.causal t ht, Matrix.mulVec, dotProduct]
  have hcont_map : Continuous (fun v : n → ℝ ↦ Mvec *ᵥ vecKronecker v v) := by
    rw [show (fun v : n → ℝ ↦ Mvec *ᵥ vecKronecker v v) =
        fun v i ↦ ∑ ab : n × n, Mvec i ab * (v ab.1 * v ab.2) from
      funext fun v ↦ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, vecKronecker_apply]]
    exact continuous_pi fun i ↦ continuous_sum_finset Finset.univ fun ab _ ↦
      continuous_const.mul ((continuous_apply ab.1).mul (continuous_apply ab.2))
  have hmeas : AEStronglyMeasurable (quadStateOutput A B Mvec u) volume := by
    rw [show quadStateOutput A B Mvec u = fun t ↦
        Mvec *ᵥ vecKronecker (causalState A B u t) (causalState A B u t) from
      funext (quadStateOutput_def A B Mvec u)]
    exact hcont_map.comp_aestronglyMeasurable hx2.aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ ↦ vecNormSq (quadStateOutput A B Mvec u t))
      (Set.Ici 0) volume := by
    refine (hx2.integrableOn.const_mul (frobNormSq Mvec * Cx ^ 2)).mono'
      ((continuous_vecNormSq (ι := p) (𝕜 := ℝ)).comp_aestronglyMeasurable hmeas.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _), quadStateOutput_def]
    have hxt : vecNormSq (causalState A B u t) ≤ Cx ^ 2 := by
      rw [← sq_vecNorm]
      exact pow_le_pow_left₀ (vecNorm_nonneg _)
        (hxinf.vecNorm_le_timeLinfNorm (Set.mem_Ici.mp ht)) 2
    calc vecNormSq (Mvec *ᵥ vecKronecker (causalState A B u t) (causalState A B u t))
        ≤ frobNormSq Mvec * vecNormSq (vecKronecker (causalState A B u t) (causalState A B u t)) :=
          vecNormSq_mulVec_le_frobNormSq_mul_vecNormSq _ _
      _ = frobNormSq Mvec * (vecNormSq (causalState A B u t) *
            vecNormSq (causalState A B u t)) := by rw [vecNormSq_vecKronecker]
      _ ≤ frobNormSq Mvec * (Cx ^ 2 * vecNormSq (causalState A B u t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxt (vecNormSq_nonneg _)) (frobNormSq_nonneg _)
      _ = (frobNormSq Mvec * Cx ^ 2) * vecNormSq (causalState A B u t) := by ring
  exact memTimeL2_iff.mpr ⟨hcausal, hmeas, hint⟩

/-- **Coordinatewise $L_1$ integrability of the state-quadratic output** (Lemma 1, `lem:assoc`,
`Hil26.tex:131-140`): since $x \in L_2([0, \infty), \mathbb{R}^n)$, every quadratic coordinate
$y_{\mathcal{M}, i}$ is integrable on $[0, \infty)$, so $y \in L_1(\mathbb{R}_+, \mathbb{R}^p)$. -/
theorem integrableOn_quadStateOutput_apply {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u)
    (i : p) :
    IntegrableOn (fun t : ℝ ↦ quadStateOutput A B Mvec u t i) (Set.Ici 0) volume := by
  have hx2 := causalState_memTimeL2 hA B hu
  have hcont : Continuous (fun v : n → ℝ ↦ (Mvec *ᵥ vecKronecker v v) i) := by
    rw [show (fun v : n → ℝ ↦ (Mvec *ᵥ vecKronecker v v) i) =
        fun v ↦ ∑ ab : n × n, Mvec i ab * (v ab.1 * v ab.2) from
      funext fun v ↦ by simp [Matrix.mulVec, dotProduct, vecKronecker_apply]]
    exact continuous_sum_finset Finset.univ fun ab _ ↦
      continuous_const.mul ((continuous_apply ab.1).mul (continuous_apply ab.2))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ quadStateOutput A B Mvec u t i)
      (volume.restrict (Set.Ici 0)) := by
    rw [show (fun t : ℝ ↦ quadStateOutput A B Mvec u t i) =
        fun t ↦ (Mvec *ᵥ vecKronecker (causalState A B u t) (causalState A B u t)) i from
      funext fun t ↦ congr_fun (quadStateOutput_def A B Mvec u t) i]
    exact (hcont.comp_aestronglyMeasurable hx2.aestronglyMeasurable).restrict
  refine (hx2.integrableOn.const_mul (vecNorm (Mvec i))).mono' hmeas (.of_forall fun t ↦ ?_)
  rw [quadStateOutput_def]
  change ‖Mvec i ⬝ᵥ vecKronecker (causalState A B u t) (causalState A B u t)‖ ≤ _
  calc ‖Mvec i ⬝ᵥ vecKronecker (causalState A B u t) (causalState A B u t)‖
      ≤ vecNorm (Mvec i) * vecNorm (vecKronecker (causalState A B u t) (causalState A B u t)) :=
        norm_dotProduct_le_vecNorm_mul_vecNorm _ _
    _ = vecNorm (Mvec i) * vecNormSq (causalState A B u t) := by
        rw [vecNorm_vecKronecker, ← sq, sq_vecNorm]

/-! ### 2. Lemma 1: Association Transform (`lem:assoc`, `Hil26.tex:131-140`) -/

/-- **Lemma 1: Association transform for the quadratic state kernel** (`lem:assoc`,
`\eqref{eq:assoc_trafo}`, `Hil26.tex:131-140`): for Hurwitz $A$ and $\Omega \in \mathbb{R}$,
$$\int_0^\infty \mathrm{e}^{-i\Omega t} h_{\mathcal{M}}(t, t)\,\mathrm{d}t =
  \frac{1}{2\pi} \int_{-\infty}^\infty
    \widetilde{G}(i\omega, i\Omega - i\omega)\,\mathrm{d}\omega.$$ -/
theorem assoc_quadKernel {n m p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Ω : ℝ) (i : p) (jk : m × m) :
    (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((quadKernel A B Mvec t t i jk : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω : ℝ, bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i jk := by
  let g : n → m → ℝ → ℝ := fun a j t ↦
    if 0 ≤ t then ((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) a j else 0
  have hg_int_R : ∀ a j, Integrable (fun t : ℝ ↦ (g a j t : ℂ)) volume := fun a j ↦ by
    have h1 : IntegrableOn (fun t : ℝ ↦
        ((((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) a j : ℝ) : ℂ)) (Set.Ici 0) volume :=
      Complex.ofRealCLM.integrable_comp
        (integrableOn_exp_smul_mul_entry hA (1 : Matrix n n ℝ) B a j)
    rw [← integrable_indicator_iff measurableSet_Ici] at h1
    exact h1.congr (.of_forall fun t ↦ by
      by_cases ht : 0 ≤ t <;> simp [g, ht, Set.indicator_of_mem, Set.indicator_of_notMem])
  have hg2 : ∀ a j, MemLp (fun t : ℝ ↦ (g a j t : ℂ)) 2 volume := fun a j ↦ by
    obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
    set Cj : ℝ := ∑ c : n, K * ‖B c j‖
    rw [memLp_two_iff_integrable_sq_norm (hg_int_R a j).aestronglyMeasurable]
    refine ((integrable_indicator_iff measurableSet_Ici).mpr
      ((integrableOn_exp_neg_mul_Ici (by positivity : 0 < 2 * α)).const_mul (Cj ^ 2))).mono'
      ((hg_int_R a j).aestronglyMeasurable.norm.pow 2) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      simp only [g, ht, ↓reduceIte, Complex.norm_real, Matrix.one_mul]
      have hle : ‖(NormedSpace.exp (t • A) * B) a j‖ ≤ Cj * Real.exp (-α * t) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [norm_mul]
        calc ‖NormedSpace.exp (t • A) a c‖ * ‖B c j‖
            ≤ (K * Real.exp (-α * t)) * ‖B c j‖ :=
              mul_le_mul_of_nonneg_right (hE t ht a c) (norm_nonneg _)
          _ = K * ‖B c j‖ * Real.exp (-α * t) := by ring
      calc ‖(NormedSpace.exp (t • A) * B) a j‖ ^ 2
          ≤ (Cj * Real.exp (-α * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = Cj ^ 2 * Real.exp (-(2 * α) * t) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht)]; simp [g, ht]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hsqrt_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by positivity)
  have hfour_g : ∀ a j, ∀ᵐ ω : ℝ,
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hg2 a j).toLp _) : ℝ → ℂ) ω =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          stateTransferMat A B (Complex.I * (ω : ℂ)) a j := fun a j ↦ by
    filter_upwards [(hg_int_R a j).coeFn_bochnerPlancherelEquiv_toLp (hg2 a j)] with ω hω
    rw [hω]
    have hsf := scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier (fun t ↦ (g a j t : ℂ)) ω
    have hsf_eq : scalarFourierAxis (fun t ↦ (g a j t : ℂ)) ω =
        stateTransferMat A B (Complex.I * (ω : ℂ)) a j := by
      rw [scalarFourierAxis_def]
      have h1 : (∫ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * (g a j t : ℂ)) =
          ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
            ((((1 : Matrix n n ℝ) * NormedSpace.exp (t • A) * B) a j : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Ici]
        exact integral_congr_ae (.of_forall fun t ↦ by by_cases ht : 0 ≤ t <;> simp [g, ht])
      rw [h1, laplaceAxis_exp_smul_mul_entry hA (1 : Matrix n n ℝ) B ω a j]; simp
    rw [← hsf_eq, hsf, inv_mul_cancel_left₀ hsqrt_ne]
  have hpair : ∀ ab : n × n,
      (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
          ((g ab.1 jk.1 t : ℂ) * (g ab.2 jk.2 t : ℂ))) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ω : ℝ, stateTransferMat A B (Complex.I * (ω : ℂ)) ab.1 jk.1 *
            stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 jk.2 :=
    fun ab ↦ by
      rw [plancherel_mul_exp (fun t ht ↦ by simp [g, not_le.mpr ht])
        (hg2 ab.1 jk.1) (hg2 ab.2 jk.2) Ω, ← integral_const_mul]
      refine integral_congr_ae (((hfour_g ab.1 jk.1).and
        (ae_comp_sub_left (hfour_g ab.2 jk.2) Ω)).mono fun ω ⟨h1, h2⟩ ↦ ?_)
      dsimp only
      rw [h1, h2, show Complex.I * ((Ω - ω : ℝ) : ℂ) = Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) by
        push_cast; ring]
      set a1 := stateTransferMat A B (Complex.I * (ω : ℂ)) ab.1 jk.1
      set a2 := stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 jk.2
      rw [show ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * a1 *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * a2) =
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) *
          (a1 * a2) by ring, hsq]
  have hint_t : ∀ ab : n × n, IntegrableOn (fun t : ℝ ↦
      ((Mvec i ab : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((g ab.1 jk.1 t : ℂ) * (g ab.2 jk.2 t : ℂ)))) (Set.Ici 0) volume := fun ab ↦
    ((integrable_exp_mul_of_memLp_two Ω (hg2 ab.1 jk.1) (hg2 ab.2 jk.2)).integrableOn).const_mul _
  have hint_w : ∀ ab : n × n, Integrable (fun ω : ℝ ↦
      ((Mvec i ab : ℝ) : ℂ) * (stateTransferMat A B (Complex.I * (ω : ℂ)) ab.1 jk.1 *
        stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 jk.2)) volume :=
    fun ab ↦ by
      let U := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
      have h1 := integrable_mul_of_memLp_two
        (MeasureTheory.Lp.memLp (U ((hg2 ab.1 jk.1).toLp _)))
        (memLp_comp_sub_left (MeasureTheory.Lp.memLp (U ((hg2 ab.2 jk.2).toLp _))) Ω)
      refine ((h1.const_mul ((2 * Real.pi : ℝ) : ℂ)).congr ?_).const_mul _
      filter_upwards [(hfour_g ab.1 jk.1).and (ae_comp_sub_left (hfour_g ab.2 jk.2) Ω)]
        with ω ⟨h1', h2'⟩
      rw [h1', h2', show Complex.I * ((Ω - ω : ℝ) : ℂ) =
        Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) by push_cast; ring]
      set a1 := stateTransferMat A B (Complex.I * (ω : ℂ)) ab.1 jk.1
      set a2 := stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 jk.2
      rw [show ((2 * Real.pi : ℝ) : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * a1 *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * a2)) =
          (((2 * Real.pi : ℝ) : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)) * (a1 * a2) by ring,
        hsq, mul_inv_cancel₀ h2pi_ne, one_mul]
  have hLHS : (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
      ((quadKernel A B Mvec t t i jk : ℝ) : ℂ)) =
      ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
        ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
          ((g ab.1 jk.1 t : ℂ) * (g ab.2 jk.2 t : ℂ)) := by
    have hcongr : (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((quadKernel A B Mvec t t i jk : ℝ) : ℂ)) =
        ∫ t in Set.Ici (0 : ℝ), ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
            ((g ab.1 jk.1 t : ℂ) * (g ab.2 jk.2 t : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      have h0 : 0 ≤ t := Set.mem_Ici.mp ht
      simp only [quadKernel_def, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, g, h0, ↓reduceIte, Matrix.one_mul]
      exact Finset.sum_congr rfl fun ab _ ↦ by ring
    rw [hcongr, integral_sum_finset Finset.univ fun ab _ ↦ hint_t ab]
    exact Finset.sum_congr rfl fun ab _ ↦ integral_const_mul _ _
  have hRHS : (∫ ω : ℝ, bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
      (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i jk) =
      ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
        ∫ ω : ℝ, stateTransferMat A B (Complex.I * (ω : ℂ)) ab.1 jk.1 *
          stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 jk.2 := by
    rw [show (fun ω : ℝ ↦ bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i jk) =
        fun ω : ℝ ↦ ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
          (stateTransferMat A B (Complex.I * (ω : ℂ)) ab.1 jk.1 *
            stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 jk.2) from
      funext fun ω ↦ by simp [bivarTransferQuad_def, Matrix.mul_apply, Matrix.kroneckerMap_apply],
      integral_sum_finset Finset.univ fun ab _ ↦ hint_w ab]
    exact Finset.sum_congr rfl fun ab _ ↦ integral_const_mul _ _
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ab _ ↦ by rw [hpair ab]; ring

/-- **Lemma 1: Association transform for the state-quadratic output** (`lem:assoc`,
`\eqref{eq:assoc_trafo_y}`, `Hil26.tex:131-140`): for Hurwitz $A$ and
$u \in L_2([0, \infty), \mathbb{R}^m)$,
$$Y(i\Omega) = \frac{1}{2\pi} \int_{-\infty}^\infty
  \widetilde{Y}(i\omega, i\Omega - i\omega)\,\mathrm{d}\omega.$$ -/
theorem assoc_quadStateOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (Ω : ℝ) (i : p) :
    laplaceAxis (quadStateOutput A B Mvec u) (Complex.I * (Ω : ℂ)) i =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω : ℝ, bivarFreqOutputQuad A B Mvec (causalL2Fourier u hu)
          (Complex.I * (ω : ℂ)) (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i := by
  have hx := causalState_memTimeL2 hA B hu
  set x := causalState A B u
  set X := causalL2Fourier x hx
  set U := causalL2Fourier u hu
  have hX_ae := causalL2Fourier_causalState_ae hA B hu
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by norm_cast; exact Real.mul_self_sqrt (by positivity)
  have hpair : ∀ ab : n × n,
      (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
          ((x t ab.1 : ℂ) * (x t ab.2 : ℂ))) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ω : ℝ, X (Complex.I * (ω : ℂ)) ab.1 *
            X (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2 := fun ab ↦ by
    rw [plancherel_mul_exp (fun t ht ↦ by simp [x, hx.causal t ht])
      (hx.memLp_coord ab.1) (hx.memLp_coord ab.2) Ω, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have him1 : (Complex.I * (ω : ℂ)).im = ω := by simp
    have him2 : (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)).im = Ω - ω := by simp
    simp only [X, causalL2Fourier_def, him1, him2]
    set z1 := (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hx.memLp_coord ab.1).toLp _) :
      ℝ → ℂ) ω
    set z2 := (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hx.memLp_coord ab.2).toLp _) :
      ℝ → ℂ) (Ω - ω)
    calc z1 * z2 = (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)) * (z1 * z2) := by
            rw [inv_mul_cancel₀ h2pi_ne, one_mul]
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z1 *
              (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z2)) := by rw [← hsq]; ring
  have hint_t : ∀ ab : n × n, IntegrableOn (fun t : ℝ ↦
      ((Mvec i ab : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((x t ab.1 : ℂ) * (x t ab.2 : ℂ)))) (Set.Ici 0) volume := fun ab ↦
    ((integrable_exp_mul_of_memLp_two Ω (hx.memLp_coord ab.1)
      (hx.memLp_coord ab.2)).integrableOn).const_mul _
  have hint_w : ∀ ab : n × n, Integrable (fun ω : ℝ ↦
      ((Mvec i ab : ℝ) : ℂ) * (X (Complex.I * (ω : ℂ)) ab.1 *
        X (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2)) volume := fun ab ↦ by
    let P := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
    have h1 := integrable_mul_of_memLp_two
      (MeasureTheory.Lp.memLp (P ((hx.memLp_coord ab.1).toLp _)))
      (memLp_comp_sub_left (MeasureTheory.Lp.memLp (P ((hx.memLp_coord ab.2).toLp _))) Ω)
    refine ((h1.const_mul ((2 * Real.pi : ℝ) : ℂ)).congr (.of_forall fun ω ↦ ?_)).const_mul _
    have him1 : (Complex.I * (ω : ℂ)).im = ω := by simp
    have him2 : (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)).im = Ω - ω := by simp
    simp only [X, causalL2Fourier_def, him1, him2, P]; rw [← hsq]; ring
  have hLHS : laplaceAxis (quadStateOutput A B Mvec u) (Complex.I * (Ω : ℂ)) i =
      ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
        ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
          ((x t ab.1 : ℂ) * (x t ab.2 : ℂ)) := by
    rw [laplaceAxis_apply]
    have hcongr : (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((quadStateOutput A B Mvec u t i : ℝ) : ℂ)) =
        ∫ t in Set.Ici (0 : ℝ), ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
            ((x t ab.1 : ℂ) * (x t ab.2 : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      simp only [quadStateOutput_def, Matrix.mulVec, dotProduct, vecKronecker_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, x]
      exact Finset.sum_congr rfl fun ab _ ↦ by ring
    rw [hcongr, integral_sum_finset Finset.univ fun ab _ ↦ hint_t ab]
    exact Finset.sum_congr rfl fun ab _ ↦ integral_const_mul _ _
  have hRHS_X : (∫ ω : ℝ, ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
      (X (Complex.I * (ω : ℂ)) ab.1 *
        X (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2)) =
      ∫ ω : ℝ, bivarFreqOutputQuad A B Mvec U
        (Complex.I * (ω : ℂ)) (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i := by
    refine integral_congr_ae ((hX_ae.and (ae_comp_sub_left hX_ae Ω)).mono fun ω ⟨h1, h2⟩ ↦ ?_)
    dsimp only
    have hs2 : Complex.I * ((Ω - ω : ℝ) : ℂ) = Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) := by
      push_cast; ring
    rw [hs2] at h2
    have hmul : (∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
        (X (Complex.I * (ω : ℂ)) ab.1 * X (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) ab.2)) =
        (Mvec.map Complex.ofReal *ᵥ vecKronecker (X (Complex.I * (ω : ℂ)))
          (X (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)))) i := by
      simp [Matrix.mulVec, dotProduct, vecKronecker_apply]
    rw [hmul]; simp only [X, U, x]
    rw [h1, h2, ← kronecker_mulVec_vecKronecker, Matrix.mulVec_mulVec,
      bivarFreqOutputQuad_def, bivarTransferQuad_def]
  rw [hLHS, ← hRHS_X, integral_sum_finset Finset.univ fun ab _ ↦ hint_w ab, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ab _ ↦ by rw [hpair ab, integral_const_mul]; ring

/-! ### 3. Lemma 2 and Theorem 1 (`lem:y-twonorm-bound-Y-onenorm`, `thm:central`) -/

/-- **Uniform boundedness of bivariate transfer fiber norms** (`thm:central`,
`Hil26.tex:118-128, 189-193`): for Hurwitz $A$,
$\Omega \mapsto \int_{-\infty}^\infty \|\widetilde{G}_i(i\omega, i\Omega - i\omega)\|_2^2\,
\mathrm{d}\omega$ is bounded above on $\mathbb{R}$. -/
theorem bddAbove_range_integral_vecNormSq_bivarTransferQuad {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (i : p) :
    BddAbove (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
      vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)) := by
  obtain ⟨CG, _, hCG⟩ := exists_bound_frobNorm_stateTransferMat_imag hA B
  have hG_int := integrable_frobNormSq_stateTransferMat_imag hA B
  refine ⟨CG ^ 2 * frobNormSq (vtf (Mvec i)) *
    ∫ ω : ℝ, frobNormSq (stateTransferMat A B (Complex.I * (ω : ℂ))), ?_⟩
  rintro _ ⟨Ω, rfl⟩
  rw [← integral_const_mul]
  refine integral_mono (integrable_vecNormSq_bivarTransferQuad hA B Mvec Ω i)
    (hG_int.const_mul _) fun ω ↦ ?_
  have hs2 : Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) =
      Complex.I * ((Ω - ω : ℝ) : ℂ) := by push_cast; ring
  have hCG2 : frobNormSq (stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ))) ≤
      CG ^ 2 := by
    rw [hs2, ← sq_frobNorm]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hCG (Ω - ω)) 2
  exact (vecNormSq_bivarTransferQuad_le A B Mvec _ _ i).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCG2 (frobNormSq_nonneg _)) (frobNormSq_nonneg _))

private lemma ae_sq_freqL1Norm_bivarFreqOutputQuad_le {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (i : p) :
    ∀ᵐ Ω : ℝ,
      freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec (causalL2Fourier u hu)
        σ (Complex.I * (Ω : ℂ) - σ) i) ^ 2 ≤
        (∫ ω : ℝ, vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
            (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)) *
          ∫ ω : ℝ, vecNormSq (causalL2Fourier u hu (Complex.I * (ω : ℂ))) *
            vecNormSq (causalL2Fourier u hu (Complex.I * ((Ω - ω : ℝ) : ℂ))) := by
  have hprod := integrable_prod_vecNormSq_causalL2Fourier hu
  filter_upwards [((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1] with Ω hΩ_int
  set U := causalL2Fourier u hu
  set Gf : ℝ → m × m → ℂ := fun ω ↦ bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
    (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i
  set U1 : ℝ → m → ℂ := fun ω ↦ U (Complex.I * (ω : ℂ))
  set U2 : ℝ → m → ℂ := fun ω ↦ U (Complex.I * ((Ω - ω : ℝ) : ℂ))
  have hG_meas : AEStronglyMeasurable (fun ω : ℝ ↦ vecNorm (Gf ω)) volume :=
    ((continuous_vecNorm (ι := m × m) (𝕜 := ℂ)).comp
      (continuous_bivarTransferQuad_imag hA B Mvec Ω i)).aestronglyMeasurable
  have hU1_meas : AEStronglyMeasurable U1 volume := aestronglyMeasurable_causalL2Fourier hu
  have hU2_meas : AEStronglyMeasurable U2 volume :=
    hU1_meas.comp_quasiMeasurePreserving (measurePreserving_sub_left_real Ω).quasiMeasurePreserving
  have hψ_meas : AEStronglyMeasurable (fun ω : ℝ ↦ vecNorm (U1 ω) * vecNorm (U2 ω)) volume :=
    ((continuous_vecNorm (ι := m) (𝕜 := ℂ)).comp_aestronglyMeasurable hU1_meas).mul
      ((continuous_vecNorm (ι := m) (𝕜 := ℂ)).comp_aestronglyMeasurable hU2_meas)
  have hφ2 : Integrable (fun ω : ℝ ↦ vecNorm (Gf ω) ^ 2) volume :=
    (integrable_vecNormSq_bivarTransferQuad hA B Mvec Ω i).congr
      (.of_forall fun ω ↦ (sq_vecNorm _).symm)
  have hψ2 : Integrable (fun ω : ℝ ↦ (vecNorm (U1 ω) * vecNorm (U2 ω)) ^ 2) volume :=
    hΩ_int.congr (.of_forall fun ω ↦ by dsimp only; rw [mul_pow, sq_vecNorm, sq_vecNorm])
  have hprod_int : Integrable (fun ω : ℝ ↦
      vecNorm (Gf ω) * (vecNorm (U1 ω) * vecNorm (U2 ω))) volume := by
    refine ((hφ2.add hψ2).div_const 2).mono' (hG_meas.mul hψ_meas) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (vecNorm_nonneg _)
      (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (vecNorm (Gf ω) - vecNorm (U1 ω) * vecNorm (U2 ω))]
  have hpt : ∀ ω : ℝ,
      ‖bivarFreqOutputQuad A B Mvec U (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i‖ ≤
        vecNorm (Gf ω) * (vecNorm (U1 ω) * vecNorm (U2 ω)) := fun ω ↦ by
    have hs2 : Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) =
        Complex.I * ((Ω - ω : ℝ) : ℂ) := by push_cast; ring
    rw [bivarFreqOutputQuad_def]
    change ‖Gf ω ⬝ᵥ vecKronecker (U1 ω) (U (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)))‖ ≤ _
    exact (norm_dotProduct_le_vecNorm_mul_vecNorm _ _).trans_eq (by rw [vecNorm_vecKronecker, hs2])
  have hY_meas : AEStronglyMeasurable (fun ω : ℝ ↦
      ‖bivarFreqOutputQuad A B Mvec U (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i‖) volume := by
    refine AEStronglyMeasurable.norm ?_
    rw [show (fun ω : ℝ ↦ bivarFreqOutputQuad A B Mvec U (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i) =
        fun ω : ℝ ↦ ∑ jk : m × m, Gf ω jk * (U1 ω jk.1 * U2 ω jk.2) from funext fun ω ↦ by
      have hs2 : Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) =
          Complex.I * ((Ω - ω : ℝ) : ℂ) := by push_cast; ring
      simp [bivarFreqOutputQuad_def, Matrix.mulVec, dotProduct, vecKronecker_apply, hs2,
        Gf, U1, U2]]
    exact aestronglyMeasurable_sum_finset Finset.univ fun jk _ ↦
      (((continuous_apply jk).comp
        (continuous_bivarTransferQuad_imag hA B Mvec Ω i)).aestronglyMeasurable).mul
        (((continuous_apply jk.1).comp_aestronglyMeasurable hU1_meas).mul
          ((continuous_apply jk.2).comp_aestronglyMeasurable hU2_meas))
  have hL1_le : freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec U σ
      (Complex.I * (Ω : ℂ) - σ) i) ≤
      Real.sqrt (∫ ω : ℝ, vecNormSq (Gf ω)) *
        Real.sqrt (∫ ω : ℝ, vecNormSq (U1 ω) * vecNormSq (U2 ω)) := by
    rw [freqL1Norm_def]
    refine (integral_mono (hprod_int.mono' hY_meas (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)) hprod_int hpt).trans ?_
    simpa only [mul_pow, sq_vecNorm] using
      integral_mul_le_sqrt_mul_sqrt (fun _ ↦ vecNorm_nonneg _)
        (fun _ ↦ mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) hG_meas hψ_meas hφ2 hψ2
  have hsq := pow_le_pow_left₀ (freqL1Norm_nonneg _) hL1_le 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ vecNormSq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))]
    at hsq
  exact hsq

private lemma integrable_sq_freqL1Norm_bivarFreqOutputQuad {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (i : p) :
    Integrable (fun Ω : ℝ ↦
      freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec (causalL2Fourier u hu)
        σ (Complex.I * (Ω : ℂ) - σ) i) ^ 2) volume := by
  set U := causalL2Fourier u hu
  obtain ⟨S, hS⟩ := bddAbove_range_integral_vecNormSq_bivarTransferQuad hA B Mvec i
  have hmeas_2d : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      ‖bivarFreqOutputQuad A B Mvec U (Complex.I * (q.2 : ℂ))
        (Complex.I * (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) i‖) (volume.prod volume) := by
    refine AEStronglyMeasurable.norm ?_
    have hG1 := continuous_stateTransferMat_imag hA B
    have hU_meas := aestronglyMeasurable_causalL2Fourier hu
    rw [show (fun q : ℝ × ℝ ↦ bivarFreqOutputQuad A B Mvec U (Complex.I * (q.2 : ℂ))
        (Complex.I * (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) i) =
        fun q : ℝ × ℝ ↦ ∑ jk : m × m,
          (∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
            (stateTransferMat A B (Complex.I * (q.2 : ℂ)) ab.1 jk.1 *
              stateTransferMat A B (Complex.I * ((q.1 - q.2 : ℝ) : ℂ)) ab.2 jk.2)) *
          (U (Complex.I * (q.2 : ℂ)) jk.1 * U (Complex.I * ((q.1 - q.2 : ℝ) : ℂ)) jk.2) from
      funext fun q ↦ by
        have hs2 : Complex.I * (q.1 : ℂ) - Complex.I * (q.2 : ℂ) =
            Complex.I * ((q.1 - q.2 : ℝ) : ℂ) := by push_cast; ring
        simp [bivarFreqOutputQuad_def, bivarTransferQuad_def, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.kroneckerMap_apply, vecKronecker_apply, hs2]]
    refine aestronglyMeasurable_sum_finset Finset.univ fun jk _ ↦ ?_
    have hG2d : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ∑ ab : n × n, ((Mvec i ab : ℝ) : ℂ) *
        (stateTransferMat A B (Complex.I * (q.2 : ℂ)) ab.1 jk.1 *
          stateTransferMat A B (Complex.I * ((q.1 - q.2 : ℝ) : ℂ)) ab.2 jk.2))
        (volume.prod volume) :=
      aestronglyMeasurable_sum_finset Finset.univ fun ab _ ↦ aestronglyMeasurable_const.mul
        ((((continuous_apply jk.1).comp ((continuous_apply ab.1).comp
            (hG1.comp continuous_snd))).mul
          ((continuous_apply jk.2).comp ((continuous_apply ab.2).comp
            (hG1.comp (continuous_fst.sub continuous_snd))))).aestronglyMeasurable)
    exact hG2d.mul
      ((((continuous_apply jk.1).comp_aestronglyMeasurable hU_meas).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
        (((continuous_apply jk.2).comp_aestronglyMeasurable hU_meas).comp_quasiMeasurePreserving
          quasiMeasurePreserving_sub_prod))
  have hmeas_L1 : AEStronglyMeasurable (fun Ω : ℝ ↦ freqL1Norm (fun σ ↦
      bivarFreqOutputQuad A B Mvec U σ (Complex.I * (Ω : ℂ) - σ) i)) volume := by
    simpa only [freqL1Norm_def] using hmeas_2d.integral_prod_right'
  refine ((integrable_prod_vecNormSq_causalL2Fourier hu).integral_prod_left.const_mul S).mono'
    (hmeas_L1.pow 2) ?_
  filter_upwards [ae_sq_freqL1Norm_bivarFreqOutputQuad_le hA B Mvec hu i] with Ω hΩ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hΩ.trans (mul_le_mul_of_nonneg_right (hS ⟨Ω, rfl⟩)
    (integral_nonneg fun _ ↦ mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)))

/-- **Lemma 2 (`lem:y-twonorm-bound-Y-onenorm`, `Hil26.tex:157-164`): Output $L_2$-norm bound by
bivariate frequency-domain $L_1$-norm**: for Hurwitz $A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathcal{M}}\|_{L_2}^2 \le \frac{1}{(2\pi)^3} \int_{-\infty}^\infty \sum_{i=1}^p
  \|\widetilde{Y}_i(\cdot, i\Omega - \cdot)\|_{L_1(i\mathbb{R})}^2\,\mathrm{d}\Omega.$$ -/
theorem timeL2NormSq_quadStateOutput_le_freqL1Norm {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2NormSq (quadStateOutput A B Mvec u) ≤
      (2 * Real.pi)⁻¹ ^ 3 * ∫ Ω : ℝ, ∑ i : p,
        freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec (causalL2Fourier u hu)
          σ (Complex.I * (Ω : ℂ) - σ) i) ^ 2 := by
  have hy2 := quadStateOutput_memTimeL2 hA B Mvec hu
  have hy1 := integrableOn_quadStateOutput_apply hA B Mvec hu
  rw [timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq_laplaceAxis hy2 hy1, freqL2NormSq_def]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hLHS_int : Integrable (fun Ω : ℝ ↦
      vecNormSq (laplaceAxis (quadStateOutput A B Mvec u) (Complex.I * (Ω : ℂ)))) volume :=
    (integrable_causalL2Fourier_vecNormSq hy2).congr
      ((causalL2Fourier_ae_eq_laplaceAxis hy2 hy1).mono fun Ω hΩ ↦ by dsimp only; rw [hΩ])
  have hRHS_int : Integrable (fun Ω : ℝ ↦ (2 * Real.pi)⁻¹ ^ 2 * ∑ i : p,
      freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec (causalL2Fourier u hu)
        σ (Complex.I * (Ω : ℂ) - σ) i) ^ 2) volume :=
    (integrable_sum_finset Finset.univ fun i _ ↦
      integrable_sq_freqL1Norm_bivarFreqOutputQuad hA B Mvec hu i).const_mul _
  have hpt : ∀ Ω : ℝ,
      vecNormSq (laplaceAxis (quadStateOutput A B Mvec u) (Complex.I * (Ω : ℂ))) ≤
        (2 * Real.pi)⁻¹ ^ 2 * ∑ i : p, freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec
          (causalL2Fourier u hu) σ (Complex.I * (Ω : ℂ) - σ) i) ^ 2 := fun Ω ↦ by
    rw [vecNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnorm : ‖laplaceAxis (quadStateOutput A B Mvec u) (Complex.I * (Ω : ℂ)) i‖ ≤
        (2 * Real.pi)⁻¹ * freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec (causalL2Fourier u hu)
          σ (Complex.I * (Ω : ℂ) - σ) i) := by
      rw [assoc_quadStateOutput hA B Mvec hu Ω i, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg h2pi_pos.le, freqL1Norm_def]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hle := mul_le_mul_of_nonneg_left (integral_mono hLHS_int hRHS_int hpt)
    (show (0 : ℝ) ≤ (2 * Real.pi)⁻¹ by positivity)
  rw [integral_const_mul] at hle
  exact hle.trans_eq (by ring)

/-- **Theorem 1 (`thm:central`, `Hil26.tex:118-128`, squared form): State-quadratic $L_2$-$L_2$ gain
bound**: for Hurwitz $A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathcal{M}}\|_{L_2}^2 \le \frac{1}{2\pi} \left(\sum_{i=1}^p \sup_{\Omega \in \mathbb{R}}
  \int_{-\infty}^\infty \|\widetilde{G}_i(i\omega, i\Omega - i\omega)\|_2^2\,\mathrm{d}\omega
  \right) \|u\|_{L_2}^4.$$ -/
theorem timeL2NormSq_quadStateOutput_le_sum_sSup {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2NormSq (quadStateOutput A B Mvec u) ≤
      (2 * Real.pi)⁻¹ * (∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
        vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))) * timeL2Norm u ^ 4 := by
  set U := causalL2Fourier u hu
  set S : p → ℝ := fun i ↦ sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
    vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
      (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))
  have hprod := integrable_prod_vecNormSq_causalL2Fourier hu
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hconv_eq : (∫ Ω : ℝ, ∫ ω : ℝ, vecNormSq (U (Complex.I * (ω : ℂ))) *
      vecNormSq (U (Complex.I * ((Ω - ω : ℝ) : ℂ)))) =
      (2 * Real.pi) ^ 2 * timeL2Norm u ^ 4 := by
    rw [integral_integral_swap hprod]
    simp_rw [integral_const_mul,
      integral_sub_right_eq_self (fun τ : ℝ ↦ vecNormSq (U (Complex.I * (τ : ℂ)))),
      ← freqL2NormSq_def]
    rw [integral_mul_const, ← freqL2NormSq_def]
    have hU2 : freqL2NormSq U = (2 * Real.pi) * timeL2NormSq u := by
      have h := congrArg ((2 * Real.pi) * ·) (timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq hu)
      rw [mul_inv_cancel_left₀ h2pi_ne] at h; exact h.symm
    rw [hU2, ← sq_timeL2Norm]; ring
  have hae_sum : ∀ᵐ Ω : ℝ, (∑ i : p, freqL1Norm (fun σ ↦ bivarFreqOutputQuad A B Mvec U σ
        (Complex.I * (Ω : ℂ) - σ) i) ^ 2) ≤ (∑ i : p, S i) * ∫ ω : ℝ,
        vecNormSq (U (Complex.I * (ω : ℂ))) * vecNormSq (U (Complex.I * ((Ω - ω : ℝ) : ℂ))) := by
    filter_upwards [ae_all_iff.mpr fun i : p ↦
      ae_sq_freqL1Norm_bivarFreqOutputQuad_le hA B Mvec hu i] with Ω hΩ
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ (hΩ i).trans (mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_range_integral_vecNormSq_bivarTransferQuad hA B Mvec i) ⟨Ω, rfl⟩)
      (integral_nonneg fun _ ↦ mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)))
  have hint_sum := integrable_sum_finset Finset.univ fun i _ ↦
    integrable_sq_freqL1Norm_bivarFreqOutputQuad hA B Mvec hu i
  calc timeL2NormSq (quadStateOutput A B Mvec u)
      ≤ (2 * Real.pi)⁻¹ ^ 3 * ∫ Ω : ℝ, ∑ i : p, freqL1Norm (fun σ ↦
          bivarFreqOutputQuad A B Mvec U σ (Complex.I * (Ω : ℂ) - σ) i) ^ 2 :=
        timeL2NormSq_quadStateOutput_le_freqL1Norm hA B Mvec hu
    _ ≤ (2 * Real.pi)⁻¹ ^ 3 * ∫ Ω : ℝ, (∑ i : p, S i) * ∫ ω : ℝ,
          vecNormSq (U (Complex.I * (ω : ℂ))) * vecNormSq (U (Complex.I * ((Ω - ω : ℝ) : ℂ))) :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae hint_sum (hprod.integral_prod_left.const_mul _) hae_sum) (by positivity)
    _ = (2 * Real.pi)⁻¹ ^ 3 * ((∑ i : p, S i) * ((2 * Real.pi) ^ 2 * timeL2Norm u ^ 4)) := by
        rw [integral_const_mul, hconv_eq]
    _ = (2 * Real.pi)⁻¹ * (∑ i : p, S i) * timeL2Norm u ^ 4 := by field_simp [h2pi_ne]

/-- **Theorem 1 (`thm:central`, `Hil26.tex:118-128`, unsquared form): State-quadratic $L_2$-$L_2$
gain bound**: for Hurwitz $A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathcal{M}}\|_{L_2} \le \frac{1}{\sqrt{2\pi}} \sqrt{\sum_{i=1}^p \sup_{\Omega \in
\mathbb{R}}
  \int_{-\infty}^\infty \|\widetilde{G}_i(i\omega, i\Omega - i\omega)\|_2^2\,\mathrm{d}\omega}
  \cdot \|u\|_{L_2}^2.$$ -/
theorem timeL2Norm_quadStateOutput_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (quadStateOutput A B Mvec u) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
          vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
            (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))) *
        timeL2Norm u ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
      vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)) :=
    Finset.sum_nonneg fun i _ ↦
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _).trans
        (le_csSup (bddAbove_range_integral_vecNormSq_bivarTransferQuad hA B Mvec i) ⟨0, rfl⟩)
  rw [timeL2Norm_def]
  refine (Real.sqrt_le_sqrt (timeL2NormSq_quadStateOutput_le_sum_sSup hA B Mvec hu)).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (by positivity) hsum_nn), Real.sqrt_mul (by positivity),
    Real.sqrt_inv, show timeL2Norm u ^ 4 = (timeL2Norm u ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-! ### 4. Auxiliary Spectral Matrix Absolute Value `symmMatrixAbs` and `absMvec` -/

/-- Spectral absolute value $|M| = U \mathrm{diag}(|\lambda_1|, \dots, |\lambda_n|) U^T$ of a
real symmetric matrix $M = U \mathrm{diag}(\lambda_1, \dots, \lambda_n) U^T$ (defaulting to $0$
for non-symmetric matrices). -/
noncomputable def symmMatrixAbs {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  if hM : M.IsSymm then
    ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun k ↦ |(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues k|) *
      star ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix n n ℝ)
  else 0

/-- Definitional expansion of `symmMatrixAbs`. -/
theorem symmMatrixAbs_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    symmMatrixAbs M =
      if hM : M.IsSymm then
        ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix n n ℝ) *
          Matrix.diagonal (fun k ↦ |(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues k|) *
          star ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix n n ℝ)
      else 0 := by rfl

/-- `symmMatrixAbs M` is symmetric whenever `M` is symmetric. -/
theorem symmMatrixAbs_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (symmMatrixAbs M).IsSymm := by
  simp only [symmMatrixAbs_def, hM, ↓reduceDIte, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `symmMatrixAbs M` is positive semidefinite whenever `M` is symmetric. -/
theorem symmMatrixAbs_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (symmMatrixAbs M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (symmMatrixAbs_isSymm hM), fun x ↦ ?_⟩
  simp only [symmMatrixAbs_def, hM, ↓reduceDIte, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  set hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
  set y : n → ℝ := Uᵀ *ᵥ x
  have hrew : star x ⬝ᵥ (U * Matrix.diagonal (fun k ↦ |hH.eigenvalues k|) * Uᵀ) *ᵥ x =
      ∑ k : n, |hH.eigenvalues k| * y k ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, show star x ᵥ* U = y by simp [y, Matrix.mulVec_transpose]]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- For a positive semidefinite real matrix $M$, $|M| = M$. -/
theorem symmMatrixAbs_eq_self_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    symmMatrixAbs M = M := by
  have hS : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.1
  simp only [symmMatrixAbs_def, hS, ↓reduceDIte]
  have habs : (fun k ↦ |(Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues k|) =
      (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues :=
    funext fun k ↦ abs_of_nonneg (hM.eigenvalues_nonneg k)
  rw [habs]
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
    (Matrix.isHermitian_iff_isSymm.mpr hS).spectral_theorem.symm

/-- For a negative semidefinite real matrix $M$ (i.e. $(-M).\mathrm{PosSemidef}$), $|M| = -M$. -/
theorem symmMatrixAbs_eq_neg_of_neg_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : (-M).PosSemidef) :
    symmMatrixAbs M = -M := by
  have hS : M.IsSymm := isSymm_of_posSemidef_or_neg (Or.inr hM)
  simp only [symmMatrixAbs_def, hS, ↓reduceDIte]
  have heig_le : ∀ k : n, (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues k ≤ 0 := fun k ↦ by
    set hH' := Matrix.isHermitian_iff_isSymm.mpr hS
    set v : n → ℝ := ⇑(hH'.eigenvectorBasis k)
    have hnn : 0 ≤ star v ⬝ᵥ ((-M) *ᵥ v) := by simpa using hM.re_dotProduct_nonneg v
    have hv_eig : M *ᵥ v = hH'.eigenvalues k • v := by simpa [v] using hH'.mulVec_eigenvectorBasis k
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 : inner ℝ (hH'.eigenvectorBasis k) (hH'.eigenvectorBasis k) = 1 := by
        rw [real_inner_self_eq_norm_sq, hH'.eigenvectorBasis.orthonormal.1 k, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [v, dotProduct_comm] using h1
    rw [Matrix.neg_mulVec, dotProduct_neg, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul,
      mul_one] at hnn
    linarith
  have habs : (fun k ↦ |(Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues k|) =
      fun k ↦ -(Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues k :=
    funext fun k ↦ abs_of_nonpos (heig_le k)
  rw [habs, ← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
    (Matrix.isHermitian_iff_isSymm.mpr hS).spectral_theorem.symm

/-- Output matrix $\mathcal{M}_{\mathrm{abs}}$ obtained by replacing each row-reconstructed matrix
$M_i = \mathrm{vtf}(\mathcal{M}_i)$ with its spectral absolute value $|M_i|$. -/
noncomputable def absMvec {n p : Type*} [Fintype n] [DecidableEq n]
    (Mvec : Matrix p (n × n) ℝ) : Matrix p (n × n) ℝ :=
  Matrix.of fun i jk ↦ (symmMatrixAbs (vtf (Mvec i))).vec jk

/-- Definitional expansion of `absMvec`. -/
theorem absMvec_def {n p : Type*} [Fintype n] [DecidableEq n] (Mvec : Matrix p (n × n) ℝ) :
    absMvec Mvec = Matrix.of fun i jk ↦ (symmMatrixAbs (vtf (Mvec i))).vec jk := by rfl

/-- Applying `vtf` to row `i` of `absMvec Mvec` recovers `symmMatrixAbs (vtf (Mvec i))`. -/
@[simp]
theorem vtf_absMvec_row {n p : Type*} [Fintype n] [DecidableEq n]
    (Mvec : Matrix p (n × n) ℝ) (i : p) :
    vtf (absMvec Mvec i) = symmMatrixAbs (vtf (Mvec i)) := by
  have hrow : absMvec Mvec i = (symmMatrixAbs (vtf (Mvec i))).vec := rfl
  rw [hrow, vtf_vec]

/-! ### 5. Auxiliary Spectral and Semidefinite Specializations of Theorem 1 -/

private lemma re_trace_conjTranspose_mul_le_frobNorm {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) :
    (Matrix.trace (Xᴴ * Y)).re ≤ frobNorm X * frobNorm Y := by
  have htr : Matrix.trace (Xᴴ * Y) = (star X.vec) ⬝ᵥ Y.vec := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Fintype.sum_prod_type, Matrix.vec]
  have hstar : vecNorm (star X.vec) = frobNorm X := by
    rw [frobNorm_eq_vecNorm_vec, vecNorm_def, vecNorm_def]; congr 1
    simp [vecNormSq_def]
  calc (Matrix.trace (Xᴴ * Y)).re
      ≤ ‖Matrix.trace (Xᴴ * Y)‖ := Complex.re_le_norm _
    _ = ‖(star X.vec) ⬝ᵥ Y.vec‖ := by rw [htr]
    _ ≤ vecNorm (star X.vec) * vecNorm Y.vec := norm_dotProduct_le_vecNorm_mul_vecNorm _ _
    _ = frobNorm X * frobNorm Y := by rw [hstar, ← frobNorm_eq_vecNorm_vec]

/-- **Auxiliary spectral bound on bivariate transfer fiber integrals**: for Hurwitz $A$ and any
symmetric row matrix $M_i = \mathrm{vtf}(\mathcal{M}_i)$,
$$\int_{-\infty}^\infty \|\widetilde{G}_i(i\omega, i\Omega - i\omega)\|_2^2\,\mathrm{d}\omega \le
  \int_{-\infty}^\infty \|\widetilde{G}_{|M_i|}(i\omega, -i\omega)\|_2^2\,\mathrm{d}\omega.$$
Used below to show that for semidefinite $M_i$, the supremum in Theorem 1 (`thm:central`) is
attained at $\Omega = 0$. -/
theorem integral_vecNormSq_bivarTransferQuad_le_abs {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) {i : p} (hM : (vtf (Mvec i)).IsSymm) (Ω : ℝ) :
    ∫ ω : ℝ, vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i) ≤
      ∫ ω : ℝ, vecNormSq (bivarTransferQuad A B (absMvec Mvec)
        (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ))) i) := by
  set M := vtf (Mvec i)
  set hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
  set Uc : Matrix n n ℂ := U.map Complex.ofReal
  set lam : n → ℝ := hH.eigenvalues
  set d : n → ℝ := fun k ↦ Real.sqrt |lam k|
  set s : n → ℝ := fun k ↦ if 0 ≤ lam k then 1 else -1
  set D : Matrix n n ℂ := Matrix.diagonal (fun k ↦ (d k : ℂ))
  set S : Matrix n n ℂ := Matrix.diagonal (fun k ↦ (s k : ℂ))
  have hD_H : Dᴴ = D := by
    ext a b; by_cases hab : a = b <;> simp [D, Matrix.conjTranspose_apply, hab, Ne.symm]
  have hS_H : Sᴴ = S := by
    ext a b; by_cases hab : a = b <;> simp [S, Matrix.conjTranspose_apply, hab, Ne.symm]
  have hUcT_H : (Ucᵀ)ᴴ = Uc := by ext a b; simp [Uc, Matrix.conjTranspose_apply]
  have hmap_triple : ∀ (K : Matrix n n ℝ),
      (U * K * Uᵀ).map Complex.ofReal = Uc * K.map Complex.ofReal * Ucᵀ := fun K ↦ by
    ext a b; simp [Uc, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hM_fac : M.map Complex.ofReal = Uc * D * S * D * Ucᵀ := by
    have hspec : M = U * Matrix.diagonal lam * Uᵀ := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, U, lam] using hH.spectral_theorem
    have hdiag : (Matrix.diagonal lam).map Complex.ofReal = D * S * D := by
      ext a b; by_cases hab : a = b
      · subst hab
        simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.mul_diagonal, D, S]
        norm_cast; by_cases hl : 0 ≤ lam a
        · simp [s, hl, d, ← sq, abs_of_nonneg hl]
        · have hlt : lam a < 0 := lt_of_not_ge hl
          simp only [s, hl, ↓reduceIte, d, abs_of_neg hlt, mul_neg, mul_one, neg_mul, ← sq]
          rw [Real.sq_sqrt (by linarith)]; ring
      · simp [Matrix.map_apply, Matrix.diagonal_apply_ne _ hab, Matrix.mul_diagonal, D, S]
    rw [hspec, hmap_triple, hdiag]; simp only [Matrix.mul_assoc]
  have habs_fac : (symmMatrixAbs M).map Complex.ofReal = Uc * D * D * Ucᵀ := by
    have hspec : symmMatrixAbs M = U * Matrix.diagonal (fun k ↦ |lam k|) * Uᵀ := by
      simp only [symmMatrixAbs_def, hM, ↓reduceDIte, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]; rfl
    have hdiag : (Matrix.diagonal (fun k ↦ |lam k|)).map Complex.ofReal = D * D := by
      ext a b; by_cases hab : a = b
      · subst hab
        simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.mul_diagonal, D]
        norm_cast; simp [d, ← sq, Real.sq_sqrt (abs_nonneg _)]
      · simp [Matrix.map_apply, Matrix.diagonal_apply_ne _ hab, Matrix.mul_diagonal, D]
    rw [hspec, hmap_triple, hdiag]; simp only [Matrix.mul_assoc]
  let V : ℝ → Matrix n m ℂ := fun ω ↦ D * Ucᵀ * stateTransferMat A B (Complex.I * (ω : ℂ))
  let H : ℝ → Matrix n n ℂ := fun ω ↦ V ω * (V ω)ᴴ
  have hH_herm : ∀ ω : ℝ, (H ω)ᴴ = H ω := fun ω ↦ by
    simp [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hV_conj : ∀ ω : ℝ, (V ω)ᴴ =
      (stateTransferMat A B (-(Complex.I * (ω : ℂ))))ᵀ * Uc * D := fun ω ↦ by
    simp only [V, Matrix.conjTranspose_mul, stateTransferMat_conjTranspose_imag,
      hUcT_H, hD_H, Matrix.mul_assoc]
  have hG_eq : ∀ ω : ℝ, vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
      (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i) =
      (Matrix.trace ((S * H ω * S)ᴴ * H (ω - Ω))).re := fun ω ↦ by
    have hmat : (stateTransferMat A B (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)))ᵀ *
        M.map Complex.ofReal * stateTransferMat A B (Complex.I * (ω : ℂ)) =
        (V (ω - Ω))ᴴ * S * V ω := by
      have hs : -(Complex.I * ((ω - Ω : ℝ) : ℂ)) =
          Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ) := by push_cast; ring
      rw [hV_conj (ω - Ω), hs, hM_fac]; simp only [V, Matrix.mul_assoc]
    rw [bivarTransferQuad_row_eq_vec, ← frobNormSq_eq_vecNormSq_vec, hmat,
      frobNormSq_eq_re_trace_conjTranspose_mul]
    congr 1
    rw [show (S * H ω * S)ᴴ = S * H ω * S by
      simp [Matrix.conjTranspose_mul, hS_H, hH_herm ω, Matrix.mul_assoc]]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS_H, H,
      Matrix.mul_assoc]
    calc Matrix.trace ((V ω)ᴴ * (S * (V (ω - Ω) * ((V (ω - Ω))ᴴ * (S * V ω)))))
        = Matrix.trace ((S * (V (ω - Ω) * ((V (ω - Ω))ᴴ * (S * V ω)))) * (V ω)ᴴ) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((S * (V (ω - Ω) * (V (ω - Ω))ᴴ)) * (S * (V ω * (V ω)ᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * (V ω * (V ω)ᴴ)) * (S * (V (ω - Ω) * (V (ω - Ω))ᴴ))) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * (V ω * ((V ω)ᴴ * (S * (V (ω - Ω) * (V (ω - Ω))ᴴ))))) := by
          simp only [Matrix.mul_assoc]
  have hH_abs : ∀ ω : ℝ, frobNormSq (H ω) = vecNormSq (bivarTransferQuad A B (absMvec Mvec)
      (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ))) i) := fun ω ↦ by
    have hmat : (stateTransferMat A B (-(Complex.I * (ω : ℂ))))ᵀ *
        (vtf (absMvec Mvec i)).map Complex.ofReal * stateTransferMat A B (Complex.I * (ω : ℂ)) =
        (V ω)ᴴ * V ω := by
      rw [vtf_absMvec_row, habs_fac, hV_conj ω]; simp only [V, Matrix.mul_assoc]
    rw [bivarTransferQuad_row_eq_vec, ← frobNormSq_eq_vecNormSq_vec, hmat,
      frobNormSq_eq_re_trace_conjTranspose_mul, frobNormSq_eq_re_trace_conjTranspose_mul]
    congr 1; rw [hH_herm ω]
    simp only [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc Matrix.trace (V ω * ((V ω)ᴴ * (V ω * (V ω)ᴴ)))
        = Matrix.trace (((V ω)ᴴ * (V ω * (V ω)ᴴ)) * V ω) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((V ω)ᴴ * (V ω * ((V ω)ᴴ * V ω))) := by simp only [Matrix.mul_assoc]
  have hSHS_norm : ∀ ω : ℝ, frobNorm (S * H ω * S) = frobNorm (H ω) := fun ω ↦ by
    rw [frobNorm_def, frobNorm_def]; congr 1; simp only [frobNormSq_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, S, norm_mul, Complex.norm_real]
    have ha : |s a| = 1 := by by_cases h : 0 ≤ lam a <;> simp [s, h]
    have hb : |s b| = 1 := by by_cases h : 0 ≤ lam b <;> simp [s, h]
    simp [Real.norm_eq_abs, ha, hb]
  have hpt : ∀ ω : ℝ, vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
      (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i) ≤ frobNorm (H ω) * frobNorm (H (ω - Ω)) :=
    fun ω ↦ by
      rw [hG_eq ω]
      exact (re_trace_conjTranspose_mul_le_frobNorm (S * H ω * S) (H (ω - Ω))).trans_eq
        (by rw [hSHS_norm ω])
  have hH_int : Integrable (fun ω : ℝ ↦ frobNormSq (H ω)) volume :=
    (integrable_vecNormSq_bivarTransferQuad hA B (absMvec Mvec) 0 i).congr
      (.of_forall fun ω ↦ by
        dsimp only
        rw [show Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ) = -(Complex.I * (ω : ℂ)) by simp,
          ← hH_abs ω])
  have hH_cont : Continuous (fun ω : ℝ ↦ frobNorm (H ω)) := by
    rw [show (fun ω : ℝ ↦ frobNorm (H ω)) = fun ω : ℝ ↦
        Real.sqrt (vecNormSq (bivarTransferQuad A B (absMvec Mvec)
          (Complex.I * (ω : ℂ)) (Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) i)) from
      funext fun ω ↦ by
        rw [frobNorm_def, hH_abs ω,
          show Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ) = -(Complex.I * (ω : ℂ)) by simp]]
    exact Real.continuous_sqrt.comp ((continuous_vecNormSq (ι := m × m) (𝕜 := ℂ)).comp
      (continuous_bivarTransferQuad_imag hA B (absMvec Mvec) 0 i))
  have hφ2 : Integrable (fun ω : ℝ ↦ frobNorm (H ω) ^ 2) volume :=
    hH_int.congr (.of_forall fun ω ↦ (sq_frobNorm _).symm)
  have hψ2 : Integrable (fun ω : ℝ ↦ frobNorm (H (ω - Ω)) ^ 2) volume := hφ2.comp_sub_right Ω
  have hprod_int : Integrable (fun ω : ℝ ↦ frobNorm (H ω) * frobNorm (H (ω - Ω))) volume := by
    refine ((hφ2.add hψ2).div_const 2).mono'
      (hH_cont.mul (hH_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (frobNorm (H ω) - frobNorm (H (ω - Ω)))]
  calc ∫ ω : ℝ, vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)
      ≤ ∫ ω : ℝ, frobNorm (H ω) * frobNorm (H (ω - Ω)) :=
        integral_mono (integrable_vecNormSq_bivarTransferQuad hA B Mvec Ω i) hprod_int hpt
    _ ≤ Real.sqrt (∫ ω : ℝ, frobNorm (H ω) ^ 2) * Real.sqrt (∫ ω : ℝ, frobNorm (H (ω - Ω)) ^ 2) :=
        integral_mul_le_sqrt_mul_sqrt (fun _ ↦ frobNorm_nonneg _) (fun _ ↦ frobNorm_nonneg _)
          hH_cont.aestronglyMeasurable
          (hH_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable hφ2 hψ2
    _ = ∫ ω : ℝ, frobNormSq (H ω) := by
        rw [integral_sub_right_eq_self (fun τ : ℝ ↦ frobNorm (H τ) ^ 2) Ω]
        simp_rw [sq_frobNorm]
        exact Real.mul_self_sqrt (integral_nonneg fun _ ↦ frobNormSq_nonneg _)
    _ = ∫ ω : ℝ, vecNormSq (bivarTransferQuad A B (absMvec Mvec)
          (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ))) i) :=
        integral_congr_ae (.of_forall hH_abs)

private lemma vecNormSq_bivarTransferQuad_absMvec_eq_of_semidef {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    {i : p} (hM : (vtf (Mvec i)).PosSemidef ∨ (-(vtf (Mvec i))).PosSemidef) (s₁ s₂ : ℂ) :
    vecNormSq (bivarTransferQuad A B (absMvec Mvec) s₁ s₂ i) =
      vecNormSq (bivarTransferQuad A B Mvec s₁ s₂ i) := by
  rw [bivarTransferQuad_row_eq_vec, bivarTransferQuad_row_eq_vec, vtf_absMvec_row]
  rcases hM with hpos | hneg
  · rw [symmMatrixAbs_eq_self_of_posSemidef hpos]
  · rw [symmMatrixAbs_eq_neg_of_neg_posSemidef hneg]
    have hmap : (-vtf (Mvec i)).map Complex.ofReal = -(vtf (Mvec i)).map Complex.ofReal := by
      ext a b; simp
    rw [hmap, Matrix.mul_neg, Matrix.neg_mul, Matrix.vec_neg]; simp [vecNormSq_def]

/-- **Auxiliary semidefinite supremum attainment for Theorem 1 (`thm:central`,
`Hil26.tex:118-128`)**: if $M_i = \mathrm{vtf}(\mathcal{M}_i)$ is positive or negative
semidefinite, then the supremum over $\Omega \in \mathbb{R}$ is attained at $\Omega = 0$
(used to evaluate the Section 7 example $M = I_3$):
$$\sup_{\Omega \in \mathbb{R}} \int_{-\infty}^\infty
    \|\widetilde{G}_i(i\omega, i\Omega - i\omega)\|_2^2\,\mathrm{d}\omega =
  \int_{-\infty}^\infty \|\widetilde{G}_i(i\omega, -i\omega)\|_2^2\,\mathrm{d}\omega.$$ -/
theorem sSup_integral_vecNormSq_bivarTransferQuad_eq_of_semidef {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) {i : p}
    (hM : (vtf (Mvec i)).PosSemidef ∨ (-(vtf (Mvec i))).PosSemidef) :
    sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
        vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)) =
      ∫ ω : ℝ, vecNormSq (bivarTransferQuad A B Mvec
        (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ))) i) := by
  have hS : (vtf (Mvec i)).IsSymm := isSymm_of_posSemidef_or_neg hM
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨Ω, rfl⟩
    refine (integral_vecNormSq_bivarTransferQuad_le_abs hA B Mvec hS Ω).trans_eq ?_
    exact integral_congr_ae (.of_forall fun ω ↦
      vecNormSq_bivarTransferQuad_absMvec_eq_of_semidef A B Mvec hM _ _)
  · refine le_csSup (bddAbove_range_integral_vecNormSq_bivarTransferQuad hA B Mvec i) ?_
    exact ⟨0, integral_congr_ae (.of_forall fun ω ↦ by simp)⟩

/-- **Auxiliary semidefinite specialization of Theorem 1 (`thm:central`, `Hil26.tex:118-128`)**:
when each $M_i = \mathrm{vtf}(\mathcal{M}_i)$ is positive or negative semidefinite, each supremum
over $\Omega \in \mathbb{R}$ in Theorem 1 is attained at $\Omega = 0$ (used to evaluate the
Section 7 example $M = I_3$), yielding
$$\|y_{\mathcal{M}}\|_{L_2([0,\infty), \mathbb{R}^p)} \le
  \frac{1}{\sqrt{2\pi}} \|\widetilde{G}(\cdot, -\cdot)\|_{L_F}
  \|u\|_{L_2([0,\infty), \mathbb{R}^m)}^2.$$ -/
theorem timeL2Norm_quadStateOutput_le_of_semidef {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (hM : ∀ i : p, (vtf (Mvec i)).PosSemidef ∨ (-(vtf (Mvec i))).PosSemidef)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (quadStateOutput A B Mvec u) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * antiDiagLFNorm (bivarTransferQuad A B Mvec) *
        timeL2Norm u ^ 2 := by
  refine (timeL2Norm_quadStateOutput_le hA B Mvec hu).trans_eq ?_
  congr 2
  rw [antiDiagLFNorm_def]
  congr 1
  have hint_row : ∀ i : p, Integrable (fun ω : ℝ ↦
      vecNormSq (bivarTransferQuad A B Mvec
        (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ))) i)) volume := fun i ↦
    (integrable_vecNormSq_bivarTransferQuad hA B Mvec 0 i).congr
      (.of_forall fun ω ↦ by simp)
  rw [Finset.sum_congr rfl fun i _ ↦
        sSup_integral_vecNormSq_bivarTransferQuad_eq_of_semidef hA B Mvec (hM i),
      ← integral_sum_finset Finset.univ fun i _ ↦ hint_row i, antiDiagLFNormSq_def]
  exact integral_congr_ae (.of_forall fun ω ↦ (frobNormSq_eq_sum_vecNormSq_row _).symm)

end Papers.arxiv_2607_00552
