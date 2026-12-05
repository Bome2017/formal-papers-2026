module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.QuadrilinearAndDriftBounds
public import Papers.arxiv_2610_29935.NoiseIntegrandBounds
public import Papers.arxiv_2610_29935.StochasticConvolution

/-!
# Bundled Normal-Form Operators on $H^s_0(\mathbb{T})$, Difference Bounds, and Time Continuity

This module bundles the Fourier-coefficient normal-form operators of Section 3 as
`RealHSpaceZero s`-valued operators for $s \ge 0$, proves their multilinear polarization/difference
estimates, establishes time and curve continuity via finite-mode approximation, and lifts the
`4 * L ≤ N` Galerkin agreement identities to `RealHSpaceZero s`.

## Source correspondence

* Section 3 (`\label{NF1b}`–`\label{NF2f}`), Section 4.1 (`\label{LEM:N01}`–`\label{LEM:Qj}`),
  and Section 5.2 of `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Extensionality, Retraction, Progressivity, and Continuity Helpers -/

section Helpers

theorem ext_realHSpaceZero {s : ℝ} {f g : RealHSpaceZero s}
    (h : ∀ n : ℤ, f.coeff n = g.coeff n) : f = g :=
  Subtype.ext (RealHSpace.ext (TauCeti.CircleSobolev.ext (funext h)))

theorem norm_sub_eq_l2sNorm {s : ℝ} (f g : RealHSpaceZero s) :
    ‖f - g‖ = l2sNorm s (fun n ↦ f.coeff n - g.coeff n) :=
  (l2sNorm_coeff_realHSpaceZero (f - g)).symm

theorem summable_coeff_realHSpaceZero {s : ℝ} (f : RealHSpaceZero s) :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖f.coeff n‖ ^ 2) :=
  (RealHSpace.hasSum_norm_sq f.1).summable

theorem projNonzeroReal_zeroMeanInclusion {s : ℝ} (f : RealHSpaceZero s) :
    projNonzeroReal s (zeroMeanInclusion s f) = f := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [coeff_projNonzeroReal, zeroMeanInclusion_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, RealHSpaceZero.coeff]

@[simp] theorem projNonzeroReal_coe {s : ℝ} (f : RealHSpaceZero s) :
    projNonzeroReal s (f : RealHSpace s) = f :=
  projNonzeroReal_zeroMeanInclusion f

theorem clm_ext_realFourierBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [T2Space E] {A B : RealHSpace 0 →L[ℝ] E}
    (h : ∀ k : ℤ, A (realFourierBasis k) = B (realFourierBasis k)) : A = B := by
  ext f
  have hf := realFourierBasis.hasSum_repr f
  exact (hf.mapL A).unique ((hf.mapL B).congr_fun fun k ↦ by simp [h k])

theorem hilbertSchmidtNorm_zeroMeanInclusion_comp {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    (zeroMeanInclusion s ∘L Φ).hilbertSchmidtNorm = Φ.hilbertSchmidtNorm :=
  ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp (zeroMeanInclusion s) (fun _ ↦ rfl) Φ

theorem isHilbertSchmidt_zeroMeanInclusion_comp_iff {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    (zeroMeanInclusion s ∘L Φ).IsHilbertSchmidt ↔ Φ.IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_energy_realFourierBasis, isHilbertSchmidt_iff_energy_realFourierBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp (zeroMeanInclusion s) (fun _ ↦ rfl)]

theorem zeroMeanInclusion_comp_hsTruncZero {s : ℝ} (L : ℕ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    zeroMeanInclusion s ∘L hsTruncZero s L Φ = hsTrunc s L (zeroMeanInclusion s ∘L Φ) := by
  refine clm_ext_realFourierBasis fun k ↦ ?_
  rw [ContinuousLinearMap.comp_apply, hsTruncZero_realFourierBasis, hsTrunc_realFourierBasis]
  split_ifs <;> rfl

theorem continuous_finset_sum_local {X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {ι : Type*}
    (S : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert has
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any `RealHSpaceZero s`-valued curve supported on modes `|n| ≤ B` with continuous mode functions
is norm-continuous. -/
theorem continuous_of_finite_mode_support {s : ℝ} {F : ℝ → RealHSpaceZero s} (B : ℕ)
    (hsupp : ∀ (t : ℝ) (n : ℤ), ¬ |n| ≤ (B : ℤ) → (F t).coeff n = 0)
    (hmode : ∀ n : ℤ, Continuous (fun t : ℝ ↦ (F t).coeff n)) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let S : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let g : ℝ → ℝ := fun t ↦
    ∑ n ∈ S, TauCeti.CircleSobolev.weight (2 * s) n * ‖(F t).coeff n - (F t₀).coeff n‖ ^ 2
  have hg_cont : Continuous g :=
    continuous_finset_sum_local S fun n _ ↦
      continuous_const.mul (((hmode n).sub continuous_const).norm.pow 2)
  have hg0 : g t₀ = 0 := by simp [g]
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.1 hg_cont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hsq_eq : dist (F t) (F t₀) ^ 2 = g t := by
    rw [dist_eq_norm, ← RealHSpaceZero.norm_coe,
      ← (RealHSpace.hasSum_norm_sq (F t - F t₀).1).tsum_eq]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hnot : ¬ |n| ≤ (B : ℤ) := fun h ↦ hn (Finset.mem_Icc.2 (abs_le.1 h))
    change TauCeti.CircleSobolev.weight (2 * s) n * ‖(F t).coeff n - (F t₀).coeff n‖ ^ 2 = 0
    simp [hsupp t n hnot, hsupp t₀ n hnot]
  have hlt : dist (F t) (F t₀) ^ 2 < ε ^ 2 := by
    have hc := hclose ht
    rw [Real.dist_eq, hg0, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun n _ ↦
        mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _))] at hc
    rwa [hsq_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- Uniform norm-limit of continuous `RealHSpaceZero s`-valued functions of `t : ℝ` is
continuous. -/
theorem continuous_of_uniform_approx {s : ℝ} {F : ℝ → RealHSpaceZero s}
    {FL : ℕ → ℝ → RealHSpaceZero s} (hcont : ∀ L : ℕ, Continuous (FL L))
    {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hbd : ∀ (L : ℕ) (t : ℝ), ‖F t - FL L t‖ ≤ err L) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨L, hL⟩ := (herr.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.1 (hcont L).continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have h1 : dist (F t) (FL L t) < ε / 3 := by
    rw [dist_eq_norm]; exact (hbd L t).trans_lt hL
  have h2 : dist (FL L t) (FL L t₀) < ε / 3 := hclose ht
  have h3 : dist (FL L t₀) (F t₀) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]; exact (hbd L t₀).trans_lt hL
  have ht1 := dist_triangle (F t) (FL L t) (F t₀)
  have ht2 := dist_triangle (FL L t) (FL L t₀) (F t₀)
  linarith

/-- Fixed-time continuity from bounded-ball Lipschitzness. -/
theorem continuous_apply_of_lip {s : ℝ} {G : ℝ → RealHSpaceZero s → RealHSpaceZero s}
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (u v : RealHSpaceZero s), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖G t u - G t v‖ ≤ C * ‖u - v‖)
    (t : ℝ) : Continuous (G t) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨C, hC, hC_bd⟩ := hlip (‖u₀‖ + 1) (by positivity)
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (by positivity), fun u hu ↦ ?_⟩
  have hu_le : ‖u‖ ≤ ‖u₀‖ + 1 := by
    have hd : ‖u - u₀‖ < 1 := by
      simpa only [dist_eq_norm] using hu.trans_le (min_le_left _ _)
    have htri := norm_add_le u₀ (u - u₀)
    rw [add_sub_cancel] at htri
    linarith
  have hd2 : ‖u - u₀‖ < ε / (C + 1) := by
    simpa only [dist_eq_norm] using hu.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖G t u - G t u₀‖
      ≤ C * ‖u - u₀‖ := hC_bd t u u₀ hu_le (by linarith)
    _ ≤ (C + 1) * ‖u - u₀‖ := by nlinarith [norm_nonneg (u - u₀)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hd2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

theorem continuousOn_curve_nnreal_of_time_and_lip {s : ℝ}
    {G : ℝ → RealHSpaceZero s → RealHSpaceZero s}
    (htime : ∀ u : RealHSpaceZero s, Continuous (fun t : ℝ ↦ G t u))
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (u v : RealHSpaceZero s), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖G t u - G t v‖ ≤ C * ‖u - v‖)
    {T : ℝ≥0} {u : ℝ≥0 → RealHSpaceZero s} (hu : ContinuousOn u (Iic T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ G (t : ℝ) (u t)) (Iic T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨C, hC, hC_bd⟩ := hlip (‖u t₀‖ + 1) (by positivity)
  obtain ⟨δ₁, hδ₁, hu_cl⟩ := Metric.continuousOn_iff.1 hu t₀ ht₀
    (min 1 (ε / (2 * (C + 1)))) (lt_min zero_lt_one (by positivity))
  obtain ⟨δ₂, hδ₂, ht_cl⟩ :=
    Metric.continuousAt_iff.1 ((htime (u t₀)).comp NNReal.continuous_coe).continuousAt
      (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have h1 := hu_cl t ht (hdist.trans_le (min_le_left _ _))
  have hu_le : ‖u t‖ ≤ ‖u t₀‖ + 1 := by
    have hd : ‖u t - u t₀‖ < 1 := by
      simpa only [dist_eq_norm] using h1.trans_le (min_le_left _ _)
    have htri := norm_add_le (u t₀) (u t - u t₀)
    rw [add_sub_cancel] at htri
    linarith
  have hd_u : ‖u t - u t₀‖ < ε / (2 * (C + 1)) := by
    simpa only [dist_eq_norm] using h1.trans_le (min_le_right _ _)
  have hd_G1 : dist (G (t : ℝ) (u t)) (G (t : ℝ) (u t₀)) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖G (t : ℝ) (u t) - G (t : ℝ) (u t₀)‖
        ≤ C * ‖u t - u t₀‖ := hC_bd (t : ℝ) (u t) (u t₀) hu_le (by linarith)
      _ ≤ (C + 1) * ‖u t - u t₀‖ := by nlinarith [norm_nonneg (u t - u t₀)]
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hd_u (by positivity)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
  have hd_G2 : dist (G (t : ℝ) (u t₀)) (G (t₀ : ℝ) (u t₀)) < ε / 2 :=
    ht_cl (hdist.trans_le (min_le_right _ _))
  exact (dist_triangle _ (G (t : ℝ) (u t₀)) _).trans_lt
    ((add_lt_add hd_G1 hd_G2).trans_eq (add_halves ε))

theorem continuousOn_curve_Icc_of_time_and_lip {s : ℝ}
    {G : ℝ → RealHSpaceZero s → RealHSpaceZero s}
    (htime : ∀ u : RealHSpaceZero s, Continuous (fun t : ℝ ↦ G t u))
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (u v : RealHSpaceZero s), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖G t u - G t v‖ ≤ C * ‖u - v‖)
    {T : ℝ≥0} {u : ℝ≥0 → RealHSpaceZero s} (hu : ContinuousOn u (Iic T)) :
    ContinuousOn (fun r : ℝ ↦ G r (u r.toNNReal)) (Icc (0 : ℝ) T) := by
  have hc := continuousOn_curve_nnreal_of_time_and_lip htime hlip hu
  rw [Metric.continuousOn_iff] at hc ⊢
  intro r₀ hr₀ ε hε
  obtain ⟨δ, hδ, hcl⟩ := hc r₀.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr₀.2) ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
  have hr₀_eq : (r₀.toNNReal : ℝ) = r₀ := Real.coe_toNNReal r₀ hr₀.1
  have hdist_nn : dist r.toNNReal r₀.toNNReal < δ := by
    rwa [NNReal.dist_eq, hr_eq, hr₀_eq, ← Real.dist_eq]
  have h := hcl r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2) hdist_nn
  rwa [hr_eq, hr₀_eq] at h

/-- Any `ℱ`-adapted pathwise continuous `RealHSpaceZero s`-valued process is strongly
progressive. -/
theorem isStronglyProgressiveOn_of_adapted_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} {T : ℝ≥0}
    {g : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (g t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ g t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T g := by
  let gR : ℝ≥0 → Ω → RealHSpace s := fun t ω ↦ zeroMeanInclusion s (g t ω)
  have hgR_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (gR t) := fun t ht ↦
    (zeroMeanInclusion s).continuous.comp_stronglyMeasurable (hadapt t ht)
  have hgR_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ gR t ω) (Iic T) := fun ω ↦
    (zeroMeanInclusion s).continuous.comp_continuousOn (hcont ω)
  have hgR_clamp : ∀ m : ℕ,
      IsStronglyProgressiveOn ℱ T (fun t ω ↦ clampBall (m : ℝ) (gR t ω)) := fun m ↦ by
    have hsup : HasContinuousSupMoment ℱ P T 2 (fun t ω ↦ clampBall (m : ℝ) (gR t ω)) := by
      refine ⟨fun t ht ↦ (continuous_clampBall (Nat.cast_nonneg m)).comp_stronglyMeasurable
          (hgR_adapt t ht),
        fun ω ↦ (continuous_clampBall (Nat.cast_nonneg m)).comp_continuousOn (hgR_cont ω), ?_⟩
      have hm := measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ ((continuous_clampBall (Nat.cast_nonneg m)).comp_stronglyMeasurable
          (hgR_adapt t ht)).mono (ℱ.le t))
        (fun ω ↦ (continuous_clampBall (Nat.cast_nonneg m)).comp_continuousOn (hgR_cont ω))
      refine MemLp.of_bound hm.aestronglyMeasurable (m : ℝ) (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖clampBall (m : ℝ) (gR t ω)‖) '' Iic T) := by
        refine Real.sSup_nonneg fun y hy ↦ ?_
        rcases hy with ⟨_, _, rfl⟩
        exact norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, _, rfl⟩
      exact norm_clampBall_le (Nat.cast_nonneg m) _
    exact hsup.isStronglyProgressiveOn
  intro t ht
  have hgR_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun p : Iic t × Ω ↦ gR p.1 p.2) := by
    refine stronglyMeasurable_of_tendsto atTop (fun m ↦ hgR_clamp m t ht) ?_
    rw [tendsto_pi_nhds]
    intro p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖gR p.1 p.2‖)] with m hm
    have hle : ‖gR p.1 p.2‖ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [clampBall_def]
    simp [hle]
  have heq : (fun p : Iic t × Ω ↦ g p.1 p.2) =
      fun p : Iic t × Ω ↦ projNonzeroReal s (gR p.1 p.2) := by
    funext p; exact (projNonzeroReal_zeroMeanInclusion _).symm
  rw [heq]
  exact (projNonzeroReal s).continuous.comp_stronglyMeasurable hgR_sm

theorem stronglyMeasurable_bochner_integral_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} {T t : ℝ≥0}
    (ht : t ≤ T) {g : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ r ≤ T, StronglyMeasurable[ℱ r] (g r))
    (hcont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ g r ω) (Iic T)) :
    StronglyMeasurable[ℱ t] (fun ω ↦ ∫ r in Icc (0 : ℝ) t, g r.toNNReal ω) := by
  let gR : ℝ≥0 → Ω → RealHSpace s := fun r ω ↦ zeroMeanInclusion s (g r ω)
  have hgR_prog : IsStronglyProgressiveOn ℱ T gR :=
    (isStronglyProgressiveOn_of_adapted_continuous P hadapt hcont).comp_continuous
      (zeroMeanInclusion s).continuous
  have hsm := (projNonzeroReal s).continuous.comp_stronglyMeasurable
    (hgR_prog.stronglyMeasurable_setIntegral_Icc ht)
  have heq : (fun ω ↦ ∫ r in Icc (0 : ℝ) t, g r.toNNReal ω) =
      ((projNonzeroReal s) ∘ fun ω ↦ ∫ r in Icc (0 : ℝ) t, gR r.toNNReal ω) := by
    funext ω
    dsimp only [Function.comp_apply, gR]
    have hint : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Icc (0 : ℝ) t) :=
      ((hcont ω).comp (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) t)) fun r hr ↦
        (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht).integrableOn_Icc
    rw [(zeroMeanInclusion s).integral_comp_comm hint, projNonzeroReal_zeroMeanInclusion]
  rw [heq]
  exact hsm

theorem continuousOn_bochner_integral_Icc {s : ℝ} {T : ℝ≥0}
    {h : ℝ → RealHSpaceZero s} (hh : ContinuousOn h (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ r in Icc (0 : ℝ) t, h r) (Iic T) := by
  let hR : ℝ → RealHSpace s := fun r ↦ zeroMeanInclusion s (h r)
  have hhR_int : IntervalIntegrable hR volume 0 (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]
    exact ((zeroMeanInclusion s).continuous.comp_continuousOn hh).integrableOn_Icc
  have hcR : ContinuousOn (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, hR r) (Icc (0 : ℝ) T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hhR_int
      (left_mem_uIcc (a := (0 : ℝ)) (b := (T : ℝ)))
    rwa [uIcc_of_le (NNReal.coe_nonneg T)] at hc
  rw [Metric.continuousOn_iff] at hcR ⊢
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hcl⟩ := hcR (t₀ : ℝ) ⟨NNReal.coe_nonneg t₀, by exact_mod_cast ht₀⟩ ε hε
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have h1 : ∀ r : ℝ≥0, r ≤ T →
      zeroMeanInclusion s (∫ u in Icc (0 : ℝ) r, h u) = ∫ u in (0 : ℝ)..(r : ℝ), hR u := by
    intro r hr
    have hint : IntegrableOn h (Icc (0 : ℝ) r) :=
      (hh.mono (Icc_subset_Icc_right (by exact_mod_cast hr))).integrableOn_Icc
    rw [← (zeroMeanInclusion s).integral_comp_comm hint, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (NNReal.coe_nonneg r)]
  have hcl_t := hcl (t : ℝ) ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩
    (by rwa [NNReal.dist_eq] at hdist)
  rw [← h1 t ht, ← h1 t₀ ht₀] at hcl_t
  exact hcl_t

end Helpers

/-! ### Section 2: Bundled Normal-Form Operators on `RealHSpaceZero s` and Lemmas 4.1–4.7 -/

section BundledOperators

/-- Bilinear boundary operator $\mathcal{B}^{(2)}(t)(f, g) \in H^s_0(\mathbb{T})$ (eq. (3.8)). -/
def opB2 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (f g : RealHSpaceZero s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opB2Coeff K M t f.coeff g.coeff)
      (opB2Coeff_l2s_bound_unif h.1 K M t (summable_coeff_realHSpaceZero f)
        (summable_coeff_realHSpaceZero g)).1
      (opB2Coeff_neg K M t f.coeff_neg g.coeff_neg)
      (opB2Coeff_zero_mode h.2 M t f.coeff g.coeff)
  else 0

/-- Trilinear boundary operator $\mathcal{B}^{(3)}(t)(f, g, w) \in H^s_0(\mathbb{T})$
(eq. (3.16)). -/
def opB3 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (f g w : RealHSpaceZero s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opB3Coeff K M t f.coeff g.coeff w.coeff)
      (opB3Coeff_l2s_bound_unif h.1 h.2 M t (summable_coeff_realHSpaceZero f)
        (summable_coeff_realHSpaceZero g) (summable_coeff_realHSpaceZero w)).1
      (opB3Coeff_neg K M t f.coeff_neg g.coeff_neg w.coeff_neg)
      (opB3Coeff_zero_mode h.2 M t f.coeff g.coeff w.coeff)
  else 0

/-- Nearly resonant bilinear drift operator $\mathcal{N}^{(1)}_1(t)(f, g) \in H^s_0(\mathbb{T})$
(eq. (3.5)). -/
def opN11 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (f g : RealHSpaceZero s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opN11Coeff K M t f.coeff g.coeff)
      (opN11Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero f)
        (summable_coeff_realHSpaceZero g)).1
      (opN11Coeff_neg K M t f.coeff_neg g.coeff_neg)
      (opN11Coeff_zero_mode K M t f.coeff g.coeff)
  else 0

/-- Nearly resonant trilinear drift operator $\mathcal{N}^{(2)}_1(t)(f, g, w) \in H^s_0(\mathbb{T})$
(eq. (3.14)). -/
def opN21 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (f g w : RealHSpaceZero s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 1 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opN21Coeff K M t f.coeff g.coeff w.coeff)
      (opN21Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero f)
        (summable_coeff_realHSpaceZero g) (summable_coeff_realHSpaceZero w)).1
      (opN21Coeff_neg K M t f.coeff_neg g.coeff_neg w.coeff_neg)
      (opN21Coeff_zero_mode (by linarith [h.2] : 0 ≤ K) M t f.coeff g.coeff w.coeff)
  else 0

/-- Quadrilinear drift operator $\mathcal{N}^{(3), 1}(t)(f_1, f_2, f_3, f_4) \in H^s_0(\mathbb{T})$
(eq. (3.17)). -/
def opN31 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (f₁ f₂ f₃ f₄ : RealHSpaceZero s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opN31Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff)
      (opN31Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero f₁)
        (summable_coeff_realHSpaceZero f₂) (summable_coeff_realHSpaceZero f₃)
        (summable_coeff_realHSpaceZero f₄)).2.1
      (opN31Coeff_neg K M t f₁.coeff_neg f₂.coeff_neg f₃.coeff_neg f₄.coeff_neg)
      (opN31Coeff_zero_mode h.2 M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff)
  else 0

/-- Quadrilinear drift operator $\mathcal{N}^{(3), 2}(t)(f_1, f_2, f_3, f_4) \in H^s_0(\mathbb{T})$
(eq. (3.18)). -/
def opN32 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (f₁ f₂ f₃ f₄ : RealHSpaceZero s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opN32Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff)
      (opN32Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero f₁)
        (summable_coeff_realHSpaceZero f₂) (summable_coeff_realHSpaceZero f₃)
        (summable_coeff_realHSpaceZero f₄)).2.1
      (opN32Coeff_neg K M t f₁.coeff_neg f₂.coeff_neg f₃.coeff_neg f₄.coeff_neg)
      (opN32Coeff_zero_mode h.2 M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff)
  else 0

/-- Quadratic covariation drift $\mathcal{Q}^{(2)}(\Phi)(t) \in H^s_0(\mathbb{T})$ (eq. (3.11)). -/
def opQ2 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) : RealHSpaceZero s := by
  classical
  exact if h : 0 ≤ s ∧ 0 ≤ K ∧ Φ.IsHilbertSchmidt then
    mkRealHSpaceZeroOfCoeff s (opQ2Coeff K M t Φ)
      (opQ2Coeff_l2s_bound h.1 K M t Φ h.2.2).2.1
      (opQ2Coeff_neg K M t Φ)
      (opQ2Coeff_zero_mode h.2.1 M t Φ)
  else 0

/-- State-dependent covariation drift $\mathcal{Q}^{(3), 1}(t)(f, \Phi) \in H^s_0(\mathbb{T})$
(eq. (3.20)). -/
def opQ31 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (f : RealHSpaceZero s)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) : RealHSpaceZero s := by
  classical
  exact if h : 0 ≤ s ∧ 0 ≤ K ∧ Φ.IsHilbertSchmidt then
    mkRealHSpaceZeroOfCoeff s (opQ31Coeff K M t f.coeff Φ)
      (opQ31Coeff_l2s_bound h.1 h.2.1 M t (summable_coeff_realHSpaceZero f) Φ h.2.2).2.1
      (opQ31Coeff_neg K M t f.coeff_neg Φ)
      (opQ31Coeff_zero_mode h.2.1 M t f.coeff Φ)
  else 0

/-- State-dependent covariation drift $\mathcal{Q}^{(3), 2}(t)(f, \Phi) \in H^s_0(\mathbb{T})$
(eq. (3.20)). -/
def opQ32 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (f : RealHSpaceZero s)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) : RealHSpaceZero s := by
  classical
  exact if h : 0 ≤ s ∧ 0 ≤ K ∧ Φ.IsHilbertSchmidt then
    mkRealHSpaceZeroOfCoeff s (opQ32Coeff K M t f.coeff Φ)
      (opQ32Coeff_l2s_bound h.1 h.2.1 M t (summable_coeff_realHSpaceZero f) Φ h.2.2).2.1
      (opQ32Coeff_neg K M t f.coeff_neg Φ)
      (opQ32Coeff_zero_mode h.2.1 M t f.coeff Φ)
  else 0

/-- Combined normal-form boundary operator $\mathcal{B}^{(2)}(t)(u, u) +
\mathcal{B}^{(3)}(t)(u, u, u)$ in eq. (3.21). -/
def nfBoundary {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u : RealHSpaceZero s) : RealHSpaceZero s :=
  opB2 K M t u u + opB3 K M t u u u

/-- Combined deterministic + covariation normal-form drift operator in eq. (3.21). -/
def nfDrift {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (u : RealHSpaceZero s) : RealHSpaceZero s :=
  opN11 K M t u u + opN21 K M t u u u + opN31 K M t u u u u + opN32 K M t u u u u +
    opQ2 K M t Φ + opQ31 K M t u Φ + opQ32 K M t u Φ

@[simp] theorem coeff_opB2 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f g : RealHSpaceZero s) (n : ℤ) :
    (opB2 K M t f g).coeff n = opB2Coeff K M t f.coeff g.coeff n := by
  simp [opB2, hs, hK]

@[simp] theorem coeff_opB3 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f g w : RealHSpaceZero s) (n : ℤ) :
    (opB3 K M t f g w).coeff n = opB3Coeff K M t f.coeff g.coeff w.coeff n := by
  simp [opB3, hs, hK]

@[simp] theorem coeff_opN11 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f g : RealHSpaceZero s) (n : ℤ) :
    (opN11 K M t f g).coeff n = opN11Coeff K M t f.coeff g.coeff n := by
  simp [opN11, hs, hK]

@[simp] theorem coeff_opN21 {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (M : Option ℕ) (t : ℝ)
    (f g w : RealHSpaceZero s) (n : ℤ) :
    (opN21 K M t f g w).coeff n = opN21Coeff K M t f.coeff g.coeff w.coeff n := by
  simp [opN21, hs, hK]

@[simp] theorem coeff_opN31 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f₁ f₂ f₃ f₄ : RealHSpaceZero s) (n : ℤ) :
    (opN31 K M t f₁ f₂ f₃ f₄).coeff n =
      opN31Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff n := by
  simp [opN31, hs, hK]

@[simp] theorem coeff_opN32 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f₁ f₂ f₃ f₄ : RealHSpaceZero s) (n : ℤ) :
    (opN32 K M t f₁ f₂ f₃ f₄).coeff n =
      opN32Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff n := by
  simp [opN32, hs, hK]

theorem coeff_opQ2 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) (n : ℤ) :
    (opQ2 K M t Φ).coeff n = opQ2Coeff K M t Φ n := by
  unfold opQ2
  simp only [hs, hK, hΦ, and_self, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem coeff_opQ31 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    (n : ℤ) : (opQ31 K M t f Φ).coeff n = opQ31Coeff K M t f.coeff Φ n := by
  unfold opQ31
  simp only [hs, hK, hΦ, and_self, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem coeff_opQ32 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    (n : ℤ) : (opQ32 K M t f Φ).coeff n = opQ32Coeff K M t f.coeff Φ n := by
  unfold opQ32
  simp only [hs, hK, hΦ, and_self, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem norm_opB2_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    (f g : RealHSpaceZero s) :
    ‖opB2 K M t f g‖ ≤ constB2 * K ^ (-(1 / 8 : ℝ)) * ‖f‖ * ‖g‖ := by
  have h := (opB2Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f)
    (summable_coeff_realHSpaceZero g)).2.2
  have heq : ‖opB2 K M t f g‖ = l2sNorm s (opB2Coeff K M t f.coeff g.coeff) := by
    unfold opB2
    simp only [hs, hK.le, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opB3_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    (f g w : RealHSpaceZero s) :
    ‖opB3 K M t f g w‖ ≤ constB3 * K ^ (-(1 / 4 : ℝ)) * ‖f‖ * ‖g‖ * ‖w‖ := by
  have h := (opB3Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f)
    (summable_coeff_realHSpaceZero g) (summable_coeff_realHSpaceZero w)).2.2
  have heq : ‖opB3 K M t f g w‖ = l2sNorm s (opB3Coeff K M t f.coeff g.coeff w.coeff) := by
    unfold opB3
    simp only [hs, hK.le, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opN11_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f g : RealHSpaceZero s) :
    ‖opN11 K M t f g‖ ≤ constN11 * K * ‖f‖ * ‖g‖ := by
  have h := (opN11Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f)
    (summable_coeff_realHSpaceZero g)).2
  have heq : ‖opN11 K M t f g‖ = l2sNorm s (opN11Coeff K M t f.coeff g.coeff) := by
    unfold opN11
    simp only [hs, hK, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opN21_le {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (M : Option ℕ) (t : ℝ)
    (f g w : RealHSpaceZero s) :
    ‖opN21 K M t f g w‖ ≤ constN21 * K * ‖f‖ * ‖g‖ * ‖w‖ := by
  have h := (opN21Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f)
    (summable_coeff_realHSpaceZero g) (summable_coeff_realHSpaceZero w)).2
  have heq : ‖opN21 K M t f g w‖ = l2sNorm s (opN21Coeff K M t f.coeff g.coeff w.coeff) := by
    unfold opN21
    simp only [hs, hK, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opN31_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f₁ f₂ f₃ f₄ : RealHSpaceZero s) :
    ‖opN31 K M t f₁ f₂ f₃ f₄‖ ≤ constN31 * ‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖ := by
  have h := (opN31Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f₁)
    (summable_coeff_realHSpaceZero f₂) (summable_coeff_realHSpaceZero f₃)
    (summable_coeff_realHSpaceZero f₄)).2.2
  have heq : ‖opN31 K M t f₁ f₂ f₃ f₄‖ =
      l2sNorm s (opN31Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff) := by
    unfold opN31
    simp only [hs, hK, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opN32_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f₁ f₂ f₃ f₄ : RealHSpaceZero s) :
    ‖opN32 K M t f₁ f₂ f₃ f₄‖ ≤ constN32 * ‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖ := by
  have h := (opN32Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f₁)
    (summable_coeff_realHSpaceZero f₂) (summable_coeff_realHSpaceZero f₃)
    (summable_coeff_realHSpaceZero f₄)).2.2
  have heq : ‖opN32 K M t f₁ f₂ f₃ f₄‖ =
      l2sNorm s (opN32Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff) := by
    unfold opN32
    simp only [hs, hK, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opQ2_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opQ2 K M t Φ‖ ≤ constQ2 * Φ.hilbertSchmidtNorm ^ 2 := by
  have h := (opQ2Coeff_l2s_bound hs K M t Φ hΦ).2.2
  have heq : ‖opQ2 K M t Φ‖ = l2sNorm s (opQ2Coeff K M t Φ) := by
    unfold opQ2
    simp only [hs, hK, hΦ, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  rwa [heq]

theorem norm_opQ31_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opQ31 K M t f Φ‖ ≤ constQ31 * Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ := by
  have h := (opQ31Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f) Φ hΦ).2.2
  have heq : ‖opQ31 K M t f Φ‖ = l2sNorm s (opQ31Coeff K M t f.coeff Φ) := by
    unfold opQ31
    simp only [hs, hK, hΦ, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

theorem norm_opQ32_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opQ32 K M t f Φ‖ ≤ constQ32 * Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ := by
  have h := (opQ32Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f) Φ hΦ).2.2
  have heq : ‖opQ32 K M t f Φ‖ = l2sNorm s (opQ32Coeff K M t f.coeff Φ) := by
    unfold opQ32
    simp only [hs, hK, hΦ, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
  simpa [heq, l2sNorm_coeff_realHSpaceZero] using h

/-- **Lemma 4.1 (`LEM:N01`) on `RealHSpaceZero s`**: $\|\mathcal{B}^{(2)}(t)(f, g)\|_{H^s} \le
C K^{-1/8} \|f\|_{H^s} \|g\|_{H^s}$ for $s \ge 0$, $K \ge 1$. -/
theorem lemma_N01_opB2 {s : ℝ} (hs : 0 ≤ s) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ)
      (f g : RealHSpaceZero s), ‖opB2 K M t f g‖ ≤ C * K ^ (-θ) * ‖f‖ * ‖g‖ :=
  ⟨1 / 8, by norm_num, constB2, constB2_pos,
    fun {_} hK M t f g ↦ norm_opB2_le hs (by linarith) M t f g⟩

/-- **Lemma 4.2 (`LEM:N02`) on `RealHSpaceZero s`**: $\|\mathcal{B}^{(3)}(t)(f, g, w)\|_{H^s} \le
C K^{-1/4} \|f\|_{H^s} \|g\|_{H^s} \|w\|_{H^s}$ for $s \ge 0$, $K \ge 1$. -/
theorem lemma_N02_opB3 {s : ℝ} (hs : 0 ≤ s) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ)
      (f g w : RealHSpaceZero s), ‖opB3 K M t f g w‖ ≤ C * K ^ (-θ) * ‖f‖ * ‖g‖ * ‖w‖ :=
  ⟨1 / 4, by norm_num, constB3, constB3_pos,
    fun {_} hK M t f g w ↦ norm_opB3_le hs (by linarith) M t f g w⟩

/-- **Lemma 4.3 (`LEM:N11K`) on `RealHSpaceZero s`**. -/
theorem lemma_N11K_opN11 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ) (f g : RealHSpaceZero s),
      ‖opN11 K M t f g‖ ≤ C * K * ‖f‖ * ‖g‖ :=
  ⟨constN11, constN11_pos, fun {_} hK M t f g ↦ norm_opN11_le hs (by linarith) M t f g⟩

/-- **Lemma 4.4 (`LEM:NR2`) on `RealHSpaceZero s`**. -/
theorem lemma_NR2_opN21 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ) (f g w : RealHSpaceZero s),
      ‖opN21 K M t f g w‖ ≤ C * K * ‖f‖ * ‖g‖ * ‖w‖ :=
  ⟨constN21, constN21_pos, fun {_} hK M t f g w ↦ norm_opN21_le hs hK M t f g w⟩

/-- **Lemma 4.5 (`LEM:N31`) on `RealHSpaceZero s`**. -/
theorem lemma_N31_opN3 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ)
      (f₁ f₂ f₃ f₄ : RealHSpaceZero s),
      ‖opN31 K M t f₁ f₂ f₃ f₄‖ ≤ C * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) ∧
      ‖opN32 K M t f₁ f₂ f₃ f₄‖ ≤ C * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) := by
  refine ⟨max constN31 constN32, lt_of_lt_of_le constN31_pos (le_max_left _ _),
    fun {K} hK M t f₁ f₂ f₃ f₄ ↦ ⟨?_, ?_⟩⟩
  · have h1 := norm_opN31_le hs (by linarith) M t f₁ f₂ f₃ f₄
    have hp : 0 ≤ ‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖ := by positivity
    exact (by linarith : ‖opN31 K M t f₁ f₂ f₃ f₄‖ ≤
      constN31 * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · have h2 := norm_opN32_le hs (by linarith) M t f₁ f₂ f₃ f₄
    have hp : 0 ≤ ‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖ := by positivity
    exact (by linarith : ‖opN32 K M t f₁ f₂ f₃ f₄‖ ≤
      constN32 * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

/-- **Lemma 4.6 (`LEM:Q1`) on `RealHSpaceZero s`**. -/
theorem lemma_Q1_opQ2 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 0 ≤ K) (M : Option ℕ) (t : ℝ)
      (Φ : RealHSpace 0 →L[ℝ] RealHSpace s),
      Φ.IsHilbertSchmidt → ‖opQ2 K M t Φ‖ ≤ C * Φ.hilbertSchmidtNorm ^ 2 :=
  ⟨constQ2, constQ2_pos, fun {_} hK M t _ hΦ ↦ norm_opQ2_le hs hK M t hΦ⟩

/-- **Lemma 4.7 (`LEM:Qj`) on `RealHSpaceZero s`**. -/
theorem lemma_Qj_opQ3 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 0 ≤ K) (M : Option ℕ) (t : ℝ) (f : RealHSpaceZero s)
      (Φ : RealHSpace 0 →L[ℝ] RealHSpace s),
      Φ.IsHilbertSchmidt →
      ‖opQ31 K M t f Φ‖ ≤ C * Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ ∧
      ‖opQ32 K M t f Φ‖ ≤ C * Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ := by
  refine ⟨max constQ31 constQ32, lt_of_lt_of_le constQ31_pos (le_max_left _ _),
    fun {_} hK M t f Φ hΦ ↦ ?_⟩
  have hnn : 0 ≤ Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ := by positivity
  exact ⟨(norm_opQ31_le hs hK M t f hΦ).trans
      (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn),
    (norm_opQ32_le hs hK M t f hΦ).trans
      (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩

end BundledOperators

/-! ### Section 3: Multilinear Polarization Identities and Difference Estimates -/

section DifferenceEstimates

private lemma summable_l2_of_realHSpaceZero {s : ℝ} (hs : 0 ≤ s) (f : RealHSpaceZero s) :
    Summable (fun n : ℤ ↦ ‖f.coeff n‖ ^ 2) :=
  (l2s_zero_le hs (summable_coeff_realHSpaceZero f)).1

private lemma mul_tsum_eq_mul_tsum_add3 {ι : Type*} (c : ℂ) {g f₁ f₂ f₃ : ι → ℂ}
    (_hg : Summable g) (h₁ : Summable f₁) (h₂ : Summable f₂) (h₃ : Summable f₃)
    (heq : ∀ x, g x = f₁ x + f₂ x + f₃ x) :
    c * (∑' x, g x) = c * ((∑' x, f₁ x) + (∑' x, f₂ x) + (∑' x, f₃ x)) := by
  congr 1
  have h12 : (∑' x, f₁ x) + (∑' x, f₂ x) = ∑' x, (f₁ x + f₂ x) := (h₁.tsum_add h₂).symm
  have h123 : (∑' x, (f₁ + f₂) x) + (∑' x, f₃ x) = ∑' x, ((f₁ + f₂) x + f₃ x) :=
    ((h₁.add h₂).tsum_add h₃).symm
  rw [h12, show (∑' x, (f₁ x + f₂ x)) = ∑' x, (f₁ + f₂) x from rfl, h123]
  exact tsum_congr heq

private lemma mul_tsum_eq_mul_tsum_add4 {ι : Type*} (c : ℂ) {g f₁ f₂ f₃ f₄ : ι → ℂ}
    (_hg : Summable g) (h₁ : Summable f₁) (h₂ : Summable f₂)
    (h₃ : Summable f₃) (h₄ : Summable f₄)
    (heq : ∀ x, g x = f₁ x + f₂ x + f₃ x + f₄ x) :
    c * (∑' x, g x) =
      c * ((∑' x, f₁ x) + (∑' x, f₂ x) + (∑' x, f₃ x) + (∑' x, f₄ x)) := by
  congr 1
  have h12 : (∑' x, f₁ x) + (∑' x, f₂ x) = ∑' x, (f₁ + f₂) x := (h₁.tsum_add h₂).symm
  have h123 : (∑' x, (f₁ + f₂) x) + (∑' x, f₃ x) = ∑' x, (f₁ + f₂ + f₃) x :=
    ((h₁.add h₂).tsum_add h₃).symm
  have h1234 : (∑' x, (f₁ + f₂ + f₃) x) + (∑' x, f₄ x) = ∑' x, (f₁ + f₂ + f₃ + f₄) x :=
    (((h₁.add h₂).add h₃).tsum_add h₄).symm
  rw [h12, h123, h1234]
  exact tsum_congr heq

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ : E) :
    ‖a₁ + a₂ + a₃‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ := by
  have h1 := norm_add_le (a₁ + a₂) a₃
  have h2 := norm_add_le a₁ a₂
  linarith

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ a₄ : E) :
    ‖a₁ + a₂ + a₃ + a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by
  have h1 := norm_add_le (a₁ + a₂ + a₃) a₄
  have h2 := norm_add3_le a₁ a₂ a₃
  linarith

private lemma norm_add6_le {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ a₄ a₅ a₆ : E) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by
  have h1 := norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆
  have h2 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
  have h3 := norm_add4_le a₁ a₂ a₃ a₄
  linarith

private lemma norm_add7_le {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : E) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇‖ ≤
      ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ := by
  have h1 := norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇
  have h2 := norm_add6_le a₁ a₂ a₃ a₄ a₅ a₆
  linarith

theorem opB2_diag_sub {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opB2 K M t u u - opB2 K M t v v = opB2 K M t (u - v) u + opB2 K M t v (u - v) := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add,
    coeff_opB2 hs hK.le, coeff_opB2 hs hK.le, coeff_opB2 hs hK.le, coeff_opB2 hs hK.le]
  have hsu := (opB2Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero u)
    (summable_coeff_realHSpaceZero u)).1 n
  have hsv := (opB2Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v)).1 n
  have hs1 := (opB2Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero (u - v))
    (summable_coeff_realHSpaceZero u)).1 n
  have hs2 := (opB2Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero (u - v))).1 n
  rw [opB2Coeff_def, opB2Coeff_def, opB2Coeff_def, opB2Coeff_def, ← hsu.tsum_sub hsv,
    ← hs1.tsum_add hs2]
  refine tsum_congr fun n₁ ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opB3_diag_sub {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opB3 K M t u u u - opB3 K M t v v v =
      opB3 K M t (u - v) u u + opB3 K M t v (u - v) u + opB3 K M t v v (u - v) := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add]
  simp only [coeff_opB3 hs hK.le, opB3Coeff_def]
  have hsu := (opB3Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero u)
    (summable_coeff_realHSpaceZero u) (summable_coeff_realHSpaceZero u)).1 n
  have hsv := (opB3Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpaceZero v)).1 n
  have hs1 := (opB3Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero (u - v))
    (summable_coeff_realHSpaceZero u) (summable_coeff_realHSpaceZero u)).1 n
  have hs2 := (opB3Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero (u - v)) (summable_coeff_realHSpaceZero u)).1 n
  have hs3 := (opB3Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpaceZero (u - v))).1 n
  rw [← mul_sub, ← hsu.tsum_sub hsv, ← mul_add, ← mul_add]
  refine mul_tsum_eq_mul_tsum_add3 _ (hsu.sub hsv) hs1 hs2 hs3 fun p ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opN11_diag_sub {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opN11 K M t u u - opN11 K M t v v = opN11 K M t (u - v) u + opN11 K M t v (u - v) := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add]
  simp only [coeff_opN11 hs hK, opN11Coeff_def]
  have hdom (a b : RealHSpaceZero s) :
      Summable (fun n₁ : ℤ ↦ if memA1 K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) * a.coeff n₁ * b.coeff (n - n₁) else 0) :=
    Summable.of_norm_bounded
      (summable_opN1Coeff_terms t (summable_l2_of_realHSpaceZero hs a)
        (summable_l2_of_realHSpaceZero hs b) n).norm
      fun n₁ ↦ by
        by_cases hm : memA1 K M n n₁ (n - n₁)
        · simp [hm]
        · simp only [hm, ↓reduceIte, norm_zero]; exact norm_nonneg _
  rw [← mul_sub, ← (hdom u u).tsum_sub (hdom v v), ← mul_add,
    ← (hdom (u - v) u).tsum_add (hdom v (u - v))]
  congr 1; refine tsum_congr fun n₁ ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opN21_diag_sub {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opN21 K M t u u u - opN21 K M t v v v =
      opN21 K M t (u - v) u u + opN21 K M t v (u - v) u + opN21 K M t v v (u - v) := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add]
  simp only [coeff_opN21 hs hK, opN21Coeff_def]
  have hdom (a b c : RealHSpaceZero s) :
      Summable (fun p : ℤ × ℤ ↦ if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
          a.coeff p.1 * b.coeff p.2 * c.coeff (n - p.1 - p.2) else 0) :=
    Summable.of_norm_bounded
      (summable_opN2Coeff_terms K M t (summable_l2_of_realHSpaceZero hs a)
        (summable_l2_of_realHSpaceZero hs b) (summable_l2_of_realHSpaceZero hs c) n).norm
      fun p ↦ by
        by_cases hA2 : memA2 K M n p.1 p.2 (n - p.1 - p.2)
        · obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := (memA2_iff _ _ _ _ _ _).1 hA2
          have hN2 : memN2 K M n p.1 p.2 (n - p.1 - p.2) :=
            (memN2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, h7, h8⟩
          simp [hA2, hN2]
        · simp only [hA2, ↓reduceIte, norm_zero]; exact norm_nonneg _
  rw [← mul_sub, ← (hdom u u u).tsum_sub (hdom v v v), ← mul_add, ← mul_add]
  refine mul_tsum_eq_mul_tsum_add3 _ ((hdom u u u).sub (hdom v v v))
    (hdom (u - v) u u) (hdom v (u - v) u) (hdom v v (u - v)) fun p ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opN31_diag_sub {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opN31 K M t u u u u - opN31 K M t v v v v =
      opN31 K M t (u - v) u u u + opN31 K M t v (u - v) u u +
        opN31 K M t v v (u - v) u + opN31 K M t v v v (u - v) := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add,
    RealHSpaceZero.coeff_add]
  simp only [coeff_opN31 hs hK, opN31Coeff_def]
  have hdom (a₁ a₂ a₃ a₄ : RealHSpaceZero s) :=
    (opN31Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero a₁)
      (summable_coeff_realHSpaceZero a₂) (summable_coeff_realHSpaceZero a₃)
      (summable_coeff_realHSpaceZero a₄)).1 n
  rw [← mul_sub, ← (hdom u u u u).tsum_sub (hdom v v v v), ← mul_add, ← mul_add, ← mul_add]
  refine mul_tsum_eq_mul_tsum_add4 _ ((hdom u u u u).sub (hdom v v v v))
    (hdom (u - v) u u u) (hdom v (u - v) u u) (hdom v v (u - v) u) (hdom v v v (u - v)) fun p ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opN32_diag_sub {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opN32 K M t u u u u - opN32 K M t v v v v =
      opN32 K M t (u - v) u u u + opN32 K M t v (u - v) u u +
        opN32 K M t v v (u - v) u + opN32 K M t v v v (u - v) := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add,
    RealHSpaceZero.coeff_add]
  simp only [coeff_opN32 hs hK, opN32Coeff_def]
  have hdom (a₁ a₂ a₃ a₄ : RealHSpaceZero s) :=
    (opN32Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero a₁)
      (summable_coeff_realHSpaceZero a₂) (summable_coeff_realHSpaceZero a₃)
      (summable_coeff_realHSpaceZero a₄)).1 n
  rw [← mul_sub, ← (hdom u u u u).tsum_sub (hdom v v v v), ← mul_add, ← mul_add, ← mul_add]
  refine mul_tsum_eq_mul_tsum_add4 _ ((hdom u u u u).sub (hdom v v v v))
    (hdom (u - v) u u u) (hdom v (u - v) u u) (hdom v v (u - v) u) (hdom v v v (u - v)) fun p ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opQ31_sub_left {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    opQ31 K M t u Φ - opQ31 K M t v Φ = opQ31 K M t (u - v) Φ := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, coeff_opQ31 hs hK M t u hΦ, coeff_opQ31 hs hK M t v hΦ,
    coeff_opQ31 hs hK M t (u - v) hΦ]
  have hsu := (opQ31Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero u) Φ hΦ).1 n
  have hsv := (opQ31Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v) Φ hΦ).1 n
  rw [opQ31Coeff_def, opQ31Coeff_def, opQ31Coeff_def, ← mul_sub, ← hsu.tsum_sub hsv]
  congr 1; refine tsum_congr fun p ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem opQ32_sub_left {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    opQ32 K M t u Φ - opQ32 K M t v Φ = opQ32 K M t (u - v) Φ := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_sub, coeff_opQ32 hs hK M t u hΦ, coeff_opQ32 hs hK M t v hΦ,
    coeff_opQ32 hs hK M t (u - v) hΦ]
  have hsu := (opQ32Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero u) Φ hΦ).1 n
  have hsv := (opQ32Coeff_l2s_bound hs hK M t (summable_coeff_realHSpaceZero v) Φ hΦ).1 n
  rw [opQ32Coeff_def, opQ32Coeff_def, opQ32Coeff_def, ← mul_sub, ← hsu.tsum_sub hsv]
  congr 1; refine tsum_congr fun p ↦ ?_
  simp only [RealHSpaceZero.coeff_sub]
  split_ifs <;> ring

theorem norm_opB2_diag_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opB2 K M t u u - opB2 K M t v v‖ ≤
      constB2 * K ^ (-(1 / 8 : ℝ)) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [opB2_diag_sub hs hK]
  have h1 := norm_opB2_le hs hK M t (u - v) u
  have h2 := norm_opB2_le hs hK M t v (u - v)
  calc ‖opB2 K M t (u - v) u + opB2 K M t v (u - v)‖
      ≤ ‖opB2 K M t (u - v) u‖ + ‖opB2 K M t v (u - v)‖ := norm_add_le _ _
    _ ≤ constB2 * K ^ (-(1 / 8 : ℝ)) * ‖u - v‖ * ‖u‖ +
          constB2 * K ^ (-(1 / 8 : ℝ)) * ‖v‖ * ‖u - v‖ := add_le_add h1 h2
    _ = constB2 * K ^ (-(1 / 8 : ℝ)) * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

theorem norm_opB3_diag_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opB3 K M t u u u - opB3 K M t v v v‖ ≤
      constB3 * K ^ (-(1 / 4 : ℝ)) * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  rw [opB3_diag_sub hs hK]
  have h1 := norm_opB3_le hs hK M t (u - v) u u
  have h2 := norm_opB3_le hs hK M t v (u - v) u
  have h3 := norm_opB3_le hs hK M t v v (u - v)
  exact (norm_add3_le _ _ _).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

theorem norm_opN11_diag_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opN11 K M t u u - opN11 K M t v v‖ ≤ constN11 * K * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [opN11_diag_sub hs hK]
  have h1 := norm_opN11_le hs hK M t (u - v) u
  have h2 := norm_opN11_le hs hK M t v (u - v)
  calc ‖opN11 K M t (u - v) u + opN11 K M t v (u - v)‖
      ≤ ‖opN11 K M t (u - v) u‖ + ‖opN11 K M t v (u - v)‖ := norm_add_le _ _
    _ ≤ constN11 * K * ‖u - v‖ * ‖u‖ + constN11 * K * ‖v‖ * ‖u - v‖ := add_le_add h1 h2
    _ = constN11 * K * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

theorem norm_opN21_diag_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opN21 K M t u u u - opN21 K M t v v v‖ ≤
      constN21 * K * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  rw [opN21_diag_sub hs hK]
  have h1 := norm_opN21_le hs hK M t (u - v) u u
  have h2 := norm_opN21_le hs hK M t v (u - v) u
  have h3 := norm_opN21_le hs hK M t v v (u - v)
  exact (norm_add3_le _ _ _).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

theorem norm_opN31_diag_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opN31 K M t u u u u - opN31 K M t v v v v‖ ≤
      constN31 * (‖u‖ ^ 3 + ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2 + ‖v‖ ^ 3) * ‖u - v‖ := by
  rw [opN31_diag_sub hs hK]
  have h1 := norm_opN31_le hs hK M t (u - v) u u u
  have h2 := norm_opN31_le hs hK M t v (u - v) u u
  have h3 := norm_opN31_le hs hK M t v v (u - v) u
  have h4 := norm_opN31_le hs hK M t v v v (u - v)
  exact (norm_add4_le _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring))

theorem norm_opN32_diag_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opN32 K M t u u u u - opN32 K M t v v v v‖ ≤
      constN32 * (‖u‖ ^ 3 + ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2 + ‖v‖ ^ 3) * ‖u - v‖ := by
  rw [opN32_diag_sub hs hK]
  have h1 := norm_opN32_le hs hK M t (u - v) u u u
  have h2 := norm_opN32_le hs hK M t v (u - v) u u
  have h3 := norm_opN32_le hs hK M t v v (u - v) u
  have h4 := norm_opN32_le hs hK M t v v v (u - v)
  exact (norm_add4_le _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring))

theorem norm_opQ2_sub_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    ‖opQ2 K M t Φ₁ - opQ2 K M t Φ₂‖ ≤
      constQ2 * (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm := by
  rw [norm_sub_eq_l2sNorm]
  have heq : (fun n : ℤ ↦ (opQ2 K M t Φ₁).coeff n - (opQ2 K M t Φ₂).coeff n) =
      fun n : ℤ ↦ opQ2Coeff K M t Φ₁ n - opQ2Coeff K M t Φ₂ n := by
    funext n; rw [coeff_opQ2 hs hK M t hΦ₁, coeff_opQ2 hs hK M t hΦ₂]
  rw [heq]
  exact opQ2Coeff_sub_l2s_bound hs K M t Φ₁ Φ₂ hΦ₁ hΦ₂

theorem norm_opQ31_sub_phi_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f : RealHSpaceZero s) {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    ‖opQ31 K M t f Φ₁ - opQ31 K M t f Φ₂‖ ≤
      constQ31 * (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm * ‖f‖ := by
  rw [norm_sub_eq_l2sNorm]
  have heq : (fun n : ℤ ↦ (opQ31 K M t f Φ₁).coeff n - (opQ31 K M t f Φ₂).coeff n) =
      fun n : ℤ ↦ opQ31Coeff K M t f.coeff Φ₁ n - opQ31Coeff K M t f.coeff Φ₂ n := by
    funext n; rw [coeff_opQ31 hs hK M t f hΦ₁, coeff_opQ31 hs hK M t f hΦ₂]
  rw [heq]
  simpa only [l2sNorm_coeff_realHSpaceZero] using
    opQ31Coeff_sub_phi_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f) Φ₁ Φ₂ hΦ₁ hΦ₂

theorem norm_opQ32_sub_phi_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (f : RealHSpaceZero s) {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    ‖opQ32 K M t f Φ₁ - opQ32 K M t f Φ₂‖ ≤
      constQ32 * (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm * ‖f‖ := by
  rw [norm_sub_eq_l2sNorm]
  have heq : (fun n : ℤ ↦ (opQ32 K M t f Φ₁).coeff n - (opQ32 K M t f Φ₂).coeff n) =
      fun n : ℤ ↦ opQ32Coeff K M t f.coeff Φ₁ n - opQ32Coeff K M t f.coeff Φ₂ n := by
    funext n; rw [coeff_opQ32 hs hK M t f hΦ₁, coeff_opQ32 hs hK M t f hΦ₂]
  rw [heq]
  simpa only [l2sNorm_coeff_realHSpaceZero] using
    opQ32Coeff_sub_phi_l2s_bound hs hK M t (summable_coeff_realHSpaceZero f) Φ₁ Φ₂ hΦ₁ hΦ₂

/-- Combined boundary norm bound on a ball $\|u\|_{H^s} \le B$ ($K \ge 1$). -/
theorem norm_nfBoundary_le_of_ball {s K B : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (M : Option ℕ) (t : ℝ) {u : RealHSpaceZero s} (hu : ‖u‖ ≤ B) :
    ‖nfBoundary K M t u‖ ≤
      (constB2 * B ^ 2 + constB3 * B ^ 3) * K ^ (-(1 / 8 : ℝ)) := by
  have hKpos : 0 < K := by linarith
  have hK_pow : K ^ (-(1 / 4 : ℝ)) ≤ K ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have h1 : ‖opB2 K M t u u‖ ≤ constB2 * K ^ (-(1 / 8 : ℝ)) * B ^ 2 := by
    refine (norm_opB2_le hs hKpos M t u u).trans ?_
    have hm : ‖u‖ * ‖u‖ ≤ B ^ 2 := by simpa [sq] using mul_le_mul hu hu (norm_nonneg _) hB
    have hc : 0 ≤ constB2 * K ^ (-(1 / 8 : ℝ)) :=
      mul_nonneg constB2_pos.le (Real.rpow_nonneg hKpos.le _)
    calc constB2 * K ^ (-(1 / 8 : ℝ)) * ‖u‖ * ‖u‖
        = constB2 * K ^ (-(1 / 8 : ℝ)) * (‖u‖ * ‖u‖) := by ring
      _ ≤ constB2 * K ^ (-(1 / 8 : ℝ)) * B ^ 2 := mul_le_mul_of_nonneg_left hm hc
  have h2 : ‖opB3 K M t u u u‖ ≤ constB3 * K ^ (-(1 / 8 : ℝ)) * B ^ 3 := by
    refine (norm_opB3_le hs hKpos M t u u u).trans ?_
    have hm : ‖u‖ * ‖u‖ * ‖u‖ ≤ B ^ 3 := by
      have hsq : ‖u‖ * ‖u‖ ≤ B * B := mul_le_mul hu hu (norm_nonneg _) hB
      calc ‖u‖ * ‖u‖ * ‖u‖ ≤ (B * B) * B := mul_le_mul hsq hu (norm_nonneg _) (mul_nonneg hB hB)
        _ = B ^ 3 := by ring
    have hc : 0 ≤ constB3 * (‖u‖ * ‖u‖ * ‖u‖) :=
      mul_nonneg constB3_pos.le (by positivity)
    calc constB3 * K ^ (-(1 / 4 : ℝ)) * ‖u‖ * ‖u‖ * ‖u‖
        = K ^ (-(1 / 4 : ℝ)) * (constB3 * (‖u‖ * ‖u‖ * ‖u‖)) := by ring
      _ ≤ K ^ (-(1 / 8 : ℝ)) * (constB3 * (‖u‖ * ‖u‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_right hK_pow hc
      _ = constB3 * K ^ (-(1 / 8 : ℝ)) * (‖u‖ * ‖u‖ * ‖u‖) := by ring
      _ ≤ constB3 * K ^ (-(1 / 8 : ℝ)) * B ^ 3 :=
          mul_le_mul_of_nonneg_left hm
            (mul_nonneg constB3_pos.le (Real.rpow_nonneg hKpos.le _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Combined boundary Lipschitz bound on a ball $\|u\|_{H^s}, \|v\|_{H^s} \le B$ ($K \ge 1$). -/
theorem norm_nfBoundary_sub_le_of_ball {s K B : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (M : Option ℕ) (t : ℝ) {u v : RealHSpaceZero s} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖nfBoundary K M t u - nfBoundary K M t v‖ ≤
      (2 * constB2 * B + 3 * constB3 * B ^ 2) * K ^ (-(1 / 8 : ℝ)) * ‖u - v‖ := by
  have hKpos : 0 < K := by linarith
  have hK_pow : K ^ (-(1 / 4 : ℝ)) ≤ K ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hsplit : nfBoundary K M t u - nfBoundary K M t v =
      (opB2 K M t u u - opB2 K M t v v) + (opB3 K M t u u u - opB3 K M t v v v) := by
    dsimp only [nfBoundary]; abel
  rw [hsplit]
  have h1 : ‖opB2 K M t u u - opB2 K M t v v‖ ≤
      2 * constB2 * B * K ^ (-(1 / 8 : ℝ)) * ‖u - v‖ := by
    refine (norm_opB2_diag_sub_le hs hKpos M t u v).trans ?_
    have hsum : ‖u‖ + ‖v‖ ≤ 2 * B := by linarith
    have hc : 0 ≤ constB2 * K ^ (-(1 / 8 : ℝ)) :=
      mul_nonneg constB2_pos.le (Real.rpow_nonneg hKpos.le _)
    calc constB2 * K ^ (-(1 / 8 : ℝ)) * (‖u‖ + ‖v‖) * ‖u - v‖
        ≤ constB2 * K ^ (-(1 / 8 : ℝ)) * (2 * B) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc) (norm_nonneg _)
      _ = 2 * constB2 * B * K ^ (-(1 / 8 : ℝ)) * ‖u - v‖ := by ring
  have h2 : ‖opB3 K M t u u u - opB3 K M t v v v‖ ≤
      3 * constB3 * B ^ 2 * K ^ (-(1 / 8 : ℝ)) * ‖u - v‖ := by
    refine (norm_opB3_diag_sub_le hs hKpos M t u v).trans ?_
    have hsq : ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 ≤ 3 * B ^ 2 := by
      have hu2 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      have hv2 : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      have huv : ‖u‖ * ‖v‖ ≤ B ^ 2 := by simpa [sq] using mul_le_mul hu hv (norm_nonneg _) hB
      linarith
    have hc1 : constB3 * K ^ (-(1 / 4 : ℝ)) * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) ≤
        constB3 * K ^ (-(1 / 8 : ℝ)) * (3 * B ^ 2) := by
      calc constB3 * K ^ (-(1 / 4 : ℝ)) * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2)
          ≤ constB3 * K ^ (-(1 / 8 : ℝ)) * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_pow constB3_pos.le) (by positivity)
        _ ≤ constB3 * K ^ (-(1 / 8 : ℝ)) * (3 * B ^ 2) :=
            mul_le_mul_of_nonneg_left hsq
              (mul_nonneg constB3_pos.le (Real.rpow_nonneg hKpos.le _))
    calc constB3 * K ^ (-(1 / 4 : ℝ)) * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖
        ≤ constB3 * K ^ (-(1 / 8 : ℝ)) * (3 * B ^ 2) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _ = 3 * constB3 * B ^ 2 * K ^ (-(1 / 8 : ℝ)) * ‖u - v‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Combined drift norm bound on a ball $\|u\|_{H^s} \le B$ ($K \ge 1$). -/
theorem norm_nfDrift_le_of_ball {s K B : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (M : Option ℕ) (t : ℝ) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {u : RealHSpaceZero s} (hu : ‖u‖ ≤ B) :
    ‖nfDrift K M t Φ u‖ ≤
      K * (constN11 * B ^ 2 + constN21 * B ^ 3) +
        (constN31 + constN32) * B ^ 4 +
        (constQ2 + (constQ31 + constQ32) * B) * Φ.hilbertSchmidtNorm ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hu2 : ‖u‖ * ‖u‖ ≤ B ^ 2 := by simpa [sq] using mul_le_mul hu hu (norm_nonneg _) hB
  have hu3 : ‖u‖ * ‖u‖ * ‖u‖ ≤ B ^ 3 := by
    calc ‖u‖ * ‖u‖ * ‖u‖ ≤ B ^ 2 * B := mul_le_mul hu2 hu (norm_nonneg _) (sq_nonneg B)
      _ = B ^ 3 := by ring
  have hu4 : ‖u‖ * ‖u‖ * ‖u‖ * ‖u‖ ≤ B ^ 4 := by
    calc ‖u‖ * ‖u‖ * ‖u‖ * ‖u‖ ≤ B ^ 3 * B :=
          mul_le_mul hu3 hu (norm_nonneg _) (pow_nonneg hB 3)
      _ = B ^ 4 := by ring
  have h1 : ‖opN11 K M t u u‖ ≤ K * (constN11 * B ^ 2) := by
    refine (norm_opN11_le hs hK0 M t u u).trans ?_
    calc constN11 * K * ‖u‖ * ‖u‖ = (constN11 * K) * (‖u‖ * ‖u‖) := by ring
      _ ≤ (constN11 * K) * B ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (mul_nonneg constN11_pos.le hK0)
      _ = K * (constN11 * B ^ 2) := by ring
  have h2 : ‖opN21 K M t u u u‖ ≤ K * (constN21 * B ^ 3) := by
    refine (norm_opN21_le hs hK M t u u u).trans ?_
    calc constN21 * K * ‖u‖ * ‖u‖ * ‖u‖ = (constN21 * K) * (‖u‖ * ‖u‖ * ‖u‖) := by ring
      _ ≤ (constN21 * K) * B ^ 3 :=
          mul_le_mul_of_nonneg_left hu3 (mul_nonneg constN21_pos.le hK0)
      _ = K * (constN21 * B ^ 3) := by ring
  have h3 : ‖opN31 K M t u u u u‖ ≤ constN31 * B ^ 4 := by
    refine (norm_opN31_le hs hK0 M t u u u u).trans ?_
    calc constN31 * ‖u‖ * ‖u‖ * ‖u‖ * ‖u‖ = constN31 * (‖u‖ * ‖u‖ * ‖u‖ * ‖u‖) := by ring
      _ ≤ constN31 * B ^ 4 := mul_le_mul_of_nonneg_left hu4 constN31_pos.le
  have h4 : ‖opN32 K M t u u u u‖ ≤ constN32 * B ^ 4 := by
    refine (norm_opN32_le hs hK0 M t u u u u).trans ?_
    calc constN32 * ‖u‖ * ‖u‖ * ‖u‖ * ‖u‖ = constN32 * (‖u‖ * ‖u‖ * ‖u‖ * ‖u‖) := by ring
      _ ≤ constN32 * B ^ 4 := mul_le_mul_of_nonneg_left hu4 constN32_pos.le
  have h5 := norm_opQ2_le hs hK0 M t hΦ
  have h6 : ‖opQ31 K M t u Φ‖ ≤ constQ31 * Φ.hilbertSchmidtNorm ^ 2 * B :=
    (norm_opQ31_le hs hK0 M t u hΦ).trans
      (mul_le_mul_of_nonneg_left hu (mul_nonneg constQ31_pos.le (sq_nonneg _)))
  have h7 : ‖opQ32 K M t u Φ‖ ≤ constQ32 * Φ.hilbertSchmidtNorm ^ 2 * B :=
    (norm_opQ32_le hs hK0 M t u hΦ).trans
      (mul_le_mul_of_nonneg_left hu (mul_nonneg constQ32_pos.le (sq_nonneg _)))
  dsimp only [nfDrift]
  have htri := norm_add7_le (opN11 K M t u u) (opN21 K M t u u u) (opN31 K M t u u u u)
    (opN32 K M t u u u u) (opQ2 K M t Φ) (opQ31 K M t u Φ) (opQ32 K M t u Φ)
  linarith

/-- Combined drift Lipschitz bound in `u` on a ball $\|u\|_{H^s}, \|v\|_{H^s} \le B$ ($K \ge 1$). -/
theorem norm_nfDrift_sub_le_of_ball {s K B : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (M : Option ℕ) (t : ℝ) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {u v : RealHSpaceZero s} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖nfDrift K M t Φ u - nfDrift K M t Φ v‖ ≤
      (K * (2 * constN11 * B + 3 * constN21 * B ^ 2) +
        4 * (constN31 + constN32) * B ^ 3 +
        (constQ31 + constQ32) * Φ.hilbertSchmidtNorm ^ 2) * ‖u - v‖ := by
  have hK0 : 0 ≤ K := by linarith
  have hsum1 : ‖u‖ + ‖v‖ ≤ 2 * B := by linarith
  have hsum2 : ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 ≤ 3 * B ^ 2 := by
    have hu2 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have hv2 : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have huv : ‖u‖ * ‖v‖ ≤ B ^ 2 := by simpa [sq] using mul_le_mul hu hv (norm_nonneg _) hB
    linarith
  have hsum3 : ‖u‖ ^ 3 + ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2 + ‖v‖ ^ 3 ≤ 4 * B ^ 3 := by
    have hu3 : ‖u‖ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hu 3
    have hv3 : ‖v‖ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hv 3
    have hu2v : ‖u‖ ^ 2 * ‖v‖ ≤ B ^ 3 := by
      have hu2 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      calc ‖u‖ ^ 2 * ‖v‖ ≤ B ^ 2 * B := mul_le_mul hu2 hv (norm_nonneg _) (sq_nonneg B)
        _ = B ^ 3 := by ring
    have huv2 : ‖u‖ * ‖v‖ ^ 2 ≤ B ^ 3 := by
      have hv2 : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      calc ‖u‖ * ‖v‖ ^ 2 ≤ B * B ^ 2 := mul_le_mul hu hv2 (sq_nonneg _) hB
        _ = B ^ 3 := by ring
    linarith
  have hsplit : nfDrift K M t Φ u - nfDrift K M t Φ v =
      (opN11 K M t u u - opN11 K M t v v) +
        (opN21 K M t u u u - opN21 K M t v v v) +
        (opN31 K M t u u u u - opN31 K M t v v v v) +
        (opN32 K M t u u u u - opN32 K M t v v v v) +
        opQ31 K M t (u - v) Φ + opQ32 K M t (u - v) Φ := by
    dsimp only [nfDrift]
    rw [← opQ31_sub_left hs hK0 M t u v hΦ, ← opQ32_sub_left hs hK0 M t u v hΦ]
    abel
  rw [hsplit]
  have h1 : ‖opN11 K M t u u - opN11 K M t v v‖ ≤ 2 * constN11 * K * B * ‖u - v‖ := by
    refine (norm_opN11_diag_sub_le hs hK0 M t u v).trans ?_
    calc constN11 * K * (‖u‖ + ‖v‖) * ‖u - v‖
        ≤ constN11 * K * (2 * B) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum1 (mul_nonneg constN11_pos.le hK0)) (norm_nonneg _)
      _ = 2 * constN11 * K * B * ‖u - v‖ := by ring
  have h2 : ‖opN21 K M t u u u - opN21 K M t v v v‖ ≤ 3 * constN21 * K * B ^ 2 * ‖u - v‖ := by
    refine (norm_opN21_diag_sub_le hs hK M t u v).trans ?_
    calc constN21 * K * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖
        ≤ constN21 * K * (3 * B ^ 2) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg constN21_pos.le hK0)) (norm_nonneg _)
      _ = 3 * constN21 * K * B ^ 2 * ‖u - v‖ := by ring
  have h3 : ‖opN31 K M t u u u u - opN31 K M t v v v v‖ ≤ 4 * constN31 * B ^ 3 * ‖u - v‖ := by
    refine (norm_opN31_diag_sub_le hs hK0 M t u v).trans ?_
    calc constN31 * (‖u‖ ^ 3 + ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2 + ‖v‖ ^ 3) * ‖u - v‖
        ≤ constN31 * (4 * B ^ 3) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum3 constN31_pos.le) (norm_nonneg _)
      _ = 4 * constN31 * B ^ 3 * ‖u - v‖ := by ring
  have h4 : ‖opN32 K M t u u u u - opN32 K M t v v v v‖ ≤ 4 * constN32 * B ^ 3 * ‖u - v‖ := by
    refine (norm_opN32_diag_sub_le hs hK0 M t u v).trans ?_
    calc constN32 * (‖u‖ ^ 3 + ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2 + ‖v‖ ^ 3) * ‖u - v‖
        ≤ constN32 * (4 * B ^ 3) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum3 constN32_pos.le) (norm_nonneg _)
      _ = 4 * constN32 * B ^ 3 * ‖u - v‖ := by ring
  have h5 := norm_opQ31_le hs hK0 M t (u - v) hΦ
  have h6 := norm_opQ32_le hs hK0 M t (u - v) hΦ
  exact (norm_add6_le _ _ _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6).trans_eq
      (by ring))

/-- Combined drift perturbation bound in `Φ` at fixed `u`. -/
theorem norm_nfDrift_sub_phi_le {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) (u : RealHSpaceZero s) :
    ‖nfDrift K M t Φ₁ u - nfDrift K M t Φ₂ u‖ ≤
      (constQ2 + (constQ31 + constQ32) * ‖u‖) *
        (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm := by
  have hsplit : nfDrift K M t Φ₁ u - nfDrift K M t Φ₂ u =
      (opQ2 K M t Φ₁ - opQ2 K M t Φ₂) +
        (opQ31 K M t u Φ₁ - opQ31 K M t u Φ₂) +
        (opQ32 K M t u Φ₁ - opQ32 K M t u Φ₂) := by
    dsimp only [nfDrift]; abel
  rw [hsplit]
  have h1 := norm_opQ2_sub_le hs hK M t hΦ₁ hΦ₂
  have h2 := norm_opQ31_sub_phi_le hs hK M t u hΦ₁ hΦ₂
  have h3 := norm_opQ32_sub_phi_le hs hK M t u hΦ₁ hΦ₂
  exact (norm_add3_le _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

end DifferenceEstimates

end Papers.arxiv_2610_29935
