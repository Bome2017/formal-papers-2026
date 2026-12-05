module

public import Papers.arxiv_2605_09916.Observables
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# The Lipschitz Transform, Continuity, and Global Identifiability

For a pseudometric or Polish metric space $X$, this module develops the pushforward Lipschitz
transform on $P(X)$ and $W_p(X)$ (`lipschitzTransform`, `wassersteinLipschitzTransform`), its
$n$-distance and distance transform restrictions (`nDistanceTransform`,
`wassersteinNDistanceTransform`, `distanceTransform`, `gridNDistanceTransform`), its continuity
and compact-domain $1$-Lipschitz property, open-set exhaustion by sublevel sets of
$\Lambda_\infty(X)$, and global identifiability of Borel probability measures from $T_\mu^\infty$.

## Main declarations

- `lipschitzTransform`, `wassersteinLipschitzTransform`, `nDistanceTransform`,
  `wassersteinNDistanceTransform`, `distanceTransform`, `gridNDistanceTransform`:
  pushforward transforms $T_\mu$, $T_\mu^n$, $D_\mu$, and $T_{\mu, A}^n$.
- `toMeasure_lipschitzTransform_distObservable_Iio`,
  `toMeasure_lipschitzTransform_distObservable_Ico`,
  `toMeasure_lipschitzTransform_anchorWedgeObservable_ones_Iio`:
  open-ball and equal-radius ball-union mass recovery.
- `wassersteinEDist_lipschitzTransform_le_eLpNorm`,
  `dist_wassersteinLipschitzTransform_le_integral_rpow`,
  `exists_isCompact_setIntegral_abs_sub_rpow_compl_lt`,
  `continuous_wassersteinLipschitzTransform`,
  `lipschitzWith_wassersteinLipschitzTransform`:
  diagonal coupling bound, off-compact tail control, Polish continuity, and compact
  $1$-Lipschitz bound for $T_\mu$.
- `preimage_min_mul_Iio`, `inf_smul_div_preimage_Iio`,
  `not_exists_open_chain_empty_real`, `exists_monotone_iUnion_eq_of_isOpen_nonempty`,
  `exists_monotone_iUnion_eq_of_isOpen`:
  sublevel-set unions and countable open-set chain representation.
- `eq_of_nDistanceTransform_top_eq`, `nDistanceTransform_top_injective`,
  `lipschitzTransform_eq_iff_nDistanceTransform_top_eq`, `lipschitzTransform_injective`,
  `wassersteinNDistanceTransform_top_injective`, `wassersteinLipschitzTransform_injective`:
  global identifiability of Borel probability measures from $T_\mu^\infty$ and $T_\mu$.

## Source correspondence

- `\label{E:mball}` (`arXiv:2605.09916`, Section 2): `lipschitzTransform`,
  `wassersteinLipschitzTransform`, `toMeasure_lipschitzTransform_distObservable_Iio`,
  `toMeasure_lipschitzTransform_distObservable_Ico`,
  `integral_abs_sub_rpow_lipschitzTransform_le`.
- `\label{P:liptr}`, `\label{L:offk}`, `\label{E:moment}`, `\label{E:coupling}`, `\label{E:offk}`
  (`arXiv:2605.09916`, Section 2.1): `exists_isCompact_setIntegral_dist_rpow_compl_lt`,
  `exists_isCompact_setIntegral_abs_sub_rpow_compl_lt`,
  `wassersteinEDist_lipschitzTransform_le_eLpNorm`,
  `dist_wassersteinLipschitzTransform_le_integral_rpow`,
  `continuous_wassersteinLipschitzTransform`, `lipschitzWith_wassersteinLipschitzTransform`.
- `\label{E:samerad}`, `\label{T:injective}`, `\label{L:union}`, `\label{P:chain}`
  (`arXiv:2605.09916`, Section 2.2):
  `toMeasure_lipschitzTransform_anchorWedgeObservable_ones_Iio`, `nDistanceTransform`,
  `wassersteinNDistanceTransform`, `distanceTransform`, `preimage_min_mul_Iio`,
  `inf_smul_div_preimage_Iio`, `not_exists_open_chain_empty_real`,
  `exists_monotone_iUnion_eq_of_isOpen_nonempty`, `exists_monotone_iUnion_eq_of_isOpen`,
  `eq_of_nDistanceTransform_top_eq`, `nDistanceTransform_top_injective`,
  `lipschitzTransform_eq_iff_nDistanceTransform_top_eq`, `lipschitzTransform_injective`.
- Section 5 (`arXiv:2605.09916`): `gridNDistanceTransform`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09916

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology UniformConvergence Uniformity unitInterval

/-! ### The Lipschitz transform on $P(X)$ and $W_p(X)$ -/

section LipschitzTransform

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **Lipschitz transform** $T_\mu \colon \Lambda(X) \to P(\mathbb{R})$,
$T_\mu(f) = f_\sharp \mu$. -/
noncomputable def lipschitzTransform (μ : ProbabilityMeasure X) (f : MetricObservable X) :
    ProbabilityMeasure ℝ := μ.map f
theorem lipschitzTransform_def (μ : ProbabilityMeasure X) (f : MetricObservable X) :
    lipschitzTransform μ f = μ.map f := rfl
@[simp, grind =] theorem toMeasure_lipschitzTransform (μ : ProbabilityMeasure X)
    (f : MetricObservable X) : (lipschitzTransform μ f : Measure ℝ) = (μ : Measure X).map f := rfl

section OpensMeasurable

variable [OpensMeasurableSpace X]

@[simp] theorem lipschitzTransform_apply (μ : ProbabilityMeasure X) (f : MetricObservable X)
    {s : Set ℝ} (hs : MeasurableSet s) : lipschitzTransform μ f s = μ (f ⁻¹' s) :=
  ProbabilityMeasure.map_apply μ f.measurable.aemeasurable hs

/-- Evaluation of the underlying measure of `lipschitzTransform` on a measurable set. -/
theorem toMeasure_lipschitzTransform_apply (μ : ProbabilityMeasure X)
    (f : MetricObservable X) {s : Set ℝ} (hs : MeasurableSet s) :
    (lipschitzTransform μ f : Measure ℝ) s = (μ : Measure X) (f ⁻¹' s) :=
  ProbabilityMeasure.map_apply' μ f.measurable.aemeasurable hs

/-- **Open-ball mass recovery** on $(-\infty, r)$:
$(f_a)_\sharp \mu((-\infty, r)) = \mu(B(a, r))$. -/
theorem toMeasure_lipschitzTransform_distObservable_Iio (μ : ProbabilityMeasure X) (a : X)
    (r : ℝ) : (lipschitzTransform μ (distObservable a) : Measure ℝ) (Iio r) =
      (μ : Measure X) (Metric.ball a r) := by
  rw [toMeasure_lipschitzTransform_apply μ (distObservable a) measurableSet_Iio,
    distObservable_preimage_Iio]

/-- **Open-ball mass recovery** on $[0, r)$: $(f_a)_\sharp \mu([0, r)) = \mu(B(a, r))$. -/
theorem toMeasure_lipschitzTransform_distObservable_Ico (μ : ProbabilityMeasure X) (a : X)
    (r : ℝ) : (lipschitzTransform μ (distObservable a) : Measure ℝ) (Ico 0 r) =
      (μ : Measure X) (Metric.ball a r) := by
  rw [toMeasure_lipschitzTransform_apply μ (distObservable a) measurableSet_Ico,
    distObservable_preimage_Ico_zero]

/-- Pushforward measure identity for equal-radius open-ball unions:
$(f_a^{(1, \ldots, 1)})_\sharp \mu((-\infty, r)) = \mu(\bigcup_{i=0}^n B(a_i, r))$. -/
theorem toMeasure_lipschitzTransform_anchorWedgeObservable_ones_Iio (μ : ProbabilityMeasure X)
    {n : ℕ} (a : Fin (n + 1) → X) (r : ℝ) :
    (lipschitzTransform μ (anchorWedgeObservable (fun _ ↦ 1) a) : Measure ℝ) (Iio r) =
      (μ : Measure X) (⋃ i : Fin (n + 1), Metric.ball (a i) r) := by
  rw [toMeasure_lipschitzTransform_apply _ _ measurableSet_Iio,
    anchorWedgeObservable_ones_preimage_Iio]

variable {p : ℝ≥0∞}

/-- The **Wasserstein Lipschitz transform** $T_\mu \colon \Lambda(X) \to W_p(\mathbb{R})$. -/
noncomputable def wassersteinLipschitzTransform (μ : TauCeti.WassersteinSpace p X)
    (f : MetricObservable X) : TauCeti.WassersteinSpace p ℝ :=
  TauCeti.WassersteinSpace.map f (fun _ ↦ measurable_edist_right) f.measurable f.lipschitz μ
theorem wassersteinLipschitzTransform_def (μ : TauCeti.WassersteinSpace p X)
    (f : MetricObservable X) : wassersteinLipschitzTransform μ f =
      TauCeti.WassersteinSpace.map f (fun _ ↦ measurable_edist_right) f.measurable f.lipschitz μ :=
  rfl
@[simp, grind =] theorem coe_wassersteinLipschitzTransform (μ : TauCeti.WassersteinSpace p X)
    (f : MetricObservable X) : (wassersteinLipschitzTransform μ f : ProbabilityMeasure ℝ) =
      lipschitzTransform (μ : ProbabilityMeasure X) f := TauCeti.WassersteinSpace.coe_map ..

/-- Change-of-variables identity for centered $q$-moments ($q \ge 0$) of $T_\mu(f)$. -/
theorem integral_abs_sub_rpow_lipschitzTransform_eq (μ : ProbabilityMeasure X)
    (f : MetricObservable X) (x₀ : X) {q : ℝ} (hq : 0 ≤ q) :
    ∫ t, |t - f x₀| ^ q ∂(lipschitzTransform μ f : Measure ℝ) =
      ∫ x, |f x - f x₀| ^ q ∂(μ : Measure X) := by
  rw [toMeasure_lipschitzTransform]
  exact integral_map f.measurable.aemeasurable
    ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hq).aestronglyMeasurable

/-- For $\mu \in W_p(X)$, $f \in \Lambda(X)$, and $x_0 \in X$, $|f(x) - f(x_0)|^p$ is integrable. -/
theorem integrable_abs_sub_rpow_of_wassersteinSpace [BorelSpace X]
    (μ : TauCeti.WassersteinSpace p X) (f : MetricObservable X) (x₀ : X) :
    Integrable (fun x ↦ |f x - f x₀| ^ p.toReal) ((μ : ProbabilityMeasure X) : Measure X) := by
  refine (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀).mono'
    ((continuous_abs.comp (f.continuous.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr ENNReal.toReal_nonneg).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (f.abs_sub_le_dist x x₀) ENNReal.toReal_nonneg

/-- **Moment bound**: $\int_{\mathbb{R}} |t - f(x_0)|^p\,df_\sharp\mu(t) \le
\int_X d(x, x_0)^p\,d\mu(x)$. -/
theorem integral_abs_sub_rpow_lipschitzTransform_le [BorelSpace X]
    (μ : TauCeti.WassersteinSpace p X) (f : MetricObservable X) (x₀ : X) :
    ∫ t, |t - f x₀| ^ p.toReal ∂(lipschitzTransform (μ : ProbabilityMeasure X) f : Measure ℝ) ≤
      ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) := by
  rw [integral_abs_sub_rpow_lipschitzTransform_eq (μ : ProbabilityMeasure X) f x₀
    ENNReal.toReal_nonneg]
  exact integral_mono (integrable_abs_sub_rpow_of_wassersteinSpace μ f x₀)
    (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀) fun x ↦
      Real.rpow_le_rpow (abs_nonneg _) (f.abs_sub_le_dist x x₀) ENNReal.toReal_nonneg

/-- **Diagonal coupling bound** (`eLpNorm` form):
$W_p(f_\sharp \mu, g_\sharp \mu) \le \|f - g\|_{L^p(\mu)}$. -/
theorem wassersteinEDist_lipschitzTransform_le_eLpNorm (p : ℝ≥0∞) (μ : ProbabilityMeasure X)
    (f g : MetricObservable X) :
    TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
        (lipschitzTransform μ g : Measure ℝ) ≤
      eLpNorm (fun x ↦ f x - g x) p (μ : Measure X) := by
  let m : Measure X := (μ : Measure X)
  have hdiag_meas : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hπ : TauCeti.IsCoupling (m.map fun x ↦ (x, x)) m m :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id',
      by rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id'⟩
  have hpair_meas : Measurable (fun q : X × X ↦ edist (f q.1) (g q.2)) :=
    measurable_edist.comp ((f.measurable.comp measurable_fst).prodMk
      (g.measurable.comp measurable_snd))
  calc
    TauCeti.wassersteinEDist p (lipschitzTransform μ f : Measure ℝ)
        (lipschitzTransform μ g : Measure ℝ)
      ≤ eLpNorm (fun q : X × X ↦ edist (f q.1) (g q.2)) p (m.map fun x ↦ (x, x)) :=
        TauCeti.wassersteinEDist_map_le_eLpNorm hπ (f.aestronglyMeasurable m)
          (g.aestronglyMeasurable m)
    _ = eLpNorm (fun x : X ↦ edist (f x) (g x)) p m :=
        eLpNorm_map_measure hpair_meas.aestronglyMeasurable hdiag_meas.aemeasurable
    _ = eLpNorm (fun x ↦ f x - g x) p m :=
        eLpNorm_congr_eNorm_ae
          (measurable_edist.comp (f.measurable.prodMk g.measurable)).aestronglyMeasurable
          (f.continuous.sub g.continuous).aestronglyMeasurable
          (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])

/-- The difference $f - g$ belongs to $L^p(\mu)$ for every $\mu \in W_p(X)$. -/
theorem memLp_sub_of_wassersteinSpace (μ : TauCeti.WassersteinSpace p X)
    (f g : MetricObservable X) :
    MemLp (fun x ↦ f x - g x) p ((μ : ProbabilityMeasure X) : Measure X) := by
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure m
  have hdist : MemLp (fun x ↦ dist x x₀) p m :=
    memLp_dist_iff_memLp_edist.mpr (μ.hasFiniteMoment.memLp
      measurable_edist_right.aestronglyMeasurable)
  refine ((hdist.const_mul 2).add (memLp_const |f x₀ - g x₀|)).mono'
    (f.continuous.sub g.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have htri : |f x - g x| ≤ |f x - f x₀| + |f x₀ - g x₀| + |g x₀ - g x| :=
    (by ring_nf : |f x - g x| = |(f x - f x₀) + (f x₀ - g x₀) + (g x₀ - g x)|).trans_le
      (abs_add_three _ _ _)
  rw [abs_sub_comm (g x₀) (g x)] at htri
  linarith [f.abs_sub_le_dist x x₀, g.abs_sub_le_dist x x₀]

private lemma integrable_abs_sub_rpow_pair [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) (f g : MetricObservable X) :
    Integrable (fun x ↦ |f x - g x| ^ p.toReal) ((μ : ProbabilityMeasure X) : Measure X) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  simpa only [Real.norm_eq_abs] using
    (memLp_sub_of_wassersteinSpace μ f g).integrable_norm_rpow hp0 hp

/-- **Diagonal coupling bound** (real integral form): for $1 \le p < \infty$,
$w_p(T_\mu(f), T_\mu(g)) \le \left(\int_X |f(x) - g(x)|^p\,d\mu(x)\right)^{1/p}$. -/
theorem dist_wassersteinLipschitzTransform_le_integral_rpow [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) (f g : MetricObservable X) :
    dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform μ g) ≤
      (∫ x, |f x - g x| ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X)) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hed : edist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform μ g) ≤
      eLpNorm (fun x ↦ f x - g x) p ((μ : ProbabilityMeasure X) : Measure X) := by
    simpa only [TauCeti.WassersteinSpace.edist_def, coe_wassersteinLipschitzTransform] using
      wassersteinEDist_lipschitzTransform_le_eLpNorm p (μ : ProbabilityMeasure X) f g
  rw [(memLp_sub_of_wassersteinSpace μ f g).eLpNorm_eq_integral_rpow_norm hp0 hp] at hed
  rw [dist_edist]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _), one_div]
  simp only [Real.norm_eq_abs]; exact le_rfl

/-- **Lipschitz property of $T_\mu$ on compact ground spaces**: on compact $X$ with $1 \le p$,
$T_\mu \colon (\Lambda(X), \|\cdot\|_\infty) \to (W_p(\mathbb{R}), w_p)$ is $1$-Lipschitz. -/
theorem lipschitzWith_wassersteinLipschitzTransform [CompactSpace X] [Fact (1 ≤ p)]
    (μ : TauCeti.WassersteinSpace p X) :
    LipschitzWith 1
      (wassersteinLipschitzTransform μ : MetricObservable X → TauCeti.WassersteinSpace p ℝ) := by
  intro f g
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  rw [ENNReal.coe_one, one_mul, TauCeti.WassersteinSpace.edist_def,
    coe_wassersteinLipschitzTransform, coe_wassersteinLipschitzTransform]
  refine (wassersteinEDist_lipschitzTransform_le_eLpNorm p (μ : ProbabilityMeasure X) f g).trans ?_
  have hle : eLpNorm (fun x ↦ f x - g x) p m ≤ eLpNorm (fun _ : X ↦ edist f g) p m :=
    eLpNorm_mono_eNorm (f.continuous.sub g.continuous).aestronglyMeasurable fun x ↦ by
      simpa [eDist_eq_eNorm_sub] using MetricObservable.edist_apply_le_edist_of_compact f g x
  exact hle.trans_eq (by rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero m)]; simp)

/-- On compact $X$ with $1 \le p$, $w_p(T_\mu(f), T_\mu(g)) \le \|f - g\|_\infty$. -/
theorem dist_wassersteinLipschitzTransform_le_dist [CompactSpace X] [Fact (1 ≤ p)]
    (μ : TauCeti.WassersteinSpace p X) (f g : MetricObservable X) :
    dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform μ g) ≤ dist f g := by
  simpa using (lipschitzWith_wassersteinLipschitzTransform μ).dist_le_mul f g

end OpensMeasurable
end LipschitzTransform

/-! ### Continuity of $T_\mu$ on Polish spaces -/

section PolishContinuity

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Tightness of $p$-moment tails**: on a Polish metric space $X$ with $1 \le p < \infty$, for
$\mu \in W_p(X)$, $x_0 \in X$, and $\eta > 0$, there exists a compact $K \subseteq X$ with
$\int_{K^c} d(x, x_0)^p\,d\mu(x) < \eta$. -/
theorem exists_isCompact_setIntegral_dist_rpow_compl_lt (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) (x₀ : X) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set X, IsCompact K ∧
      ∫ x in Kᶜ, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) < η := by
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  let g : X → ℝ≥0∞ := fun x ↦ edist x x₀ ^ p.toReal
  have hg_fin : ∫⁻ x, g x ∂m ≠ ∞ := by
    simpa only [g, edist_comm x₀] using
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ m).mp μ.hasFiniteMoment
  let ν : Measure X := m.withDensity g
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity hg_fin
  obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν)) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine ⟨K, hK, ?_⟩
  have hint_eq : ∫ x in Kᶜ, dist x x₀ ^ p.toReal ∂m = (ν Kᶜ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀).integrableOn.aestronglyMeasurable,
      withDensity_apply g hK.isClosed.measurableSet.compl]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg, ← edist_dist]
  rw [hint_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKν ν (mem_singleton ν))).trans_lt
    ((ENNReal.toReal_ofReal (half_pos hη).le).trans_lt (half_lt_self hη))

omit [CompleteSpace X] [SecondCountableTopology X] in
private lemma setIntegral_abs_sub_rpow_compl_lt_of_dist_tail (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) {K : Set X} (_hK : IsCompact K) (x₀ : X)
    {f₁ f₂ : MetricObservable X} {δ : ℝ} (_hδ : 0 < δ)
    (htail : ∫ x in Kᶜ, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) <
      (δ / 3) ^ p.toReal) (hpt : |f₁ x₀ - f₂ x₀| < δ / 3) :
    ∫ x in Kᶜ, |f₁ x - f₂ x| ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) <
      δ ^ p.toReal := by
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X).restrict Kᶜ
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmem_sub : MemLp (fun x ↦ f₁ x - f₂ x) p m :=
    (memLp_sub_of_wassersteinSpace μ f₁ f₂).restrict Kᶜ
  have hmem_dist : MemLp (fun x ↦ dist x x₀) p m :=
    (memLp_dist_iff_memLp_edist.mpr (μ.hasFiniteMoment.memLp
      measurable_edist_right.aestronglyMeasurable)).restrict Kᶜ
  let c : ℝ := |f₁ x₀ - f₂ x₀|
  have hpw : ∀ x : X, ‖f₁ x - f₂ x‖ ≤ (2 : ℝ) * dist x x₀ + c := fun x ↦ by
    rw [Real.norm_eq_abs]
    have htri : |f₁ x - f₂ x| ≤ |f₁ x - f₁ x₀| + |f₁ x₀ - f₂ x₀| + |f₂ x₀ - f₂ x| :=
      (by ring_nf : |f₁ x - f₂ x| = |(f₁ x - f₁ x₀) + (f₁ x₀ - f₂ x₀) + (f₂ x₀ - f₂ x)|).trans_le
        (abs_add_three _ _ _)
    rw [abs_sub_comm (f₂ x₀) (f₂ x)] at htri
    linarith [f₁.abs_sub_le_dist x x₀, f₂.abs_sub_le_dist x x₀]
  have heLp : eLpNorm (fun x ↦ f₁ x - f₂ x) p m ≤
      2 * eLpNorm (fun x ↦ dist x x₀) p m + ENNReal.ofReal c := by
    have h1 : eLpNorm (fun x ↦ f₁ x - f₂ x) p m ≤
        eLpNorm (((2 : ℝ) • fun x ↦ dist x x₀) + fun _ ↦ c) p m :=
      eLpNorm_mono_eNorm (f₁.continuous.sub f₂.continuous).aestronglyMeasurable fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hpw x).trans (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          exact le_abs_self _))
    refine h1.trans ((eLpNorm_add_le hp1).trans ?_)
    gcongr
    · rw [eLpNorm_const_smul (2 : ℝ) (fun x ↦ dist x x₀), Real.eNorm_eq_ofReal zero_le_two,
        ENNReal.ofReal_ofNat]
    · by_cases hm0 : m = 0
      · simp [hm0]
      · rw [eLpNorm_const c hp0 hm0]
        have hmu_le : m univ ≤ 1 := by
          simpa [m] using (measure_mono (subset_univ Kᶜ)).trans_eq measure_univ
        have hrpow_le : m univ ^ (1 / p.toReal) ≤ 1 :=
          (ENNReal.rpow_le_rpow hmu_le (by positivity)).trans_eq (ENNReal.one_rpow _)
        exact (mul_le_mul_right hrpow_le ‖c‖ₑ).trans_eq
          (by rw [mul_one, Real.eNorm_eq_ofReal (abs_nonneg _)])
  let A : ℝ := (∫ x in Kᶜ, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X)) ^
    p.toReal⁻¹
  have hdist_norm : eLpNorm (fun x ↦ dist x x₀) p m = ENNReal.ofReal A := by
    rw [hmem_dist.eLpNorm_eq_integral_rpow_norm hp0 hp]; congr 2
    exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hA_lt : A < δ / 3 := by
    have hδ3 : 0 < δ / 3 := (abs_nonneg _).trans_lt hpt
    exact (Real.rpow_lt_rpow (integral_nonneg fun _ ↦ by positivity) htail
      (inv_pos.mpr hq)).trans_eq (by rw [← Real.rpow_mul hδ3.le, mul_inv_cancel₀ hq.ne',
        Real.rpow_one])
  have heLp' : eLpNorm (fun x ↦ f₁ x - f₂ x) p m ≤ ENNReal.ofReal (2 * A + c) := by
    rw [hdist_norm] at heLp
    refine heLp.trans_eq ?_
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  rw [hmem_sub.eLpNorm_eq_integral_rpow_norm hp0 hp] at heLp'
  have hint_nonneg : 0 ≤ ∫ x, ‖f₁ x - f₂ x‖ ^ p.toReal ∂m :=
    integral_nonneg fun _ ↦ by positivity
  have hroot_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp heLp'
  have hrpow_lt : ((∫ x, ‖f₁ x - f₂ x‖ ^ p.toReal ∂m) ^ p.toReal⁻¹) ^ p.toReal < δ ^ p.toReal :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hint_nonneg _) (hroot_le.trans_lt (by linarith)) hq
  rw [← Real.rpow_mul hint_nonneg, inv_mul_cancel₀ hq.ne', Real.rpow_one] at hrpow_lt
  simpa only [m, Real.norm_eq_abs] using hrpow_lt

/-- **Uniform off-compact $L^p$ tail bound**: on Polish $X$ with $1 \le p < \infty$, if
$f_n(x_0) \to f_0(x_0)$ for some $x_0 \in X$, then $\int_{K^c} |f_n - f_0|^p\,d\mu < \varepsilon^p$
for some compact $K \subseteq X$ and all $n \ge n_0$. -/
theorem exists_isCompact_setIntegral_abs_sub_rpow_compl_lt (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) (f : ℕ → MetricObservable X) (f₀ : MetricObservable X)
    {ε : ℝ} (hε : 0 < ε) (hx₀ : ∃ x₀ : X, Tendsto (fun n ↦ f n x₀) atTop (𝓝 (f₀ x₀))) :
    ∃ (K : Set X) (n₀ : ℕ), IsCompact K ∧ ∀ n ≥ n₀,
      ∫ x in Kᶜ, |f n x - f₀ x| ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) <
        ε ^ p.toReal := by
  obtain ⟨x₀, hconv⟩ := hx₀
  obtain ⟨K, hK, htail⟩ := exists_isCompact_setIntegral_dist_rpow_compl_lt hp μ x₀
    (Real.rpow_pos_of_pos (by linarith : 0 < ε / 3) p.toReal)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hconv (ε / 3) (by linarith)
  exact ⟨K, n₀, hK, fun n hn ↦ setIntegral_abs_sub_rpow_compl_lt_of_dist_tail hp μ hK x₀ hε
    htail (by simpa [Real.dist_eq] using hn₀ n hn)⟩

/-- **Continuity of the Lipschitz transform**: on a Polish metric space $X$ with
$1 \le p < \infty$, $T_\mu \colon \Lambda(X) \to W_p(\mathbb{R})$ is continuous. -/
theorem continuous_wassersteinLipschitzTransform (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) :
    Continuous
      (wassersteinLipschitzTransform μ : MetricObservable X → TauCeti.WassersteinSpace p ℝ) := by
  refine continuous_iff_continuousAt.mpr fun f₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq1 : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp hp1
  have hq : 0 < p.toReal := zero_lt_one.trans_le hq1
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure m
  obtain ⟨K₀, hK₀, htail₀⟩ := exists_isCompact_setIntegral_dist_rpow_compl_lt hp μ x₀
    (Real.rpow_pos_of_pos (by linarith : 0 < ε / 6) p.toReal)
  let K : Set X := K₀ ∪ {x₀}
  have hK : IsCompact K := hK₀.union isCompact_singleton
  have htail : ∫ x in Kᶜ, dist x x₀ ^ p.toReal ∂m < ((ε / 2) / 3) ^ p.toReal := by
    have hsub : Kᶜ ⊆ K₀ᶜ := compl_subset_compl.mpr subset_union_left
    have hle : ∫ x in Kᶜ, dist x x₀ ^ p.toReal ∂m ≤ ∫ x in K₀ᶜ, dist x x₀ ^ p.toReal ∂m :=
      setIntegral_mono_set (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀).integrableOn
        (.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub)
    exact (by ring : (ε / 2) / 3 = ε / 6) ▸ hle.trans_lt htail₀
  let E : Set (C(X, ℝ) × C(X, ℝ)) := {fg | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < ε / 6}
  have hE : E ∈ 𝓤 C(X, ℝ) := (ContinuousMap.mem_compactConvergence_entourage_iff E).mpr
    ⟨K, {ab : ℝ × ℝ | dist ab.1 ab.2 < ε / 6}, hK, Metric.dist_mem_uniformity (by linarith),
      Subset.rfl⟩
  have hpre := (MetricObservable.continuous_toContinuousMap (X := X)).continuousAt.preimage_mem_nhds
    (SetRel.ball_mem_nhds (f₀ : C(X, ℝ)) hE)
  have hnhds : {f : MetricObservable X | ∀ x ∈ K, |f x - f₀ x| < ε / 6} ∈ 𝓝 f₀ :=
    Filter.mem_of_superset hpre fun f hf x hxK ↦ by
      have hfx : ((f : C(X, ℝ)), (f₀ : C(X, ℝ))) ∈ E := SetRel.mem_ball.mp hf
      simpa [Real.dist_eq] using hfx x hxK
  filter_upwards [hnhds] with f hf
  have hpt : |f x₀ - f₀ x₀| < (ε / 2) / 3 :=
    (by ring : (ε / 2) / 3 = ε / 6) ▸ hf x₀ (mem_union_right K₀ (mem_singleton x₀))
  have hoffK := setIntegral_abs_sub_rpow_compl_lt_of_dist_tail hp μ hK x₀ (half_pos hε) htail hpt
  have honK : ∫ x in K, |f x - f₀ x| ^ p.toReal ∂m ≤ (ε / 2) ^ p.toReal := by
    have hstep1 : ∫ x in K, |f x - f₀ x| ^ p.toReal ∂m ≤ ∫ _ in K, (ε / 2) ^ p.toReal ∂m :=
      setIntegral_mono_on (integrable_abs_sub_rpow_pair hp μ f f₀).integrableOn
        (integrableOn_const (hs := measure_ne_top m K)) hK.isClosed.measurableSet
        fun x hxK ↦ Real.rpow_le_rpow (abs_nonneg _) ((hf x hxK).le.trans (by linarith)) hq.le
    refine hstep1.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    refine mul_le_of_le_one_left (Real.rpow_nonneg (half_pos hε).le p.toReal) ?_
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (subset_univ K)).trans_eq measure_univ)
  have hhalf_pow : 2 * (ε / 2) ^ p.toReal ≤ ε ^ p.toReal := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ p.toReal := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq1
    rw [Real.div_rpow hε.le zero_le_two, mul_div_assoc',
      div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two p.toReal)]
    nlinarith [Real.rpow_nonneg hε.le p.toReal]
  have htot_lt : ∫ x, |f x - f₀ x| ^ p.toReal ∂m < ε ^ p.toReal := by
    rw [← integral_add_compl hK.isClosed.measurableSet (integrable_abs_sub_rpow_pair hp μ f f₀)]
    linarith
  refine (dist_wassersteinLipschitzTransform_le_integral_rpow hp μ f f₀).trans_lt ?_
  exact (Real.rpow_lt_rpow (integral_nonneg fun _ ↦ by positivity) htot_lt
    (one_div_pos.mpr hq)).trans_eq
      (by rw [one_div, ← Real.rpow_mul hε.le, mul_inv_cancel₀ hq.ne', Real.rpow_one])

end PolishContinuity

/-! ### Restricted transforms $T_\mu^n$, $D_\mu$, $T_{\mu, A}^n$ and global injectivity -/

section Transforms

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **$n$-distance transform** $T_\mu^n \colon \Lambda_n(X) \to P(\mathbb{R})$
($0 \le n \le \infty$), restricting `lipschitzTransform μ` to `observableSubspaceENat n`. -/
noncomputable def nDistanceTransform (n : ℕ∞) (μ : ProbabilityMeasure X)
    (f : observableSubspaceENat (X := X) n) : ProbabilityMeasure ℝ := lipschitzTransform μ f.1
theorem nDistanceTransform_def (n : ℕ∞) (μ : ProbabilityMeasure X)
    (f : observableSubspaceENat (X := X) n) :
    nDistanceTransform n μ f = lipschitzTransform μ f.1 := rfl
@[simp, grind =] theorem nDistanceTransform_apply (n : ℕ∞) (μ : ProbabilityMeasure X)
    (f : observableSubspaceENat (X := X) n) :
    nDistanceTransform n μ f = lipschitzTransform μ f.1 := rfl

/-- The **Wasserstein $n$-distance transform** $T_\mu^n \colon \Lambda_n(X) \to W_p(\mathbb{R})$
($0 \le n \le \infty$) for $\mu \in W_p(X)$. -/
noncomputable def wassersteinNDistanceTransform [OpensMeasurableSpace X] {p : ℝ≥0∞} (n : ℕ∞)
    (μ : TauCeti.WassersteinSpace p X) (f : observableSubspaceENat (X := X) n) :
    TauCeti.WassersteinSpace p ℝ := wassersteinLipschitzTransform μ f.1
theorem wassersteinNDistanceTransform_def [OpensMeasurableSpace X] {p : ℝ≥0∞} (n : ℕ∞)
    (μ : TauCeti.WassersteinSpace p X) (f : observableSubspaceENat (X := X) n) :
    wassersteinNDistanceTransform n μ f = wassersteinLipschitzTransform μ f.1 := rfl
@[simp, grind =] theorem wassersteinNDistanceTransform_apply [OpensMeasurableSpace X] {p : ℝ≥0∞}
    (n : ℕ∞) (μ : TauCeti.WassersteinSpace p X) (f : observableSubspaceENat (X := X) n) :
    wassersteinNDistanceTransform n μ f = wassersteinLipschitzTransform μ f.1 := rfl

/-- Coercion of `wassersteinNDistanceTransform` to `ProbabilityMeasure ℝ`. -/
theorem coe_wassersteinNDistanceTransform [OpensMeasurableSpace X] {p : ℝ≥0∞} (n : ℕ∞)
    (μ : TauCeti.WassersteinSpace p X) (f : observableSubspaceENat (X := X) n) :
    (wassersteinNDistanceTransform n μ f : ProbabilityMeasure ℝ) =
      nDistanceTransform n (μ : ProbabilityMeasure X) f :=
  coe_wassersteinLipschitzTransform μ f.1

/-- The **distance transform** $D_\mu \colon X \to P(\mathbb{R})$ sending $a \in X$ to
$(f_a)_\sharp \mu$. -/
noncomputable def distanceTransform (μ : ProbabilityMeasure X) (a : X) : ProbabilityMeasure ℝ :=
  lipschitzTransform μ (distObservable a)
theorem distanceTransform_def (μ : ProbabilityMeasure X) (a : X) :
    distanceTransform μ a = lipschitzTransform μ (distObservable a) := rfl
@[simp, grind =] theorem distanceTransform_apply (μ : ProbabilityMeasure X) (a : X) :
    distanceTransform μ a = lipschitzTransform μ (distObservable a) := rfl

/-- The **grid $n$-distance transform** $T_{\mu, A}^n \colon \Lambda_n(X, A) \to P(\mathbb{R})$
restricting `lipschitzTransform μ` to observables anchored on $A \subseteq X$. -/
noncomputable def gridNDistanceTransform (A : Set X) (n : ℕ) (μ : ProbabilityMeasure X)
    (f : gridObservableSubspace A n) : ProbabilityMeasure ℝ := lipschitzTransform μ f.1
theorem gridNDistanceTransform_def (A : Set X) (n : ℕ) (μ : ProbabilityMeasure X)
    (f : gridObservableSubspace A n) :
    gridNDistanceTransform A n μ f = lipschitzTransform μ f.1 := rfl
@[simp, grind =] theorem gridNDistanceTransform_apply (A : Set X) (n : ℕ) (μ : ProbabilityMeasure X)
    (f : gridObservableSubspace A n) :
    gridNDistanceTransform A n μ f = lipschitzTransform μ f.1 := rfl

end Transforms

section SublevelUnion

/-- **Sublevel-set union via weighted minimum** (raw function form): for any maps
$f, g \colon X \to \mathbb{R}$ and $0 < r \le r'$, $h(x) = \min(f(x), (r / r') g(x))$ satisfies
$h^{-1}((-\infty, r)) = f^{-1}((-\infty, r)) \cup g^{-1}((-\infty, r'))$. -/
theorem preimage_min_mul_Iio {X : Type*} {f g : X → ℝ} {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r') :
    (fun x ↦ min (f x) ((r / r') * g x)) ⁻¹' Iio r = (f ⁻¹' Iio r) ∪ (g ⁻¹' Iio r') := by
  have hr' : 0 < r' := hr.trans_le hrr'
  ext x; simp only [mem_preimage, mem_Iio, mem_union, min_lt_iff]
  exact or_congr Iff.rfl (by rw [div_mul_eq_mul_div, div_lt_iff₀ hr', mul_lt_mul_iff_right₀ hr])

/-- **Sublevel-set union via weighted wedge** (`MetricObservable` form): for $0 < r \le r'$ and
$\alpha = r / r'$, $(f \wedge \alpha g)^{-1}((-\infty, r)) = f^{-1}((-\infty, r)) \cup
g^{-1}((-\infty, r'))$. -/
theorem inf_smul_div_preimage_Iio {X : Type*} [PseudoMetricSpace X] (f g : MetricObservable X)
    {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r') :
    ((f ⊓ (⟨r / r', div_nonneg hr.le (hr.trans_le hrr').le,
      div_le_one_of_le₀ hrr' (hr.trans_le hrr').le⟩ : unitInterval) • g : MetricObservable X) :
        X → ℝ) ⁻¹' Iio r = (f ⁻¹' Iio r) ∪ (g ⁻¹' Iio r') := preimage_min_mul_Iio hr hrr'

private lemma inf_smul_min_div_preimage_Iio {X : Type*} [PseudoMetricSpace X]
    (f₁ f₂ : MetricObservable X) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (α₁ α₂ : unitInterval) (hα₁ : (α₁ : ℝ) = min r₁ r₂ / r₁)
    (hα₂ : (α₂ : ℝ) = min r₁ r₂ / r₂) :
    (((α₁ • f₁) ⊓ (α₂ • f₂) : MetricObservable X) : X → ℝ) ⁻¹' Iio (min r₁ r₂) =
      (f₁ ⁻¹' Iio r₁) ∪ (f₂ ⁻¹' Iio r₂) := by
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  ext x
  change min ((α₁ : ℝ) * f₁ x) ((α₂ : ℝ) * f₂ x) < min r₁ r₂ ↔ f₁ x < r₁ ∨ f₂ x < r₂
  rw [min_lt_iff, hα₁, hα₂]
  exact or_congr (by rw [div_mul_eq_mul_div, div_lt_iff₀ hr₁, mul_lt_mul_iff_right₀ hr])
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ hr₂, mul_lt_mul_iff_right₀ hr])

end SublevelUnion

section OpenChainAndInjectivity

/-- **Counterexample for $U = \emptyset$ with strictly positive thresholds**: on $\mathbb{R}$,
there is no sequence $U_j = f_j^{-1}((-\infty, r_j))$ with $f_j \in \Lambda_\infty(\mathbb{R})$
and $r_j > 0$ whose union is empty. -/
theorem not_exists_open_chain_empty_real :
    ¬ ∃ (U_seq : ℕ → Set ℝ) (f : ℕ → MetricObservable ℝ) (r : ℕ → ℝ),
      (⋃ j, U_seq j) = ∅ ∧ (∀ j, f j ∈ observableSubspaceTop) ∧ (∀ j, 0 < r j) ∧
      (∀ j, U_seq j = f j ⁻¹' Iio (r j)) := by
  rintro ⟨U_seq, f, r, hU, hf, hr, hUf⟩
  obtain ⟨x, hx⟩ := exists_apply_eq_zero_of_mem_observableSubspaceTop (hf 0)
  have hx0 : x ∈ U_seq 0 := by rw [hUf 0, mem_preimage, mem_Iio, hx]; exact hr 0
  have hxU : x ∈ ⋃ j, U_seq j := mem_iUnion.mpr ⟨0, hx0⟩
  rw [hU] at hxU
  exact notMem_empty x hxU

section SeparableOpenChain

variable {X : Type*} [MetricSpace X] [SeparableSpace X]

private noncomputable def openChainStep (a : ℕ → X) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ℕ → {f : MetricObservable X // f ∈ observableSubspaceTop} × {r : ℝ // 0 < r}
  | 0 => ⟨⟨distObservable (a 0), distObservable_mem_observableSubspaceTop (a 0)⟩, ⟨δ 0, hδ 0⟩⟩
  | j + 1 =>
    let prev := openChainStep a δ hδ j
    let r_next : ℝ := min prev.2.1 (δ (j + 1))
    have hr_next : 0 < r_next := lt_min prev.2.2 (hδ (j + 1))
    let α₁ : unitInterval := ⟨r_next / prev.2.1, div_nonneg hr_next.le prev.2.2.le,
      div_le_one_of_le₀ (min_le_left _ _) prev.2.2.le⟩
    let α₂ : unitInterval := ⟨r_next / δ (j + 1), div_nonneg hr_next.le (hδ (j + 1)).le,
      div_le_one_of_le₀ (min_le_right _ _) (hδ (j + 1)).le⟩
    ⟨⟨(α₁ • prev.1.1) ⊓ (α₂ • distObservable (a (j + 1))),
      inf_mem_observableSubspaceTop (smul_mem_observableSubspaceTop α₁ prev.1.2)
        (smul_mem_observableSubspaceTop α₂
          (distObservable_mem_observableSubspaceTop (a (j + 1))))⟩,
      ⟨r_next, hr_next⟩⟩

omit [SeparableSpace X] in
private lemma openChainStep_preimage (a : ℕ → X) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (j : ℕ) :
    ((openChainStep a δ hδ j).1.1 : X → ℝ) ⁻¹' Iio (openChainStep a δ hδ j).2.1 =
      ⋃ i ≤ j, Metric.ball (a i) (δ i) := by
  induction j with
  | zero => simp [openChainStep]
  | succ j ih =>
    let prev := openChainStep a δ hδ j
    let r_next : ℝ := min prev.2.1 (δ (j + 1))
    have hr_next : 0 < r_next := lt_min prev.2.2 (hδ (j + 1))
    let α₁ : unitInterval := ⟨r_next / prev.2.1, div_nonneg hr_next.le prev.2.2.le,
      div_le_one_of_le₀ (min_le_left _ _) prev.2.2.le⟩
    let α₂ : unitInterval := ⟨r_next / δ (j + 1), div_nonneg hr_next.le (hδ (j + 1)).le,
      div_le_one_of_le₀ (min_le_right _ _) (hδ (j + 1)).le⟩
    have hstep := inf_smul_min_div_preimage_Iio prev.1.1 (distObservable (a (j + 1)))
      prev.2.2 (hδ (j + 1)) α₁ α₂ rfl rfl
    change (((α₁ • prev.1.1) ⊓ (α₂ • distObservable (a (j + 1))) : MetricObservable X) : X → ℝ) ⁻¹'
      Iio (min prev.2.1 (δ (j + 1))) = ⋃ i ≤ j + 1, Metric.ball (a i) (δ i)
    rw [hstep, ih, distObservable_preimage_Iio]
    ext x; simp only [mem_union, mem_iUnion]
    refine ⟨?_, fun ⟨i, hi, hx⟩ ↦ (Nat.of_le_succ hi).elim (fun hij ↦ Or.inl ⟨i, hij, hx⟩)
      (fun h ↦ Or.inr (by simpa [h] using hx))⟩
    rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
    · exact ⟨j + 1, le_rfl, hx⟩

/-- **Exhaustion of nonempty open sets by sublevel sets of $\Lambda_\infty(X)$**: in a separable
metric space $X$, every nonempty open $U \subseteq X$ is the union of a monotone sequence
$U_j = f_j^{-1}((-\infty, r_j))$ with $f_j \in \Lambda_\infty(X)$ and $r_j > 0$. -/
theorem exists_monotone_iUnion_eq_of_isOpen_nonempty {U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) :
    ∃ (U_seq : ℕ → Set X) (f : ℕ → MetricObservable X) (r : ℕ → ℝ),
      Monotone U_seq ∧ (∀ j, IsOpen (U_seq j)) ∧ (⋃ j, U_seq j) = U ∧
      (∀ j, f j ∈ observableSubspaceTop) ∧ (∀ j, 0 < r j) ∧
      (∀ j, U_seq j = f j ⁻¹' Iio (r j)) := by
  have hne : Nonempty U := hUne.to_subtype
  choose ε hε_pos hε_sub using fun x : U ↦ Metric.isOpen_iff.mp hU x.1 x.2
  have hcov : (⋃ x : U, Metric.ball x.1 (ε x)) = U := Subset.antisymm (iUnion_subset hε_sub)
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hε_pos ⟨y, hy⟩)⟩
  obtain ⟨k, hk⟩ := eq_open_union_nat (fun x : U ↦ Metric.ball x.1 (ε x))
    (fun _ ↦ Metric.isOpen_ball)
  let a : ℕ → X := fun n ↦ (k n).1
  let δ : ℕ → ℝ := fun n ↦ ε (k n)
  have hδ : ∀ n, 0 < δ n := fun n ↦ hε_pos (k n)
  let U_seq : ℕ → Set X := fun j ↦ ⋃ i ≤ j, Metric.ball (a i) (δ i)
  let step := openChainStep a δ hδ
  refine ⟨U_seq, fun j ↦ (step j).1.1, fun j ↦ (step j).2.1, ?_,
    fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball, ?_,
    fun j ↦ (step j).1.2, fun j ↦ (step j).2.2, fun j ↦ (openChainStep_preimage a δ hδ j).symm⟩
  · intro i j hij x hx; simp only [U_seq, mem_iUnion] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx; exact ⟨m, hm.trans hij, hxm⟩
  · refine (?_ : (⋃ j, U_seq j) = ⋃ n, Metric.ball (a n) (δ n)).trans (hk.trans hcov)
    ext x; simp only [U_seq, mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i, i, le_rfl, hx⟩⟩

/-- **Unconditional open-set chain representation with $r_j \ge 0$** on nonempty separable $X$. -/
theorem exists_monotone_iUnion_eq_of_isOpen [Nonempty X] {U : Set X} (hU : IsOpen U) :
    ∃ (U_seq : ℕ → Set X) (f : ℕ → MetricObservable X) (r : ℕ → ℝ),
      Monotone U_seq ∧ (∀ j, IsOpen (U_seq j)) ∧ (⋃ j, U_seq j) = U ∧
      (∀ j, f j ∈ observableSubspaceTop) ∧ (∀ j, 0 ≤ r j) ∧
      (∀ j, U_seq j = f j ⁻¹' Iio (r j)) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨fun _ ↦ ∅, fun _ ↦ distObservable x₀, fun _ ↦ 0, monotone_const,
      fun _ ↦ isOpen_empty, by simp, fun _ ↦ distObservable_mem_observableSubspaceTop x₀,
      fun _ ↦ le_rfl, fun _ ↦ by simp⟩
  · obtain ⟨U_seq, f, r, hmono, hopen, hunion, hf, hr, hUf⟩ :=
      exists_monotone_iUnion_eq_of_isOpen_nonempty hU hUne
    exact ⟨U_seq, f, r, hmono, hopen, hunion, hf, fun j ↦ (hr j).le, hUf⟩

end SeparableOpenChain

section Injectivity

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Global identifiability from $T_\mu^\infty$**: if $T_\mu^\infty = T_\nu^\infty$, then
$\mu = \nu$. -/
theorem eq_of_nDistanceTransform_top_eq {μ ν : ProbabilityMeasure X}
    (h : nDistanceTransform ⊤ μ = nDistanceTransform ⊤ ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite {U : Set X | IsOpen U} BorelSpace.measurable_eq isPiSystem_isOpen
    (fun U hU ↦ ?_) (by simp)
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  · obtain ⟨U_seq, f, r, hmono, _, hunion, hf, _, hUf⟩ :=
      exists_monotone_iUnion_eq_of_isOpen_nonempty hU hUne
    have hseq : ∀ j, (μ : Measure X) (U_seq j) = (ν : Measure X) (U_seq j) := fun j ↦ by
      have hfj : lipschitzTransform μ (f j) = lipschitzTransform ν (f j) :=
        congrFun h ⟨f j, by simpa using hf j⟩
      rw [hUf j, ← toMeasure_lipschitzTransform_apply μ (f j) measurableSet_Iio, hfj,
        toMeasure_lipschitzTransform_apply ν (f j) measurableSet_Iio, ← hUf j]
    rw [← hunion, hmono.measure_iUnion, hmono.measure_iUnion]; exact iSup_congr hseq

/-- The $\infty$-distance transform $\mu \mapsto T_\mu^\infty$ is injective on $P(X)$. -/
theorem nDistanceTransform_top_injective : Injective (nDistanceTransform (X := X) ⊤) :=
  fun _ _ ↦ eq_of_nDistanceTransform_top_eq
/-- For $\mu, \nu \in P(X)$, $T_\mu = T_\nu \iff T_\mu^\infty = T_\nu^\infty$. -/
theorem lipschitzTransform_eq_iff_nDistanceTransform_top_eq {μ ν : ProbabilityMeasure X} :
    lipschitzTransform μ = lipschitzTransform ν ↔ nDistanceTransform ⊤ μ = nDistanceTransform ⊤ ν :=
  ⟨fun h ↦ funext fun f ↦ congrFun h f.1, fun h ↦ eq_of_nDistanceTransform_top_eq h ▸ rfl⟩
/-- The full Lipschitz transform $\mu \mapsto T_\mu$ is injective on $P(X)$. -/
theorem lipschitzTransform_injective : Injective (lipschitzTransform (X := X)) :=
  fun _ _ h ↦ eq_of_nDistanceTransform_top_eq
    (lipschitzTransform_eq_iff_nDistanceTransform_top_eq.mp h)
/-- The Wasserstein $\infty$-distance transform $\mu \mapsto T_\mu^\infty$ is injective. -/
theorem wassersteinNDistanceTransform_top_injective {p : ℝ≥0∞} :
    Injective (wassersteinNDistanceTransform (X := X) (p := p) ⊤) := fun _ _ h ↦
  TauCeti.WassersteinSpace.ext <| eq_of_nDistanceTransform_top_eq <| funext fun f ↦ by
    simpa using congrArg TauCeti.WassersteinSpace.toProbabilityMeasure (congrFun h f)
/-- The Wasserstein Lipschitz transform $\mu \mapsto T_\mu$ is injective on $W_p(X)$. -/
theorem wassersteinLipschitzTransform_injective {p : ℝ≥0∞} :
    Injective (wassersteinLipschitzTransform (X := X) (p := p)) := fun _ _ h ↦
  TauCeti.WassersteinSpace.ext <| lipschitzTransform_injective <| funext fun f ↦ by
    simpa using congrArg TauCeti.WassersteinSpace.toProbabilityMeasure (congrFun h f)

end Injectivity
end OpenChainAndInjectivity
end Papers.arxiv_2605_09916
