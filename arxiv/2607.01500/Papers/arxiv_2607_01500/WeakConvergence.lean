module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Chun-Kit Lai,
   Kailing Lai, Jinjun Li, "Spectrality of factors of product spectral measures",
   arXiv:2607.01500v1, https://arxiv.org/abs/2607.01500v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01500.Defs
public import PaperLib.Analysis.Fourier.SpectralMeasure.EquiPositive
public import PaperLib.Probability.Independence.InfiniteConvolution.Basic

/-!
# Failure of Weak Convergence for Singular Spectral Measures (Part I)

Formalization of Subsection 4.1 (`\label{3.1}`), Example 4.3, and the Fourier-product lower bound
`\eqref{eq-show}` of `arXiv:2607.01500` (*"Spectrality of factors of product spectral measures"*
by Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li), under standard Lean axioms:

1. **Weak convergence of sets (`WeaklyConvergesTo`)**: local Hausdorff-ball approximation
   $\Lambda_n \cap B(0, R) \subseteq \Lambda + B(0, \varepsilon)$ and
   $\Lambda \cap B(0, R) \subseteq \Lambda_n + B(0, \varepsilon)$ for all $\varepsilon, R > 0$.
2. **Example 4.3 (arbitrarily sparse spectra)**: sufficient condition
   `weaklyConvergesTo_singleton_zero_of_tendsto_min_norm` for weak convergence to $\{0\}$,
   non-spectrality `not_isSpectrumOf_singleton_zero_of_noAtoms` of $\{0\}$ for every nonzero finite
   continuous Borel measure on $\mathbb{R}^d$, and the 2D unit-segment example
   `unitSegmentMeasure2D` with spectra `sparseLineSpectrum n` converging weakly to $\{0\}$.
3. **One-quarter Cantor measure and uniform lower bound `\eqref{eq-show}`**: construction of
   $\nu = \nu_1 * \nu_2 * \cdots$ (`quarterCantorMeasure`) with
   $\nu_j = \frac{1}{2}(\delta_0 + \delta_{2 \cdot 4^{-j}})$, its infinite-product Fourier modulus
   formula `fourierMeasure_quarterCantorMeasure`, the finite approximating sets
   `cantorApproxSpectrumFin`, and the uniform lower bound
   `pos_iInf_norm_fourierMeasure_quarterCantorMeasure`.

## Main declarations

* `Papers.«arxiv-2607.01500».WeaklyConvergesTo`
* `Papers.«arxiv-2607.01500».weaklyConvergesTo_singleton_zero_of_tendsto_min_norm`
* `Papers.«arxiv-2607.01500».not_isSpectrumOf_singleton_zero_of_noAtoms`
* `Papers.«arxiv-2607.01500».unitSegmentMeasure2D`,
  `Papers.«arxiv-2607.01500».sparseLineSpectrum`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_unitSegmentMeasure2D_sparseLine`,
  `Papers.«arxiv-2607.01500».weaklyConvergesTo_unitSegmentMeasure2D_sparseLine`
* `Papers.«arxiv-2607.01500».quarterCantorStep`,
  `Papers.«arxiv-2607.01500».infiniteConvExists_quarterCantorStep`,
  `Papers.«arxiv-2607.01500».quarterCantorMeasure`,
  `Papers.«arxiv-2607.01500».isProbabilityMeasure_quarterCantorMeasure`,
  `Papers.«arxiv-2607.01500».fourierMeasure_quarterCantorMeasure`
* `Papers.«arxiv-2607.01500».cantorApproxNat`,
  `Papers.«arxiv-2607.01500».cantorApproxSpectrumFin`,
  `Papers.«arxiv-2607.01500».cantorApproxSpectrum`,
  `Papers.«arxiv-2607.01500».cantorLimitSet`,
  `Papers.«arxiv-2607.01500».cantorApproxSpectrumFin_div_pow_lt_three_eighths`,
  `Papers.«arxiv-2607.01500».pos_iInf_norm_fourierMeasure_quarterCantorMeasure`

## Source correspondence

* `factor.tex`:
  * §1.1 (lines 289–296, equation `\eqref{jdcd}`): `quarterCantorStep`, `quarterCantorMeasure`,
    `fourierMeasure_quarterCantorMeasure`
  * §4.1 (`\label{3.1}`, lines 990–993): `WeaklyConvergesTo`
  * Example 4.3 (lines 996–1004): `weaklyConvergesTo_singleton_zero_of_tendsto_min_norm`,
    `not_isSpectrumOf_singleton_zero_of_noAtoms`, `unitSegmentMeasure2D`, `sparseLineSpectrum`,
    `isSpectrumOf_unitSegmentMeasure2D_sparseLine`,
    `weaklyConvergesTo_unitSegmentMeasure2D_sparseLine`
  * Example 4.4 (lines 1007–1042, equation `\eqref{eq-show}`): `cantorApproxSpectrumFin`,
    `cantorApproxSpectrum`, `cantorLimitSet`, `cantorApproxSpectrumFin_div_pow_lt_three_eighths`,
    `pos_iInf_norm_fourierMeasure_quarterCantorMeasure`

-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Weak convergence of sets in Euclidean space -/

section WeakConvergenceSets

variable {d : ℕ}

/-- A sequence of subsets $\Lambda_n \subseteq \mathbb{R}^d$ converges weakly to $\Lambda$ if for
every $\varepsilon > 0$ and $R > 0$, for all sufficiently large $n$, every point of
$\Lambda_n \cap B(0, R)$ lies within distance $\varepsilon$ of $\Lambda$ and every point of
$\Lambda \cap B(0, R)$ lies within distance $\varepsilon$ of $\Lambda_n$. -/
@[expose] def WeaklyConvergesTo {d : ℕ} (Λseq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ε > 0, ∀ R > 0, ∃ N : ℕ, ∀ n > N,
    (Λseq n ∩ Metric.ball 0 R ⊆ {x | ∃ y ∈ Λ, dist x y < ε}) ∧
      (Λ ∩ Metric.ball 0 R ⊆ {x | ∃ y ∈ Λseq n, dist x y < ε})

lemma weaklyConvergesTo_def (Λseq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyConvergesTo Λseq Λ =
      (∀ ε > 0, ∀ R > 0, ∃ N : ℕ, ∀ n > N,
        (Λseq n ∩ Metric.ball 0 R ⊆ {x | ∃ y ∈ Λ, dist x y < ε}) ∧
          (Λ ∩ Metric.ball 0 R ⊆ {x | ∃ y ∈ Λseq n, dist x y < ε})) := rfl

lemma weaklyConvergesTo_iff {Λseq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    WeaklyConvergesTo Λseq Λ ↔
      ∀ ε > 0, ∀ R > 0, ∃ N : ℕ, ∀ n > N,
        (Λseq n ∩ Metric.ball 0 R ⊆ {x | ∃ y ∈ Λ, dist x y < ε}) ∧
          (Λ ∩ Metric.ball 0 R ⊆ {x | ∃ y ∈ Λseq n, dist x y < ε}) := Iff.rfl

end WeakConvergenceSets

/-! ### 2. Example 4.3: Arbitrarily sparse spectra and the 2D unit segment -/

section Example43

variable {d : ℕ}

/-- If $0 \in \Lambda_n$ for every $n$ and the minimum norm of nonzero elements of $\Lambda_n$
diverges to $\infty$ as $n \to \infty$, then $\Lambda_n$ converges weakly to $\{0\}$. -/
theorem weaklyConvergesTo_singleton_zero_of_tendsto_min_norm
    {Λseq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hzero : ∀ n, (0 : EuclideanSpace ℝ (Fin d)) ∈ Λseq n)
    (hsparse : ∀ R > 0, ∃ N : ℕ, ∀ n > N, ∀ l ∈ Λseq n, l ≠ 0 → R ≤ ‖l‖) :
    WeaklyConvergesTo Λseq {(0 : EuclideanSpace ℝ (Fin d))} := by
  intro ε hε R hR
  obtain ⟨N, hN⟩ := hsparse R hR
  refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    rcases hx with ⟨hxΛ, hxB⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    have hx0 : x = 0 := by
      by_contra hne
      exact not_lt_of_ge (hN n hn x hxΛ hne) hxB
    exact ⟨0, Set.mem_singleton 0, by simp [hx0, hε]⟩
  · intro x hx
    rcases hx with ⟨hx0, _⟩
    rw [Set.mem_singleton_iff] at hx0
    exact ⟨0, hzero n, by simp [hx0, hε]⟩

/-- For any nonzero finite atomless Borel measure $\mu$ on $\mathbb{R}^d$, the singleton $\{0\}$
is never a spectrum of $\mu$. -/
theorem not_isSpectrumOf_singleton_zero_of_noAtoms
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [NeZero μ]
    [NullSingletonClass μ] :
    ¬ IsSpectrumOf μ {(0 : EuclideanSpace ℝ (Fin d))} := by
  intro hspec
  have hsupp_ne : (Measure.support μ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp
      (by rw [← Measure.measure_compl_support (μ := μ), hemp, Set.compl_empty]))
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball x₀ (1 / ((n : ℝ) + 1))
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_anti : Antitone B := by
    intro m n hmn
    refine Metric.ball_subset_ball ?_
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hB_inter : (⋂ n : ℕ, B n) = {x₀} := by
    ext x
    simp only [Set.mem_iInter, B, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ dist_le_zero.mp ?_, fun hx n ↦ by rw [hx, dist_self]; positivity⟩
    exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hx n).le
  have htend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top μ (B 0)⟩
    rwa [hB_inter, measure_singleton] at ht
  have huniv_pos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr (NeZero.ne μ)
  obtain ⟨n, hn_lt⟩ := ((tendsto_order.mp htend).2 (μ Set.univ) huniv_pos).exists
  have hn_pos : 0 < μ (B n) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    exact (Measure.notMem_support_iff.mpr (Filter.eventually_smallSets.mpr
      ⟨B n, Metric.ball_mem_nhds x₀ (by positivity), fun t ht ↦ measure_mono_null ht h0⟩)) hx₀
  have hreal_pos : 0 < μ.real (B n) :=
    ENNReal.toReal_pos hn_pos.ne' (measure_ne_top μ (B n))
  have hreal_lt : μ.real (B n) < μ.real Set.univ :=
    ENNReal.toReal_strict_mono (measure_ne_top μ Set.univ) hn_lt
  have hmem : MemLp ((B n).indicator fun _ ↦ (1 : ℂ)) 2 μ :=
    memLp_indicator_const 2 (hB_meas n).nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ (B n)))
  let f : Lp ℂ 2 μ := hmem.toLp ((B n).indicator fun _ ↦ (1 : ℂ))
  have hparseval := ((isSpectrumOf_iff_parseval μ {0}).mp hspec).2 f
  have h0_eq : ‖⟪f, expFuncLp μ 0⟫_ℂ‖ ^ 2 = μ.real Set.univ * ‖f‖ ^ 2 :=
    (hparseval.unique (hasSum_unique _)).symm
  have hinner : ⟪f, expFuncLp μ 0⟫_ℂ = (μ.real (B n) : ℂ) := by
    rw [L2.inner_def]
    have hint : ∫ x, ⟪(f : _ → ℂ) x, (expFuncLp μ 0 : _ → ℂ) x⟫_ℂ ∂μ =
        ∫ x, (B n).indicator (fun _ ↦ (1 : ℂ)) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp, expFuncLp_ae_eq μ 0] with x hfx hex
      rw [hfx, hex, expFunc_zero_left, RCLike.inner_apply]
      by_cases hxB : x ∈ B n <;> simp [hxB]
    rw [hint, integral_indicator_const (1 : ℂ) (hB_meas n), Complex.real_smul, mul_one]
  have hnorm_sq : ‖f‖ ^ 2 = μ.real (B n) := by
    rw [Lp.norm_def]
    have heLp : eLpNorm f 2 μ = eLpNorm ((B n).indicator fun _ ↦ (1 : ℂ)) 2 μ :=
      eLpNorm_congr_ae hmem.coeFn_toLp
    rw [heLp, eLpNorm_indicator_const (hB_meas n).nullMeasurableSet
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    simp only [eNorm_one, one_mul, one_div]
    rw [← ENNReal.toReal_rpow, ← Measure.real_def, ← Real.rpow_natCast,
      ← Real.rpow_mul hreal_pos.le]
    norm_num
  rw [hinner, Complex.norm_of_nonneg hreal_pos.le, hnorm_sq] at h0_eq
  nlinarith

/-- Continuous linear embedding $\mathbb{R}^1 \to \mathbb{R}^2$ sending $x \mapsto (x_0, 0)$. -/
@[expose] def embedXAxis2D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (pairContinuousLinearEquiv 1 1).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))

lemma embedXAxis2D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    embedXAxis2D x = pairVec (n := 1) (m := 1) x 0 := rfl

lemma embedXAxis2D_adjoint_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    embedXAxis2D.adjoint ξ = WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ 0) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  change ((ContinuousLinearMap.adjoint embedXAxis2D) ξ) 0 = ξ 0
  have h1 : ⟪embedXAxis2D.adjoint ξ, EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ =
      ⟪ξ, embedXAxis2D (EuclideanSpace.single (0 : Fin 1) 1)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left embedXAxis2D _ _
  rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h1
  rw [h1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [embedXAxis2D_apply, RCLike.inner_apply, conj_trivial]
  have hp0 : pairVec (n := 1) (m := 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 = 1 := by
    simpa using pairVec_apply_castAdd (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 1)) 0
  have hp1 : pairVec (n := 1) (m := 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 1 = 0 := by
    simpa using pairVec_apply_natAdd (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 1)) 0
  rw [hp0, hp1]
  ring

/-- The arc-length measure on the unit segment $[0, 1] \times \{0\} \subset \mathbb{R}^2$, defined
as the pushforward of Lebesgue measure on $[0, 1]^1$ along $x \mapsto (x_0, 0)$. -/
@[expose] def unitSegmentMeasure2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (MeasureTheory.unitCubeIcc 1)).map embedXAxis2D

lemma unitSegmentMeasure2D_def :
    unitSegmentMeasure2D = (volume.restrict (MeasureTheory.unitCubeIcc 1)).map embedXAxis2D := rfl

instance instIsProbabilityMeasureUnitSegmentMeasure2D :
    IsProbabilityMeasure unitSegmentMeasure2D := by
  refine ⟨?_⟩
  rw [unitSegmentMeasure2D_def,
    Measure.map_apply embedXAxis2D.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc 1]

instance instNullSingletonClassUnitSegmentMeasure2D :
    NullSingletonClass unitSegmentMeasure2D where
  measure_singleton y := by
    rw [unitSegmentMeasure2D_def,
      Measure.map_apply embedXAxis2D.continuous.measurable (MeasurableSet.singleton y)]
    have hsub : embedXAxis2D ⁻¹' {y} ⊆ {WithLp.toLp 2 (fun _ : Fin 1 ↦ y 0)} := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [Set.mem_singleton_iff]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      dsimp only
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
      rw [embedXAxis2D_apply] at h0
      have hp0 : pairVec (n := 1) (m := 1) x 0 0 = x 0 :=
        pairVec_apply_castAdd x (0 : EuclideanSpace ℝ (Fin 1)) 0
      simpa [hp0] using h0
    exact measure_mono_null hsub (measure_singleton _)

/-- The sparse line frequency set $\Lambda_n = \{k (1, n)^T : k \in \mathbb{Z}\} \subset
\mathbb{R}^2$. -/
@[expose] def sparseLineSpectrum (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (fun k : ℤ ↦ WithLp.toLp 2 ![(k : ℝ), (n : ℝ) * (k : ℝ)])

lemma sparseLineSpectrum_def (n : ℕ) :
    sparseLineSpectrum n =
      Set.range (fun k : ℤ ↦ WithLp.toLp 2 ![(k : ℝ), (n : ℝ) * (k : ℝ)]) := rfl

/-- For every $n \in \mathbb{N}$, $\Lambda_n = \{k(1, n)^T : k \in \mathbb{Z}\}$ is a spectrum of
the 2D unit-segment measure. -/
theorem isSpectrumOf_unitSegmentMeasure2D_sparseLine (n : ℕ) :
    IsSpectrumOf unitSegmentMeasure2D (sparseLineSpectrum n) := by
  rw [isSpectrumOf_iff_spectralSum_eq]
  intro ξ
  let f : ℤ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(k : ℝ), (n : ℝ) * (k : ℝ)]
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simpa [f] using h0
  let ef : ℤ ≃ sparseLineSpectrum n := Equiv.ofInjective f hf_inj
  let g : ℤ → EuclideanSpace ℝ (Fin 1) := fun k ↦ zLatticeVec (d := 1) (fun _ ↦ k)
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simpa [g] using h0
  have hrange : Set.range g = Set.range (zLatticeVec (d := 1)) := by
    ext x
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, hk⟩, fun ⟨v, hv⟩ ↦ ⟨v 0, ?_⟩⟩
    convert hv using 2
    ext i
    fin_cases i
    rfl
  let eg : ℤ ≃ Set.range g := Equiv.ofInjective g hg_inj
  let ξ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ 0)
  have hcube : MeasureTheory.spectralSum (volume.restrict (MeasureTheory.unitCubeIcc 1))
      (Set.range g) ξ₁ = 1 := by
    rw [hrange]
    exact (MeasureTheory.isSpectralPair_iff_spectralSum_eq_one _ _).mp
      (MeasureTheory.isSpectralPair_restrict_unitCube 1) ξ₁
  rw [MeasureTheory.spectralSum_def, ← ef.tsum_eq]
  have hterm : ∀ k : ℤ,
      ‖MeasureTheory.fourierMeasure unitSegmentMeasure2D (ξ + (ef k).1)‖ ^ 2 =
        ‖MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1))
          (ξ₁ + (eg k).1)‖ ^ 2 := fun k ↦ by
    have hefk : (ef k).1 = f k := rfl
    have hegk : (eg k).1 = g k := rfl
    rw [hefk, hegk, unitSegmentMeasure2D_def, MeasureTheory.fourierMeasure_map_continuousLinearMap]
    congr 3
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    simp [embedXAxis2D_adjoint_apply, f, g, ξ₁]
  simp_rw [hterm]
  rw [eg.tsum_eq fun y : Set.range g ↦
    ‖MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1)) (ξ₁ + y.1)‖ ^ 2,
    ← MeasureTheory.spectralSum_def, hcube]
  simp

/-- The spectra $\Lambda_n = \{k(1, n)^T : k \in \mathbb{Z}\}$ converge weakly to $\{0\}$ as
$n \to \infty$. -/
theorem weaklyConvergesTo_unitSegmentMeasure2D_sparseLine :
    WeaklyConvergesTo sparseLineSpectrum {(0 : EuclideanSpace ℝ (Fin 2))} := by
  refine weaklyConvergesTo_singleton_zero_of_tendsto_min_norm
    (fun n ↦ ⟨0, PiLp.ext fun i ↦ by fin_cases i <;> simp⟩)
    fun R hR ↦ ⟨⌈R⌉₊, fun n hn l hl hne ↦ ?_⟩
  rcases hl with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hnR : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hn.le)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(k : ℝ), (n : ℝ) * (k : ℝ)]
  calc R ≤ (n : ℝ) * 1 := by linarith
    _ ≤ (n : ℝ) * |(k : ℝ)| := mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg n)
    _ = |v 1| := by simp [v, abs_mul]
    _ ≤ ‖v‖ := PiLp.norm_apply_le v (1 : Fin 2)

/-- The singleton $\{0\}$ is not a spectrum of the 2D unit-segment measure. -/
theorem not_isSpectrumOf_unitSegmentMeasure2D_singleton_zero :
    ¬ IsSpectrumOf unitSegmentMeasure2D {(0 : EuclideanSpace ℝ (Fin 2))} :=
  not_isSpectrumOf_singleton_zero_of_noAtoms unitSegmentMeasure2D

end Example43

/-! ### 3. Example 4.4: One-quarter Cantor measure and non-spectral weak limit -/

section Example44

/-- The $j$-th Bernoulli convolution factor $\nu_{j+1} = \frac{1}{2}(\delta_0 +
\delta_{2 \cdot 4^{-(j+1)}})$ of the one-quarter Cantor measure. -/
@[expose] def quarterCantorStep (j : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ℝ≥0∞) •
    (Measure.dirac 0 + Measure.dirac (WithLp.toLp 2 (fun _ ↦ 2 * (4 : ℝ)⁻¹ ^ (j + 1))))

lemma quarterCantorStep_def (j : ℕ) :
    quarterCantorStep j =
      (1 / 2 : ℝ≥0∞) •
        (Measure.dirac 0 + Measure.dirac (WithLp.toLp 2 (fun _ ↦ 2 * (4 : ℝ)⁻¹ ^ (j + 1)))) :=
  rfl

instance instIsProbabilityMeasureQuarterCantorStep (j : ℕ) :
    IsProbabilityMeasure (quarterCantorStep j) := by
  refine ⟨?_⟩
  rw [quarterCantorStep_def, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, one_add_one_eq_two, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma fourierMeasure_quarterCantorStep (j : ℕ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure (quarterCantorStep j) ξ =
      Complex.exp (-((2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1) : ℝ) : ℂ) * Complex.I) *
        (Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1)) : ℂ) := by
  rw [quarterCantorStep_def, MeasureTheory.fourierMeasure_smul, MeasureTheory.fourierMeasure_add,
    MeasureTheory.fourierMeasure_dirac, MeasureTheory.fourierMeasure_dirac,
    MeasureTheory.expChar_zero_right, MeasureTheory.expChar_def, PiLp.inner_apply,
    Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  have hhalf : (((1 / 2 : ℝ≥0∞).toReal : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  set α : ℝ := 2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1)
  have hphase : -(2 * Real.pi * Complex.I) *
      (((2 * (4 : ℝ)⁻¹ ^ (j + 1)) * (WithLp.ofLp ξ 0) : ℝ) : ℂ) =
      -((α : ℂ) * Complex.I) + -((α : ℂ) * Complex.I) := by
    dsimp only [α]
    rw [inv_pow, ← div_eq_mul_inv]
    push_cast
    ring
  rw [hphase, Complex.exp_add, Complex.ofReal_cos, Complex.cos]
  have hexp_cancel :
      Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc (1 / 2 : ℂ) *
        (1 + Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I)))
      = (1 / 2 : ℂ) *
          (Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp ((α : ℂ) * Complex.I) +
            Complex.exp (-((α : ℂ) * Complex.I)) *
              Complex.exp (-((α : ℂ) * Complex.I))) := by
        rw [hexp_cancel]
    _ = Complex.exp (-((α : ℂ)) * Complex.I) *
          ((Complex.exp ((α : ℂ) * Complex.I) +
            Complex.exp (-((α : ℂ)) * Complex.I)) / 2) := by
        simp only [neg_mul]; ring

lemma norm_fourierMeasure_quarterCantorStep (j : ℕ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖MeasureTheory.fourierMeasure (quarterCantorStep j) ξ‖ =
      |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))| := by
  rw [fourierMeasure_quarterCantorStep, norm_mul,
    show -((2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1) : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The infinite convolution of the one-quarter Cantor factors exists. -/
theorem infiniteConvExists_quarterCantorStep :
    MeasureTheory.InfiniteConvExists quarterCantorStep := by
  rw [MeasureTheory.infiniteConvExists_iff_ae_exists_tendsto_infinitePi]
  have hae_coord : ∀ k : ℕ, ∀ᵐ ω ∂(Measure.infinitePi quarterCantorStep),
      ‖ω k‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (k + 1)}
    have hS_meas : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := by
      rw [Set.mem_ofPred_eq, norm_zero]
      positivity
    have ha : WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (k + 1)) ∈ S := by
      rw [Set.mem_ofPred_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs, abs_of_nonneg (by positivity)]
    rw [inv_pow] at ha
    rw [ae_iff, show {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ¬ ‖ω k‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (k + 1)} =
      (fun ω ↦ ω k) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply k) hS_meas.compl,
      Measure.infinitePi_map_eval, quarterCantorStep_def, smul_apply, add_apply,
      Measure.dirac_apply' _ hS_meas.compl, Measure.dirac_apply' _ hS_meas.compl]
    simp [h0, ha]
  have hsum_bound : Summable (fun k : ℕ ↦ 2 * (4 : ℝ)⁻¹ ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ', mul_assoc] using (hg.mul_left ((4 : ℝ)⁻¹)).mul_left 2
  filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
  have hsum : Summable ω := Summable.of_norm_bounded hsum_bound hω
  exact ⟨∑' k : ℕ, ω k, hsum.hasSum.tendsto_sum_nat⟩

/-- The one-quarter Cantor measure $\nu = \nu_1 * \nu_2 * \cdots$ on $\mathbb{R}^1$
(`\eqref{jdcd}`). -/
@[expose] def quarterCantorMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  MeasureTheory.infiniteConv quarterCantorStep

lemma quarterCantorMeasure_def :
    quarterCantorMeasure = MeasureTheory.infiniteConv quarterCantorStep := rfl

lemma hasInfiniteConv_quarterCantorMeasure :
    MeasureTheory.HasInfiniteConv quarterCantorStep quarterCantorMeasure :=
  MeasureTheory.hasInfiniteConv_infiniteConv infiniteConvExists_quarterCantorStep

instance isProbabilityMeasure_quarterCantorMeasure :
    IsProbabilityMeasure quarterCantorMeasure :=
  MeasureTheory.isProbabilityMeasure_infiniteConv infiniteConvExists_quarterCantorStep

/-- `HasProd` evaluation of the Fourier modulus of the one-quarter Cantor measure. -/
theorem hasProd_norm_fourierMeasure_quarterCantorMeasure (ξ : EuclideanSpace ℝ (Fin 1)) :
    HasProd (fun j : ℕ ↦ |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))|)
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure ξ‖ := by
  have ht := (hasInfiniteConv_quarterCantorMeasure.tendsto_prod_charFun
    (-(2 * Real.pi) • ξ)).norm
  simp_rw [← MeasureTheory.fourierMeasure_eq_charFun, norm_prod,
    norm_fourierMeasure_quarterCantorStep] at ht
  let f : ℕ → ℝ := fun j ↦ |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))|
  have hf0 : ∀ j, 0 ≤ f j := fun _ ↦ abs_nonneg _
  have hf1 : ∀ j, f j ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hanti : Antitone (fun u : Finset ℕ ↦ ∏ j ∈ u, f j) := fun s t hst ↦ by
    classical
    dsimp only
    rw [← Finset.union_sdiff_of_subset hst, Finset.prod_union Finset.sdiff_disjoint.symm]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ hf0 j)
      ((Finset.prod_le_prod₀ (fun j _ ↦ hf0 j) fun j _ ↦ hf1 j).trans_eq Finset.prod_const_one)
  have hinf : HasProd f (⨅ u : Finset ℕ, ∏ j ∈ u, f j) :=
    tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ Finset.prod_nonneg fun j _ ↦ hf0 j⟩
  have heq : (⨅ u : Finset ℕ, ∏ j ∈ u, f j) =
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure ξ‖ :=
    tendsto_nhds_unique hinf.tendsto_prod_nat ht
  exact heq ▸ hinf

/-- Infinite-product formula $|\widehat{\nu}(\xi)| = \prod_{j=1}^{\infty} |\cos(2\pi \xi / 4^j)|$
for the one-quarter Cantor measure. -/
theorem fourierMeasure_quarterCantorMeasure (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖MeasureTheory.fourierMeasure quarterCantorMeasure ξ‖ =
      ∏' j : ℕ, |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))| :=
  (hasProd_norm_fourierMeasure_quarterCantorMeasure ξ).tprod_eq.symm

/-- The integer frequency corresponding to a finite binary digit choice
$\varepsilon \in \{0, 1\}^{n+k+1}$ in $\Lambda_{n,k}$ (using digit $3$ for $j < n$ and $1$ for
$j \ge n$). -/
@[expose] def cantorApproxNat (n k : ℕ) (ε : Fin (n + k + 1) → Bool) : ℕ :=
  ∑ j : Fin (n + k + 1), (if ε j then (if j.1 < n then 3 else 1) else 0) * 4 ^ j.1

lemma cantorApproxNat_def (n k : ℕ) (ε : Fin (n + k + 1) → Bool) :
    cantorApproxNat n k ε =
      ∑ j : Fin (n + k + 1), (if ε j then (if j.1 < n then 3 else 1) else 0) * 4 ^ j.1 := rfl

/-- The finite approximating set $\Lambda_{n,k} = \{0, 3\} + 4\{0, 3\} + \cdots +
4^{n-1}\{0, 3\} + 4^n\{0, 1\} + \cdots + 4^{n+k}\{0, 1\} \subset \mathbb{R}^1$. -/
@[expose] def cantorApproxSpectrumFin (n k : ℕ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  (Finset.univ : Finset (Fin (n + k + 1) → Bool)).image
    (fun ε ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k ε : ℝ)))

lemma cantorApproxSpectrumFin_def (n k : ℕ) :
    cantorApproxSpectrumFin n k =
      (Finset.univ : Finset (Fin (n + k + 1) → Bool)).image
        (fun ε ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k ε : ℝ))) := rfl

/-- The approximating spectrum $\Lambda_n = \bigcup_{k \ge 1} \Lambda_{n,k}$ of the one-quarter
Cantor measure. -/
@[expose] def cantorApproxSpectrum (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ k ≥ 1, (cantorApproxSpectrumFin n k : Set (EuclideanSpace ℝ (Fin 1)))

lemma cantorApproxSpectrum_def (n : ℕ) :
    cantorApproxSpectrum n =
      ⋃ k ≥ 1, (cantorApproxSpectrumFin n k : Set (EuclideanSpace ℝ (Fin 1))) := rfl

/-- The weak limit set $\Lambda = \{0, 3\} + 4\{0, 3\} + 4^2\{0, 3\} + \cdots$ of finite sums
with digits in $\{0, 3\}$. -/
@[expose] def cantorLimitSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ (M : ℕ) (ε : Fin M → Bool),
    x = WithLp.toLp 2 (fun _ : Fin 1 ↦
      ((∑ j : Fin M, (if ε j then 3 else 0) * 4 ^ j.1 : ℕ) : ℝ))}

lemma cantorLimitSet_def :
    cantorLimitSet =
      {x | ∃ (M : ℕ) (ε : Fin M → Bool),
        x = WithLp.toLp 2 (fun _ : Fin 1 ↦
          ((∑ j : Fin M, (if ε j then 3 else 0) * 4 ^ j.1 : ℕ) : ℝ))} := rfl

private lemma three_mul_sum_three_four_pow (n : ℕ) :
    3 * ∑ j ∈ Finset.range n, 3 * 4 ^ j = 3 * (4 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ]
    omega

private lemma three_mul_sum_Ico_four_pow (n k : ℕ) :
    3 * ∑ j ∈ Finset.Ico n (n + k + 1), 4 ^ j = 4 ^ (n + k + 1) - 4 ^ n := by
  induction k with
  | zero => simp [pow_succ]; omega
  | succ k ih =>
    have hle : n ≤ n + k + 1 := by omega
    rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, Finset.sum_Ico_succ_top hle, mul_add, ih]
    have h1 : 4 ^ n ≤ 4 ^ (n + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

private lemma eight_mul_cantorApproxNat_lt (n k : ℕ) (hk : 1 ≤ k) (ε : Fin (n + k + 1) → Bool) :
    8 * cantorApproxNat n k ε < 3 * 4 ^ (n + k + 1) := by
  have hsum_le : cantorApproxNat n k ε ≤
      ∑ j ∈ Finset.range (n + k + 1), (if j < n then 3 else 1) * 4 ^ j := by
    rw [cantorApproxNat,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ (if j < n then 3 else 1) * 4 ^ j) (n + k + 1)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> simp
  have hsplit : ∑ j ∈ Finset.range (n + k + 1), (if j < n then 3 else 1) * 4 ^ j =
      (∑ j ∈ Finset.range n, 3 * 4 ^ j) + ∑ j ∈ Finset.Ico n (n + k + 1), 4 ^ j := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ n + k + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [hj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hnot : ¬ j < n := Nat.not_lt.mpr hj.1
      simp [hnot]
  have h3 : 3 * cantorApproxNat n k ε ≤ 4 ^ (n + k + 1) + 2 * 4 ^ n - 3 := by
    have hmul3 := Nat.mul_le_mul_left 3 (hsum_le.trans_eq hsplit)
    rw [mul_add, three_mul_sum_three_four_pow, three_mul_sum_Ico_four_pow] at hmul3
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    have h2 : 4 ^ n ≤ 4 ^ (n + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4n : 16 * 4 ^ n ≤ 4 ^ (n + k + 1) := by
    calc 16 * 4 ^ n = 4 ^ (n + 2) := by rw [pow_add, mul_comm]; norm_num
      _ ≤ 4 ^ (n + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4pos : 4 ≤ 4 ^ (n + k + 1) := by
    have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    omega
  omega

/-- For $n \ge 1, k \ge 1$ and $\lambda \in \Lambda_{n,k}$, we have
$0 \le \lambda / 4^{n+k+1} < 3/8$ (`factor.tex` lines 1032–1034). -/
theorem cantorApproxSpectrumFin_div_pow_lt_three_eighths {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k)
    {l : EuclideanSpace ℝ (Fin 1)} (hl : l ∈ cantorApproxSpectrumFin n k) :
    0 ≤ l 0 / (4 : ℝ) ^ (n + k + 1) ∧ l 0 / (4 : ℝ) ^ (n + k + 1) < 3 / 8 := by
  rw [cantorApproxSpectrumFin_def, Finset.mem_image] at hl
  rcases hl with ⟨ε, _, rfl⟩
  have hnonneg : (0 : ℝ) ≤ (cantorApproxNat n k ε : ℝ) := Nat.cast_nonneg _
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (n + k + 1) := by positivity
  refine ⟨div_nonneg hnonneg hpow_pos.le, ?_⟩
  rw [div_lt_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 8)]
  have hlt : ((8 * cantorApproxNat n k ε : ℕ) : ℝ) < ((3 * 4 ^ (n + k + 1) : ℕ) : ℝ) := by
    exact_mod_cast eight_mul_cantorApproxNat_lt n k hk ε
  push_cast at hlt
  simpa [mul_comm] using hlt

private lemma tprod_cos_quarter_pow_sq_le_norm_fourierMeasure_sq
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : |ξ 0| ≤ 7 / 16) :
    (∏' j : ℕ, Real.cos ((1 / 4 : ℝ) ^ j)) ^ 2 ≤
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure ξ‖ ^ 2 := by
  have hε : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hstep : ∀ j : ℕ,
      Real.cos ((1 / 4 : ℝ) ^ j) ≤ |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))| := fun j ↦ by
    rw [← Real.cos_abs (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))]
    refine (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_).trans (le_abs_self _)
    · have hle1 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [Real.two_le_pi]
    · rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (j + 1)),
        pow_succ', div_eq_mul_inv, mul_inv]
      have hpi : 2 * Real.pi * |ξ 0| * (4 : ℝ)⁻¹ ≤ 1 := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        nlinarith [abs_nonneg (ξ 0)]
      calc 2 * Real.pi * |ξ 0| * ((4 : ℝ)⁻¹ * ((4 : ℝ) ^ j)⁻¹)
          = (2 * Real.pi * |ξ 0| * (4 : ℝ)⁻¹) * (1 / 4 : ℝ) ^ j := by rw [one_div, inv_pow]; ring
        _ ≤ 1 * (1 / 4 : ℝ) ^ j := mul_le_mul_of_nonneg_right hpi (by positivity)
        _ = (1 / 4 : ℝ) ^ j := one_mul _
  have hprod_le : (∏' j : ℕ, Real.cos ((1 / 4 : ℝ) ^ j)) ≤
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure ξ‖ := by
    rw [MeasureTheory.tprod_cos_pow_eq_exp_tsum hε]
    refine le_of_tendsto_of_tendsto'
      (MeasureTheory.hasProd_cos_pow hε).tendsto_prod_nat
      (hasProd_norm_fourierMeasure_quarterCantorMeasure ξ).tendsto_prod_nat fun N ↦ ?_
    exact Finset.prod_le_prod₀ (fun j _ ↦ (MeasureTheory.cos_pow_pos hε j).le) fun j _ ↦ hstep j
  exact pow_le_pow_left₀ (MeasureTheory.tprod_cos_pow_pos hε).le hprod_le 2

/-- Uniform positive lower bound `\eqref{eq-show}`: for every $n \ge 1$,
$\inf_{k \ge 1} \inf_{\lambda \in \Lambda_{n,k}} |\widehat{\nu}(\lambda / 4^{n+k+1})|^2 > 0$. -/
theorem pos_iInf_norm_fourierMeasure_quarterCantorMeasure {n : ℕ} (hn : 1 ≤ n) :
    0 < ⨅ k : {k : ℕ // 1 ≤ k},
      ⨅ l : cantorApproxSpectrumFin n k.1,
        ‖MeasureTheory.fourierMeasure quarterCantorMeasure
          (((4 : ℝ) ^ (n + k.1 + 1))⁻¹ • l.1)‖ ^ 2 := by
  have hε : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  set c : ℝ := (∏' j : ℕ, Real.cos ((1 / 4 : ℝ) ^ j)) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (MeasureTheory.tprod_cos_pow_pos hε)
  have hne_l : ∀ k : {k : ℕ // 1 ≤ k}, Nonempty (cantorApproxSpectrumFin n k.1) := fun k ↦
    ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k.1 (fun _ ↦ false) : ℝ)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have hinner_ge : ∀ k : {k : ℕ // 1 ≤ k},
      c ≤ ⨅ l : cantorApproxSpectrumFin n k.1,
        ‖MeasureTheory.fourierMeasure quarterCantorMeasure
          (((4 : ℝ) ^ (n + k.1 + 1))⁻¹ • l.1)‖ ^ 2 := fun k ↦ by
    have : Nonempty (cantorApproxSpectrumFin n k.1) := hne_l k
    refine le_ciInf fun l ↦ ?_
    obtain ⟨h0, hlt⟩ := cantorApproxSpectrumFin_div_pow_lt_three_eighths hn k.2 l.2
    have hcoord :
        |((((4 : ℝ) ^ (n + k.1 + 1))⁻¹ • l.1) : EuclideanSpace ℝ (Fin 1)) 0| ≤ 7 / 16 := by
      rw [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, abs_of_nonneg h0]
      linarith
    exact tprod_cos_quarter_pow_sq_le_norm_fourierMeasure_sq hcoord
  exact hc_pos.trans_le (le_ciInf hinner_ge)


end Example44

end Papers.arxiv_2607_01500
