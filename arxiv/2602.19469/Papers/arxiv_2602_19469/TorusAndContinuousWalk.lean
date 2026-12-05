module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2602_19469.CirculantWalk
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Density

/-!
# Torus Random Walks and Continuous-Time Processes

Formalizes Proposition `torusprop` and Subsection `ctstime` of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`.

## Main declarations

- `torusCharFun`, `torusWalkKernel`, `torusMarkovOp`: characteristic function, shift-invariant
  Markov kernel, and transition operator on `UnitAddTorus (Fin d)`.
- `torusWalk_eigenfunction`, `torusWalkKernel_invariant_volume`,
  `torusKernel_eq_torusWalkKernel_of_eigenfunction`: Proposition `torusprop` forward eigenfunction
  and Haar stationarity statements plus kernel converse via Fourier density.
- `torusConvPow`, `torusPoissonMeasure`, `isProbabilityMeasure_torusPoissonMeasure`,
  `integral_mFourier_torusPoissonMeasure`: iterated torus walk convolution powers and the
  Poisson-embedded continuous-time torus transition measure.
- `poissonTransition`, `poissonTransition_eq_exp_generator`, `poissonTransition_spectral`,
  `levyRateMatrix`, `levyRateMatrix_isMarkovGenerator`, `exp_levyRateMatrix_eq_circulant`,
  `levyKhintchine_eigenvalue_limit`: finite-state Poisson embedding and generator (`ctstime`).
- `wrapUnitAddTorus`, `unitCube`, `torusLevyIntegrand`, `torusLevyExponent`,
  `norm_torusLevyIntegrand_le`, `integrable_torusLevyIntegrand`,
  `torus_levyKhintchine_eigenvalue_limit`, `torus_levyKhintchine_witness`: continuous-time torus
  Lévy–Khintchine limit (`GaussianCircle21SPARevision.tex:397-407`).

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 280–286 and
  lines 363–407.

## Formalization notes

- Line 280 (`torusprop`) indexes eigenvectors over $\mathbb{N}^d$ instead of $\mathbb{Z}^d$.
- Lines 389–395 (`ctstime`, bullet 1) include a spurious $\exp(\tau \int \cdots)$ in the rate
  matrix $Q_{xy}$; formalized as the true generator `levyRateMatrix` generating `exp (τ • Q)`.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix ProbabilityTheory ENNReal

@[expose] public section

/-- Characteristic function $\rho_{\mathfrak{r}} = \int_{\mathbb{T}^d}
e^{2\pi i \mathfrak{v} \cdot \mathfrak{r}} \, d\mu(\mathfrak{v})$ of a wrapped probability
measure $\mu$ on `UnitAddTorus (Fin d)`. -/
noncomputable def torusCharFun {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    (r : Fin d → ℤ) : ℂ :=
  ∫ v : UnitAddTorus (Fin d), UnitAddTorus.mFourier r v ∂μ

lemma torusCharFun_def {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    (r : Fin d → ℤ) :
    torusCharFun μ r = ∫ v : UnitAddTorus (Fin d), UnitAddTorus.mFourier r v ∂μ := rfl

/-- Shift-invariant Markov kernel $\kappa_\mu(\mathfrak{a})$ pushing $\mu$ by
$(\mathfrak{a} + \cdot)$ for a wrapped random walk on `UnitAddTorus (Fin d)`. -/
noncomputable def torusWalkKernel {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) :
    ProbabilityTheory.Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) :=
  (ProbabilityTheory.Kernel.deterministic
    (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ p.1 + p.2)
    measurable_add).comp
    (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const (UnitAddTorus (Fin d)) μ)

/-- Shift-invariant Markov transition operator $(P_\mu f)(\mathfrak{a}) =
\int_{\mathbb{T}^d} f(\mathfrak{a} + \mathfrak{v}) \, d\mu(\mathfrak{v})$ on
`UnitAddTorus (Fin d)`. -/
noncomputable def torusMarkovOp {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    (f : UnitAddTorus (Fin d) → ℂ) (a : UnitAddTorus (Fin d)) : ℂ :=
  ∫ v : UnitAddTorus (Fin d), f (a + v) ∂μ

lemma torusMarkovOp_def {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    (f : UnitAddTorus (Fin d) → ℂ) (a : UnitAddTorus (Fin d)) :
    torusMarkovOp μ f a = ∫ v : UnitAddTorus (Fin d), f (a + v) ∂μ := rfl

end

public section

lemma torusWalkKernel_apply {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ] (a : UnitAddTorus (Fin d)) :
    torusWalkKernel μ a = μ.map (a + ·) := by
  rw [torusWalkKernel]
  ext s hs
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hs, ProbabilityTheory.Kernel.prod_apply]
  simp only [ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply]
  rw [MeasureTheory.Measure.map_apply (measurable_const_add a) hs]
  have hm_ind : Measurable (s.indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hdet : ∀ p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d),
      (ProbabilityTheory.Kernel.deterministic
        (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ q.1 + q.2)
        measurable_add p) s = s.indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞) (p.1 + p.2) :=
    fun p ↦ ProbabilityTheory.Kernel.deterministic_apply' measurable_add p hs
  simp_rw [hdet]
  have hm_pair : Measurable fun b : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      s.indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞) (b.1 + b.2) :=
    hm_ind.comp measurable_add
  rw [MeasureTheory.lintegral_prod _ hm_pair.aemeasurable]
  have hind : (fun y ↦ s.indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞) (a + y)) =
      ((a + ·) ⁻¹' s).indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞) := rfl
  rw [MeasureTheory.lintegral_dirac' a hm_pair.lintegral_prod_right', hind]
  exact MeasureTheory.lintegral_indicator_one (measurable_const_add a hs)

scoped instance instIsMarkovKernel_torusWalkKernel {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ProbabilityTheory.IsMarkovKernel (torusWalkKernel μ) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel
    ((ProbabilityTheory.Kernel.deterministic
      (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ p.1 + p.2)
      measurable_add).comp
      (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const (UnitAddTorus (Fin d)) μ)))

/-- **Proposition `torusprop` (forward, `GaussianCircle21SPARevision.tex:280-286`)**: every
Fourier character `UnitAddTorus.mFourier r` is an eigenfunction of the torus random walk with
eigenvalue $\rho_{\mathfrak{r}} = \mathbb{E}[e^{2\pi i \mathfrak{V} \cdot \mathfrak{r}}]$. -/
theorem torusWalk_eigenfunction {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)) :
    torusMarkovOp μ (UnitAddTorus.mFourier r) a =
      torusCharFun μ r * UnitAddTorus.mFourier r a := by
  rw [torusMarkovOp_def, torusCharFun_def]
  simp_rw [UnitAddTorus.mFourier_apply_add, mul_comm (UnitAddTorus.mFourier r a)]
  exact MeasureTheory.integral_mul_const (UnitAddTorus.mFourier r a)
    (fun v ↦ UnitAddTorus.mFourier r v)

/-- Haar measure (`volume`) on `UnitAddTorus (Fin d)` is stationary for any shift-invariant
torus walk (Proposition `torusprop`, `GaussianCircle21SPARevision.tex:280-286`). -/
theorem torusWalkKernel_invariant_volume {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    (torusWalkKernel μ).Invariant
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin d))) := by
  rw [ProbabilityTheory.Kernel.Invariant]
  ext s hs
  rw [MeasureTheory.Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _)]
  simp_rw [torusWalkKernel_apply, MeasureTheory.Measure.map_apply (measurable_const_add _) hs]
  have hswap : ∫⁻ a : UnitAddTorus (Fin d), μ ((fun x ↦ a + x) ⁻¹' s) ∂MeasureTheory.volume =
      ∫⁻ v : UnitAddTorus (Fin d),
        MeasureTheory.volume {a : UnitAddTorus (Fin d) | a + v ∈ s} ∂μ := by
    have hm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2) :=
      (measurable_const.indicator hs).comp measurable_add
    have h1 : ∀ a, μ ((fun x ↦ a + x) ⁻¹' s) =
        ∫⁻ v, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + v) ∂μ := by
      intro a
      have hind : (fun v ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + v)) =
          ((fun x ↦ a + x) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
      rw [hind, MeasureTheory.lintegral_indicator (μ := μ) (measurable_const_add a hs)]
      simp
    have h2 : ∀ v, MeasureTheory.volume {a : UnitAddTorus (Fin d) | a + v ∈ s} =
        ∫⁻ a, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + v) ∂MeasureTheory.volume := by
      intro v
      have hind : (fun a ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + v)) =
          {a : UnitAddTorus (Fin d) | a + v ∈ s}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
      rw [hind, MeasureTheory.lintegral_indicator (μ := MeasureTheory.volume)
        (s := {a : UnitAddTorus (Fin d) | a + v ∈ s}) (measurable_add_const v hs)]
      simp
    simp_rw [h1, h2]
    exact MeasureTheory.lintegral_lintegral_swap hm.aemeasurable
  rw [hswap]
  have hinv : ∀ v : UnitAddTorus (Fin d),
      MeasureTheory.volume {a : UnitAddTorus (Fin d) | a + v ∈ s} = MeasureTheory.volume s := by
    intro v
    change MeasureTheory.volume (Set.preimage (· + v) s) = MeasureTheory.volume s
    exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume v s
  simp_rw [hinv, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

/-- **Proposition `torusprop` (kernel converse, `GaussianCircle21SPARevision.tex:280-286`)**:
any Markov kernel on `UnitAddTorus (Fin d)` having every Fourier character `mFourier r` as an
eigenfunction with eigenvalue `ρ r` equals `torusWalkKernel (κ 0)`, with
`ρ r = torusCharFun (κ 0) r`, and preserves Haar measure `volume`. -/
theorem torusKernel_eq_torusWalkKernel_of_eigenfunction {d : ℕ}
    (κ : ProbabilityTheory.Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)))
    [ProbabilityTheory.IsMarkovKernel κ]
    (ρ : (Fin d → ℤ) → ℂ)
    (heig : ∀ (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)),
      ∫ b, UnitAddTorus.mFourier r b ∂(κ a) = ρ r * UnitAddTorus.mFourier r a) :
    κ = torusWalkKernel (κ 0) ∧
      (∀ r, ρ r = torusCharFun (κ 0) r) ∧
      κ.Invariant (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin d))) := by
  have hρ : ∀ r, ρ r = torusCharFun (κ 0) r := by
    intro r
    have h0 := heig r 0
    have hm0 : UnitAddTorus.mFourier r 0 = 1 := by
      simp [UnitAddTorus.mFourier]
    rw [hm0, mul_one] at h0
    rw [torusCharFun_def, h0]
  have hκ : κ = torusWalkKernel (κ 0) := by
    ext a s hs
    have hmeas : κ a = torusWalkKernel (κ 0) a := by
      have hint_char : ∀ r : Fin d → ℤ,
          ∫ b, UnitAddTorus.mFourier r b ∂(κ a) =
            ∫ b, UnitAddTorus.mFourier r b ∂(torusWalkKernel (κ 0) a) := by
        intro r
        rw [heig r a, hρ r, torusWalkKernel_apply,
          MeasureTheory.integral_map (measurable_const_add a).aemeasurable
            (UnitAddTorus.mFourier r).continuous.aestronglyMeasurable]
        simpa [torusMarkovOp_def] using (torusWalk_eigenfunction (κ 0) r a).symm
      have hint_elem : ∀ (r : Fin d → ℤ) (c : ℂ)
          (ν : MeasureTheory.Measure (UnitAddTorus (Fin d)))
          [MeasureTheory.IsProbabilityMeasure ν],
          MeasureTheory.Integrable (fun b ↦ c * UnitAddTorus.mFourier r b) ν := by
        intro r c ν _
        have hcont : Continuous (fun b ↦ c * UnitAddTorus.mFourier r b) :=
          continuous_const.mul (UnitAddTorus.mFourier r).continuous
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_sum : ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
          (ν : MeasureTheory.Measure (UnitAddTorus (Fin d)))
          [MeasureTheory.IsProbabilityMeasure ν],
          ∫ b, (∑ r ∈ S, c r * UnitAddTorus.mFourier r b) ∂ν =
            ∑ r ∈ S, c r * ∫ b, UnitAddTorus.mFourier r b ∂ν := by
        intro S c ν _
        classical
        have hint_fin : ∀ T : Finset (Fin d → ℤ),
            MeasureTheory.Integrable (fun b ↦ ∑ u ∈ T, c u * UnitAddTorus.mFourier u b) ν := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert u S' hu ih2 =>
            simp_rw [Finset.sum_insert hu]
            exact (hint_elem u (c u) ν).add ih2
        induction S using Finset.induction_on with
        | empty => simp
        | insert r S hr ih =>
          simp_rw [Finset.sum_insert hr]
          rw [MeasureTheory.integral_add (hint_elem r (c r) ν) (hint_fin S),
            MeasureTheory.integral_const_mul, ih]
      have hint_span : ∀ g ∈ Submodule.span ℂ
          (Set.range (UnitAddTorus.mFourier (d := Fin d))),
          ∫ b, g b ∂(κ a) = ∫ b, g b ∂(torusWalkKernel (κ 0) a) := by
        intro g hg
        obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
        have heval : ∀ b, (c.sum fun i a ↦ a • UnitAddTorus.mFourier i) b =
            ∑ r ∈ c.support, c r * UnitAddTorus.mFourier r b := by
          intro b
          simp [Finsupp.sum, ContinuousMap.sum_apply]
        simp_rw [heval]
        rw [hint_sum _ _ (κ a), hint_sum _ _ (torusWalkKernel (κ 0) a)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hint_char r]
      have hint_C : ∀ f : C(UnitAddTorus (Fin d), ℂ),
          ∫ b, f b ∂(κ a) = ∫ b, f b ∂(torusWalkKernel (κ 0) a) := by
        intro f
        refine eq_of_forall_dist_le fun ε hε ↦ ?_
        have hdense := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin d)
        have hf_mem : f ∈ closure (Submodule.span ℂ
            (Set.range (UnitAddTorus.mFourier (d := Fin d))) : Set _) := by
          change f ∈ (Submodule.span ℂ
            (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure
          rw [hdense]; trivial
        obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_mem (ε / 2) (half_pos hε)
        have hbound : ∀ (ν : MeasureTheory.Measure (UnitAddTorus (Fin d)))
            [MeasureTheory.IsProbabilityMeasure ν],
            ‖∫ b, f b ∂ν - ∫ b, g b ∂ν‖ ≤ ε / 2 := by
          intro ν _
          rw [← MeasureTheory.integral_sub
            (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          calc ‖∫ b, (f b - g b) ∂ν‖
              ≤ (ε / 2) * ν.real Set.univ :=
                MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b ↦
                  le_of_lt ((ContinuousMap.norm_lt_iff _ (half_pos hε)).mp
                    (dist_eq_norm f g ▸ hg_dist) b))
            _ = ε / 2 := by simp
        have h1 := hbound (κ a)
        have h2 := hbound (torusWalkKernel (κ 0) a)
        rw [hint_span g hg_mem] at h1
        calc dist (∫ b, f b ∂(κ a)) (∫ b, f b ∂(torusWalkKernel (κ 0) a))
            ≤ dist (∫ b, f b ∂(κ a)) (∫ b, g b ∂(torusWalkKernel (κ 0) a)) +
                dist (∫ b, g b ∂(torusWalkKernel (κ 0) a))
                  (∫ b, f b ∂(torusWalkKernel (κ 0) a)) := dist_triangle _ _ _
          _ = ‖∫ b, f b ∂(κ a) - ∫ b, g b ∂(torusWalkKernel (κ 0) a)‖ +
                ‖∫ b, f b ∂(torusWalkKernel (κ 0) a) -
                  ∫ b, g b ∂(torusWalkKernel (κ 0) a)‖ := by
              rw [dist_eq_norm, dist_comm (∫ b, g b ∂(torusWalkKernel (κ 0) a)), dist_eq_norm]
          _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
          _ = ε := add_halves ε
      refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
      have hC : ∫ b, (f b : ℂ) ∂(κ a) = ∫ b, (f b : ℂ) ∂(torusWalkKernel (κ 0) a) :=
        hint_C ⟨fun b ↦ (f b : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
      have hre := congrArg Complex.re hC
      rwa [integral_complex_ofReal, integral_complex_ofReal,
        Complex.ofReal_re, Complex.ofReal_re] at hre
    rw [hmeas]
  refine ⟨hκ, hρ, ?_⟩
  rw [hκ]
  exact torusWalkKernel_invariant_volume (κ 0)

/-- The $t$-step convolution power of a probability measure $\mu$ on `UnitAddTorus (Fin d)`
iterated via `torusWalkKernel μ` (`GaussianCircle21SPARevision.tex:280-286`, `430`). -/
noncomputable def torusConvPow {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) :
    ℕ → MeasureTheory.Measure (UnitAddTorus (Fin d))
  | 0 => MeasureTheory.Measure.dirac 0
  | t + 1 => (torusConvPow μ t).bind (torusWalkKernel μ)

lemma torusConvPow_zero {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) :
    torusConvPow μ 0 = MeasureTheory.Measure.dirac 0 := (rfl)

lemma torusConvPow_succ {d : ℕ} (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) (t : ℕ) :
    torusConvPow μ (t + 1) = (torusConvPow μ t).bind (torusWalkKernel μ) := (rfl)

scoped instance instIsProbabilityMeasure_torusConvPow {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) [MeasureTheory.IsProbabilityMeasure μ]
    (t : ℕ) :
    MeasureTheory.IsProbabilityMeasure (torusConvPow μ t) := by
  induction t with
  | zero => rw [torusConvPow_zero]; infer_instance
  | succ t ih =>
    rw [torusConvPow_succ]
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.bind_apply MeasurableSet.univ
      (torusWalkKernel μ).measurable.aemeasurable]
    simp

lemma integral_mFourier_torusConvPow {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) [MeasureTheory.IsProbabilityMeasure μ]
    (r : Fin d → ℤ) (t : ℕ) :
    ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b ∂(torusConvPow μ t) =
      (torusCharFun μ r) ^ t := by
  induction t with
  | zero =>
    rw [torusConvPow_zero, MeasureTheory.integral_dirac, pow_zero]
    simp [UnitAddTorus.mFourier]
  | succ t ih =>
    rw [torusConvPow_succ]
    have hint : MeasureTheory.Integrable (fun b : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier r b)
        ((torusConvPow μ t).bind (torusWalkKernel μ)) :=
      (UnitAddTorus.mFourier r).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.Measure.integral_bind (torusWalkKernel μ).measurable.aemeasurable hint]
    have hinner : ∀ x : UnitAddTorus (Fin d),
        ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b ∂(torusWalkKernel μ x) =
          torusCharFun μ r * UnitAddTorus.mFourier r x := fun x ↦ by
      rw [torusWalkKernel_apply, MeasureTheory.integral_map (measurable_const_add x).aemeasurable
        (UnitAddTorus.mFourier r).continuous.aestronglyMeasurable]
      simpa [torusMarkovOp_def] using torusWalk_eigenfunction μ r x
    simp_rw [hinner, MeasureTheory.integral_const_mul, ih, pow_succ']

/-- Poisson-embedded continuous-time torus transition measure at time $\tau \ge 0$ with jump rate
$\lambda \ge 0$ starting at $a \in \mathbb{T}^d$
(`GaussianCircle21SPARevision.tex:363-370`, `ctstime`). -/
noncomputable def torusPoissonMeasure {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) (lam τ : ℝ)
    (a : UnitAddTorus (Fin d)) : MeasureTheory.Measure (UnitAddTorus (Fin d)) :=
  MeasureTheory.Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ))) •
      ((torusConvPow μ k).map (a + ·))

lemma torusPoissonMeasure_def {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) (lam τ : ℝ)
    (a : UnitAddTorus (Fin d)) :
    torusPoissonMeasure μ lam τ a = MeasureTheory.Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ))) •
        ((torusConvPow μ k).map (a + ·)) := by
  rw [torusPoissonMeasure]

/-- `torusPoissonMeasure μ lam τ a` is a probability measure whenever `μ` is a probability
measure and `0 ≤ lam`, `0 ≤ τ`. -/
theorem isProbabilityMeasure_torusPoissonMeasure {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) [MeasureTheory.IsProbabilityMeasure μ]
    {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (a : UnitAddTorus (Fin d)) :
    MeasureTheory.IsProbabilityMeasure (torusPoissonMeasure μ lam τ a) := by
  refine ⟨?_⟩
  rw [torusPoissonMeasure_def, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ))) •
        ((torusConvPow μ k).map (a + ·))) Set.univ =
        ENNReal.ofReal (Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ))) := fun k ↦ by
    rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply (measurable_const_add a) MeasurableSet.univ,
      Set.preimage_univ, MeasureTheory.measure_univ, mul_one]
  simp_rw [hterm]
  have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ)) := fun k ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg hlam hτ) k) (Nat.cast_nonneg _))
  have hsum : HasSum
      (fun k : ℕ ↦ Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ))) 1 := by
    have hbase := (NormedSpace.expSeries_div_hasSum_exp (lam * τ)).mul_left (Real.exp (-lam * τ))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at hbase
    simpa [neg_mul] using hbase
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Spectral action of the Poisson-embedded continuous-time torus walk on Fourier characters
(`GaussianCircle21SPARevision.tex:363-372`, `ctstime`):
$\int_{\mathbb{T}^d} e^{2\pi i b \cdot r}\, d\mathcal{P}_\tau^{\mathbb{T}^d}(a, db) =
\exp(-\lambda \tau (1 - \rho_r)) e^{2\pi i a \cdot r}$. -/
theorem integral_mFourier_torusPoissonMeasure {d : ℕ}
    (μ : MeasureTheory.Measure (UnitAddTorus (Fin d))) [MeasureTheory.IsProbabilityMeasure μ]
    {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)) :
    ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b
        ∂(torusPoissonMeasure μ lam τ a) =
      Complex.exp (-(lam : ℂ) * (τ : ℂ) * (1 - torusCharFun μ r)) *
        UnitAddTorus.mFourier r a := by
  have : MeasureTheory.IsProbabilityMeasure (torusPoissonMeasure μ lam τ a) :=
    isProbabilityMeasure_torusPoissonMeasure μ hlam hτ a
  have hint : MeasureTheory.Integrable
      (fun b : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier r b)
      (torusPoissonMeasure μ lam τ a) :=
    (UnitAddTorus.mFourier r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [torusPoissonMeasure_def] at hint ⊢
  rw [MeasureTheory.integral_sum_measure hint]
  have hterm : ∀ k : ℕ,
      ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b
          ∂(ENNReal.ofReal (Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ))) •
            ((torusConvPow μ k).map (a + ·))) =
        (Complex.exp (-(lam : ℂ) * (τ : ℂ)) *
          (((lam : ℂ) * (τ : ℂ) * torusCharFun μ r) ^ k / (k.factorial : ℂ))) *
          UnitAddTorus.mFourier r a := fun k ↦ by
    have hnn : 0 ≤ Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg hlam hτ) k) (Nat.cast_nonneg _))
    rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hnn, Complex.real_smul,
      MeasureTheory.integral_map (measurable_const_add a).aemeasurable
        (UnitAddTorus.mFourier r).continuous.aestronglyMeasurable]
    simp_rw [UnitAddTorus.mFourier_apply_add, mul_comm (UnitAddTorus.mFourier r a),
      MeasureTheory.integral_mul_const, integral_mFourier_torusConvPow]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow]
    push_cast
    ring
  simp_rw [hterm, tsum_mul_right, tsum_mul_left]
  have hexp : ∑' k : ℕ, ((lam : ℂ) * (τ : ℂ) * torusCharFun μ r) ^ k / (k.factorial : ℂ) =
      Complex.exp ((lam : ℂ) * (τ : ℂ) * torusCharFun μ r) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Complex.exp_add]
  congr 1
  ring_nf

/-- The Poisson-embedded transition matrix $\mathcal{P}_\tau(y \mid x; \lambda) = \sum_{k=0}^\infty
e^{-\lambda \tau} \frac{(\lambda \tau)^k}{k!} (P^k)_{xy}$
(`GaussianCircle21SPARevision.tex:367`, `ctstime`). -/
@[expose] noncomputable def poissonTransition {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (lam τ : ℝ) (x y : α) : ℝ :=
  ∑' k : ℕ, Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ)) * (P ^ k) x y

lemma poissonTransition_def {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (lam τ : ℝ) (x y : α) :
    poissonTransition P lam τ x y =
      ∑' k : ℕ, Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ)) * (P ^ k) x y :=
  rfl

private lemma isStochasticMatrix_pow {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) (k : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (P ^ k) := by
  have hP' := (ProbabilityTheory.isStochasticMatrix_iff P).mp hP
  induction k with
  | zero =>
    rw [pow_zero, ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ k ih =>
    have hih := (ProbabilityTheory.isStochasticMatrix_iff (P ^ k)).mp ih
    rw [pow_succ, ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hih.1 x z) (hP'.1 z y)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP'.2, mul_one, hih.2]

lemma summable_poissonTransition_term {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    (lam τ : ℝ) (x y : α) :
    Summable fun k : ℕ ↦
      Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ)) * (P ^ k) x y := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦
      Real.exp (-lam * τ) * (|lam * τ| ^ k / (k.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial |lam * τ|).mul_left _
  · intro k
    have hPk := (ProbabilityTheory.isStochasticMatrix_iff (P ^ k)).mp
      (isStochasticMatrix_pow hP k)
    have hnonneg : 0 ≤ (P ^ k) x y := hPk.1 x y
    have hle_one : (P ^ k) x y ≤ 1 := by
      calc (P ^ k) x y
          ≤ ∑ z : α, (P ^ k) x z :=
              Finset.single_le_sum (fun z _ ↦ hPk.1 x z) (Finset.mem_univ y)
        _ = 1 := hPk.2 x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_pow,
      Nat.abs_cast, abs_of_nonneg hnonneg]
    exact mul_le_of_le_one_right
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg (pow_nonneg (abs_nonneg _) _)
        (Nat.cast_nonneg _))) hle_one

/-- Matrix-semigroup identification: for `lam > 0`, `poissonTransition P lam τ x y` equals
the matrix exponential `NormedSpace.exp (τ • (lam • (P - 1))) x y`, whose generator
`lam • (P - 1)` is a Markov generator (`ctstime`). -/
theorem poissonTransition_eq_exp_generator {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) (x y : α) :
    (lam • (P - 1)).IsMarkovGenerator ∧
      poissonTransition P lam τ x y = NormedSpace.exp (τ • (lam • (P - 1))) x y := by
  have hP' := (ProbabilityTheory.isStochasticMatrix_iff P).mp hP
  have hgen : (lam • (P - 1)).IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [Matrix.isMetzler_iff_hasNonnegOffDiag]
      intro i j hij
      simp [hij, mul_nonneg hlam.le (hP'.1 i j)]
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hP'.2 i, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, sub_self, mul_zero]
  refine ⟨hgen, ?_⟩
  have hunif : Matrix.uniformizedChain (lam • (P - 1)) lam = P := by
    ext i j
    rw [Matrix.uniformizedChain_apply]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hlam.ne']
    ring
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply (lam • (P - 1)) hlam.ne' τ x y
  rw [hunif] at hsum
  rw [poissonTransition_def, ← hsum.tsum_eq]
  simp [neg_mul]

/-- Spectral expansion of the Poisson-embedded transition kernel with eigenvalues
$\exp(-\lambda \tau (1 - \rho_r))$ (`GaussianCircle21SPARevision.tex:367-371`, `ctstime`). -/
theorem poissonTransition_spectral {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP_eq : ∀ x y, circulantKernel ρ x y = (P x y : ℂ))
    (lam τ : ℝ) (x y : Fin d → ZMod q) :
    (poissonTransition P lam τ x y : ℂ) =
      circulantKernel (fun r ↦ Complex.exp (-(lam : ℂ) * (τ : ℂ) * (1 - ρ r))) x y := by
  have hsum := summable_poissonTransition_term hP_stoch lam τ x y
  rw [poissonTransition_def, Complex.ofReal_tsum]
  have hterm : ∀ k : ℕ,
      ((Real.exp (-lam * τ) * ((lam * τ) ^ k / (k.factorial : ℝ)) *
        (P ^ k) x y : ℝ) : ℂ) =
        (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
          Complex.exp (-(lam : ℂ) * (τ : ℂ)) *
            (((lam : ℂ) * (τ : ℂ) * ρ r) ^ k / (k.factorial : ℂ)) *
            rootOfUnityPow q (innerZMod (x - y) r) := by
    intro k
    push_cast
    rw [circulantMatrix_pow ρ P hP_eq k x y, circulantKernel_def]
    rw [← mul_assoc, mul_comm _ (1 / (q : ℂ) ^ d), mul_assoc, Finset.mul_sum]
    refine congrArg ((1 / (q : ℂ) ^ d) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, circulantKernel_def]
  congr 1
  have hsum_r : ∀ r : Fin d → ZMod q,
      Summable fun k : ℕ ↦
        Complex.exp (-(lam : ℂ) * (τ : ℂ)) *
          (((lam : ℂ) * (τ : ℂ) * ρ r) ^ k / (k.factorial : ℂ)) *
            rootOfUnityPow q (innerZMod (x - y) r) := by
    intro r
    exact ((NormedSpace.expSeries_div_summable ((lam : ℂ) * (τ : ℂ) * ρ r)).mul_left
      (Complex.exp (-(lam : ℂ) * (τ : ℂ)))).mul_right
      (rootOfUnityPow q (innerZMod (x - y) r))
  rw [Summable.tsum_finsetSum (fun r _ ↦ hsum_r r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tsum_mul_right, tsum_mul_left]
  have hexp : ∑' k : ℕ, ((lam : ℂ) * (τ : ℂ) * ρ r) ^ k / (k.factorial : ℂ) =
      Complex.exp ((lam : ℂ) * (τ : ℂ) * ρ r) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Complex.exp_add]
  congr 1
  ring_nf

/-- Continuous-time Lévy–Khintchine rate matrix $Q_{xy}$ on $\mathbb{Z}_q^d$ generated by jump
rates $\beta : (\mathrm{Fin}\ d \to \mathrm{ZMod}\ q) \to \mathbb{R}$, repairing the spurious
exponential in `GaussianCircle21SPARevision.tex:389-395`. -/
@[expose] noncomputable def levyRateMatrix {q d : ℕ} [NeZero q] (β : (Fin d → ZMod q) → ℝ) :
    Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ :=
  Matrix.of fun x y ↦ if x = y then -(∑ v ∈ Finset.univ.filter (· ≠ 0), β v) else β (y - x)

lemma levyRateMatrix_apply {q d : ℕ} [NeZero q] (β : (Fin d → ZMod q) → ℝ) (x y : Fin d → ZMod q) :
    levyRateMatrix β x y =
      if x = y then -(∑ v ∈ Finset.univ.filter (· ≠ 0), β v) else β (y - x) := rfl

/-- `levyRateMatrix β` is a Markov generator whenever jump rates `β v ≥ 0` on `v ≠ 0`, and
its circulant spectral representation has eigenvalues
$\psi_r = \sum_{v \neq 0} \beta(v) (\theta_1^{v \cdot r} - 1)$
(`GaussianCircle21SPARevision.tex:378-395`, `ctstime`). -/
theorem levyRateMatrix_isMarkovGenerator {q d : ℕ} [NeZero q]
    (β : (Fin d → ZMod q) → ℝ) (hβ : ∀ v ≠ 0, 0 ≤ β v) :
    (levyRateMatrix β).IsMarkovGenerator ∧
      ∀ x y, (levyRateMatrix β x y : ℂ) =
        circulantKernel (fun r ↦ ∑ v ∈ Finset.univ.filter (· ≠ 0),
          (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) x y := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isMarkovGenerator_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isMetzler_iff_hasNonnegOffDiag]
      intro x y hxy
      rw [levyRateMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      exact hβ (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
    · simp_rw [levyRateMatrix_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hself : (if x = x then -(∑ v ∈ Finset.univ.filter (· ≠ 0), β v) else β (x - x)) =
          -(∑ v ∈ Finset.univ.filter (· ≠ 0), β v) := by simp
      rw [hself]
      have hrest : ∑ y ∈ Finset.univ.erase x,
          (if x = y then -(∑ v ∈ Finset.univ.filter (· ≠ 0), β v) else β (y - x)) =
          ∑ v ∈ Finset.univ.filter (· ≠ 0), β v := by
        refine Finset.sum_bij (fun y _ ↦ y - x)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            sub_ne_zero.mpr (Finset.mem_erase.mp hy).1⟩)
          (fun y₁ _ y₂ _ heq ↦ sub_left_injective heq)
          (fun v hv ↦ ⟨v + x, Finset.mem_erase.mpr ⟨by
            intro h
            have : v = 0 := by simpa using congrArg (· - x) h
            exact (Finset.mem_filter.mp hv).2 this, Finset.mem_univ _⟩, by abel⟩)
          (fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1.symm])
      rw [hrest, neg_add_cancel]
  · intro x y
    let S : ℝ := ∑ v ∈ Finset.univ.filter (· ≠ 0), β v
    let p : (Fin d → ZMod q) → ℝ := fun v ↦ if v = 0 then -S else β v
    have hcirc := circulantKernel_of_charFuncZMod p x y
    have hchar : charFuncZMod p = fun r ↦ ∑ v ∈ Finset.univ.filter (· ≠ 0),
        (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1) := by
      ext r
      rw [charFuncZMod_def]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod q))]
      have hp0 : (p 0 : ℂ) * rootOfUnityPow q (innerZMod 0 r) = -(S : ℂ) := by
        simp [p, S]
      have herase : Finset.univ.erase (0 : Fin d → ZMod q) = Finset.univ.filter (· ≠ 0) := by
        ext v; simp [Finset.mem_erase, Finset.mem_filter]
      rw [hp0, herase]
      have hterm : ∀ v ∈ Finset.univ.filter (· ≠ (0 : Fin d → ZMod q)),
          (p v : ℂ) * rootOfUnityPow q (innerZMod v r) =
            (β v : ℂ) * rootOfUnityPow q (innerZMod v r) := by
        intro v hv
        simp [p, (Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hterm]
      have hS : (S : ℂ) = ∑ v ∈ Finset.univ.filter (· ≠ (0 : Fin d → ZMod q)), (β v : ℂ) := by
        simp [S]
      rw [hS, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hchar] at hcirc
    rw [hcirc, levyRateMatrix_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [p, S]
    · have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      simp [p, hxy, hyx]

/-- Continuous-time transition semigroup $\exp(\tau Q)$ equals the circulant kernel with
Lévy–Khintchine eigenvalues $\exp(\tau \psi_r)$
(`GaussianCircle21SPARevision.tex:378-395`, `ctstime`). -/
theorem exp_levyRateMatrix_eq_circulant {q d : ℕ} [NeZero q]
    (β : (Fin d → ZMod q) → ℝ) (hβ : ∀ v ≠ 0, 0 ≤ β v) (τ : ℝ)
    (x y : Fin d → ZMod q) :
    (NormedSpace.exp (τ • levyRateMatrix β) x y : ℂ) =
      circulantKernel (fun r ↦ Complex.exp ((τ : ℂ) *
        ∑ v ∈ Finset.univ.filter (· ≠ 0),
          (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1))) x y := by
  let S : ℝ := ∑ v ∈ Finset.univ.filter (· ≠ 0), β v
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun v hv ↦ hβ v (Finset.mem_filter.mp hv).2
  by_cases hS0 : S = 0
  · have hβ0 : ∀ v ≠ 0, β v = 0 := fun v hv ↦
      le_antisymm (hS0 ▸ Finset.single_le_sum (fun u hu ↦ hβ u (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)) (hβ v hv)
    have hQ0 : levyRateMatrix β = 0 := by
      ext a b
      rw [levyRateMatrix_apply]
      split_ifs with hab
      · simp [S, hS0]
      · exact hβ0 _ (sub_ne_zero.mpr (Ne.symm hab))
    rw [hQ0, smul_zero, NormedSpace.exp_zero, Matrix.one_apply]
    have hψ0 : ∀ r, (∑ v ∈ Finset.univ.filter (· ≠ 0),
        (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) = 0 := by
      intro r
      exact Finset.sum_eq_zero fun v hv ↦ by simp [hβ0 v (Finset.mem_filter.mp hv).2]
    simp_rw [hψ0, mul_zero, Complex.exp_zero]
    rw [circulantKernel_def]
    simp only [one_mul]
    rw [@sum_rootOfUnity_inner_eq_ite q d _]
    have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, sub_self, Complex.ofReal_one]
      field_simp [hq]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp [hxy, hne]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ :=
      Matrix.uniformizedChain (levyRateMatrix β) S
    have hP_stoch : ProbabilityTheory.IsStochasticMatrix P := by
      rw [ProbabilityTheory.isStochasticMatrix_iff]
      refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [P]
        rw [Matrix.uniformizedChain_apply, levyRateMatrix_apply]
        by_cases hab : a = b
        · subst hab
          simp [S, hS_pos.ne']
        · simp only [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hab, zero_add]
          exact mul_nonneg (inv_nonneg.mpr hS_nonneg) (hβ _ (sub_ne_zero.mpr (Ne.symm hab)))
      · dsimp only [P]
        simp_rw [Matrix.uniformizedChain_apply, Matrix.one_apply, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have hrow := (levyRateMatrix_isMarkovGenerator β hβ).1.row_sum a
        simp [hrow]
    have hQ_eq : levyRateMatrix β = S • (P - 1) := by
      ext a b
      dsimp only [P]
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.uniformizedChain_apply]
      simp [smul_eq_mul, hS_pos.ne']
    have hpois := (poissonTransition_eq_exp_generator hP_stoch hS_pos τ x y).2
    rw [← hQ_eq] at hpois
    rw [← hpois]
    have hP_eq : ∀ a b, circulantKernel (fun r ↦ 1 + (S : ℂ)⁻¹ *
        ∑ v ∈ Finset.univ.filter (· ≠ 0),
          (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) a b = (P a b : ℂ) := by
      intro a b
      have hQ_spec := (levyRateMatrix_isMarkovGenerator β hβ).2 a b
      have hPab : (P a b : ℂ) = ((1 : Matrix _ _ ℝ) a b : ℂ) +
          (S : ℂ)⁻¹ * (levyRateMatrix β a b : ℂ) := by
        dsimp only [P]
        rw [Matrix.uniformizedChain_apply]
        push_cast
        rfl
      have h1c : ((1 : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ) a b : ℂ) =
          circulantKernel (fun _ ↦ (1 : ℂ)) a b := by
        have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
        rw [circulantKernel_def]
        simp only [one_mul]
        rw [@sum_rootOfUnity_inner_eq_ite q d _]
        by_cases hab : a = b
        · subst hab
          simp [hq]
        · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
          simp [hab, hne]
      rw [hPab, hQ_spec, h1c, circulantKernel_def, circulantKernel_def, circulantKernel_def]
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      have hpull : (1 / (q : ℂ) ^ d) *
          (∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod (a - b) r) +
            ∑ r : Fin d → ZMod q, (S : ℂ)⁻¹ *
              (∑ v ∈ Finset.univ.filter (· ≠ 0),
                (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) *
                rootOfUnityPow q (innerZMod (a - b) r)) =
          (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod (a - b) r) +
            (S : ℂ)⁻¹ * ((1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
              (∑ v ∈ Finset.univ.filter (· ≠ 0),
                (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) *
                rootOfUnityPow q (innerZMod (a - b) r)) := by
        rw [mul_add]
        congr 1
        simp_rw [mul_assoc (S : ℂ)⁻¹, ← Finset.mul_sum]
        ring
      exact hpull
    rw [poissonTransition_spectral _ P hP_stoch hP_eq S τ x y]
    congr 1
    ext r
    congr 1
    have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    field_simp [hSc]
    ring

/-- Continuous-time Lévy–Khintchine eigenvalue limit as $\lambda_n \to \infty$ when
$\lambda_n (1 - \rho_n) \to \psi$ (`GaussianCircle21SPARevision.tex:371-387`, `ctstime`). -/
theorem levyKhintchine_eigenvalue_limit
    {lam : ℕ → ℝ} {ρ : ℕ → ℂ} {ψ : ℂ} (τ : ℝ)
    (hlim : Filter.Tendsto (fun n ↦ (lam n : ℂ) * (1 - ρ n)) Filter.atTop (nhds ψ)) :
    Filter.Tendsto
      (fun n ↦ Complex.exp (-(lam n : ℂ) * (τ : ℂ) * (1 - ρ n)))
      Filter.atTop
      (nhds (Complex.exp (-(τ : ℂ) * ψ))) := by
  have harg : Filter.Tendsto
      (fun n ↦ -(lam n : ℂ) * (τ : ℂ) * (1 - ρ n))
      Filter.atTop
      (nhds (-(τ : ℂ) * ψ)) := by
    have hmul := hlim.const_mul (-(τ : ℂ))
    refine hmul.congr fun n ↦ ?_
    ring
  exact Complex.continuous_exp.continuousAt.tendsto.comp harg

/-- Wrapping map $\mathbb{R}^d \to \mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ sending $\xi$ to
$(\xi_k \bmod 1)_{k=1}^d$ (`GaussianCircle21SPARevision.tex:284`, `397-407`). -/
noncomputable def wrapUnitAddTorus (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) :=
  fun k ↦ ((ξ k : ℝ) : UnitAddCircle)

lemma wrapUnitAddTorus_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    wrapUnitAddTorus d ξ k = ((ξ k : ℝ) : UnitAddCircle) := by
  rw [wrapUnitAddTorus]

lemma continuous_wrapUnitAddTorus (d : ℕ) : Continuous (wrapUnitAddTorus d) := by
  rw [show wrapUnitAddTorus d = fun ξ k ↦ ((ξ k : ℝ) : UnitAddCircle) from by
    ext ξ k; exact wrapUnitAddTorus_apply d ξ k]
  exact continuous_pi fun k ↦
    continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)

/-- The closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$
(`GaussianCircle21SPARevision.tex:401`). -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ k, ξ k ∈ Set.Icc (0 : ℝ) 1}

lemma mem_unitCube {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ξ ∈ unitCube d ↔ ∀ k, ξ k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube]
  rfl

/-- Integrand $\xi \mapsto (e^{2\pi i \xi \cdot r} - 1) / \|\xi\|$ (set to $0$ at $\xi = 0$) in
the continuous-time torus Lévy–Khintchine exponent
(`GaussianCircle21SPARevision.tex:401-405`). -/
noncomputable def torusLevyIntegrand {d : ℕ} (r : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ξ = 0 then 0
  else (Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ)) - 1) /
    (‖ξ‖ : ℂ)

lemma torusLevyIntegrand_zero {d : ℕ} (r : Fin d → ℤ) :
    torusLevyIntegrand r 0 = 0 := by
  rw [torusLevyIntegrand, ite_eq_left_iff.mpr (by simp)]

lemma torusLevyIntegrand_of_ne_zero {d : ℕ} (r : Fin d → ℤ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ≠ 0) :
    torusLevyIntegrand r ξ =
      (Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ)) - 1) /
        (‖ξ‖ : ℂ) := by
  rw [torusLevyIntegrand, ite_eq_right_iff.mpr fun h ↦ absurd h hξ]

/-- Continuous-time torus Lévy–Khintchine exponent
$\psi_r = \int_{[0,1]^d} \frac{e^{2\pi i \xi \cdot r} - 1}{\|\xi\|} \, \beta(d\xi)$
(`GaussianCircle21SPARevision.tex:401-405`). -/
noncomputable def torusLevyExponent (d : ℕ)
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (r : Fin d → ℤ) : ℂ :=
  ∫ ξ in unitCube d, torusLevyIntegrand r ξ ∂β

lemma torusLevyExponent_def (d : ℕ)
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (r : Fin d → ℤ) :
    torusLevyExponent d β r = ∫ ξ in unitCube d, torusLevyIntegrand r ξ ∂β := by
  rw [torusLevyExponent]

lemma torusLevyExponent_eq_integral_of_compl_zero {d : ℕ}
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (hβ_supp : β (unitCube d)ᶜ = 0) (r : Fin d → ℤ) :
    torusLevyExponent d β r = ∫ ξ, torusLevyIntegrand r ξ ∂β := by
  rw [torusLevyExponent_def,
    MeasureTheory.Measure.restrict_eq_self_of_ae_mem (MeasureTheory.ae_iff.mpr hβ_supp)]

/-- Uniform bound $\| \mathrm{torusLevyIntegrand}\ r\ \xi \| \le 2\pi \|r\|_2$. -/
theorem norm_torusLevyIntegrand_le {d : ℕ} (r : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖torusLevyIntegrand r ξ‖ ≤ 2 * Real.pi * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖ := by
  by_cases hξ : ξ = 0
  · rw [hξ, torusLevyIntegrand_zero, norm_zero]
    positivity
  · rw [torusLevyIntegrand_of_ne_zero r hξ, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg ξ)]
    have hθ : 2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ) =
        Complex.I * ((2 * Real.pi * ∑ k : Fin d, ξ k * (r k : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hθ]
    have hnum : ‖Complex.exp
        (Complex.I * ((2 * Real.pi * ∑ k : Fin d, ξ k * (r k : ℝ) : ℝ) : ℂ)) - 1‖ ≤
        2 * Real.pi * (‖ξ‖ * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖) := by
      calc ‖Complex.exp
            (Complex.I * ((2 * Real.pi * ∑ k : Fin d, ξ k * (r k : ℝ) : ℝ) : ℂ)) - 1‖
          ≤ ‖2 * Real.pi * ∑ k : Fin d, ξ k * (r k : ℝ)‖ :=
            Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |∑ k : Fin d, ξ k * (r k : ℝ)| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
        _ = 2 * Real.pi * |@inner ℝ _ _ ξ (WithLp.toLp 2 (fun k ↦ (r k : ℝ)))| := by
            congr 2
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [mul_comm]
        _ ≤ 2 * Real.pi * (‖ξ‖ * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖) := by
            gcongr
            exact abs_real_inner_le_norm ξ (WithLp.toLp 2 (fun k ↦ (r k : ℝ)))
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [div_le_iff₀ hpos]
    calc ‖Complex.exp
          (Complex.I * ((2 * Real.pi * ∑ k : Fin d, ξ k * (r k : ℝ) : ℝ) : ℂ)) - 1‖
        ≤ 2 * Real.pi * (‖ξ‖ * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖) := hnum
      _ = 2 * Real.pi * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖ * ‖ξ‖ := by ring

lemma measurable_torusLevyIntegrand {d : ℕ} (r : Fin d → ℤ) :
    Measurable (torusLevyIntegrand r) := by
  rw [show torusLevyIntegrand r = fun ξ ↦ if ξ = 0 then (0 : ℂ)
      else (Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ)) - 1) /
        (‖ξ‖ : ℂ) from funext fun ξ ↦ by
    by_cases hξ : ξ = 0
    · simp [hξ, torusLevyIntegrand_zero]
    · simp [hξ, torusLevyIntegrand_of_ne_zero r hξ]]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hsum : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ) := by
    fun_prop
  have hnum : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ)) - 1 :=
    (Complex.continuous_exp.comp (continuous_const.mul hsum)).sub continuous_const
  exact hnum.measurable.div (Complex.continuous_ofReal.comp continuous_norm).measurable

/-- `torusLevyIntegrand r` is integrable with respect to any finite measure `β`. -/
theorem integrable_torusLevyIntegrand {d : ℕ}
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure β] (r : Fin d → ℤ) :
    MeasureTheory.Integrable (torusLevyIntegrand r) β :=
  MeasureTheory.Integrable.of_bound
    (measurable_torusLevyIntegrand r).aestronglyMeasurable
    (2 * Real.pi * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖)
    (Filter.Eventually.of_forall (norm_torusLevyIntegrand_le r))

private lemma norm_smul_torusLevyIntegrand {d : ℕ} (r : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ • torusLevyIntegrand r ξ =
      Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ)) - 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ, torusLevyIntegrand_zero]
  · rw [torusLevyIntegrand_of_ne_zero r hξ, Complex.real_smul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ))]

private lemma torusCharFun_sub_one_eq_integral {d : ℕ}
    {lam : ℝ} (hlam : 0 < lam)
    (μtilde : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μtilde]
    (r : Fin d → ℤ) :
    (lam : ℂ) * (torusCharFun (μtilde.map (wrapUnitAddTorus d)) r - 1) =
      ∫ ξ, torusLevyIntegrand r ξ ∂(ENNReal.ofReal lam •
        (μtilde.withDensity fun ξ ↦ ENNReal.ofReal ‖ξ‖)) := by
  have hchar : torusCharFun (μtilde.map (wrapUnitAddTorus d)) r =
      ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ))
        ∂μtilde := by
    rw [torusCharFun_def, MeasureTheory.integral_map (continuous_wrapUnitAddTorus d).aemeasurable
      (UnitAddTorus.mFourier r).continuous.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hwrap : wrapUnitAddTorus d ξ = fun k ↦ ((ξ k : ℝ) : UnitAddCircle) :=
      funext (wrapUnitAddTorus_apply d ξ)
    dsimp only
    rw [hwrap, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h1 : (1 : ℂ) = ∫ _ξ : EuclideanSpace ℝ (Fin d), (1 : ℂ) ∂μtilde := by
    simp
  have hint_exp : MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ))) μtilde := by
    refine MeasureTheory.Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · have hsum : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ) := by
        fun_prop
      exact (Complex.continuous_exp.comp (continuous_const.mul hsum)).aestronglyMeasurable
    · rw [show 2 * Real.pi * Complex.I * ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ) =
          (((2 * Real.pi * ∑ k : Fin d, ξ k * (r k : ℝ) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hchar, h1, ← MeasureTheory.integral_sub hint_exp (MeasureTheory.integrable_const 1)]
  have hnorm_smul : (∫ ξ, (Complex.exp (2 * Real.pi * Complex.I *
        ∑ k : Fin d, (ξ k : ℂ) * (r k : ℂ)) - 1) ∂μtilde) =
      ∫ ξ, ‖ξ‖ • torusLevyIntegrand r ξ ∂μtilde :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ξ ↦ (norm_smul_torusLevyIntegrand r ξ).symm)
  rw [hnorm_smul, ← TauCeti.Probability.integral_withDensity_ofReal
      continuous_norm.measurable.aemeasurable (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hlam.le, Complex.real_smul]

private noncomputable def levyCutoff {d : ℕ} (δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (max 0 ((‖ξ‖ - δ) / δ))

private lemma levyCutoff_nonneg {d : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ levyCutoff δ ξ := by
  rw [levyCutoff]
  exact le_min zero_le_one (le_max_left _ _)

private lemma levyCutoff_le_one {d : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    levyCutoff δ ξ ≤ 1 := by
  rw [levyCutoff]
  exact min_le_left _ _

private lemma continuous_levyCutoff {d : ℕ} (δ : ℝ) :
    Continuous (levyCutoff (d := d) δ) := by
  rw [show levyCutoff (d := d) δ = fun ξ ↦ min 1 (max 0 ((‖ξ‖ - δ) / δ)) from rfl]
  exact continuous_const.min
    (continuous_const.max ((continuous_norm.sub continuous_const).div_const δ))

private lemma levyCutoff_eq_zero_of_norm_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ δ) :
    levyCutoff δ ξ = 0 := by
  rw [levyCutoff]
  have hle : (‖ξ‖ - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hξ) hδ.le
  rw [max_eq_left hle, min_eq_right zero_le_one]

private lemma levyCutoff_eq_one_of_le_norm {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 2 * δ ≤ ‖ξ‖) :
    levyCutoff δ ξ = 1 := by
  rw [levyCutoff]
  have hge : 1 ≤ (‖ξ‖ - δ) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]

private lemma continuous_levyCutoff_mul_integrand {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (r : Fin d → ℤ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (levyCutoff δ ξ : ℂ) * torusLevyIntegrand r ξ := by
  rw [continuous_iff_continuousAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    have hconst : ContinuousAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) 0 :=
      continuousAt_const
    refine hconst.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp [levyCutoff_eq_zero_of_norm_le hδ hy.le]
  · have hsum : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ k : Fin d, (y k : ℂ) * (r k : ℂ) := by
      fun_prop
    have hnum : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (y k : ℂ) * (r k : ℂ)) - 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul hsum)).sub continuous_const
    have hcont_base : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        (levyCutoff δ y : ℂ) *
          ((Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (y k : ℂ) * (r k : ℂ)) - 1) /
            (‖y‖ : ℂ))) ξ :=
      (Complex.continuous_ofReal.comp (continuous_levyCutoff δ)).continuousAt.mul
        (hnum.continuousAt.div
          (Complex.continuous_ofReal.comp continuous_norm).continuousAt
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)))
    refine hcont_base.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hξ] with y hy
    rw [torusLevyIntegrand_of_ne_zero r hy]

private lemma tendsto_closedBall_zero_measure_real {d : ℕ}
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure β] (hβ_zero : β {0} = 0) :
    Filter.Tendsto
      (fun k : ℕ ↦ β.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((k : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ Metric.closedBall 0 (1 / ((k : ℝ) + 1))
  have hs : ∀ k, MeasureTheory.NullMeasurableSet (B k) β :=
    fun k ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hm : Antitone B := fun k₁ k₂ hk ↦
    Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hf : ∃ k, β (B k) ≠ ⊤ := ⟨0, MeasureTheory.measure_ne_top β _⟩
  have hinter : (⋂ k : ℕ, B k) = {0} := by
    ext ξ
    simp only [B, Set.mem_iInter, Metric.mem_closedBall, dist_zero_right, Set.mem_singleton_iff]
    refine ⟨fun h ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg ξ)),
      fun h k ↦ by rw [h, norm_zero]; positivity⟩
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat h
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hs hm hf
  rw [hinter, hβ_zero] at htend
  simpa only [MeasureTheory.measureReal_def, B, Function.comp_def, one_div,
    ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma integral_one_sub_levyCutoff_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure β] :
    ∫ ξ, (1 - levyCutoff δ ξ) ∂β ≤
      β.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * δ)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * δ)
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hle : ∀ ξ, 1 - levyCutoff δ ξ ≤ S.indicator (fun _ ↦ (1 : ℝ)) ξ := fun ξ ↦ by
    by_cases hmem : ξ ∈ S
    · rw [Set.indicator_of_mem hmem]
      linarith [levyCutoff_nonneg δ ξ]
    · rw [Set.indicator_of_notMem hmem]
      simp only [S, Metric.mem_closedBall, dist_zero_right, not_le] at hmem
      rw [levyCutoff_eq_one_of_le_norm hδ hmem.le, sub_self]
  have hint_l : MeasureTheory.Integrable (fun ξ ↦ 1 - levyCutoff δ ξ) β :=
    (MeasureTheory.integrable_const 1).sub
      (MeasureTheory.Integrable.of_bound (continuous_levyCutoff δ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (levyCutoff_nonneg δ ξ)]
          exact levyCutoff_le_one δ ξ))
  have hint_r : MeasureTheory.Integrable (S.indicator fun _ ↦ (1 : ℝ)) β :=
    (MeasureTheory.integrable_const 1).indicator hS_meas
  calc ∫ ξ, (1 - levyCutoff δ ξ) ∂β
      ≤ ∫ ξ, S.indicator (fun _ ↦ (1 : ℝ)) ξ ∂β :=
        MeasureTheory.integral_mono hint_l hint_r hle
    _ = β.real S := by
        rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_one]

private lemma tendsto_integral_torusLevyIntegrand {d : ℕ}
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure β] (hβ_zero : β {0} = 0)
    (ν : ℕ → MeasureTheory.FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hconv : Filter.Tendsto ν Filter.atTop (nhds ⟨β, inferInstance⟩))
    (r : Fin d → ℤ) :
    Filter.Tendsto
      (fun n ↦ ∫ ξ,
        torusLevyIntegrand r ξ ∂(ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))))
      Filter.atTop (nhds (∫ ξ, torusLevyIntegrand r ξ ∂β)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 2 * Real.pi * ‖WithLp.toLp 2 (fun k ↦ (r k : ℝ))‖
  have hM_nonneg : 0 ≤ M := by positivity
  have hM1_pos : 0 < M + 1 := by linarith
  have hball := tendsto_closedBall_zero_measure_real β hβ_zero
  rw [Metric.tendsto_atTop] at hball
  obtain ⟨k, hk⟩ := hball (ε / (4 * (M + 1))) (by positivity)
  have hk_lt : β.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / ((k : ℝ) + 1))) <
      ε / (4 * (M + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg MeasureTheory.measureReal_nonneg] using hk k le_rfl
  let δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ = 1 / ((k : ℝ) + 1) := by
    have hkn : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [δ]
    field_simp [hkn]
  have hint_rem_β_lt : (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂β < ε / 4 := by
    have h1 := integral_one_sub_levyCutoff_le hδ β
    rw [h2δ] at h1
    have h2 : (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂β < (M + 1) * (ε / (4 * (M + 1))) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hk_lt) hM1_pos
    calc (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂β
        < (M + 1) * (ε / (4 * (M + 1))) := h2
      _ = ε / 4 := by field_simp [hM1_pos.ne']
  let g_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ ↦ (levyCutoff δ ξ : ℂ) * torusLevyIntegrand r ξ)
      (continuous_levyCutoff_mul_integrand hδ r) M fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (levyCutoff_nonneg δ ξ)]
        calc levyCutoff δ ξ * ‖torusLevyIntegrand r ξ‖
            ≤ 1 * M := mul_le_mul (levyCutoff_le_one δ ξ) (norm_torusLevyIntegrand_le r ξ)
              (norm_nonneg _) zero_le_one
          _ = M := one_mul M
  let rem_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ ↦ 1 - levyCutoff δ ξ)
      (continuous_const.sub (continuous_levyCutoff δ)) 1 fun ξ ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (levyCutoff_le_one δ ξ)), sub_le_self_iff]
        exact levyCutoff_nonneg δ ξ
  have hg_conv :=
    (MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hconv g_bcf
  have hrem_conv :=
    (MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto).mp hconv rem_bcf
  rw [Metric.tendsto_atTop] at hg_conv hrem_conv
  obtain ⟨N₁, hN₁⟩ := hg_conv (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hrem_conv (ε / (4 * (M + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let νn : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    (ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hrem_n_lt : (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂νn < ε / 2 := by
    have hdiff := hN₂ n hn₂
    simp only [rem_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.dist_eq] at hdiff
    change |∫ x, (1 - levyCutoff δ x) ∂νn - ∫ x, (1 - levyCutoff δ x) ∂β| <
      ε / (4 * (M + 1)) at hdiff
    have hle_diff : ∫ ξ, (1 - levyCutoff δ ξ) ∂νn <
        ∫ ξ, (1 - levyCutoff δ ξ) ∂β + ε / (4 * (M + 1)) := by
      linarith [(abs_lt.mp hdiff).2]
    calc (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂νn
        < (M + 1) * (∫ ξ, (1 - levyCutoff δ ξ) ∂β + ε / (4 * (M + 1))) :=
          mul_lt_mul_of_pos_left hle_diff hM1_pos
      _ = (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂β + ε / 4 := by
          rw [mul_add]
          congr 1
          field_simp [hM1_pos.ne']
      _ < ε / 4 + ε / 4 := by linarith [hint_rem_β_lt]
      _ = ε / 2 := by ring
  have herr_bound : ∀ (m : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      [MeasureTheory.IsFiniteMeasure m],
      ‖∫ ξ, torusLevyIntegrand r ξ ∂m - ∫ ξ, g_bcf ξ ∂m‖ ≤
        (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂m := fun m _ ↦ by
    have hint_f := integrable_torusLevyIntegrand m r
    have hint_g : MeasureTheory.Integrable (fun ξ ↦ g_bcf ξ) m :=
      g_bcf.integrable (⟨m, inferInstance⟩ : MeasureTheory.FiniteMeasure _)
    have hint_rem : MeasureTheory.Integrable (fun ξ ↦ M * (1 - levyCutoff δ ξ)) m := by
      simpa only [rem_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        (rem_bcf.integrable (⟨m, inferInstance⟩ : MeasureTheory.FiniteMeasure _)).const_mul M
    rw [← MeasureTheory.integral_sub hint_f hint_g]
    calc ‖∫ ξ, (torusLevyIntegrand r ξ - g_bcf ξ) ∂m‖
        ≤ ∫ ξ, ‖torusLevyIntegrand r ξ - g_bcf ξ‖ ∂m :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, M * (1 - levyCutoff δ ξ) ∂m := by
          refine MeasureTheory.integral_mono (hint_f.sub hint_g).norm hint_rem ?_
          · intro ξ
            simp only [g_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
            have hsub : torusLevyIntegrand r ξ - (levyCutoff δ ξ : ℂ) * torusLevyIntegrand r ξ =
                ((1 - levyCutoff δ ξ : ℝ) : ℂ) * torusLevyIntegrand r ξ := by
              push_cast
              ring
            rw [hsub, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (levyCutoff_le_one δ ξ)), mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_torusLevyIntegrand_le r ξ)
              (sub_nonneg.mpr (levyCutoff_le_one δ ξ))
      _ = M * ∫ ξ, (1 - levyCutoff δ ξ) ∂m := MeasureTheory.integral_const_mul _ _
      _ ≤ (M + 1) * ∫ ξ, (1 - levyCutoff δ ξ) ∂m := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          exact MeasureTheory.integral_nonneg fun ξ ↦ sub_nonneg.mpr (levyCutoff_le_one δ ξ)
  have h1 := herr_bound νn
  have h2 := hN₁ n hn₁
  have h3 := herr_bound β
  rw [dist_eq_norm]
  calc ‖∫ ξ, torusLevyIntegrand r ξ ∂νn - ∫ ξ, torusLevyIntegrand r ξ ∂β‖
      ≤ ‖∫ ξ, torusLevyIntegrand r ξ ∂νn - ∫ ξ, g_bcf ξ ∂νn‖ +
          ‖∫ ξ, g_bcf ξ ∂νn - ∫ ξ, g_bcf ξ ∂β‖ +
          ‖∫ ξ, g_bcf ξ ∂β - ∫ ξ, torusLevyIntegrand r ξ ∂β‖ := by
        have htri1 := norm_add_le
          (∫ ξ, torusLevyIntegrand r ξ ∂νn - ∫ ξ, g_bcf ξ ∂νn)
          (∫ ξ, g_bcf ξ ∂νn - ∫ ξ, torusLevyIntegrand r ξ ∂β)
        have htri2 := norm_add_le
          (∫ ξ, g_bcf ξ ∂νn - ∫ ξ, g_bcf ξ ∂β)
          (∫ ξ, g_bcf ξ ∂β - ∫ ξ, torusLevyIntegrand r ξ ∂β)
        have heq1 : (∫ ξ, torusLevyIntegrand r ξ ∂νn - ∫ ξ, g_bcf ξ ∂νn) +
            (∫ ξ, g_bcf ξ ∂νn - ∫ ξ, torusLevyIntegrand r ξ ∂β) =
            ∫ ξ, torusLevyIntegrand r ξ ∂νn - ∫ ξ, torusLevyIntegrand r ξ ∂β := by abel
        have heq2 : (∫ ξ, g_bcf ξ ∂νn - ∫ ξ, g_bcf ξ ∂β) +
            (∫ ξ, g_bcf ξ ∂β - ∫ ξ, torusLevyIntegrand r ξ ∂β) =
            ∫ ξ, g_bcf ξ ∂νn - ∫ ξ, torusLevyIntegrand r ξ ∂β := by abel
        rw [heq1] at htri1
        rw [heq2] at htri2
        linarith
    _ < ε / 2 + ε / 4 + ε / 4 := by
        rw [dist_eq_norm] at h2
        rw [norm_sub_rev (∫ ξ, g_bcf ξ ∂β)]
        exact add_lt_add (add_lt_add (lt_of_le_of_lt h1 hrem_n_lt) h2)
          (lt_of_le_of_lt h3 hint_rem_β_lt)
    _ = ε := by ring

/-- **Continuous-time torus Lévy–Khintchine theorem** (`GaussianCircle21SPARevision.tex:397-407`,
`ctstime`, Proposition `torusprop` bullet 2): if `lam n > 0`, `μtilde n` are probability measures
supported on `[0, 1]^d`, and `lam n • ‖ξ‖ • μtilde n → β` weakly as finite measures on
`EuclideanSpace ℝ (Fin d)` where `β` is a finite measure on `[0, 1]^d` with `β {0} = 0`, then for
the wrapped torus step laws `μ n := (μtilde n).map (wrapUnitAddTorus d)`:
(1) each `μ n` is a probability measure on `UnitAddTorus (Fin d)`,
(2) `lam n * (torusCharFun (μ n) r - 1) → torusLevyExponent d β r`,
(3) `exp (-lam n * τ * (1 - torusCharFun (μ n) r)) → exp (τ * torusLevyExponent d β r)`,
(4) the Fourier mode `r` expectation under `torusPoissonMeasure (μ n) (lam n) τ a` converges to
`exp (τ * torusLevyExponent d β r) * mFourier r a`, and
(5) each `ν n` is supported on `unitCube d`. -/
theorem torus_levyKhintchine_eigenvalue_limit {d : ℕ}
    (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (μtilde : ℕ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (hμ_prob : ∀ n, MeasureTheory.IsProbabilityMeasure (μtilde n))
    (hμ_supp : ∀ n, (μtilde n) (unitCube d)ᶜ = 0)
    (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure β]
    (hβ_supp : β (unitCube d)ᶜ = 0) (hβ_zero : β {0} = 0)
    (ν : ℕ → MeasureTheory.FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hν : ∀ n, (ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (lam n) • ((μtilde n).withDensity fun ξ ↦ ENNReal.ofReal ‖ξ‖))
    (hconv : Filter.Tendsto ν Filter.atTop (nhds ⟨β, inferInstance⟩))
    (τ : ℝ) (hτ : 0 ≤ τ) (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)) :
    (∀ n, MeasureTheory.IsProbabilityMeasure ((μtilde n).map (wrapUnitAddTorus d))) ∧
    Filter.Tendsto
      (fun n ↦ (lam n : ℂ) * (torusCharFun ((μtilde n).map (wrapUnitAddTorus d)) r - 1))
      Filter.atTop (nhds (torusLevyExponent d β r)) ∧
    Filter.Tendsto
      (fun n ↦ Complex.exp (-(lam n : ℂ) * (τ : ℂ) *
        (1 - torusCharFun ((μtilde n).map (wrapUnitAddTorus d)) r)))
      Filter.atTop (nhds (Complex.exp ((τ : ℂ) * torusLevyExponent d β r))) ∧
    Filter.Tendsto
      (fun n ↦ ∫ b, UnitAddTorus.mFourier r b ∂(torusPoissonMeasure
        ((μtilde n).map (wrapUnitAddTorus d)) (lam n) τ a))
      Filter.atTop
      (nhds (Complex.exp ((τ : ℂ) * torusLevyExponent d β r) * UnitAddTorus.mFourier r a)) ∧
    (∀ n, (ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (unitCube d)ᶜ = 0) := by
  have h1 : ∀ n, MeasureTheory.IsProbabilityMeasure ((μtilde n).map (wrapUnitAddTorus d)) :=
    fun n ↦ by
      have := hμ_prob n
      infer_instance
  have h2 : Filter.Tendsto
      (fun n ↦ (lam n : ℂ) * (torusCharFun ((μtilde n).map (wrapUnitAddTorus d)) r - 1))
      Filter.atTop (nhds (torusLevyExponent d β r)) := by
    have hbase := tendsto_integral_torusLevyIntegrand β hβ_zero ν hconv r
    rw [← torusLevyExponent_eq_integral_of_compl_zero β hβ_supp r] at hbase
    refine hbase.congr fun n ↦ ?_
    have := hμ_prob n
    rw [hν n, ← torusCharFun_sub_one_eq_integral (hlam n) (μtilde n) r]
  have h3 : Filter.Tendsto
      (fun n ↦ Complex.exp (-(lam n : ℂ) * (τ : ℂ) *
        (1 - torusCharFun ((μtilde n).map (wrapUnitAddTorus d)) r)))
      Filter.atTop (nhds (Complex.exp ((τ : ℂ) * torusLevyExponent d β r))) := by
    have harg : Filter.Tendsto
        (fun n ↦ -(lam n : ℂ) * (τ : ℂ) *
          (1 - torusCharFun ((μtilde n).map (wrapUnitAddTorus d)) r))
        Filter.atTop (nhds ((τ : ℂ) * torusLevyExponent d β r)) := by
      refine (h2.const_mul (τ : ℂ)).congr fun n ↦ ?_
      ring
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  have h4 : Filter.Tendsto
      (fun n ↦ ∫ b, UnitAddTorus.mFourier r b ∂(torusPoissonMeasure
        ((μtilde n).map (wrapUnitAddTorus d)) (lam n) τ a))
      Filter.atTop
      (nhds (Complex.exp ((τ : ℂ) * torusLevyExponent d β r) * UnitAddTorus.mFourier r a)) := by
    refine (h3.mul_const (UnitAddTorus.mFourier r a)).congr fun n ↦ ?_
    have := h1 n
    exact (integral_mFourier_torusPoissonMeasure ((μtilde n).map (wrapUnitAddTorus d))
      (hlam n).le hτ r a).symm
  have h5 : ∀ n, (ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (unitCube d)ᶜ = 0 :=
    fun n ↦ by
      have hwd : ((μtilde n).withDensity fun ξ ↦ ENNReal.ofReal ‖ξ‖) (unitCube d)ᶜ = 0 :=
        MeasureTheory.withDensity_absolutelyContinuous (μtilde n) _ (hμ_supp n)
      rw [hν n, smul_apply, smul_eq_mul, hwd, mul_zero]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Unconditional non-vacuous witness for `torus_levyKhintchine_eigenvalue_limit` at $d = 1$ with
$\beta = \delta_{1/2}$, $\lambda_n = 2(n+1)$, and
$\tilde\mu_n = (1 - \frac{1}{n+1}) \delta_0 + \frac{1}{n+1} \delta_{1/2}$. -/
theorem torus_levyKhintchine_witness (τ : ℝ) (hτ : 0 ≤ τ) (r : Fin 1 → ℤ)
    (a : UnitAddTorus (Fin 1)) :
    ∃ (lam : ℕ → ℝ)
      (μtilde : ℕ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)))
      (β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)))
      (hβ_fin : MeasureTheory.IsFiniteMeasure β)
      (ν : ℕ → MeasureTheory.FiniteMeasure (EuclideanSpace ℝ (Fin 1))),
      (∀ n, 0 < lam n) ∧
      (∀ n, MeasureTheory.IsProbabilityMeasure (μtilde n)) ∧
      (∀ n, (μtilde n) (unitCube 1)ᶜ = 0) ∧
      β ≠ 0 ∧
      β (unitCube 1)ᶜ = 0 ∧
      β {0} = 0 ∧
      (∀ n, (ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1))) =
        ENNReal.ofReal (lam n) • ((μtilde n).withDensity fun ξ ↦ ENNReal.ofReal ‖ξ‖)) ∧
      Filter.Tendsto ν Filter.atTop (nhds ⟨β, hβ_fin⟩) ∧
      Filter.Tendsto
        (fun n ↦ ∫ b, UnitAddTorus.mFourier r b ∂(torusPoissonMeasure
          ((μtilde n).map (wrapUnitAddTorus 1)) (lam n) τ a))
        Filter.atTop
        (nhds (Complex.exp ((τ : ℂ) * torusLevyExponent 1 β r) * UnitAddTorus.mFourier r a)) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.Measure.dirac x₀
  let lam : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 1)
  let μtilde : ℕ → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)) := fun n ↦
    ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • MeasureTheory.Measure.dirac 0 +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) • MeasureTheory.Measure.dirac x₀
  let hβ_fin : MeasureTheory.IsFiniteMeasure β := inferInstance
  let ν : ℕ → MeasureTheory.FiniteMeasure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ⟨β, hβ_fin⟩
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x₀] at hv
  have hx₀_mem : x₀ ∈ unitCube 1 := by
    rw [mem_unitCube]
    intro k
    simp only [x₀, Set.mem_Icc]
    norm_num
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitCube 1 := by
    rw [mem_unitCube]
    intro k
    simp
  have hlam : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  have hμ_prob : ∀ n, MeasureTheory.IsProbabilityMeasure (μtilde n) := fun n ↦ by
    refine ⟨?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, MeasureTheory.measure_univ, MeasureTheory.measure_univ,
      mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (by positivity),
      sub_add_cancel, ENNReal.ofReal_one]
  have hμ_supp : ∀ n, (μtilde n) (unitCube 1)ᶜ = 0 := fun n ↦ by
    have h0_nmem : (0 : EuclideanSpace ℝ (Fin 1)) ∉ (unitCube 1)ᶜ := by simp [h0_mem]
    have hx₀_nmem : x₀ ∉ (unitCube 1)ᶜ := by simp [hx₀_mem]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply,
      Set.indicator_of_notMem h0_nmem, Set.indicator_of_notMem hx₀_nmem,
      mul_zero, mul_zero, add_zero]
  have hβ_ne : β ≠ 0 := by
    intro h
    have h1 : β Set.univ = 1 := MeasureTheory.measure_univ
    simp [h] at h1
  have hβ_supp : β (unitCube 1)ᶜ = 0 := by
    have hx₀_nmem : x₀ ∉ (unitCube 1)ᶜ := by simp [hx₀_mem]
    rw [show β (unitCube 1)ᶜ = MeasureTheory.Measure.dirac x₀ (unitCube 1)ᶜ from rfl,
      MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem hx₀_nmem]
  have hβ_zero : β {0} = 0 := by
    have hx₀_nmem : x₀ ∉ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by simp [hx₀_ne]
    rw [show β {0} = MeasureTheory.Measure.dirac x₀ {0} from rfl,
      MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem hx₀_nmem]
  have hν_eq : ∀ n, (ν n : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1))) =
      ENNReal.ofReal (lam n) • ((μtilde n).withDensity fun ξ ↦ ENNReal.ofReal ‖ξ‖) := fun n ↦ by
    have hd0 : (MeasureTheory.Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).withDensity
        (fun ξ ↦ ENNReal.ofReal ‖ξ‖) = 0 := by
      ext t ht
      rw [MeasureTheory.withDensity_apply _ ht]
      classical
      rw [MeasureTheory.setLIntegral_dirac]
      simp
    have hdx₀ : (MeasureTheory.Measure.dirac x₀).withDensity (fun ξ ↦ ENNReal.ofReal ‖ξ‖) =
        ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac x₀ := by
      ext t ht
      rw [MeasureTheory.withDensity_apply _ ht, smul_apply, smul_eq_mul,
        MeasureTheory.Measure.dirac_apply]
      classical
      rw [MeasureTheory.setLIntegral_dirac, hx₀_norm]
      split_ifs with hx <;> simp [hx]
    have hm_wd : (μtilde n).withDensity (fun ξ ↦ ENNReal.ofReal ‖ξ‖) =
        (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (1 / 2)) •
          MeasureTheory.Measure.dirac x₀ := by
      dsimp only [μtilde]
      rw [MeasureTheory.withDensity_add_measure,
        MeasureTheory.withDensity_smul_measure,
        MeasureTheory.withDensity_smul_measure,
        hd0, smul_zero, zero_add, hdx₀, smul_smul]
    have hprod : ENNReal.ofReal (lam n) *
        (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (1 / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hlam n).le]
      have hval : lam n * (1 / ((n : ℝ) + 1) * (1 / 2)) = 1 := by
        dsimp [lam]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]
      rw [hval, ENNReal.ofReal_one]
    rw [hm_wd, smul_smul, hprod, one_smul]
    rfl
  have hconv : Filter.Tendsto ν Filter.atTop (nhds ⟨β, hβ_fin⟩) := tendsto_const_nhds
  have hmain := torus_levyKhintchine_eigenvalue_limit lam hlam μtilde hμ_prob hμ_supp β hβ_supp
    hβ_zero ν hν_eq hconv τ hτ r a
  exact ⟨lam, μtilde, β, hβ_fin, ν, hlam, hμ_prob, hμ_supp, hβ_ne, hβ_supp, hβ_zero, hν_eq,
    hconv, hmain.2.2.2.1⟩

end

end Papers.arxiv_2602_19469
