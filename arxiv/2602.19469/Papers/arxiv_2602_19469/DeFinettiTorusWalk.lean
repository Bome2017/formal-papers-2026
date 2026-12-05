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

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.KilledGreenFunction
public import Papers.arxiv_2602_19469.TorusAndContinuousWalk
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Infinite-Dimensional de Finetti Torus Walk (`Subsection 3.2`)

Formalizes Subsection 3.2 (`deft:00a`, `points:01b`, `moments:01`, and the infinite-dimensional
de Finetti torus Lemma and Proposition) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `torusCharFun1D`, `deFinettiTorusMeasure`, `deFinettiTorusMeasure_map_perm`,
  `torusCharFun_deFinettiTorusMeasure`: finite-dimensional de Finetti torus mixture
  (lines 854–859).
- `torusPartitionPointProd`, `torus_pointProcess_superposition_pgfl`,
  `torus_multitype_pgfl_eq_resolvent`, `torusInfLemma_moments_zpow`, `torusInfLemma_moments_nat`,
  `integral_mFourier_torusKilledGreenMeasure_deFinetti`: multitype point-process p.g.fl. and
  moment identities (`points:01b`, `moments:01`, lines 864–914).
- `not_summable_torusPartitionPointProd_geom`, `tsum_pi_geom_torus_eq_prod`,
  `deFinettiY_geomSeries_factorization`: boundary unit-modulus divergence vs. open-polydisk
  geometric series factorization.

## Source correspondence

- `GaussianCircle21SPARevision.tex` Subsection 3.2 lines 846–928 (`\label{deft:00a}` at line
  861, `\label{points:01b}` at line 886, `\label{moments:01}` at line 894).
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix ProbabilityTheory ENNReal ComplexConjugate
open MeasureTheory

public section

/-- One-dimensional Fourier characteristic function $\int_{\mathbb{T}} e^{2\pi i n x}\,\nu(dx)$
of a measure $\nu$ on `UnitAddCircle`. -/
noncomputable def torusCharFun1D (ν : Measure UnitAddCircle) (n : ℤ) : ℂ :=
  ∫ x : UnitAddCircle, fourier n x ∂ν

theorem torusCharFun1D_def (ν : Measure UnitAddCircle) (n : ℤ) :
    torusCharFun1D ν n = ∫ x : UnitAddCircle, fourier n x ∂ν := (rfl)

/-- **de Finetti mixture measure (`GaussianCircle21SPARevision.tex:854-859`)**: finite-dimensional
de Finetti mixture $\nu_d = \int_\Phi \nu(\cdot; \varphi)^{\otimes d}\,\mu(d\varphi)$ on
`UnitAddTorus (Fin d)`. -/
noncomputable def deFinettiTorusMeasure {Φ : Type*} [MeasurableSpace Φ] (d : ℕ)
    (μ : Measure Φ) (ν : Φ → Measure UnitAddCircle) : Measure (UnitAddTorus (Fin d)) :=
  μ.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν φ)

theorem deFinettiTorusMeasure_def {Φ : Type*} [MeasurableSpace Φ] (d : ℕ)
    (μ : Measure Φ) (ν : Φ → Measure UnitAddCircle) :
    deFinettiTorusMeasure d μ ν = μ.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν φ) := (rfl)

private lemma measurable_pi_family {Φ α : Type*} [MeasurableSpace Φ] [MeasurableSpace α] (d : ℕ)
    (ν : Φ → Measure α) (hν_meas : Measurable ν) (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ)) :
    Measurable fun φ ↦ Measure.pi fun _ : Fin d ↦ ν φ := by
  let νp : Φ → ProbabilityMeasure α := fun φ ↦ ⟨ν φ, hν_prob φ⟩
  have hmeas := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
    (m := d) νp hν_meas.subtype_mk
  have heq : (fun φ ↦ (ProbabilityMeasure.pi fun _ : Fin d ↦ νp φ).toMeasure) =
      fun φ ↦ Measure.pi fun _ : Fin d ↦ ν φ :=
    funext fun φ ↦ by rw [MeasureTheory.ProbabilityMeasure.toMeasure_pi]; rfl
  rwa [heq] at hmeas

lemma isProbabilityMeasure_deFinettiTorusMeasure {Φ : Type*} [MeasurableSpace Φ] (d : ℕ)
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ)) :
    IsProbabilityMeasure (deFinettiTorusMeasure d μ ν) := by
  rw [deFinettiTorusMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_pi_family d ν hν_meas hν_prob).aemeasurable
    (Filter.Eventually.of_forall fun φ ↦ by
      have := hν_prob φ; exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _)

/-- Exchangeability of `deFinettiTorusMeasure` (`GaussianCircle21SPARevision.tex:854-859`):
invariance under any coordinate permutation $\sigma \in S_d$. -/
theorem deFinettiTorusMeasure_map_perm {Φ : Type*} [MeasurableSpace Φ] (d : ℕ)
    (μ : Measure Φ) (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ)) (σ : Equiv.Perm (Fin d)) :
    (deFinettiTorusMeasure d μ ν).map (fun v k ↦ v (σ k)) = deFinettiTorusMeasure d μ ν := by
  have hperm_meas : Measurable (fun v : UnitAddTorus (Fin d) ↦ fun k : Fin d ↦ v (σ k)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (σ k)
  rw [deFinettiTorusMeasure_def, Measure.map_bind
    (measurable_pi_family d ν hν_meas hν_prob).aemeasurable hperm_meas.aemeasurable]
  refine congrArg (μ.bind ·) (funext fun φ ↦ ?_)
  have := hν_prob φ
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin d ↦ ν φ) σ.symm
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ UnitAddCircle) σ.symm) =
      fun v k ↦ v (σ k) := funext fun v ↦ funext fun k ↦ by
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d ↦ UnitAddCircle)
      σ.symm v (σ k)
  rw [← hfun]; exact hmp.map_eq

/-- Characteristic function of a de Finetti torus mixture
(`GaussianCircle21SPARevision.tex:900-903`):
$\rho_r = \int_\Phi \prod_{k=1}^d \left(\int_{\mathbb{T}} e^{2\pi i x r_k}\,\nu(dx;\varphi)\right)
\,\mu(d\varphi)$. -/
theorem torusCharFun_deFinettiTorusMeasure {Φ : Type*} [MeasurableSpace Φ] {d : ℕ}
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ)) (r : Fin d → ℤ) :
    torusCharFun (deFinettiTorusMeasure d μ ν) r =
      ∫ φ, ∏ k : Fin d, torusCharFun1D (ν φ) (r k) ∂μ := by
  have := isProbabilityMeasure_deFinettiTorusMeasure d μ ν hν_meas hν_prob
  have hint : Integrable (fun v : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier r v)
      (deFinettiTorusMeasure d μ ν) :=
    (UnitAddTorus.mFourier r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [torusCharFun_def, deFinettiTorusMeasure_def, MeasureTheory.Measure.integral_bind
    (measurable_pi_family d ν hν_meas hν_prob).aemeasurable hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  have := hν_prob φ
  simpa [UnitAddTorus.mFourier, torusCharFun1D_def] using
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (k : Fin d) (x : UnitAddCircle) ↦ fourier (r k) x) (μ := fun _ : Fin d ↦ ν φ)

/-- Product of $t$ unit-circle points (`deft:00a`, `GaussianCircle21SPARevision.tex:861, 873-877`):
$Y[k] = \prod_{\tau=1}^t e^{2\pi i V_\tau^{(k)}}$. -/
noncomputable def torusPartitionPointProd {d : ℕ} (t : ℕ)
    (vSeq : Fin t → UnitAddTorus (Fin d)) (k : Fin d) : ℂ :=
  ∏ τ : Fin t, fourier (1 : ℤ) (vSeq τ k)

theorem torusPartitionPointProd_def {d : ℕ} (t : ℕ)
    (vSeq : Fin t → UnitAddTorus (Fin d)) (k : Fin d) :
    torusPartitionPointProd t vSeq k = ∏ τ : Fin t, fourier (1 : ℤ) (vSeq τ k) := (rfl)

@[simp]
lemma torusPartitionPointProd_zero {d : ℕ} (vSeq : Fin 0 → UnitAddTorus (Fin d)) (k : Fin d) :
    torusPartitionPointProd 0 vSeq k = 1 := by simp [torusPartitionPointProd_def]

lemma norm_torusPartitionPointProd {d : ℕ} (t : ℕ)
    (vSeq : Fin t → UnitAddTorus (Fin d)) (k : Fin d) :
    ‖torusPartitionPointProd t vSeq k‖ = 1 := by
  rw [torusPartitionPointProd_def, norm_prod]
  exact Finset.prod_eq_one fun τ _ ↦ by rw [fourier_apply, Circle.norm_coe]

private lemma fourier_one_zpow (n : ℤ) (x : UnitAddCircle) :
    (fourier (1 : ℤ) x) ^ n = fourier n x := by
  rw [fourier_one, fourier_apply, ← Circle.coe_zpow, AddCircle.toCircle_zsmul]

private lemma measurable_zpow_complex (m : ℤ) : Measurable (fun z : ℂ ↦ z ^ m) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using measurable_id.pow_const n
  · simp_rw [zpow_neg, zpow_natCast]; exact (measurable_id.pow_const n).inv

private lemma integrable_of_norm_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℂ}
    (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Integrable g μ ∧ ‖∫ x, g x ∂μ‖ ≤ 1 := by
  have hint : Integrable g μ := Integrable.of_bound
    hg.stronglyMeasurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  exact ⟨hint, (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (integrable_const 1) hb).trans_eq (by simp))⟩

private lemma integrable_prod_kernel_of_norm_le_one {Φ α : Type*}
    [MeasurableSpace Φ] [MeasurableSpace α] {d : ℕ}
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure α) (hν_meas : Measurable ν) (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ))
    (g : Fin d → α → ℂ) (hg_meas : ∀ k, Measurable (g k)) (hg_bd : ∀ k x, ‖g k x‖ ≤ 1) :
    Integrable (fun φ ↦ ∏ k : Fin d, ∫ x : α, g k x ∂(ν φ)) μ ∧
      ‖∫ φ, ∏ k : Fin d, ∫ x : α, g k x ∂(ν φ) ∂μ‖ ≤ 1 := by
  let κ : ProbabilityTheory.Kernel Φ α := ⟨ν, hν_meas⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨hν_prob⟩
  have hmeas : Measurable (fun φ ↦ ∏ k : Fin d, ∫ x : α, g k x ∂(ν φ)) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      ((hg_meas k).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hbd : ∀ φ : Φ, ‖∏ k : Fin d, ∫ x : α, g k x ∂(ν φ)‖ ≤ 1 := fun φ ↦ by
    have := hν_prob φ; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun k _ ↦ (integrable_of_norm_le_one (ν φ) (hg_meas k) (hg_bd k)).2
  exact integrable_of_norm_le_one μ hmeas hbd

/-- **Superposition p.g.fl. (`GaussianCircle21SPARevision.tex:864-870`)**:
the p.g.fl. of the superposition of $T_\alpha \sim \mathrm{Geom}(1 - \alpha)$ i.i.d. points
$e^{2\pi i V_1}, \dots, e^{2\pi i V_{T_\alpha}}$ distributed according to
$\int_\Phi \nu(\cdot; \varphi)\,\mu(d\varphi)$. -/
theorem torus_pointProcess_superposition_pgfl {Φ : Type*} [MeasurableSpace Φ]
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : ℂ → ℂ) (hf_meas : Measurable f) (hf_bound : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        (∫ vSeq : Fin t → UnitAddCircle, ∏ τ : Fin t, f (fourier 1 (vSeq τ))
          ∂(Measure.pi fun _ : Fin t ↦ μ.bind ν)) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) *
        ∫ φ, ∫ x : UnitAddCircle, (1 - f (fourier 1 x)) ∂(ν φ) ∂μ)⁻¹ := by
  have : IsProbabilityMeasure (μ.bind ν) :=
    MeasureTheory.isProbabilityMeasure_bind hν_meas.aemeasurable
      (Filter.Eventually.of_forall hν_prob)
  have hcomp_meas : Measurable (fun x : UnitAddCircle ↦ f (fourier 1 x)) :=
    hf_meas.comp (fourier (T := 1) 1).continuous.measurable
  have hcomp_bd : ∀ x : UnitAddCircle, ‖f (fourier 1 x)‖ ≤ 1 :=
    fun x ↦ hf_bound _ (by rw [fourier_apply, Circle.norm_coe])
  let κ : ProbabilityTheory.Kernel Φ UnitAddCircle := ⟨ν, hν_meas⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨hν_prob⟩
  have hint_φ : Integrable (fun φ ↦ ∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ)) μ :=
    (integrable_of_norm_le_one μ
      (hcomp_meas.stronglyMeasurable.integral_kernel (κ := κ)).measurable
      (fun φ ↦ by
        have := hν_prob φ; exact (integrable_of_norm_le_one (ν φ) hcomp_meas hcomp_bd).2)).1
  have heq_bind : ∫ x : UnitAddCircle, f (fourier 1 x) ∂(μ.bind ν) =
      ∫ φ, (∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ)) ∂μ :=
    MeasureTheory.Measure.integral_bind hν_meas.aemeasurable
      (integrable_of_norm_le_one (μ.bind ν) hcomp_meas hcomp_bd).1
  have hnorm_z : ‖∫ φ, (∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ)) ∂μ‖ ≤ 1 := by
    rw [← heq_bind]; exact (integrable_of_norm_le_one (μ.bind ν) hcomp_meas hcomp_bd).2
  have ht_eq : ∀ t : ℕ,
      (∫ vSeq : Fin t → UnitAddCircle, ∏ τ : Fin t, f (fourier 1 (vSeq τ))
          ∂(Measure.pi fun _ : Fin t ↦ μ.bind ν)) =
        (∫ φ, ∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ) ∂μ) ^ t := fun t ↦ by
    rw [MeasureTheory.integral_fintype_prod_eq_pow
      (f := fun x : UnitAddCircle ↦ f (fourier 1 x)), Fintype.card_fin, heq_bind]
  simp_rw [ht_eq, tsum_geomKilling_eq_resolvent hα0 hα1 hnorm_z]
  have hsub1 : 1 - ∫ φ, (∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ)) ∂μ =
      ∫ φ, (1 - ∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ)) ∂μ := by
    rw [integral_sub (integrable_const _) hint_φ]; simp
  have hsub2 : ∀ φ : Φ, (1 : ℂ) - ∫ x : UnitAddCircle, f (fourier 1 x) ∂(ν φ) =
      ∫ x : UnitAddCircle, (1 - f (fourier 1 x)) ∂(ν φ) := fun φ ↦ by
    have := hν_prob φ
    rw [integral_sub (integrable_const _) (integrable_of_norm_le_one (ν φ) hcomp_meas hcomp_bd).1]
    simp
  simp_rw [hsub1, hsub2]

/-- **Joint multitype p.g.fl. (`\label{points:01b}`, `GaussianCircle21SPARevision.tex:878-887`)**:
joint p.g.fl. of the $d$ partitioned point processes on `UnitAddCircle`. -/
theorem torus_multitype_pgfl_eq_resolvent {Φ : Type*} [MeasurableSpace Φ] {d : ℕ}
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : Fin d → ℂ → ℂ) (hf_meas : ∀ k, Measurable (f k))
    (hf_bound : ∀ k (z : ℂ), ‖z‖ = 1 → ‖f k z‖ ≤ 1) :
    ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        (∫ vSeq : Fin t → UnitAddTorus (Fin d),
          ∏ k : Fin d, ∏ τ : Fin t, f k (fourier 1 (vSeq τ k))
          ∂(Measure.pi fun _ : Fin t ↦ deFinettiTorusMeasure d μ ν)) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) *
        ∫ φ, (1 - ∏ k : Fin d, ∫ x : UnitAddCircle, f k (fourier 1 x) ∂(ν φ)) ∂μ)⁻¹ := by
  have := isProbabilityMeasure_deFinettiTorusMeasure d μ ν hν_meas hν_prob
  have hk_meas : ∀ k : Fin d, Measurable (fun x : UnitAddCircle ↦ f k (fourier 1 x)) :=
    fun k ↦ (hf_meas k).comp (fourier (T := 1) 1).continuous.measurable
  have hk_bd : ∀ k (x : UnitAddCircle), ‖f k (fourier 1 x)‖ ≤ 1 :=
    fun k x ↦ hf_bound k _ (by rw [fourier_apply, Circle.norm_coe])
  have hpi_meas : Measurable (fun v : UnitAddTorus (Fin d) ↦
      ∏ k : Fin d, f k (fourier 1 (v k))) :=
    Finset.measurable_prod Finset.univ fun k _ ↦ (hk_meas k).comp (measurable_pi_apply k)
  have hpi_bound : ∀ v : UnitAddTorus (Fin d), ‖∏ k : Fin d, f k (fourier 1 (v k))‖ ≤ 1 := by
    intro v; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hk_bd k (v k)
  have hint_deF := (integrable_of_norm_le_one (deFinettiTorusMeasure d μ ν) hpi_meas hpi_bound).1
  have heq_single : (∫ v : UnitAddTorus (Fin d),
      ∏ k : Fin d, f k (fourier 1 (v k)) ∂(deFinettiTorusMeasure d μ ν)) =
      ∫ φ, ∏ k : Fin d, (∫ x : UnitAddCircle, f k (fourier 1 x) ∂(ν φ)) ∂μ := by
    rw [deFinettiTorusMeasure_def, MeasureTheory.Measure.integral_bind
      (measurable_pi_family d ν hν_meas hν_prob).aemeasurable hint_deF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    have := hν_prob φ
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (fun (k : Fin d) (x : UnitAddCircle) ↦ f k (fourier 1 x)) (μ := fun _ : Fin d ↦ ν φ)
  have ht_eq : ∀ t : ℕ,
      (∫ vSeq : Fin t → UnitAddTorus (Fin d),
          ∏ k : Fin d, ∏ τ : Fin t, f k (fourier 1 (vSeq τ k))
          ∂(Measure.pi fun _ : Fin t ↦ deFinettiTorusMeasure d μ ν)) =
        (∫ φ, ∏ k : Fin d, (∫ x : UnitAddCircle, f k (fourier 1 x) ∂(ν φ)) ∂μ) ^ t := fun t ↦ by
    have hcomm : (fun vSeq : Fin t → UnitAddTorus (Fin d) ↦
        ∏ k : Fin d, ∏ τ : Fin t, f k (fourier 1 (vSeq τ k))) =
        fun vSeq ↦ ∏ τ : Fin t, ∏ k : Fin d, f k (fourier 1 (vSeq τ k)) :=
      funext fun _ ↦ Finset.prod_comm
    rw [hcomm, MeasureTheory.integral_fintype_prod_eq_pow
      (f := fun v : UnitAddTorus (Fin d) ↦ ∏ k : Fin d, f k (fourier 1 (v k))),
      Fintype.card_fin, heq_single]
  obtain ⟨hint_prod, hnorm_I⟩ :=
    integrable_prod_kernel_of_norm_le_one μ ν hν_meas hν_prob _ hk_meas hk_bd
  simp_rw [ht_eq, tsum_geomKilling_eq_resolvent hα0 hα1 hnorm_I]
  have hsub : 1 - ∫ φ, ∏ k : Fin d, (∫ x : UnitAddCircle, f k (fourier 1 x) ∂(ν φ)) ∂μ =
      ∫ φ, (1 - ∏ k : Fin d, ∫ x : UnitAddCircle, f k (fourier 1 x) ∂(ν φ)) ∂μ := by
    rw [integral_sub (integrable_const _) hint_prod]; simp
  rw [hsub]

/-- **De Finetti product moments (`\label{moments:01}`, `GaussianCircle21SPARevision.tex:890-896`)**
generalized to all integer frequencies $r \in \mathbb{Z}^d$ via `zpow`:
$(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r))^{-1} = \mathbb{E}[\prod_{k=1}^d Y[k]^{r_k}]$. -/
theorem torusInfLemma_moments_zpow {Φ : Type*} [MeasurableSpace Φ] {d : ℕ}
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r : Fin d → ℤ) :
    (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun (deFinettiTorusMeasure d μ ν) r))⁻¹ =
      ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        ∫ vSeq : Fin t → UnitAddTorus (Fin d),
          (∏ k : Fin d, (torusPartitionPointProd t vSeq k) ^ (r k))
          ∂(Measure.pi fun _ : Fin t ↦ deFinettiTorusMeasure d μ ν) := by
  have hpgfl := torus_multitype_pgfl_eq_resolvent μ ν hν_meas hν_prob hα0 hα1
    (fun k z ↦ z ^ (r k)) (fun k ↦ measurable_zpow_complex (r k))
    (fun k z hz ↦ by rw [norm_zpow, hz, one_zpow])
  have hprod_eq : ∀ (t : ℕ) (vSeq : Fin t → UnitAddTorus (Fin d)),
      (∏ k : Fin d, (torusPartitionPointProd t vSeq k) ^ (r k)) =
        ∏ k : Fin d, ∏ τ : Fin t, (fourier 1 (vSeq τ k)) ^ (r k) := fun t vSeq ↦
    Finset.prod_congr rfl fun k _ ↦ by rw [torusPartitionPointProd_def, Finset.prod_zpow]
  simp_rw [hprod_eq]
  rw [hpgfl]
  have hchar : ∀ φ, ∏ k : Fin d, ∫ x : UnitAddCircle, (fourier 1 x) ^ (r k) ∂(ν φ) =
      ∏ k : Fin d, torusCharFun1D (ν φ) (r k) := fun φ ↦
    Finset.prod_congr rfl fun k _ ↦ by simp_rw [fourier_one_zpow, torusCharFun1D_def]
  simp_rw [hchar]
  have hint_prod : Integrable (fun φ ↦ ∏ k : Fin d, torusCharFun1D (ν φ) (r k)) μ :=
    (integrable_prod_kernel_of_norm_le_one μ ν hν_meas hν_prob
      (fun k x ↦ fourier (T := 1) (r k) x)
      (fun k ↦ (fourier (T := 1) (r k)).continuous.measurable)
      (fun k x ↦ by rw [fourier_apply, Circle.norm_coe])).1
  rw [torusCharFun_deFinettiTorusMeasure μ ν hν_meas hν_prob r,
    integral_sub (integrable_const (1 : ℂ)) hint_prod]
  simp

/-- **De Finetti product moments (`\label{moments:01}`, `GaussianCircle21SPARevision.tex:890-896`)**
for $\mathbb{N}^d$ indices, obtained by restricting `torusInfLemma_moments_zpow`. -/
theorem torusInfLemma_moments_nat {Φ : Type*} [MeasurableSpace Φ] {d : ℕ}
    (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r : Fin d → ℕ) :
    (1 + ((α / (1 - α) : ℝ) : ℂ) *
        (1 - torusCharFun (deFinettiTorusMeasure d μ ν) (fun k ↦ (r k : ℤ))))⁻¹ =
      ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        ∫ vSeq : Fin t → UnitAddTorus (Fin d),
          (∏ k : Fin d, (torusPartitionPointProd t vSeq k) ^ (r k))
          ∂(Measure.pi fun _ : Fin t ↦ deFinettiTorusMeasure d μ ν) := by
  simpa only [zpow_natCast] using torusInfLemma_moments_zpow μ ν hν_meas hν_prob hα0 hα1
    (fun k ↦ (r k : ℤ))

/-- **Infinite-dimensional torus Green eigenrelation (`GaussianCircle21SPARevision.tex:908-914`)**
indexed over $\mathbb{Z}^d$: combining Proposition `PropB` with `torusInfLemma_moments_zpow`. -/
theorem integral_mFourier_torusKilledGreenMeasure_deFinetti {Φ : Type*} [MeasurableSpace Φ]
    {d : ℕ} (μ : Measure Φ) [IsProbabilityMeasure μ]
    (ν : Φ → Measure UnitAddCircle) (hν_meas : Measurable ν)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν φ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)) :
    ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b
        ∂(torusKilledGreenMeasure (deFinettiTorusMeasure d μ ν) α a) =
      (∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        ∫ vSeq : Fin t → UnitAddTorus (Fin d),
          (∏ k : Fin d, (torusPartitionPointProd t vSeq k) ^ (r k))
          ∂(Measure.pi fun _ : Fin t ↦ deFinettiTorusMeasure d μ ν)) *
        UnitAddTorus.mFourier r a := by
  have : IsProbabilityMeasure (deFinettiTorusMeasure d μ ν) :=
    isProbabilityMeasure_deFinettiTorusMeasure d μ ν hν_meas hν_prob
  rw [integral_mFourier_torusKilledGreenMeasure (deFinettiTorusMeasure d μ ν) hα0 hα1 r a,
    torusInfLemma_moments_zpow μ ν hν_meas hν_prob hα0 hα1 r]

/-- **$T_\alpha = 0$ and unit-modulus boundary obstruction
(`GaussianCircle21SPARevision.tex:919-928`)**:
for every $t \in \mathbb{N}$ (in particular at $T_\alpha = 0$, where $Y[k] = 1$ with probability
$1 - \alpha > 0$), $|Y[k]| = 1$, so the unconditioned geometric series
$\sum_{n=0}^\infty (Y[k] e^{2\pi i (a_k - b_k)})^n$ diverges. -/
theorem not_summable_torusPartitionPointProd_geom {d : ℕ} (t : ℕ)
    (vSeq : Fin t → UnitAddTorus (Fin d)) (k : Fin d) (a b : UnitAddTorus (Fin d)) :
    ¬ Summable fun n : ℕ ↦
      (torusPartitionPointProd t vSeq k * fourier (1 : ℤ) (a k - b k)) ^ n := by
  intro hs
  have hnorm : ∀ n : ℕ,
      ‖(torusPartitionPointProd t vSeq k * fourier (1 : ℤ) (a k - b k)) ^ n‖ = 1 := fun n ↦ by
    rw [norm_pow, norm_mul, norm_torusPartitionPointProd, fourier_apply, Circle.norm_coe,
      one_mul, one_pow]
  have hlim := hs.tendsto_atTop_zero.norm
  simp_rw [hnorm, norm_zero] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

private def piNatSuccEquiv (m : ℕ) : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) where
  toFun r := (r 0, fun k ↦ r k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext (Fin.cases rfl (fun _ ↦ rfl))
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private lemma summable_tsum_pi_pow_of_norm_lt_one (m : ℕ) (g : Fin m → ℂ)
    (hg : ∀ k, ‖g k‖ < 1) :
    Summable (fun r : Fin m → ℕ ↦ ‖∏ k : Fin m, g k ^ (r k)‖) ∧
      ∑' r : Fin m → ℕ, ∏ k : Fin m, g k ^ (r k) = ∏ k : Fin m, ∑' n : ℕ, g k ^ n := by
  induction m with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ m ih =>
      have hs0 : Summable fun n : ℕ ↦ ‖g 0 ^ n‖ := by
        simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hg 0)
      obtain ⟨hs_tail, htsum_tail⟩ := ih (fun k : Fin m ↦ g k.succ) (fun k ↦ hg k.succ)
      have hs_pair : Summable fun p : ℕ × (Fin m → ℕ) ↦
          ‖g 0 ^ p.1 * ∏ k : Fin m, (g k.succ) ^ (p.2 k)‖ := by
        have h1 : Summable fun n : ℕ ↦ ‖‖g 0 ^ n‖‖ := by
          simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hs0
        have h2 : Summable fun r : Fin m → ℕ ↦ ‖‖∏ k : Fin m, (g k.succ) ^ (r k)‖‖ := by
          simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hs_tail
        simpa only [norm_mul] using summable_mul_of_summable_norm h1 h2
      have hfac_norm : (fun r : Fin (m + 1) → ℕ ↦ ‖∏ k : Fin (m + 1), g k ^ (r k)‖) =
          (fun p : ℕ × (Fin m → ℕ) ↦ ‖g 0 ^ p.1 * ∏ k : Fin m, (g k.succ) ^ (p.2 k)‖) ∘
            piNatSuccEquiv m := funext fun r ↦ by
        simp only [Function.comp_apply, piNatSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ]
      have hfac : (fun r : Fin (m + 1) → ℕ ↦ ∏ k : Fin (m + 1), g k ^ (r k)) =
          (fun p : ℕ × (Fin m → ℕ) ↦ g 0 ^ p.1 * ∏ k : Fin m, (g k.succ) ^ (p.2 k)) ∘
            piNatSuccEquiv m := funext fun r ↦ by
        simp only [Function.comp_apply, piNatSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ]
      refine ⟨by rw [hfac_norm]; exact (piNatSuccEquiv m).summable_iff.mpr hs_pair, ?_⟩
      let F : ℕ × (Fin m → ℕ) → ℂ := fun p ↦ g 0 ^ p.1 * ∏ k : Fin m, (g k.succ) ^ (p.2 k)
      rw [hfac]; change (∑' r : Fin (m + 1) → ℕ, F (piNatSuccEquiv m r)) = _
      rw [(piNatSuccEquiv m).tsum_eq F, ← tsum_mul_tsum_of_summable_norm hs0 hs_tail,
        htsum_tail, Fin.prod_univ_succ]

/-- Pointwise geometric series factorization over $\mathbb{N}^d$ on the open polydisk
$\{y \in \mathbb{C}^d : \forall k, \|y_k\| < 1\}$ (`GaussianCircle21SPARevision.tex:921-927`). -/
theorem tsum_pi_geom_torus_eq_prod {d : ℕ} {y : Fin d → ℂ} (hy : ∀ k, ‖y k‖ < 1)
    (a b : UnitAddTorus (Fin d)) :
    Summable (fun r : Fin d → ℕ ↦
        ∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k)) ∧
      ∑' r : Fin d → ℕ, ∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k) =
        ∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n ∧
      ∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n =
        ∏ k : Fin d, (1 - y k * fourier (1 : ℤ) (a k - b k))⁻¹ := by
  let c : Fin d → ℂ := fun k ↦ y k * fourier (1 : ℤ) (a k - b k)
  have hc : ∀ k, ‖c k‖ < 1 := fun k ↦ by
    dsimp only [c]; rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hy k
  have hrew : ∀ r : Fin d → ℕ,
      (∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k)) = ∏ k : Fin d, c k ^ (r k) :=
    fun r ↦ Finset.prod_congr rfl fun k _ ↦ by
      dsimp only [c]; rw [mul_pow, ← zpow_natCast (fourier (1 : ℤ) (a k - b k)), fourier_one_zpow]
  simp_rw [hrew]
  obtain ⟨hs_norm, htsum⟩ := summable_tsum_pi_pow_of_norm_lt_one d c hc
  exact ⟨hs_norm.of_norm, htsum,
    Finset.prod_congr rfl fun k _ ↦ tsum_geometric_of_norm_lt_one (hc k)⟩

/-- **Geometric series factorization (`GaussianCircle21SPARevision.tex:919-928`)**:
under a de Finetti mixing law $Y \sim \int_\Phi \nu_Y(\cdot;\varphi)^{\otimes d}\,\mu_Y(d\varphi)$
on $\mathbb{C}^d$ satisfying $\|Y_k\| < 1$ almost surely (away from the $T_\alpha = 0$ unit-modulus
boundary) together with $L^1$/Fubini summability, the sum over $\mathbb{N}^d$ factorizes through
the conditional one-dimensional geometric series. -/
theorem deFinettiY_geomSeries_factorization {Φ : Type*} [MeasurableSpace Φ] {d : ℕ}
    (μ_Y : Measure Φ) [IsProbabilityMeasure μ_Y]
    (ν_Y : Φ → Measure ℂ) (hν_meas : Measurable ν_Y)
    (hν_prob : ∀ φ, IsProbabilityMeasure (ν_Y φ))
    (a b : UnitAddTorus (Fin d))
    (hnorm : ∀ᵐ φ ∂μ_Y, ∀ᵐ z ∂(ν_Y φ), ‖z‖ < 1)
    (hF_int : ∀ r : Fin d → ℕ, Integrable
      (fun y : Fin d → ℂ ↦ ∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k))
      (μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ)))
    (hF_sum : Summable fun r : Fin d → ℕ ↦
      ∫ y : Fin d → ℂ, ‖∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k)‖
        ∂(μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ)))
    (hlim_int : Integrable (fun y : Fin d → ℂ ↦
      ∏ k : Fin d, (1 - y k * fourier (1 : ℤ) (a k - b k))⁻¹)
      (μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ))) :
    (∑' r : Fin d → ℕ, ∫ y : Fin d → ℂ,
        ∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k)
        ∂(μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ))) =
      ∫ y : Fin d → ℂ,
        (∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n)
        ∂(μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ)) ∧
    ∫ y : Fin d → ℂ,
        (∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n)
        ∂(μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ)) =
      ∫ φ : Φ, (∏ k : Fin d, ∫ z : ℂ,
        (∑' n : ℕ, (z * fourier (1 : ℤ) (a k - b k)) ^ n) ∂(ν_Y φ)) ∂μ_Y := by
  let deF := μ_Y.bind (fun φ ↦ Measure.pi fun _ : Fin d ↦ ν_Y φ)
  have hae_pi : ∀ᵐ φ ∂μ_Y, ∀ᵐ y ∂(Measure.pi fun _ : Fin d ↦ ν_Y φ), ∀ k : Fin d, ‖y k‖ < 1 := by
    filter_upwards [hnorm] with φ hφ
    have := hν_prob φ
    exact Filter.eventually_all.2 fun k ↦
      (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ↦ ν_Y φ)).eventually hφ
  have hae_deF : ∀ᵐ y ∂deF, ∀ k : Fin d, ‖y k‖ < 1 := by
    have hmeas_set : MeasurableSet {y : Fin d → ℂ | ∀ k : Fin d, ‖y k‖ < 1} := by
      rw [show {y : Fin d → ℂ | ∀ k : Fin d, ‖y k‖ < 1} =
          ⋂ k : Fin d, {y : Fin d → ℂ | ‖y k‖ < 1} from by ext y; simp]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_lt (continuous_norm.comp (continuous_apply k)).measurable measurable_const
    rw [ae_iff]; change deF ({y : Fin d → ℂ | ∀ k : Fin d, ‖y k‖ < 1})ᶜ = 0
    rw [Measure.bind_apply hmeas_set.compl
      (measurable_pi_family d ν_Y hν_meas hν_prob).aemeasurable]
    have hzero : (fun φ ↦ (Measure.pi fun _ : Fin d ↦ ν_Y φ)
        ({y : Fin d → ℂ | ∀ k : Fin d, ‖y k‖ < 1})ᶜ) =ᵐ[μ_Y] 0 := by
      filter_upwards [hae_pi] with φ hφ; exact ae_iff.mp hφ
    rw [lintegral_congr_ae hzero]; simp
  have h1 : (∑' r : Fin d → ℕ, ∫ y : Fin d → ℂ,
      ∏ k : Fin d, y k ^ (r k) * fourier (r k : ℤ) (a k - b k) ∂deF) =
      ∫ y : Fin d → ℂ,
        (∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n) ∂deF := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine integral_congr_ae ?_
    filter_upwards [hae_deF] with y hy
    exact (tsum_pi_geom_torus_eq_prod hy a b).2.1
  have h2 : ∫ y : Fin d → ℂ,
      (∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n) ∂deF =
      ∫ φ : Φ, (∏ k : Fin d, ∫ z : ℂ,
        (∑' n : ℕ, (z * fourier (1 : ℤ) (a k - b k)) ^ n) ∂(ν_Y φ)) ∂μ_Y := by
    have hae_inv : (fun y : Fin d → ℂ ↦
        ∏ k : Fin d, ∑' n : ℕ, (y k * fourier (1 : ℤ) (a k - b k)) ^ n) =ᵐ[deF]
        fun y : Fin d → ℂ ↦ ∏ k : Fin d, (1 - y k * fourier (1 : ℤ) (a k - b k))⁻¹ := by
      filter_upwards [hae_deF] with y hy
      exact (tsum_pi_geom_torus_eq_prod hy a b).2.2
    rw [MeasureTheory.Measure.integral_bind
      (measurable_pi_family d ν_Y hν_meas hν_prob).aemeasurable (hlim_int.congr hae_inv.symm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    have := hν_prob φ
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (fun (k : Fin d) (z : ℂ) ↦ ∑' n : ℕ, (z * fourier (1 : ℤ) (a k - b k)) ^ n)
      (μ := fun _ : Fin d ↦ ν_Y φ)
  exact ⟨h1, h2⟩

end

end Papers.arxiv_2602_19469
