module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardVaryingCoupling
public import Papers.arxiv_2610_10860.Poissonization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Poissonized Experiment, De-Poissonization, and Sample-Size Lower Bound for Varying Checkerboard

Formalization of the Poissonized experiment, sufficient-count reconstruction, de-Poissonization,
and conditioning steps in Section 4.2.4 of `arXiv:2610.10860`:
* prior pushforward `rrPriorZ0_map_rrAffineVec`, `rrPriorZ1_map_rrAffineVec`, and measurable
  Markov kernels `rrSymbolKernel`, `rrFixedMarkKernel`, `rrPoiMarkKernel`, `rrFixedMarkKernelU`,
  and `rrTrajKernelU`;
* Poissonization TV bound via `poissonHistReconKernel_comp_pi_poissonParityMixture` and
  `pi_poissonParityMixture_tvDist_lt`, giving TV `< 1 / 80`, followed by de-Poissonization
  `rrFixedMark_half_tvDist_lt` (`< 1 / 40`);
* conditioning TV bound `half_tvDist_cond_le` (`< 1 / 80` on each side), yielding combined TV
  `< 1 / 20` on the conditioned trajectory laws `rrTrajKernelU ∘ₘ (rrPriorMu_i)[|rrLocU_i]`;
* Le Cam lower bound `rrSupport_R_lower_bound`: any estimator with uniform risk `≤ δ ≤ 19 / 40` on
  `rrLocP0 ∪ rrLocP1` satisfies `m - 1 > cInf * M / ((1 / R) * η^2 * ℓ)`.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Nat ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Priors, experiment kernels, and trajectory coupling identities -/

section ExperimentKernels

/-- Coordinatewise affine map `z ↦ (e ↦ rrLocAffine R D ε (z e))` on `Fin (rrM D) → ℝ`. -/
noncomputable def rrAffineVec (R D : ℕ) (ε : ℝ) (z : Fin (rrM D) → ℝ) : Fin (rrM D) → ℝ :=
  fun e ↦ rrLocAffine R D ε (z e)

lemma rrAffineVec_apply (R D : ℕ) (ε : ℝ) (z : Fin (rrM D) → ℝ) (e : Fin (rrM D)) :
    rrAffineVec R D ε z e = rrLocAffine R D ε (z e) := by
  rw [rrAffineVec]

private lemma measurable_rrAffineVec (R D : ℕ) (ε : ℝ) : Measurable (rrAffineVec R D ε) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  rw [show (fun z : Fin (rrM D) → ℝ ↦ rrAffineVec R D ε z e) =
      fun z ↦ rrLocTau R + rrLocH R D ε * z e from
    funext fun z ↦ by rw [rrAffineVec_apply, rrLocAffine_def]]
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply e))

/-- Product prior `ν₀^{⊗ M}` on `Fin (rrM D) → ℝ`. -/
noncomputable def rrPriorZ0 (D : ℕ) : Measure (Fin (rrM D) → ℝ) :=
  Measure.pi fun _ : Fin (rrM D) ↦ momentMatchMeasure₀ (rrEll D)

/-- Product prior `ν₁^{⊗ M}` on `Fin (rrM D) → ℝ`. -/
noncomputable def rrPriorZ1 (D : ℕ) : Measure (Fin (rrM D) → ℝ) :=
  Measure.pi fun _ : Fin (rrM D) ↦ momentMatchMeasure₁ (rrEll D)

/-- Product prior `μ₀^{⊗ M}` on `Fin (rrM D) → ℝ`. -/
noncomputable def rrPriorMu0 (R D : ℕ) (ε : ℝ) : Measure (Fin (rrM D) → ℝ) :=
  Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu0 R D ε

/-- Product prior `μ₁^{⊗ M}` on `Fin (rrM D) → ℝ`. -/
noncomputable def rrPriorMu1 (R D : ℕ) (ε : ℝ) : Measure (Fin (rrM D) → ℝ) :=
  Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu1 R D ε

instance instIsProbabilityMeasureRrPriorZ0 (D : ℕ) : IsProbabilityMeasure (rrPriorZ0 D) := by
  rw [rrPriorZ0]; infer_instance

instance instIsProbabilityMeasureRrPriorZ1 (D : ℕ) : IsProbabilityMeasure (rrPriorZ1 D) := by
  rw [rrPriorZ1]; infer_instance

instance instIsProbabilityMeasureRrPriorMu0 (R D : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (rrPriorMu0 R D ε) := by
  rw [rrPriorMu0]; infer_instance

instance instIsProbabilityMeasureRrPriorMu1 (R D : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (rrPriorMu1 R D ε) := by
  rw [rrPriorMu1]; infer_instance

private lemma pi_map_comp_coord {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : Measurable f) :
    (Measure.pi fun _ : ι ↦ μ).map (fun z i ↦ f (z i)) =
      Measure.pi fun _ : ι ↦ μ.map f := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun (z : ι → ℝ) i ↦ f (z i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (z : ι → ℝ) i ↦ f (z i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i ↦ f ⁻¹' s i) := by
    ext z; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hf (hs i)).symm

lemma rrPriorZ0_map_rrAffineVec (R D : ℕ) (ε : ℝ) :
    (rrPriorZ0 D).map (rrAffineVec R D ε) = rrPriorMu0 R D ε := by
  have hmeas : Measurable (rrLocAffine R D ε) := by
    rw [show rrLocAffine R D ε = fun z ↦ rrLocTau R + rrLocH R D ε * z from
      funext (rrLocAffine_def R D ε)]
    fun_prop
  rw [rrPriorZ0, rrPriorMu0, rrLocMu0_def]
  exact pi_map_comp_coord hmeas

lemma rrPriorZ1_map_rrAffineVec (R D : ℕ) (ε : ℝ) :
    (rrPriorZ1 D).map (rrAffineVec R D ε) = rrPriorMu1 R D ε := by
  have hmeas : Measurable (rrLocAffine R D ε) := by
    rw [show rrLocAffine R D ε = fun z ↦ rrLocTau R + rrLocH R D ε * z from
      funext (rrLocAffine_def R D ε)]
    fun_prop
  rw [rrPriorZ1, rrPriorMu1, rrLocMu1_def]
  exact pi_map_comp_coord hmeas

private lemma measurable_clampUnit : Measurable clampUnit := by
  rw [show clampUnit = fun x : ℝ ↦ max (-1 : ℝ) (min 1 x) from funext clampUnit_def]
  fun_prop

private lemma measurable_rrSymbolPMF (R D : ℕ) (c : ℝ) (y : RRSymbol D) :
    Measurable (fun u : Fin (rrM D) → ℝ ↦ rrSymbolPMF R D c u y) := by
  rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩
  · simp_rw [rrSymbolPMF_inl_noRefresh]; exact measurable_const
  · simp_rw [rrSymbolPMF_inl_controlMark]; exact measurable_const
  · simp_rw [rrSymbolPMF_inr]
    have hm : Measurable (fun u : Fin (rrM D) → ℝ ↦ clampUnit (u e)) :=
      measurable_clampUnit.comp (measurable_pi_apply e)
    exact measurable_const.mul (by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (measurable_const.sub hm).div_const 2
      · simp only [↓reduceIte]
        exact (measurable_const.add hm).div_const 2)

/-- Single-transition mark kernel `u ↦ rrSymbolMeasure R D (rrLocC R D ε) u`. -/
noncomputable def rrSymbolKernelU (R D : ℕ) (ε : ℝ) :
    Kernel (Fin (rrM D) → ℝ) (RRSymbol D) :=
  have _ := measurableSingletonClass_rrSymbol D
  Kernel.mk (fun u ↦ rrSymbolMeasure R D (rrLocC R D ε) u) (by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [rrSymbolMeasure_apply_set (rrLocC R D ε) _ hs]
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy]
      exact ENNReal.measurable_ofReal.comp (measurable_rrSymbolPMF R D (rrLocC R D ε) y)
    · simp only [Set.indicator_of_notMem hy]; exact measurable_const)

lemma rrSymbolKernelU_apply (R D : ℕ) (ε : ℝ) (u : Fin (rrM D) → ℝ) :
    rrSymbolKernelU R D ε u = rrSymbolMeasure R D (rrLocC R D ε) u := by
  rw [rrSymbolKernelU]; rfl

lemma isMarkovKernel_rrSymbolKernelU {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    IsMarkovKernel (rrSymbolKernelU R D ε) :=
  ⟨fun u ↦ by rw [rrSymbolKernelU_apply]; exact isProbabilityMeasure_rrSymbolMeasure h _ u⟩

/-- Single-transition mark kernel `z ↦ rrSymbolMeasure R D (rrLocC R D ε) (rrAffineVec R D ε z)`.
-/
noncomputable def rrSymbolKernelZ (R D : ℕ) (ε : ℝ) :
    Kernel (Fin (rrM D) → ℝ) (RRSymbol D) :=
  (rrSymbolKernelU R D ε).comap (rrAffineVec R D ε) (measurable_rrAffineVec R D ε)

lemma rrSymbolKernelZ_apply (R D : ℕ) (ε : ℝ) (z : Fin (rrM D) → ℝ) :
    rrSymbolKernelZ R D ε z = rrSymbolMeasure R D (rrLocC R D ε) (rrAffineVec R D ε z) := by
  rw [rrSymbolKernelZ, Kernel.comap_apply, rrSymbolKernelU_apply]

lemma isMarkovKernel_rrSymbolKernelZ {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    IsMarkovKernel (rrSymbolKernelZ R D ε) := by
  have _ := isMarkovKernel_rrSymbolKernelU h ε
  rw [rrSymbolKernelZ]; infer_instance

/-- Fixed-length `(m - 1)` i.i.d. marked sequence kernel indexed by `u`. -/
noncomputable def rrFixedMarkKernelU {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ) :
    Kernel (Fin (rrM D) → ℝ) (Fin (m - 1) → RRSymbol D) :=
  have _ := measurableSingletonClass_rrSymbol D
  have _ (u : Fin (rrM D) → ℝ) := (isMarkovKernel_rrSymbolKernelU h ε).isProbabilityMeasure u
  Kernel.mk (fun u ↦ Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolKernelU R D ε u) (by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm_pi (w : Fin (m - 1) → RRSymbol D) :
        Measurable fun u ↦ (Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolKernelU R D ε u) {w} := by
      simp_rw [Measure.pi_singleton, rrSymbolKernelU_apply, rrSymbolMeasure_singleton]
      exact Finset.measurable_prod Finset.univ fun t _ ↦
        ENNReal.measurable_ofReal.comp (measurable_rrSymbolPMF R D (rrLocC R D ε) (w t))
    rw [show (fun u ↦ (Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolKernelU R D ε u) s) =
        fun u ↦ ∑ w : Fin (m - 1) → RRSymbol D,
          if w ∈ s then (Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolKernelU R D ε u) {w} else 0 from
      funext fun u ↦ by
        rw [← Measure.tsum_indicator_apply_singleton _ s hs, tsum_fintype]
        exact Finset.sum_congr rfl fun w _ ↦ Set.indicator_apply s _ w]
    exact Finset.measurable_sum Finset.univ fun w _ ↦ by
      by_cases hw : w ∈ s
      · simp only [hw, ↓reduceIte]
        exact hm_pi w
      · simp only [hw, ↓reduceIte]
        exact measurable_const)

lemma rrFixedMarkKernelU_apply {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ)
    (u : Fin (rrM D) → ℝ) :
    rrFixedMarkKernelU h m ε u =
      Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolMeasure R D (rrLocC R D ε) u := by
  rw [rrFixedMarkKernelU]; rfl

lemma isMarkovKernel_rrFixedMarkKernelU {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ) :
    IsMarkovKernel (rrFixedMarkKernelU h m ε) :=
  ⟨fun u ↦ by
    have _ := isProbabilityMeasure_rrSymbolMeasure h (rrLocC R D ε) u
    rw [rrFixedMarkKernelU_apply]; infer_instance⟩

/-- Fixed-length `(m - 1)` i.i.d. marked sequence kernel indexed by `z`. -/
noncomputable def rrFixedMarkKernelZ {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ) :
    Kernel (Fin (rrM D) → ℝ) (Fin (m - 1) → RRSymbol D) :=
  (rrFixedMarkKernelU h m ε).comap (rrAffineVec R D ε) (measurable_rrAffineVec R D ε)

lemma rrFixedMarkKernelZ_apply {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ)
    (z : Fin (rrM D) → ℝ) :
    rrFixedMarkKernelZ h m ε z =
      Measure.pi fun _ : Fin (m - 1) ↦
        rrSymbolMeasure R D (rrLocC R D ε) (rrAffineVec R D ε z) := by
  rw [rrFixedMarkKernelZ, Kernel.comap_apply, rrFixedMarkKernelU_apply]

lemma isMarkovKernel_rrFixedMarkKernelZ {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ) :
    IsMarkovKernel (rrFixedMarkKernelZ h m ε) := by
  have _ := isMarkovKernel_rrFixedMarkKernelU h m ε
  rw [rrFixedMarkKernelZ]; infer_instance

/-- Poissonized marked sequence kernel indexed by `z`, with opportunity rate `2 * (m - 1)`. -/
noncomputable def rrPoiMarkKernelZ {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ) :
    Kernel (Fin (rrM D) → ℝ) ((k : ℕ) × (Fin k → RRSymbol D)) :=
  have _ := measurableSingletonClass_rrSymbol D
  have _ : MeasurableSingletonClass ((k : ℕ) × (Fin k → RRSymbol D)) :=
    ⟨fun ⟨k, w⟩ ↦ measurableSet_singleton_sigma k w⟩
  have _ (z : Fin (rrM D) → ℝ) := (isMarkovKernel_rrSymbolKernelZ h ε).isProbabilityMeasure z
  Kernel.mk (fun z ↦
    poissonSeqLaw ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩ (rrSymbolKernelZ R D ε z)) (by
      classical
      let r : ℝ≥0 := ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩
      change Measurable fun z ↦ poissonSeqLaw r (rrSymbolKernelZ R D ε z)
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hsum_eq (z : Fin (rrM D) → ℝ) :
          poissonSeqLaw r (rrSymbolKernelZ R D ε z) s =
            ⨆ F : Finset ((k : ℕ) × (Fin k → RRSymbol D)), ∑ p ∈ F,
              if p ∈ s then poissonSeqLaw r (rrSymbolKernelZ R D ε z) {p} else 0 := by
        rw [← Measure.tsum_indicator_apply_singleton _ s hs, tsum_eq_iSup_sum]
        rfl
      simp_rw [hsum_eq]
      refine Measurable.iSup fun F ↦ Finset.measurable_sum F fun ⟨k, w⟩ _ ↦ ?_
      by_cases hp : (⟨k, w⟩ : (k : ℕ) × (Fin k → RRSymbol D)) ∈ s
      · simp only [hp, ↓reduceIte]
        simp_rw [poissonSeqLaw_singleton, rrSymbolKernelZ_apply, rrSymbolMeasure_singleton]
        refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
        exact ENNReal.measurable_ofReal.comp
          ((measurable_rrSymbolPMF R D (rrLocC R D ε) (w i)).comp
            (measurable_rrAffineVec R D ε))
      · simp only [hp, ↓reduceIte]; exact measurable_const)

lemma rrPoiMarkKernelZ_apply {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ)
    (z : Fin (rrM D) → ℝ) :
    rrPoiMarkKernelZ h m ε z =
      poissonSeqLaw ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩ (rrSymbolKernelZ R D ε z) := by
  rw [rrPoiMarkKernelZ]; rfl

lemma isMarkovKernel_rrPoiMarkKernelZ {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (ε : ℝ) :
    IsMarkovKernel (rrPoiMarkKernelZ h m ε) :=
  ⟨fun z ↦ by
    have _ := (isMarkovKernel_rrSymbolKernelZ h ε).isProbabilityMeasure z
    rw [rrPoiMarkKernelZ_apply]
    exact instIsProbabilityMeasurePoissonSeqLaw _ _⟩

/-- Clamped varying-coefficient checkerboard matrix agreeing with `rrLocMatrix h ε u` whenever
`|u e| ≤ 1`. -/
noncomputable def rrClampedLocMatrix {R D : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (u : Fin (rrM D) → ℝ) : Matrix (CheckerboardState D) (CheckerboardState D) ℝ :=
  rareRefreshMatrix R D (splitTheta D h.eight_dvd_D (clampUnit (rrLocC R D ε))
    (fun e ↦ clampUnit (u e)))

lemma rrClampedLocMatrix_def {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) (u : Fin (rrM D) → ℝ) :
    rrClampedLocMatrix h ε u = rareRefreshMatrix R D (splitTheta D h.eight_dvd_D
      (clampUnit (rrLocC R D ε)) (fun e ↦ clampUnit (u e))) := by
  rw [rrClampedLocMatrix]

lemma isStochasticMatrix_rrClampedLocMatrix {R D : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (u : Fin (rrM D) → ℝ) : IsStochasticMatrix (rrClampedLocMatrix h ε u) := by
  rw [rrClampedLocMatrix_def]
  refine isStochasticMatrix_rareRefreshMatrix_of_le h fun e ↦ ?_
  rw [splitTheta_apply]
  cases (blockSplitEquiv D h.eight_dvd_D).symm e with
  | inl _ => exact abs_clampUnit_le_one _
  | inr j => exact abs_clampUnit_le_one (u j)

lemma rrClampedLocMatrix_eq_rrLocMatrix {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    {u : Fin (rrM D) → ℝ} (hu : ∀ e, |u e| ≤ 1) :
    rrClampedLocMatrix h.assumption1 ε u = rrLocMatrix h.assumption1 ε u := by
  have hc := (lem_coefficient_validity_check h).2.1
  rw [rrClampedLocMatrix_def, rrLocMatrix_def, clampUnit_eq_self hc.le]
  congr 1; ext e
  rw [splitTheta_apply, splitTheta_apply]
  cases (blockSplitEquiv D h.assumption1.eight_dvd_D).symm e with
  | inl _ => rfl
  | inr j => simp [clampUnit_eq_self (hu j)]

private lemma measurable_rrClampedLocMatrix {R D : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (x y : CheckerboardState D) :
    Measurable (fun u : Fin (rrM D) → ℝ ↦ rrClampedLocMatrix h ε u x y) := by
  simp_rw [rrClampedLocMatrix_def, rareRefreshMatrix_apply]
  by_cases hxy : x.1 = y.1
  · simp only [hxy, ↓reduceIte]; exact measurable_const
  · simp only [hxy, ↓reduceIte]
    by_cases hx0 : x.1 = 0
    · simp only [hx0, ↓reduceIte, checkerboardLeftRightKernel_apply, splitTheta_apply]
      cases (blockSplitEquiv D h.eight_dvd_D).symm (x.2.1, y.2.1) with
      | inl _ => simp only [Sum.elim_inl]; exact measurable_const
      | inr j =>
        simp only [Sum.elim_inr]
        have hm : Measurable (fun u : Fin (rrM D) → ℝ ↦ clampUnit (u j)) :=
          measurable_clampUnit.comp (measurable_pi_apply j)
        refine measurable_const.mul (Measurable.div_const ?_ _)
        by_cases hpar : x.2.2 = y.2.2
        · simp only [hpar, ↓reduceIte]
          exact measurable_const.add hm
        · simp only [hpar, ↓reduceIte]
          exact measurable_const.sub hm
    · simp only [hx0, ↓reduceIte]; exact measurable_const

/-- Clamped trajectory Markov kernel indexed by `u`. -/
noncomputable def rrTrajKernelU {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) :
    Kernel (Fin (rrM D) → ℝ) (Fin m → CheckerboardState D) :=
  Kernel.mk (fun u ↦ trajectoryLaw (rrClampedLocMatrix h ε u)
      (isStochasticMatrix_rrClampedLocMatrix h ε u)
      (uniformCheckerboard D) (isProbDist_uniformCheckerboard_of_assumption1 h) m) (by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hsing (w : Fin m → CheckerboardState D) :
        Measurable fun u ↦ trajectoryLaw (rrClampedLocMatrix h ε u)
          (isStochasticMatrix_rrClampedLocMatrix h ε u)
          (uniformCheckerboard D) (isProbDist_uniformCheckerboard_of_assumption1 h) m {w} := by
      simp_rw [trajectoryLaw_singleton _ _ _ _ hm w]
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Finset.measurable_prod Finset.univ fun i _ ↦ measurable_rrClampedLocMatrix h ε _ _))
    rw [show (fun u ↦ trajectoryLaw (rrClampedLocMatrix h ε u)
          (isStochasticMatrix_rrClampedLocMatrix h ε u)
          (uniformCheckerboard D) (isProbDist_uniformCheckerboard_of_assumption1 h) m s) =
        fun u ↦ ∑ w : Fin m → CheckerboardState D,
          if w ∈ s then trajectoryLaw (rrClampedLocMatrix h ε u)
            (isStochasticMatrix_rrClampedLocMatrix h ε u)
            (uniformCheckerboard D) (isProbDist_uniformCheckerboard_of_assumption1 h) m {w}
          else 0 from
      funext fun u ↦ by
        rw [← Measure.tsum_indicator_apply_singleton _ s hs, tsum_fintype]
        exact Finset.sum_congr rfl fun w _ ↦ Set.indicator_apply s _ w]
    exact Finset.measurable_sum Finset.univ fun w _ ↦ by
      by_cases hw : w ∈ s <;> simp [hw, hsing w])

lemma rrTrajKernelU_apply {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ)
    (u : Fin (rrM D) → ℝ) :
    rrTrajKernelU h m hm ε u =
      trajectoryLaw (rrClampedLocMatrix h ε u) (isStochasticMatrix_rrClampedLocMatrix h ε u)
        (uniformCheckerboard D) (isProbDist_uniformCheckerboard_of_assumption1 h) m := by
  rw [rrTrajKernelU]; rfl

instance instIsMarkovKernelRrTrajKernelU {R D : ℕ} (h : Assumption1 R D) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) : IsMarkovKernel (rrTrajKernelU h m hm ε) :=
  ⟨fun u ↦ by rw [rrTrajKernelU_apply]; infer_instance⟩

private lemma reconKernel_comp_rrFixedMarkKernelU {R D m : ℕ} {ε : ℝ}
    (h : Assumption2 R D ε) (hm : 1 ≤ m) (u : Fin (rrM D) → ℝ) :
    reconKernel D m h.assumption1 ∘ₘ rrFixedMarkKernelU h.assumption1 m ε u =
      rrTrajKernelU h.assumption1 m hm ε u := by
  have hc : |rrLocC R D ε| ≤ 1 := (lem_coefficient_validity_check h).2.1.le
  have heq_sym : rrSymbolMeasure R D (rrLocC R D ε) u =
      rrSymbolMeasure R D (rrLocC R D ε) (fun e ↦ clampUnit (u e)) := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [rrSymbolMeasure_singleton, rrSymbolMeasure_singleton]
    rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩
    · rw [rrSymbolPMF_inl_noRefresh, rrSymbolPMF_inl_noRefresh]
    · rw [rrSymbolPMF_inl_controlMark, rrSymbolPMF_inl_controlMark]
    · rw [rrSymbolPMF_inr, rrSymbolPMF_inr, clampUnit_eq_self (abs_clampUnit_le_one _)]
  rw [rrFixedMarkKernelU_apply, rrTrajKernelU_apply,
    show (Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolMeasure R D (rrLocC R D ε) u) =
      Measure.pi fun _ : Fin (m - 1) ↦
        rrSymbolMeasure R D (rrLocC R D ε) (fun e ↦ clampUnit (u e)) by simp_rw [heq_sym],
    reconKernel_comp_pi_eq_trajectoryLaw h.assumption1 hm hc (fun e ↦ abs_clampUnit_le_one (u e))]
  have heq_mat : rareRefreshMatrix R D (splitTheta D h.assumption1.eight_dvd_D (rrLocC R D ε)
      (fun e ↦ clampUnit (u e))) = rrClampedLocMatrix h.assumption1 ε u := by
    rw [rrClampedLocMatrix_def, clampUnit_eq_self hc]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [trajectoryLaw_singleton _ _ _ _ hm w, trajectoryLaw_singleton _ _ _ _ hm w]
  simp_rw [heq_mat]

lemma rrTrajKernelU_comp_eq_reconKernel_comp {R D m : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (μ : Measure (Fin (rrM D) → ℝ)) :
    rrTrajKernelU h.assumption1 m hm ε ∘ₘ μ =
      reconKernel D m h.assumption1 ∘ₘ (rrFixedMarkKernelU h.assumption1 m ε ∘ₘ μ) := by
  rw [Measure.comp_assoc]
  refine Measure.comp_congr (ae_of_all _ fun u ↦ ?_)
  exact (reconKernel_comp_rrFixedMarkKernelU h hm u).symm

end ExperimentKernels

/-! ### 2. Poissonization TV bound and de-Poissonization (`< 1 / 40`) -/

section PoissonAndDePoisson

private lemma rrFixedMarkKernelU_comp_map {R D m : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (ν : Measure (Fin (rrM D) → ℝ)) :
    rrFixedMarkKernelU h m ε ∘ₘ (ν.map (rrAffineVec R D ε)) =
      rrFixedMarkKernelZ h m ε ∘ₘ ν := by
  have _ := measurableSingletonClass_rrSymbol D
  have _ := isMarkovKernel_rrFixedMarkKernelU h m ε
  have _ := isMarkovKernel_rrFixedMarkKernelZ h m ε
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton w) (Kernel.aemeasurable _),
    Measure.bind_apply (measurableSet_singleton w) (Kernel.aemeasurable _),
    lintegral_map _ (measurable_rrAffineVec R D ε)]
  · refine lintegral_congr fun z ↦ ?_
    rw [rrFixedMarkKernelZ_apply, rrFixedMarkKernelU_apply]
  · exact (Kernel.measurable_coe _ (measurableSet_singleton w))

private lemma rrH_sq_le_of_assumption2 {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    {m : ℕ} (hm_le : ((m - 1 : ℕ) : ℝ) ≤
      cInf * (rrM D : ℝ) / ((1 / (R : ℝ)) * (rrLocEta ε) ^ 2 * (rrEll D : ℝ))) :
    ((((m - 1 : ℕ) : ℝ) * (1 / (R : ℝ)) / (rrM D : ℝ)) / (1 - (rrLocTau R) ^ 2)) *
        (rrLocH R D ε) ^ 2 ≤
      ((rrEll D : ℕ) : ℝ) / (32 * Real.exp 1) := by
  obtain ⟨_, _, ⟨hw_lo, _⟩, ⟨htau_pos, htau_lt, _⟩, _⟩ :=
    lem_rr_localised_lag_bounds h.assumption1
  have hRpos : (0 : ℝ) < R := h.assumption1.R_pos_real
  have hMpos : (0 : ℝ) < (rrM D : ℝ) := by exact_mod_cast one_le_rrM h.assumption1
  have hℓ_pos : (0 : ℝ) < (rrEll D : ℝ) := by exact_mod_cast one_le_rrEll h.assumption1
  have hη_pos : 0 < rrLocEta ε := by rw [rrLocEta_def]; exact mul_pos xiZero_pos h.eps_pos
  have hγ_ge : bernsteinAbsConst / (rrEll D : ℝ) ≤ rrLocGamma D := rrLocGamma_ge h.assumption1
  have ha_pos : 0 < bernsteinAbsConst := bernsteinAbsConst_pos
  have hcInf_pos : 0 < cInf := cInf_pos
  have hexp_pos : 0 < Real.exp (-320 / 99) := Real.exp_pos _
  have hτ_one_sub : (1 - 1 / 10000 : ℝ) ≤ 1 - (rrLocTau R) ^ 2 := by
    rw [rrLocTau_def, rrLocS_def]
    have hτ_lt' : rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5)) ≤ 1 / 100 := by linarith
    have hτ_sq : (rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5))) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ htau_pos.le hτ_lt' 2
    linarith
  have hden_pos : (0 : ℝ) < 1 - 1 / 10000 := by norm_num
  have hlam_le : ((m - 1 : ℕ) : ℝ) * (1 / (R : ℝ)) / (rrM D : ℝ) ≤
      cInf / ((rrLocEta ε) ^ 2 * (rrEll D : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ (1 / (R : ℝ)) / (rrM D : ℝ))
    have hRne := hRpos.ne'
    have hMne := hMpos.ne'
    have hηne := hη_pos.ne'
    have hℓne := hℓ_pos.ne'
    calc ((m - 1 : ℕ) : ℝ) * (1 / (R : ℝ)) / (rrM D : ℝ)
        = ((m - 1 : ℕ) : ℝ) * ((1 / (R : ℝ)) / (rrM D : ℝ)) := by ring
      _ ≤ (cInf * (rrM D : ℝ) / ((1 / (R : ℝ)) * (rrLocEta ε) ^ 2 * (rrEll D : ℝ))) *
            ((1 / (R : ℝ)) / (rrM D : ℝ)) := h1
      _ = cInf / ((rrLocEta ε) ^ 2 * (rrEll D : ℝ)) := by field_simp
  have hwγ_ge : (16 / 5 : ℝ) * Real.exp (-320 / 99) * (bernsteinAbsConst / (rrEll D : ℝ)) ≤
      rrW R (rrLocS R) * rrLocGamma D := by
    rw [rrLocS_def]
    exact mul_le_mul hw_lo hγ_ge (div_nonneg ha_pos.le hℓ_pos.le) (rrW_nonneg h.assumption1 _)
  have hh_le : rrLocH R D ε ≤
      32 * rrLocEta ε /
        ((16 / 5 : ℝ) * Real.exp (-320 / 99) * (bernsteinAbsConst / (rrEll D : ℝ))) := by
    rw [rrLocH_def]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hwγ_ge
  have hh_sq : (rrLocH R D ε) ^ 2 ≤
      (32 * rrLocEta ε /
        ((16 / 5 : ℝ) * Real.exp (-320 / 99) * (bernsteinAbsConst / (rrEll D : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (rrLocH_pos h).le hh_le 2
  have hfrac_le :
      (((m - 1 : ℕ) : ℝ) * (1 / (R : ℝ)) / (rrM D : ℝ)) / (1 - (rrLocTau R) ^ 2) ≤
        (cInf / ((rrLocEta ε) ^ 2 * (rrEll D : ℝ))) / (1 - 1 / 10000) :=
    div_le_div₀ (by positivity) hlam_le hden_pos hτ_one_sub
  have hprod :
      ((((m - 1 : ℕ) : ℝ) * (1 / (R : ℝ)) / (rrM D : ℝ)) / (1 - (rrLocTau R) ^ 2)) *
          (rrLocH R D ε) ^ 2 ≤
        ((cInf / ((rrLocEta ε) ^ 2 * (rrEll D : ℝ))) / (1 - 1 / 10000)) *
          (32 * rrLocEta ε /
            ((16 / 5 : ℝ) * Real.exp (-320 / 99) * (bernsteinAbsConst / (rrEll D : ℝ)))) ^ 2 :=
    mul_le_mul hfrac_le hh_sq (sq_nonneg _) (by positivity)
  refine hprod.trans_eq ?_
  rw [cInf_def]
  have hηne := hη_pos.ne'
  have hℓne := hℓ_pos.ne'
  have hane := ha_pos.ne'
  have hexpne := hexp_pos.ne'
  have hexp1ne := (Real.exp_pos 1).ne'
  field_simp
  ring

private lemma poiMark_half_tvDist_lt {R D m : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    (hm_le : ((m - 1 : ℕ) : ℝ) ≤
      cInf * (rrM D : ℝ) / ((1 / (R : ℝ)) * (rrLocEta ε) ^ 2 * (rrEll D : ℝ))) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist
      (rrPoiMarkKernelZ h.assumption1 m ε ∘ₘ rrPriorZ0 D)
      (rrPoiMarkKernelZ h.assumption1 m ε ∘ₘ rrPriorZ1 D) < 1 / 80 := by
  let h1 := h.assumption1
  have _ := measurableSingletonClass_rrSymbol D
  have _ := neZero_div_four_of_assumption1 h1
  have _ := isMarkovKernel_rrSymbolKernelZ h1 ε
  have _ := isMarkovKernel_rrPoiMarkKernelZ h1 m ε
  let M : ℕ := rrM D
  let r : ℝ≥0 := ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩
  have hr_coe : (r : ℝ) = 2 * ((m - 1 : ℕ) : ℝ) := rfl
  let lam : ℝ := ((m - 1 : ℕ) : ℝ) * (1 / (R : ℝ)) / (M : ℝ)
  let τ : ℝ := rrLocTau R
  let hamp : ℝ := rrLocH R D ε
  let pFixed : RRFixedAlpha D → ℝ := fun a ↦ rrFixedPMF R D (rrLocC R D ε) a
  have hM1 : 1 ≤ M := one_le_rrM h1
  have hlam0 : 0 ≤ lam := by positivity
  obtain ⟨_, _, _, ⟨htau_pos, htau_lt, _⟩, _⟩ := lem_rr_localised_lag_bounds h1
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [rrLocTau_def, rrLocS_def]; exact htau_pos
  have hτ_lt : τ < 0.00658 := by dsimp only [τ]; rw [rrLocTau_def, rrLocS_def]; exact htau_lt
  have hτ0 : -1 < τ := by linarith
  have hτ1 : τ < 1 := by linarith
  have hh0 : 0 ≤ hamp := (rrLocH_pos h).le
  have hh_half : hamp ≤ τ / 2 := rrLocH_le_half_tau h
  have hlo : -1 ≤ τ - hamp := by linarith
  have hhi : τ + hamp ≤ 1 := by linarith
  have hRpos : (0 : ℝ) < R := h1.R_pos_real
  have hRne := hRpos.ne'
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMne := hMpos.ne'
  have hrec (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
      poissonHistReconKernel M r pFixed ∘ₘ
          (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ hamp ν) =
        rrPoiMarkKernelZ h1 m ε ∘ₘ (Measure.pi fun _ : Fin M ↦ ν) := by
    refine poissonHistReconKernel_comp_pi_poissonParityMixture M r hlam0 hτ0 hτ1 hh0 hlo hhi hν
      pFixed (rrSymbolKernelZ R D ε) (rrPoiMarkKernelZ h1 m ε)
      (fun z ↦ rrPoiMarkKernelZ_apply h1 m ε z) ?_ ?_ ?_
    · intro z a _
      rw [rrSymbolKernelZ_apply, rrSymbolMeasure_real_singleton h1, rrSymbolPMF_inl]
    · intro z e hz
      have hze := hz e (Set.mem_univ e)
      have haff_mem : rrAffineVec R D ε z e ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [rrAffineVec_apply, rrLocAffine_def]
        exact ⟨by nlinarith [hze.1, hze.2], by nlinarith [hze.1, hze.2]⟩
      rw [rrSymbolKernelZ_apply, rrSymbolMeasure_real_singleton h1, rrSymbolPMF_inr,
        clampUnit_eq_self (abs_le.mpr haff_mem), rrAffineVec_apply, rrLocAffine_def, hr_coe]
      dsimp only [lam, τ, hamp, M]
      simp only [↓reduceIte]
      field_simp
    · intro z e hz
      have hze := hz e (Set.mem_univ e)
      have haff_mem : rrAffineVec R D ε z e ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [rrAffineVec_apply, rrLocAffine_def]
        exact ⟨by nlinarith [hze.1, hze.2], by nlinarith [hze.1, hze.2]⟩
      rw [rrSymbolKernelZ_apply, rrSymbolMeasure_real_singleton h1, rrSymbolPMF_inr,
        clampUnit_eq_self (abs_le.mpr haff_mem), rrAffineVec_apply, rrLocAffine_def, hr_coe]
      dsimp only [lam, τ, hamp, M]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp
  have hrec0 := hrec (momentMatchMeasure₀ (rrEll D)) (momentMatchMeasure₀_compl_Icc_eq_zero _)
  have hrec1 := hrec (momentMatchMeasure₁ (rrEll D)) (momentMatchMeasure₁_compl_Icc_eq_zero _)
  change poissonHistReconKernel M r pFixed ∘ₘ
      (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ hamp (momentMatchMeasure₀ (rrEll D))) =
    rrPoiMarkKernelZ h1 m ε ∘ₘ rrPriorZ0 D at hrec0
  change poissonHistReconKernel M r pFixed ∘ₘ
      (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ hamp (momentMatchMeasure₁ (rrEll D))) =
    rrPoiMarkKernelZ h1 m ε ∘ₘ rrPriorZ1 D at hrec1
  have hdpi : MeasureTheory.tvDist
      (rrPoiMarkKernelZ h1 m ε ∘ₘ rrPriorZ0 D)
      (rrPoiMarkKernelZ h1 m ε ∘ₘ rrPriorZ1 D) ≤
      MeasureTheory.tvDist
        (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ hamp (momentMatchMeasure₀ (rrEll D)))
        (Measure.pi fun _ : Fin M ↦
          poissonParityMixture lam τ hamp (momentMatchMeasure₁ (rrEll D))) := by
    rw [← hrec0, ← hrec1]
    have _ := isProbabilityMeasure_poissonParityMixture hlam0 hτ0 hτ1 hh0 hlo hhi
      (momentMatchMeasure₀_compl_Icc_eq_zero (rrEll D))
    have _ := isProbabilityMeasure_poissonParityMixture hlam0 hτ0 hτ1 hh0 hlo hhi
      (momentMatchMeasure₁_compl_Icc_eq_zero (rrEll D))
    exact tvDist_comp_le (poissonHistReconKernel M r pFixed) (by simp)
  have hu : (lam / (1 - τ ^ 2)) * hamp ^ 2 ≤
      ((2 * Nat.ceil (2 * Real.log (40 * (M : ℝ))) : ℕ) : ℝ) / (32 * Real.exp 1) := by
    rw [← rrEll_def D]
    exact rrH_sq_le_of_assumption2 h hm_le
  have hpi := pi_poissonParityMixture_tvDist_lt hM1 hlam0 hτ0 hτ1 hh0 hlo hhi
    (momentMatchMeasure₀_compl_Icc_eq_zero (rrEll D))
    (momentMatchMeasure₁_compl_Icc_eq_zero (rrEll D))
    (fun j hj ↦ integral_pow_momentMatchMeasure₀_eq (rrEll D) (by rwa [rrEll_def])) hu
  linarith

/-- De-Poissonized total-variation bound `< 1 / 40` between the fixed-length marked sequence laws
under `rrPriorMu0` and `rrPriorMu1` when `m - 1 ≤ cInf * M / ((1 / R) * η^2 * ℓ)`. -/
theorem rrFixedMark_half_tvDist_lt {R D m : ℕ} {ε : ℝ} (h : Assumption2 R D ε) (hm : 1 ≤ m)
    (hm_le : ((m - 1 : ℕ) : ℝ) ≤
      cInf * (rrM D : ℝ) / ((1 / (R : ℝ)) * (rrLocEta ε) ^ 2 * (rrEll D : ℝ))) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist
      (rrFixedMarkKernelU h.assumption1 m ε ∘ₘ rrPriorMu0 R D ε)
      (rrFixedMarkKernelU h.assumption1 m ε ∘ₘ rrPriorMu1 R D ε) < 1 / 40 := by
  let h1 := h.assumption1
  have _ := measurableSingletonClass_rrSymbol D
  have _ := isMarkovKernel_rrSymbolKernelZ h1 ε
  have _ := isMarkovKernel_rrPoiMarkKernelZ h1 m ε
  have _ := isMarkovKernel_rrFixedMarkKernelZ h1 m ε
  rw [← rrPriorZ0_map_rrAffineVec R D ε, ← rrPriorZ1_map_rrAffineVec R D ε,
    rrFixedMarkKernelU_comp_map, rrFixedMarkKernelU_comp_map]
  have hde := dePoissonization_tvDist_le m hm (rrPriorZ0 D) (rrPriorZ1 D)
    (fun z ↦ rrSymbolKernelZ R D ε z) (fun z ↦ rrSymbolKernelZ R D ε z)
    (rrPoiMarkKernelZ h1 m ε) (rrPoiMarkKernelZ h1 m ε)
    (rrFixedMarkKernelZ h1 m ε) (rrFixedMarkKernelZ h1 m ε)
    (fun z ↦ rrPoiMarkKernelZ_apply h1 m ε z) (fun z ↦ rrPoiMarkKernelZ_apply h1 m ε z)
    (fun z ↦ rrFixedMarkKernelZ_apply h1 m ε z) (fun z ↦ rrFixedMarkKernelZ_apply h1 m ε z)
  exact half_tvDist_fixed_lt_of_poisson m hm hde (poiMark_half_tvDist_lt h hm_le)

end PoissonAndDePoisson

/-! ### 3. Conditioning on separating events and `R`-scale Le Cam lower bound -/

section ConditioningAndLeCam

private lemma tvDist_cond_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {U : Set α} (hU : MeasurableSet U) (hpos : μ U ≠ 0) :
    MeasureTheory.tvDist μ (μ[|U]) ≤ 2 * μ.real Uᶜ := by
  have _ := cond_isProbabilityMeasure hpos
  have huniv : μ Set.univ = (μ[|U]) Set.univ := by simp
  have hle : ∀ A : Set α, MeasurableSet A → μ A ≤ (μ[|U]) A + μ Uᶜ := by
    intro A _
    have hsplit : μ A = μ (A ∩ U) + μ (A \ U) := (measure_inter_add_sdiff A hU).symm
    have hμU_le : μ U ≤ 1 := (measure_mono (Set.subset_univ U)).trans_eq measure_univ
    have hinv_ge : 1 ≤ (μ U)⁻¹ := ENNReal.one_le_inv.mpr hμU_le
    have h1 : μ (A ∩ U) ≤ (μ[|U]) A := by
      rw [cond_apply hU μ A, Set.inter_comm U A]
      calc μ (A ∩ U) = 1 * μ (A ∩ U) := (one_mul _).symm
        _ ≤ (μ U)⁻¹ * μ (A ∩ U) := mul_le_mul_of_nonneg_right hinv_ge zero_le
    have h2 : μ (A \ U) ≤ μ Uᶜ := measure_mono (fun _ hx ↦ hx.2)
    rw [hsplit]
    exact add_le_add h1 h2
  have hetv : etvDist μ (μ[|U]) ≤ 2 * μ Uᶜ := (etvDist_le_two_mul_iff huniv).mpr hle
  have htoReal := ENNReal.toReal_mono (by
    refine ENNReal.mul_ne_top (by simp) (measure_ne_top μ Uᶜ)) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
  exact htoReal

private lemma measureReal_cond_traj_le {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (hδ0 : 0 ≤ δ) (μ : Measure (Fin (rrM D) → ℝ)) [IsProbabilityMeasure μ]
    {U : Set (Fin (rrM D) → ℝ)} (hUm : MeasurableSet U) (hU_pos : μ U ≠ 0)
    (hU_sub : ∀ u ∈ U, ∀ e, |u e| ≤ 1)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    {I : Set ℕ} (herr : ∀ u ∈ U,
      (est ∘ₘ rrTrajKernelU h.assumption1 m hm ε u).real Iᶜ ≤ δ) :
    (est ∘ₘ (rrTrajKernelU h.assumption1 m hm ε ∘ₘ (μ[|U]))).real Iᶜ ≤ δ := by
  have _ := cond_isProbabilityMeasure hU_pos
  have _ := hU_sub
  rw [Measure.real, Measure.comp_assoc,
    Measure.bind_apply (MeasurableSet.of_discrete (s := Iᶜ)) (Kernel.aemeasurable _)]
  have hae : ∀ᵐ u ∂(μ[|U]),
      (est ∘ₖ rrTrajKernelU h.assumption1 m hm ε) u Iᶜ ≤ ENNReal.ofReal δ := by
    filter_upwards [ae_cond_mem hUm] with u hu
    rw [Kernel.comp_apply]
    have hr := herr u hu
    rw [Measure.real] at hr
    calc (est ∘ₘ rrTrajKernelU h.assumption1 m hm ε u) Iᶜ
        = ENNReal.ofReal ((est ∘ₘ rrTrajKernelU h.assumption1 m hm ε u) Iᶜ).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hr
  have hlint := lintegral_mono_ae hae
  rw [lintegral_const, measure_univ, mul_one] at hlint
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hδ0)

/-- Sample-size lower bound on the `R` scale from the varying-coefficient checkerboard priors:
for `R, D, ε` satisfying `Assumption2`, `m ≥ 1`, `0 < δ ≤ 19 / 40`, and any randomized estimator
`est` with failure probability `≤ δ` across `rrLocP0 ∪ rrLocP1`, we must have
`m - 1 > cInf * M / ((1 / R) * η^2 * ℓ)`. -/
theorem rrSupport_R_lower_bound {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε) (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 19 / 40)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr : ∀ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε, ∀ hP : IsStochasticMatrix P,
      estimatorFailureProb P hP (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ) :
    cInf * (rrM D : ℝ) / ((1 / (R : ℝ)) * (rrLocEta ε) ^ 2 * (rrEll D : ℝ)) <
      ((m - 1 : ℕ) : ℝ) := by
  by_contra! hm_le
  have hconc := lem_loc_profile_concentration h
  have hsupp := lem_loc_hidden_coefficient_support h
  have hU0m : MeasurableSet (rrLocU0 R D ε) := measurableSet_rrLocU0 R D ε
  have hU1m : MeasurableSet (rrLocU1 R D ε) := measurableSet_rrLocU1 R D ε
  let μ₀ := rrPriorMu0 R D ε
  let μ₁ := rrPriorMu1 R D ε
  have hμ0_real : (79 / 80 : ℝ) ≤ μ₀.real (rrLocU0 R D ε) := hconc.1.1
  have hμ1_real : (79 / 80 : ℝ) ≤ μ₁.real (rrLocU1 R D ε) := hconc.1.2
  have hμ0_ne : μ₀ (rrLocU0 R D ε) ≠ 0 := fun hz ↦ by
    simp [Measure.real, hz] at hμ0_real
    linarith
  have hμ1_ne : μ₁ (rrLocU1 R D ε) ≠ 0 := fun hz ↦ by
    simp [Measure.real, hz] at hμ1_real
    linarith
  have hc0_compl : μ₀.real (rrLocU0 R D ε)ᶜ ≤ 1 / 80 := by
    have hsum : μ₀.real (rrLocU0 R D ε) + μ₀.real (rrLocU0 R D ε)ᶜ = 1 := by
      simp only [Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hU0m, measure_univ, ENNReal.toReal_one]
    linarith
  have hc1_compl : μ₁.real (rrLocU1 R D ε)ᶜ ≤ 1 / 80 := by
    have hsum : μ₁.real (rrLocU1 R D ε) + μ₁.real (rrLocU1 R D ε)ᶜ = 1 := by
      simp only [Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hU1m, measure_univ, ENNReal.toReal_one]
    linarith
  have _ := cond_isProbabilityMeasure hμ0_ne
  have _ := cond_isProbabilityMeasure hμ1_ne
  let ν₀ := rrTrajKernelU h.assumption1 m hm ε ∘ₘ (μ₀[|rrLocU0 R D ε])
  let ν₁ := rrTrajKernelU h.assumption1 m hm ε ∘ₘ (μ₁[|rrLocU1 R D ε])
  have htv_fixed := rrFixedMark_half_tvDist_lt h hm hm_le
  have htv_cond0 : (1 / 2 : ℝ) * MeasureTheory.tvDist (μ₀[|rrLocU0 R D ε]) μ₀ ≤ 1 / 80 := by
    rw [MeasureTheory.tvDist_comm]
    linarith [tvDist_cond_le μ₀ hU0m hμ0_ne]
  have htv_cond1 : (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ (μ₁[|rrLocU1 R D ε]) ≤ 1 / 80 := by
    linarith [tvDist_cond_le μ₁ hU1m hμ1_ne]
  have htv_traj_lt : (1 / 2 : ℝ) * MeasureTheory.tvDist ν₀ ν₁ < 1 / 20 := by
    have _ := isMarkovKernel_rrFixedMarkKernelU h.assumption1 m ε
    let fm := rrFixedMarkKernelU h.assumption1 m ε
    have h1 : MeasureTheory.tvDist ν₀ ν₁ ≤
        MeasureTheory.tvDist (fm ∘ₘ (μ₀[|rrLocU0 R D ε])) (fm ∘ₘ (μ₁[|rrLocU1 R D ε])) := by
      dsimp only [ν₀, ν₁, fm]
      rw [rrTrajKernelU_comp_eq_reconKernel_comp h hm _,
        rrTrajKernelU_comp_eq_reconKernel_comp h hm _]
      exact tvDist_comp_le (reconKernel D m h.assumption1) (by simp)
    have htri := (tvDist_triangle (fm ∘ₘ (μ₀[|rrLocU0 R D ε])) (fm ∘ₘ μ₀)
      (fm ∘ₘ (μ₁[|rrLocU1 R D ε]))).trans (add_le_add le_rfl
        (tvDist_triangle (fm ∘ₘ μ₀) (fm ∘ₘ μ₁) (fm ∘ₘ (μ₁[|rrLocU1 R D ε]))))
    have hc0 : MeasureTheory.tvDist (fm ∘ₘ (μ₀[|rrLocU0 R D ε])) (fm ∘ₘ μ₀) ≤
        MeasureTheory.tvDist (μ₀[|rrLocU0 R D ε]) μ₀ :=
      tvDist_comp_le fm (by simp)
    have hc1 : MeasureTheory.tvDist (fm ∘ₘ μ₁) (fm ∘ₘ (μ₁[|rrLocU1 R D ε])) ≤
        MeasureTheory.tvDist μ₁ (μ₁[|rrLocU1 R D ε]) :=
      tvDist_comp_le fm (by simp)
    linarith
  have hU0_abs : ∀ u ∈ rrLocU0 R D ε, ∀ e, |u e| ≤ 1 := fun u hu e ↦ by
    rw [mem_rrLocU0_iff] at hu
    have hm_supp := hsupp.1.2 (hu.1 e)
    exact abs_le.mpr ⟨by linarith [hm_supp.1, hsupp.2.2.2.1],
      by linarith [hm_supp.2, hsupp.2.2.2.2]⟩
  have hU1_abs : ∀ u ∈ rrLocU1 R D ε, ∀ e, |u e| ≤ 1 := fun u hu e ↦ by
    rw [mem_rrLocU1_iff] at hu
    have hm_supp := hsupp.2.1.2 (hu.1 e)
    exact abs_le.mpr ⟨by linarith [hm_supp.1, hsupp.2.2.2.1],
      by linarith [hm_supp.2, hsupp.2.2.2.2]⟩
  let I₀ : Set ℕ := Set.Iic (rrLocS R)
  let I₁ : Set ℕ := Set.Ioi (rrLocS R)
  have hdisj : Disjoint I₀ I₁ := Set.Iic_disjoint_Ioi le_rfl
  have hcond0_err : (est ∘ₘ ν₀).real I₀ᶜ ≤ δ := by
    refine measureReal_cond_traj_le h hm hδ0.le μ₀ hU0m hμ0_ne hU0_abs est fun u hu ↦ ?_
    have hP_mem0 : rrLocMatrix h.assumption1 ε u ∈ rrLocP0 h.assumption1 ε := by
      rw [mem_rrLocP0_iff]
      exact ⟨u, hu, rfl⟩
    have hP_mem :
        rrLocMatrix h.assumption1 ε u ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε :=
      Or.inl hP_mem0
    have hu_mem := (mem_rrLocU0_iff R D ε u).mp hu
    have hP_sto : IsStochasticMatrix (rrLocMatrix h.assumption1 ε u) := by
      rw [rrLocMatrix_def]
      exact isStochasticMatrix_rareRefreshMatrix_of_le h.assumption1 fun b ↦
        (abs_splitTheta_lt_one h.assumption1.eight_dvd_D (lem_coefficient_validity_check h).2.1
          (fun e ↦ abs_lt.mpr (by
            have hm_supp := hsupp.1.2 (hu_mem.1 e)
            exact ⟨by linarith [hm_supp.1, hsupp.2.2.2.1],
              by linarith [hm_supp.2, hsupp.2.2.2.2]⟩)) b).le
    have hβ_le : betaMixingCoeff (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D)
        (rrLocS R) ≤ xiZero * (1 - ε) := by
      rw [xiZero_def]
      have h1 := hconc.2.1 _ hP_mem0
      linarith
    have hband_sub : toleranceBand (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D)
        xiZero ε ⊆ I₀ := by
      intro t ht
      rw [mem_toleranceBand_iff] at ht
      exact ht.2.trans (averageMixingTime_le_of_le hβ_le)
    have heq_traj : rrTrajKernelU h.assumption1 m hm ε u =
        trajectoryLaw (rrLocMatrix h.assumption1 ε u) hP_sto (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m := by
      rw [rrTrajKernelU_apply]
      refine Measure.ext_of_singleton fun w ↦ ?_
      rw [trajectoryLaw_singleton _ _ _ _ hm w, trajectoryLaw_singleton _ _ _ _ hm w,
        rrClampedLocMatrix_eq_rrLocMatrix h (hU0_abs u hu)]
    rw [heq_traj]
    have hmono : (est ∘ₘ trajectoryLaw (rrLocMatrix h.assumption1 ε u) hP_sto
          (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m).real I₀ᶜ ≤
        (est ∘ₘ trajectoryLaw (rrLocMatrix h.assumption1 ε u) hP_sto (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m).real
          (toleranceBand (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D) xiZero ε)ᶜ :=
      measureReal_mono (Set.compl_subset_compl.mpr hband_sub)
    have herr_u := herr _ hP_mem hP_sto
    rw [estimatorFailureProb_def, ← Measure.real_def] at herr_u
    exact hmono.trans herr_u
  have hcond1_err : (est ∘ₘ ν₁).real I₁ᶜ ≤ δ := by
    refine measureReal_cond_traj_le h hm hδ0.le μ₁ hU1m hμ1_ne hU1_abs est fun u hu ↦ ?_
    have hP_mem1 : rrLocMatrix h.assumption1 ε u ∈ rrLocP1 h.assumption1 ε := by
      rw [mem_rrLocP1_iff]
      exact ⟨u, hu, rfl⟩
    have hP_mem :
        rrLocMatrix h.assumption1 ε u ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε :=
      Or.inr hP_mem1
    have hu_mem := (mem_rrLocU1_iff R D ε u).mp hu
    have hu_abs : ∀ e, |u e| < 1 := fun e ↦ abs_lt.mpr (by
      have hm_supp := hsupp.2.1.2 (hu_mem.1 e)
      exact ⟨by linarith [hm_supp.1, hsupp.2.2.2.1], by linarith [hm_supp.2, hsupp.2.2.2.2]⟩)
    have hθ_abs :
        ∀ b : BlockIdx D, |splitTheta D h.assumption1.eight_dvd_D (rrLocC R D ε) u b| < 1 :=
      abs_splitTheta_lt_one h.assumption1.eight_dvd_D (lem_coefficient_validity_check h).2.1 hu_abs
    have hP_sto : IsStochasticMatrix (rrLocMatrix h.assumption1 ε u) := by
      rw [rrLocMatrix_def]; exact isStochasticMatrix_rareRefreshMatrix h.assumption1 hθ_abs
    have hUE : isUniformlyErgodicMatrix (rrLocMatrix h.assumption1 ε u) := by
      rw [rrLocMatrix_def]; exact isUniformlyErgodicMatrix_rareRefreshMatrix h.assumption1 hθ_abs
    have hπ := isStationaryMeasure_rareRefreshMatrix h.assumption1
      (splitTheta D h.assumption1.eight_dvd_D (rrLocC R D ε) u)
    rw [← rrLocMatrix_def h.assumption1 ε u] at hπ
    have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h.assumption1
    have hthresh_pos : 0 < xiZero * (1 + ε) := by
      have := xiZero_pos; have := h.eps_pos; positivity
    have hreach := betaMixingCoeff_averageMixingTime_le
      (hUE.exists_betaMixingCoeff_le hπ hπ_prob hthresh_pos)
    have hβ_gt : xiZero * (1 + ε) <
        betaMixingCoeff (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D) (rrLocS R) := by
      rw [xiZero_def]
      have h1 := hconc.2.2 _ hP_mem1
      linarith
    have hlt_avg : rrLocS R <
        averageMixingTime (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D)
          (xiZero * (1 + ε)) := by
      by_contra! hle
      have hant := betaMixingCoeff_antitone hP_sto hπ_prob.nonneg hπ hle
      linarith
    have hband_sub : toleranceBand (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D)
        xiZero ε ⊆ I₁ := by
      intro t ht
      rw [mem_toleranceBand_iff] at ht
      exact lt_of_lt_of_le hlt_avg ht.1
    have heq_traj : rrTrajKernelU h.assumption1 m hm ε u =
        trajectoryLaw (rrLocMatrix h.assumption1 ε u) hP_sto (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m := by
      rw [rrTrajKernelU_apply]
      refine Measure.ext_of_singleton fun w ↦ ?_
      rw [trajectoryLaw_singleton _ _ _ _ hm w, trajectoryLaw_singleton _ _ _ _ hm w,
        rrClampedLocMatrix_eq_rrLocMatrix h (hU1_abs u hu)]
    rw [heq_traj]
    have hmono : (est ∘ₘ trajectoryLaw (rrLocMatrix h.assumption1 ε u) hP_sto
          (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m).real I₁ᶜ ≤
        (est ∘ₘ trajectoryLaw (rrLocMatrix h.assumption1 ε u) hP_sto (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m).real
          (toleranceBand (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D) xiZero ε)ᶜ :=
      measureReal_mono (Set.compl_subset_compl.mpr hband_sub)
    have herr_u := herr _ hP_mem hP_sto
    rw [estimatorFailureProb_def, ← Measure.real_def] at herr_u
    exact hmono.trans herr_u
  have htv_le_delta : (1 / 2 : ℝ) * MeasureTheory.tvDist ν₀ ν₁ < 1 - 2 * δ := by linarith
  exact (not_estimator_of_tvDist_lt ν₀ ν₁ est MeasurableSet.of_discrete hdisj htv_le_delta)
    ⟨hcond0_err, hcond1_err⟩

end ConditioningAndLeCam

end Papers.arxiv_2610_10860
