module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.SumGraphConductance
public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.LazyKernel
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.MarkovChain.RelaxationTime
import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral-Gap Bridge, Active-Support Restriction, and Conditional TV Perturbation

This module bridges `Kernel.spectralGap` on the standard lazy kernel of a reversible finite Markov
chain to `Matrix.absSpectralGap`, constructs the active-support conductance sub-network restriction
(`conductanceSubNetwork`, `conductanceSubMatrix`), proves bottleneck-ratio and spectral-gap
preservation on active closed supports, establishes the conditional total-variation perturbation
lemma (`tvDist_cond_le_of_tvDist_le`) and lazy-walk conditional mixing bound
(`tvDist_stdLazyKernel_pow_cond_le`), and derives the lazy Cheeger-mixing bridge
(`conductance_lazy_mixing_bounds`).

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`):
- Conditional total-variation perturbation (`appendix/aoar_vgb.tex:918-949`):
  `tvDist_cond_le_of_tvDist_le`, `tvDist_stdLazyKernel_pow_cond_le`.
- Active-support lazy spectral-gap bridge: `kernel_spectralGap_stdLazyKernel_eq_absSpectralGap`,
  `spectralGap_stdLazyKernel_eq_absSpectralGap_conductanceSubMatrix`,
  `conductance_lazy_mixing_bounds`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix ProbabilityTheory

namespace Papers.arxiv_2606_28301

/-! ### 1. Eigenvalue Spectral Gap Bridge and Active-Support Restriction -/

section SpectralGapBridge

private lemma mem_spectrum_real_of_mulVec_eq {T : Type*} [Fintype T] [DecidableEq T]
    {A : Matrix T T ℝ} {r : ℝ} {f : T → ℝ} (hf : f ≠ 0) (hmul : A *ᵥ f = r • f) :
    r ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h0 : (algebraMap ℝ (Matrix T T ℝ) r - A) *ᵥ f = 0 := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmul, sub_self]
  have h1 : f = 0 := calc
    f = (1 : Matrix T T ℝ) *ᵥ f := (Matrix.one_mulVec f).symm
    _ = ((↑u⁻¹ : Matrix T T ℝ) * ↑u) *ᵥ f := by rw [u.inv_mul]
    _ = (↑u⁻¹ : Matrix T T ℝ) *ᵥ ((u : Matrix T T ℝ) *ᵥ f) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (↑u⁻¹ : Matrix T T ℝ) *ᵥ 0 := by rw [hu, h0]
    _ = 0 := Matrix.mulVec_zero _
  exact hf h1

/-- Exact equality between the variational spectral gap of the standard lazy kernel of a
reversible row-stochastic matrix (on a strictly positive probability measure) and
`Matrix.absSpectralGap` of its lazy transition matrix. -/
theorem kernel_spectralGap_stdLazyKernel_eq_absSpectralGap {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T] (M : Matrix.rowStochastic ℝ≥0 T)
    (μ : Measure T) [IsProbabilityMeasure μ] (hμ : ∀ x : T, 0 < μ.real {x})
    (hrev : ProbabilityTheory.IsReversibleMeasure (fun x y : T ↦ (M.val x y : ℝ))
      (fun x ↦ μ.real {x})) :
    (Matrix.rowStochastic.toKernel M).stdLazyKernel.spectralGap μ =
      (Matrix.of fun x y : T ↦ (M.val x y : ℝ)).lazyChain.absSpectralGap := by
  classical
  let P : Matrix T T ℝ := Matrix.of fun x y : T ↦ (M.val x y : ℝ)
  change _ = P.lazyChain.absSpectralGap
  let π : T → ℝ := fun x ↦ μ.real {x}
  have hP : ProbabilityTheory.IsStochasticMatrix P := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun _ _ ↦ NNReal.coe_nonneg _, fun x ↦ ?_⟩
    simp only [P, Matrix.of_apply]
    exact_mod_cast Matrix.sum_row_of_mem_rowStochastic M.property x
  have hπ_prob : ProbabilityTheory.IsProbDist π :=
    ⟨fun _ ↦ measureReal_nonneg, by
      simp only [π, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]⟩
  have hμ_real : ∀ x : T, ((μ {x}).toNNReal : ℝ) = μ.real {x} := fun x ↦ by
    rw [Measure.real_def, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top μ {x})]
  have hrevK : (Matrix.rowStochastic.toKernel M).IsReversible μ :=
    (ProbabilityTheory.isReversible_toKernel_iff_isReversibleMeasure M μ).mpr fun x y ↦
      NNReal.coe_injective (by simpa [hμ_real, P] using hrev x y)
  have hinvK := hrevK.invariant
  have hstep : ∀ (f : T → ℝ) (x : T),
      ProbabilityTheory.markovStepOp (Matrix.rowStochastic.toKernel M).stdLazyKernel f x =
        (P.lazyChain *ᵥ f) x := fun f x ↦ by
    rw [ProbabilityTheory.Kernel.markovStepOp_stdLazyKernel_of_finite,
      ProbabilityTheory.Kernel.markovStepOp_eq_sum]
    have hrow : ∀ y : T, ((Matrix.rowStochastic.toKernel M) x).real {y} = P x y := fun y ↦ by
      rw [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]; rfl
    simp only [hrow, Matrix.mulVec, dotProduct, Matrix.lazyChain_apply, mul_assoc, ← Finset.mul_sum,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  rcases subsingleton_or_nontrivial T with hsub | hnt
  · have hcut : ¬ {A : Set T | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty := by
      rintro ⟨A, hA₀, hA₁⟩
      obtain ⟨x, hx⟩ : A.Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hA₀
        exact lt_irrefl 0 hA₀
      have hAu : A = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦
        Subsingleton.elim y x ▸ hx
      rw [hAu, probReal_univ] at hA₁; linarith
    have hvar : ¬ ∃ f : T → ℝ, 0 < ProbabilityTheory.Kernel.stationaryVar μ f :=
      mt (ProbabilityTheory.Kernel.exists_stationaryVar_pos_iff_nonempty_cut μ).mp hcut
    rw [ProbabilityTheory.Kernel.spectralGap_def _ _,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvar), Matrix.absSpectralGap_def,
      Matrix.secondEigenvalueAbs_eq_zero_of_subsingleton (Matrix.isStochasticMatrix_lazyChain hP)
        (Matrix.isReversibleMeasure_lazyChain hrev) hπ_prob hμ, sub_zero]
  · have hPl := Matrix.isStochasticMatrix_lazyChain hP
    have hrevl := Matrix.isReversibleMeasure_lazyChain hrev
    obtain ⟨f, r, hf_ne, hf_mean, hf_eig, hr_abs⟩ :=
      Matrix.exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs hPl hrevl hπ_prob hμ
    have hr_nn : 0 ≤ r := Matrix.nonneg_of_mem_spectrum_lazyChain hP hrev hπ_prob hμ
      (mem_spectrum_real_of_mulVec_eq hf_ne hf_eig)
    have hgap_rhs : P.lazyChain.absSpectralGap = 1 - r := by
      rw [Matrix.absSpectralGap_def, ← hr_abs, abs_of_nonneg hr_nn]
    have hf_mean' : ProbabilityTheory.Kernel.stationaryMean μ f = 0 := by
      rw [ProbabilityTheory.Kernel.stationaryMean_def]
      simpa [ProbabilityTheory.l2Inner_def, π] using hf_mean
    have hf_var_pos : 0 < ProbabilityTheory.Kernel.stationaryVar μ f := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : T, f x₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hf_ne (funext h0)
      rw [ProbabilityTheory.Kernel.stationaryVar_def]
      simp_rw [hf_mean', sub_zero]
      exact lt_of_lt_of_le (mul_pos (hμ x₀) (sq_pos_of_ne_zero hx₀))
        (Finset.single_le_sum (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
          (Finset.mem_univ x₀))
    apply le_antisymm
    · have hf_E : (Matrix.rowStochastic.toKernel M).stdLazyKernel.dirichletEnergy μ f =
          (1 - r) * ProbabilityTheory.Kernel.stationaryVar μ f := by
        rw [ProbabilityTheory.Kernel.dirichletEnergy_def,
          ProbabilityTheory.Kernel.dirichletForm_def,
          ProbabilityTheory.Kernel.stationaryInner_def, ProbabilityTheory.Kernel.stationaryVar_def]
        simp_rw [hf_mean', sub_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hstep f x, congrFun hf_eig x, Pi.smul_apply, smul_eq_mul]; ring
      have hpoinc := hinvK.stdLazyKernel.isPoincareConstant_spectralGap f
      rw [hf_E] at hpoinc; rw [hgap_rhs]
      exact le_of_mul_le_mul_right hpoinc hf_var_pos
    · rw [hinvK.stdLazyKernel.le_spectralGap_iff_isPoincareConstant ⟨f, hf_var_pos⟩,
        ProbabilityTheory.Kernel.isPoincareConstant_iff]
      intro g
      obtain ⟨hg₀_mean, hg_var, _, hg_E⟩ := hinvK.stdLazyKernel.center_stationaryVar_and_energy g
      let g₀ : T → ℝ := fun x ↦ g x - ProbabilityTheory.Kernel.stationaryMean μ g
      have hinner_eq : ∀ u v : T → ℝ,
          ProbabilityTheory.Kernel.stationaryInner μ u v = ProbabilityTheory.l2Inner π u v :=
        fun u v ↦ by
          simp only [ProbabilityTheory.Kernel.stationaryInner_def, ProbabilityTheory.l2Inner_def,
            π]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hg₀_l2 : ProbabilityTheory.l2Inner π g₀ (fun _ ↦ 1) = 0 := by
        dsimp only [π]
        rw [ProbabilityTheory.l2Inner_def]
        simpa [← ProbabilityTheory.Kernel.stationaryMean_def] using hg₀_mean
      have hcontr := Matrix.l2Inner_pow_mulVec_le hPl hrevl hπ_prob hμ 1 hg₀_l2
      rw [pow_one, mul_one] at hcontr
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : T ↦ Real.sqrt (π x) * (P.lazyChain *ᵥ g₀) x)
        (fun x : T ↦ Real.sqrt (π x) * g₀ x)
      have hcs_rew : ∀ u v : T → ℝ,
          (∑ x : T, (Real.sqrt (π x) * u x) * (Real.sqrt (π x) * v x)) =
            ProbabilityTheory.l2Inner π u v := fun u v ↦ by
        rw [ProbabilityTheory.l2Inner_def]
        exact Finset.sum_congr rfl fun x _ ↦ by
          calc (Real.sqrt (π x) * u x) * (Real.sqrt (π x) * v x)
              = (Real.sqrt (π x) * Real.sqrt (π x)) * (u x * v x) := by ring
            _ = π x * (u x * v x) := by rw [Real.mul_self_sqrt measureReal_nonneg]
      simp only [sq] at hcs
      rw [hcs_rew _ _, hcs_rew _ _, hcs_rew _ _] at hcs
      have hnn := ProbabilityTheory.l2Inner_self_nonneg (fun x ↦ (hμ x).le) g₀
      have hmul_cs : ProbabilityTheory.l2Inner π (P.lazyChain *ᵥ g₀) g₀ ^ 2 ≤
          (P.lazyChain.secondEigenvalueAbs * ProbabilityTheory.l2Inner π g₀ g₀) ^ 2 := calc
        ProbabilityTheory.l2Inner π (P.lazyChain *ᵥ g₀) g₀ ^ 2
            ≤ ProbabilityTheory.l2Inner π (P.lazyChain *ᵥ g₀) (P.lazyChain *ᵥ g₀) *
                ProbabilityTheory.l2Inner π g₀ g₀ := by simpa only [← sq] using hcs
        _ ≤ (P.lazyChain.secondEigenvalueAbs ^ 2 * ProbabilityTheory.l2Inner π g₀ g₀) *
                ProbabilityTheory.l2Inner π g₀ g₀ := mul_le_mul_of_nonneg_right hcontr hnn
        _ = (P.lazyChain.secondEigenvalueAbs * ProbabilityTheory.l2Inner π g₀ g₀) ^ 2 := by ring
      have hcross : ProbabilityTheory.l2Inner π (P.lazyChain *ᵥ g₀) g₀ ≤
          P.lazyChain.secondEigenvalueAbs * ProbabilityTheory.l2Inner π g₀ g₀ :=
        le_of_sq_le_sq hmul_cs (mul_nonneg (Matrix.secondEigenvalueAbs_nonneg _) hnn)
      have hstep_g₀ : ProbabilityTheory.markovStepOp
          (Matrix.rowStochastic.toKernel M).stdLazyKernel g₀ = P.lazyChain *ᵥ g₀ :=
        funext (hstep g₀)
      rw [hg_E, hstep_g₀, hinner_eq, hinner_eq, ← hg_var] at *
      rw [Matrix.absSpectralGap_def]; linarith

/-- Variational spectral gap lower-bounds `Matrix.absSpectralGap` on lazy reversible finite
Markov chains with full-support stationary measure. -/
theorem kernel_spectralGap_stdLazyKernel_le_absSpectralGap {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T] (M : Matrix.rowStochastic ℝ≥0 T)
    (μ : Measure T) [IsProbabilityMeasure μ] (hμ : ∀ x : T, 0 < μ.real {x})
    (hrev : ProbabilityTheory.IsReversibleMeasure (fun x y : T ↦ (M.val x y : ℝ))
      (fun x ↦ μ.real {x})) :
    (Matrix.rowStochastic.toKernel M).stdLazyKernel.spectralGap μ ≤
      (Matrix.of fun x y : T ↦ (M.val x y : ℝ)).lazyChain.absSpectralGap :=
  (kernel_spectralGap_stdLazyKernel_eq_absSpectralGap M μ hμ hrev).le

/-- Restricted conductance network on a subtype `{z : S // z ∈ S_act}`. -/
def conductanceSubNetwork {S : Type*} (c : S → S → ℝ≥0) (S_act : Finset S)
    (u v : {z : S // z ∈ S_act}) : ℝ≥0 :=
  c u.1 v.1

theorem conductanceSubNetwork_def {S : Type*} (c : S → S → ℝ≥0) (S_act : Finset S)
    (u v : {z : S // z ∈ S_act}) :
    conductanceSubNetwork c S_act u v = c u.1 v.1 := by rfl

theorem isConductanceNetwork_conductanceSubNetwork {S : Type*} {c : S → S → ℝ≥0}
    (hc : ProbabilityTheory.IsConductanceNetwork c) (S_act : Finset S) :
    ProbabilityTheory.IsConductanceNetwork (conductanceSubNetwork c S_act) :=
  (ProbabilityTheory.isConductanceNetwork_iff).mpr fun u v ↦ hc.symm u.1 v.1

/-- Normalized stationary distribution of `conductanceSubNetwork c S_act`. -/
noncomputable def conductanceSubStationary {S : Type*} [MeasurableSpace S]
    (c : S → S → ℝ≥0) (S_act : Finset S) : Measure {z : S // z ∈ S_act} :=
  (ENNReal.ofReal (ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act)))⁻¹ •
    ProbabilityTheory.conductanceMeasure (conductanceSubNetwork c S_act)

theorem conductanceSubStationary_def {S : Type*} [MeasurableSpace S]
    (c : S → S → ℝ≥0) (S_act : Finset S) :
    conductanceSubStationary c S_act =
      (ENNReal.ofReal (ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (conductanceSubNetwork c S_act) := by rfl

/-- Row-stochastic transition matrix of the active-support conductance walk on
`{z : S // z ∈ S_act}`. -/
noncomputable def conductanceSubRowStochastic {S : Type*} [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : S → S → ℝ≥0) (S_act : Finset S) :
    Matrix.rowStochastic ℝ≥0 {z : S // z ∈ S_act} :=
  ⟨(ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act)).toMatrix,
    ProbabilityTheory.Kernel.toMatrix_mem_rowStochastic _⟩

theorem conductanceSubRowStochastic_def {S : Type*} [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : S → S → ℝ≥0) (S_act : Finset S) :
    conductanceSubRowStochastic c S_act =
      ⟨(ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act)).toMatrix,
        ProbabilityTheory.Kernel.toMatrix_mem_rowStochastic _⟩ := by rfl

/-- Real-valued transition matrix of the active-support conductance walk on
`{z : S // z ∈ S_act}`. -/
noncomputable def conductanceSubMatrix {S : Type*} [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : S → S → ℝ≥0) (S_act : Finset S) :
    Matrix {z : S // z ∈ S_act} {z : S // z ∈ S_act} ℝ :=
  Matrix.of fun u v ↦ ((conductanceSubRowStochastic c S_act).val u v : ℝ)

theorem conductanceSubMatrix_def {S : Type*} [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : S → S → ℝ≥0) (S_act : Finset S) :
    conductanceSubMatrix c S_act =
      Matrix.of fun u v ↦ ((conductanceSubRowStochastic c S_act).val u v : ℝ) := by rfl

theorem conductanceKernel_conductanceSubNetwork_eq_toKernel {S : Type*}
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (c : S → S → ℝ≥0) (S_act : Finset S) :
    ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act) =
      Matrix.rowStochastic.toKernel (conductanceSubRowStochastic c S_act) := by
  rw [conductanceSubRowStochastic_def]
  exact (ProbabilityTheory.Kernel.toKernel_toMatrix _).symm

private lemma vertexConductance_conductanceSubNetwork {S : Type*} [Fintype S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0) (u : {z : S // z ∈ S_act}) :
    ProbabilityTheory.vertexConductance (conductanceSubNetwork c S_act) u =
      ProbabilityTheory.vertexConductance c u.1 := by
  classical
  rw [ProbabilityTheory.vertexConductance_def, ProbabilityTheory.vertexConductance_def]
  have h1 : ∑ v : {z : S // z ∈ S_act}, (conductanceSubNetwork c S_act u v : ℝ) =
      ∑ v ∈ S_act, (c u.1 v : ℝ) := by
    simp_rw [conductanceSubNetwork_def]
    exact Finset.sum_coe_sort S_act (fun v ↦ (c u.1 v : ℝ))
  rw [h1, ← Finset.sum_subset (Finset.subset_univ S_act)]
  intro v _ hv
  have hv0 : c u.1 v = 0 := by rw [hc.symm u.1 v]; exact hout v hv u.1
  simp [hv0]

private lemma totalConductance_conductanceSubNetwork {S : Type*} [Fintype S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0) :
    ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act) =
      ProbabilityTheory.totalConductance c := by
  classical
  rw [ProbabilityTheory.totalConductance_def, ProbabilityTheory.totalConductance_def]
  have h1 : ∑ u : {z : S // z ∈ S_act},
      ProbabilityTheory.vertexConductance (conductanceSubNetwork c S_act) u =
      ∑ u ∈ S_act, ProbabilityTheory.vertexConductance c u := by
    simp_rw [vertexConductance_conductanceSubNetwork hc hout]
    exact Finset.sum_coe_sort S_act (ProbabilityTheory.vertexConductance c)
  rw [h1, ← Finset.sum_subset (Finset.subset_univ S_act)]
  intro z _ hz
  rw [ProbabilityTheory.vertexConductance_def]
  exact Finset.sum_eq_zero fun u _ ↦ by simp [hout z hz u]

private lemma conductanceSub_real_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (htot : 0 < ProbabilityTheory.totalConductance c) (u : {z : S // z ∈ S_act}) :
    (conductanceSubStationary c S_act).real {u} =
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real {u.1} := by
  have htot_sub : 0 < ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act) := by
    rwa [totalConductance_conductanceSubNetwork hc hout]
  rw [conductanceSubStationary_def, conductance_stationary_real_singleton htot_sub u,
    conductance_stationary_real_singleton htot u.1,
    vertexConductance_conductanceSubNetwork hc hout u,
    totalConductance_conductanceSubNetwork hc hout]

private lemma conductanceSub_real_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (htot : 0 < ProbabilityTheory.totalConductance c) (A : Set S) :
    ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real A =
      (conductanceSubStationary c S_act).real (Subtype.val ⁻¹' A) := by
  classical
  have htot_sub : 0 < ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act) := by
    rwa [totalConductance_conductanceSubNetwork hc hout]
  have _ := ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have _ : IsProbabilityMeasure (conductanceSubStationary c S_act) :=
    conductanceSubStationary_def c S_act ▸
      ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot_sub
  conv_lhs => rw [show A = ↑(Finset.univ.filter (· ∈ A)) from by ext; simp]
  conv_rhs => rw [show Subtype.val ⁻¹' A =
    ↑(Finset.univ.filter fun u : {z : S // z ∈ S_act} ↦ u.1 ∈ A) from by ext; simp]
  rw [← MeasureTheory.sum_measureReal_singleton, ← MeasureTheory.sum_measureReal_singleton,
    Finset.sum_filter, Finset.sum_filter]
  simp_rw [conductanceSub_real_singleton hc hout htot]
  rw [← Finset.sum_subset (Finset.subset_univ S_act)]
  · exact (Finset.sum_coe_sort S_act (fun z ↦ if z ∈ A then
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real {z} else 0)).symm
  · intro z _ hz
    have h0 : ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real {z} = 0 := by
      rw [conductance_stationary_real_singleton htot z,
        (ProbabilityTheory.vertexConductance_eq_zero_iff c z).mpr (hout z hz), zero_div]
    simp [h0]

private lemma conductanceSub_double_sum_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (htot : 0 < ProbabilityTheory.totalConductance c) (w : S → S → ℝ) :
    (∑ z : S, ∑ u : S,
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real {z} *
        (ProbabilityTheory.conductanceKernel c z).real {u} * w z u) =
      ∑ z : {x : S // x ∈ S_act}, ∑ u : {x : S // x ∈ S_act},
        (conductanceSubStationary c S_act).real {z} *
          (ProbabilityTheory.conductanceKernel
            (conductanceSubNetwork c S_act) z).real {u} * w z.1 u.1 := by
  classical
  have htot_sub : 0 < ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act) := by
    rwa [totalConductance_conductanceSubNetwork hc hout]
  simp_rw [conductance_flow_pt htot, conductanceSubStationary_def, conductance_flow_pt htot_sub,
    conductanceSubNetwork_def, totalConductance_conductanceSubNetwork hc hout]
  rw [← Finset.sum_subset (Finset.subset_univ S_act)]
  · trans ∑ z ∈ S_act, ∑ u ∈ S_act, ((c z u : ℝ) / ProbabilityTheory.totalConductance c) * w z u
    · refine Finset.sum_congr rfl fun z _ ↦ (Finset.sum_subset (Finset.subset_univ S_act)
        fun u _ hu ↦ by simp [hc.symm z u ▸ hout u hu z]).symm
    · rw [← Finset.sum_coe_sort S_act (fun z ↦ ∑ u ∈ S_act,
        ((c z u : ℝ) / ProbabilityTheory.totalConductance c) * w z u)]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_coe_sort S_act
        (fun u ↦ ((c z.1 u : ℝ) / ProbabilityTheory.totalConductance c) * w z.1 u)).symm
  · intro z _ hz; exact Finset.sum_eq_zero fun u _ ↦ by simp [hout z hz u]

private lemma double_sum_indicator_eq {T : Type*} [Fintype T] (B : Set T)
    [DecidablePred (· ∈ B)] (p : T → T → ℝ) :
    (∑ z : T, ∑ u : T, B.indicator (fun z ↦ Bᶜ.indicator (fun u ↦ p z u) u) z) =
      ∑ z : T, ∑ u : T, p z u * (if z ∈ B ∧ u ∉ B then (1 : ℝ) else 0) :=
  Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ by
    by_cases hz : z ∈ B <;> by_cases hu : u ∈ B <;> simp [hz, hu]

private lemma conductanceSub_edgeFlow_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (htot : 0 < ProbabilityTheory.totalConductance c) (A : Set S) :
    (ProbabilityTheory.conductanceKernel c).edgeFlow
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
          ProbabilityTheory.conductanceMeasure c) A Aᶜ =
      (ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act)).edgeFlow
        (conductanceSubStationary c S_act) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A)ᶜ := by
  classical
  rw [ProbabilityTheory.Kernel.edgeFlow_def, ProbabilityTheory.Kernel.edgeFlow_def,
    double_sum_indicator_eq, double_sum_indicator_eq]
  exact conductanceSub_double_sum_eq hc hout htot
    (fun z u ↦ if z ∈ A ∧ u ∉ A then (1 : ℝ) else 0)

/-- Bottleneck conductance equality between `conductanceKernel c` on `S` and its restriction to an
active closed support `S_act`. -/
theorem bottleneckRatio_eq_conductanceSubNetwork {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (htot : 0 < ProbabilityTheory.totalConductance c) :
    (ProbabilityTheory.conductanceKernel c).bottleneckRatio
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
          ProbabilityTheory.conductanceMeasure c) =
      (ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act)).bottleneckRatio
        (conductanceSubStationary c S_act) := by
  classical
  let K := ProbabilityTheory.conductanceKernel c
  let μ := (ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
    ProbabilityTheory.conductanceMeasure c
  let K_sub := ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act)
  let μ_sub := conductanceSubStationary c S_act
  have hratio : ∀ A : Set S,
      K.conductanceRatio μ A = K_sub.conductanceRatio μ_sub (Subtype.val ⁻¹' A) := fun A ↦ by
    rw [ProbabilityTheory.Kernel.conductanceRatio_def,
      ProbabilityTheory.Kernel.conductanceRatio_def,
      conductanceSub_edgeFlow_eq hc hout htot A, conductanceSub_real_eq hc hout htot A]
  have hpre : ∀ B : Set {x : S // x ∈ S_act}, Subtype.val ⁻¹' (Subtype.val '' B) = B := fun B ↦
    Set.preimage_image_eq B Subtype.val_injective
  have hne_iff : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty ↔
      {B : Set {x : S // x ∈ S_act} | 0 < μ_sub.real B ∧ μ_sub.real B ≤ 1 / 2}.Nonempty :=
    ⟨fun ⟨A, hA⟩ ↦ ⟨Subtype.val ⁻¹' A, by
        change 0 < μ_sub.real _ ∧ μ_sub.real _ ≤ 1 / 2
        dsimp only [μ_sub]; rwa [← conductanceSub_real_eq hc hout htot A]⟩,
      fun ⟨B, hB⟩ ↦ ⟨Subtype.val '' B, by
        change 0 < μ.real _ ∧ μ.real _ ≤ 1 / 2
        dsimp only [μ]; rwa [conductanceSub_real_eq hc hout htot _, hpre B]⟩⟩
  by_cases hne : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ :=
      ProbabilityTheory.Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio K μ hne
    obtain ⟨B, ⟨hB₀, hB₁⟩, hEq_sub⟩ :=
      ProbabilityTheory.Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio
        K_sub μ_sub (hne_iff.mp hne)
    apply le_antisymm
    · rw [← hEq_sub]
      have hA_mem : 0 < μ.real (Subtype.val '' B) ∧ μ.real (Subtype.val '' B) ≤ 1 / 2 := by
        dsimp only [μ]; rw [conductanceSub_real_eq hc hout htot _, hpre B]; exact ⟨hB₀, hB₁⟩
      have hle := ProbabilityTheory.Kernel.bottleneckRatio_le_conductanceRatio K μ hA_mem.1 hA_mem.2
      rwa [hratio (Subtype.val '' B), hpre B] at hle
    · rw [← hEq]
      have hB_mem :
          0 < μ_sub.real (Subtype.val ⁻¹' A) ∧ μ_sub.real (Subtype.val ⁻¹' A) ≤ 1 / 2 := by
        dsimp only [μ_sub]; rw [← conductanceSub_real_eq hc hout htot A]; exact ⟨hA₀, hA₁⟩
      have hle := ProbabilityTheory.Kernel.bottleneckRatio_le_conductanceRatio
        K_sub μ_sub hB_mem.1 hB_mem.2
      rwa [← hratio A] at hle
  · rw [ProbabilityTheory.Kernel.bottleneckRatio_def K μ,
      ProbabilityTheory.Kernel.bottleneckRatio_def K_sub μ_sub,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hne_iff.mpr h) hne)]

/-- Variational spectral gap equality between the standard lazy walk on `S` and its restriction to
an active closed support `S_act`. -/
theorem spectralGap_stdLazyKernel_eq_conductanceSubNetwork {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (htot : 0 < ProbabilityTheory.totalConductance c) :
    (ProbabilityTheory.conductanceKernel c).stdLazyKernel.spectralGap
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
          ProbabilityTheory.conductanceMeasure c) =
      (ProbabilityTheory.conductanceKernel
        (conductanceSubNetwork c S_act)).stdLazyKernel.spectralGap
        (conductanceSubStationary c S_act) := by
  classical
  let K := ProbabilityTheory.conductanceKernel c
  let μ := (ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
    ProbabilityTheory.conductanceMeasure c
  let K_sub := ProbabilityTheory.conductanceKernel (conductanceSubNetwork c S_act)
  let μ_sub := conductanceSubStationary c S_act
  have htot_sub : 0 < ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act) := by
    rwa [totalConductance_conductanceSubNetwork hc hout]
  have _ := ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have _ : IsProbabilityMeasure μ_sub := by
    dsimp only [μ_sub]; rw [conductanceSubStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure
      htot_sub
  have hinv : K.Invariant μ := ProbabilityTheory.invariant_conductanceKernel_normalized hc
  have hinv_sub : K_sub.Invariant μ_sub := by
    dsimp only [K_sub, μ_sub]; rw [conductanceSubStationary_def]
    exact ProbabilityTheory.invariant_conductanceKernel_normalized
      (isConductanceNetwork_conductanceSubNetwork hc S_act)
  have hμ_zero : ∀ z ∉ S_act, μ.real {z} = 0 := fun z hz ↦ by
    rw [conductance_stationary_real_singleton htot z,
      (ProbabilityTheory.vertexConductance_eq_zero_iff c z).mpr (hout z hz), zero_div]
  have hμ_sub := conductanceSub_real_singleton hc hout htot
  have hmean : ∀ f : S → ℝ,
      ProbabilityTheory.Kernel.stationaryMean μ f =
        ProbabilityTheory.Kernel.stationaryMean μ_sub (fun u ↦ f u.1) := fun f ↦ by
    rw [ProbabilityTheory.Kernel.stationaryMean_def, ProbabilityTheory.Kernel.stationaryMean_def,
      ← Finset.sum_subset (Finset.subset_univ S_act)]
    · dsimp only [μ_sub, μ]; simp_rw [hμ_sub]
      exact (Finset.sum_coe_sort S_act (fun z ↦ μ.real {z} * f z)).symm
    · intro z _ hz; simp [hμ_zero z hz]
  have hvar : ∀ f : S → ℝ,
      ProbabilityTheory.Kernel.stationaryVar μ f =
        ProbabilityTheory.Kernel.stationaryVar μ_sub (fun u ↦ f u.1) := fun f ↦ by
    rw [ProbabilityTheory.Kernel.stationaryVar_def, ProbabilityTheory.Kernel.stationaryVar_def,
      ← Finset.sum_subset (Finset.subset_univ S_act)]
    · rw [← hmean f]; dsimp only [μ_sub, μ]; simp_rw [hμ_sub]
      exact (Finset.sum_coe_sort S_act
        (fun z ↦ μ.real {z} * (f z - ProbabilityTheory.Kernel.stationaryMean μ f) ^ 2)).symm
    · intro z _ hz; simp [hμ_zero z hz]
  have hE : ∀ f : S → ℝ, K.stdLazyKernel.dirichletEnergy μ f =
      K_sub.stdLazyKernel.dirichletEnergy μ_sub (fun u ↦ f u.1) := fun f ↦ by
    rw [ProbabilityTheory.Kernel.dirichletEnergy_stdLazyKernel,
      ProbabilityTheory.Kernel.dirichletEnergy_stdLazyKernel,
      hinv.dirichletEnergy_eq_half_sum_sq_sub, hinv_sub.dirichletEnergy_eq_half_sum_sq_sub]
    dsimp only [μ, K, μ_sub, K_sub]
    rw [conductanceSub_double_sum_eq hc hout htot (fun z u ↦ (f z - f u) ^ 2)]
  by_cases hex : ∃ f : S → ℝ, 0 < ProbabilityTheory.Kernel.stationaryVar μ f
  · have hex_sub : ∃ g : {x : S // x ∈ S_act} → ℝ,
        0 < ProbabilityTheory.Kernel.stationaryVar μ_sub g :=
      let ⟨f, hf⟩ := hex; ⟨fun u ↦ f u.1, by rwa [← hvar f]⟩
    apply le_antisymm
    · rw [hinv_sub.stdLazyKernel.le_spectralGap_iff_isPoincareConstant hex_sub,
        ProbabilityTheory.Kernel.isPoincareConstant_iff]
      intro g
      let f : S → ℝ := fun z ↦ if hz : z ∈ S_act then g ⟨z, hz⟩ else 0
      have hfg : (fun u : {x : S // x ∈ S_act} ↦ f u.1) = g := funext fun u ↦ by simp [f, u.2]
      have hp := hinv.stdLazyKernel.isPoincareConstant_spectralGap f
      rwa [hvar f, hE f, hfg] at hp
    · rw [hinv.stdLazyKernel.le_spectralGap_iff_isPoincareConstant hex,
        ProbabilityTheory.Kernel.isPoincareConstant_iff]
      intro f
      have hp := hinv_sub.stdLazyKernel.isPoincareConstant_spectralGap (fun u ↦ f u.1)
      rwa [← hvar f, ← hE f] at hp
  · have hex_sub : ¬ ∃ g : {x : S // x ∈ S_act} → ℝ,
        0 < ProbabilityTheory.Kernel.stationaryVar μ_sub g := by
      rintro ⟨g, hg⟩
      let f : S → ℝ := fun z ↦ if hz : z ∈ S_act then g ⟨z, hz⟩ else 0
      have hfg : (fun u : {x : S // x ∈ S_act} ↦ f u.1) = g := funext fun u ↦ by simp [f, u.2]
      exact hex ⟨f, by rw [hvar f, hfg]; exact hg⟩
    rw [ProbabilityTheory.Kernel.spectralGap_def K.stdLazyKernel μ,
      ProbabilityTheory.Kernel.spectralGap_def K_sub.stdLazyKernel μ_sub,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hex),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hex_sub)]

/-- Exact equality between the variational spectral gap of the standard lazy walk on `S` and
`Matrix.absSpectralGap` of the lazy active-support matrix
`(conductanceSubMatrix c S_act).lazyChain`. -/
theorem spectralGap_stdLazyKernel_eq_absSpectralGap_conductanceSubMatrix
    {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {c : S → S → ℝ≥0} {S_act : Finset S}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (hdeg : ∀ z ∈ S_act, 0 < ProbabilityTheory.vertexConductance c z)
    (hS_ne : S_act.Nonempty) :
    (ProbabilityTheory.conductanceKernel c).stdLazyKernel.spectralGap
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
          ProbabilityTheory.conductanceMeasure c) =
      (conductanceSubMatrix c S_act).lazyChain.absSpectralGap := by
  have htot : 0 < ProbabilityTheory.totalConductance c :=
    let ⟨z₀, hz₀⟩ := hS_ne
    ProbabilityTheory.totalConductance_def c ▸ lt_of_lt_of_le (hdeg z₀ hz₀)
      (Finset.single_le_sum (fun z _ ↦ ProbabilityTheory.vertexConductance_nonneg c z)
        (Finset.mem_univ z₀))
  have htot_sub : 0 < ProbabilityTheory.totalConductance (conductanceSubNetwork c S_act) := by
    rwa [totalConductance_conductanceSubNetwork hc hout]
  have _ : IsProbabilityMeasure (conductanceSubStationary c S_act) :=
    conductanceSubStationary_def c S_act ▸
      ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot_sub
  have hμ_pos : ∀ u : {z : S // z ∈ S_act}, 0 < (conductanceSubStationary c S_act).real {u} :=
    fun u ↦ by
      rw [conductanceSubStationary_def, conductance_stationary_real_singleton htot_sub u,
        vertexConductance_conductanceSubNetwork hc hout u]
      exact div_pos (hdeg u.1 u.2) htot_sub
  have hrev_K : (Matrix.rowStochastic.toKernel
      (conductanceSubRowStochastic c S_act)).IsReversible (conductanceSubStationary c S_act) := by
    rw [← conductanceKernel_conductanceSubNetwork_eq_toKernel c S_act, conductanceSubStationary_def]
    have hrev0 := ProbabilityTheory.isReversible_conductanceKernel
      (isConductanceNetwork_conductanceSubNetwork hc S_act)
    rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at hrev0 ⊢
    exact fun u v ↦ by simp only [smul_apply, smul_eq_mul, mul_assoc, hrev0 u v]
  have hμ_real : ∀ u : {z : S // z ∈ S_act},
      (((conductanceSubStationary c S_act) {u}).toNNReal : ℝ) =
        (conductanceSubStationary c S_act).real {u} := fun u ↦ by
    rw [Measure.real_def, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ {u})]
  have hrev_M : ProbabilityTheory.IsReversibleMeasure
      (fun u v : {z : S // z ∈ S_act} ↦ ((conductanceSubRowStochastic c S_act).val u v : ℝ))
      (fun u ↦ (conductanceSubStationary c S_act).real {u}) := by
    have h := (ProbabilityTheory.isReversible_toKernel_iff_isReversibleMeasure
      (conductanceSubRowStochastic c S_act) (conductanceSubStationary c S_act)).mp hrev_K
    exact fun u v ↦ by simpa [hμ_real] using congrArg NNReal.toReal (h u v)
  rw [spectralGap_stdLazyKernel_eq_conductanceSubNetwork hc hout htot,
    conductanceKernel_conductanceSubNetwork_eq_toKernel, conductanceSubMatrix_def]
  exact kernel_spectralGap_stdLazyKernel_eq_absSpectralGap
    (conductanceSubRowStochastic c S_act) (conductanceSubStationary c S_act) hμ_pos hrev_M

end SpectralGapBridge

/-! ### 2. Conditional Total-Variation Perturbation and Lazy Mixing Bounds -/

section ConditionalTVAndMixing

/-- Conditional total-variation perturbation bound (`appendix/aoar_vgb.tex:918-949`):
since `MeasureTheory.tvDist = 2 * d_TV`, `tvDist ν μ ≤ 2 * eps` with `eps ≤ μ.real Y / 2` yields
`μ.real Y / 2 ≤ ν.real Y` and `tvDist ν[|Y] μ[|Y] ≤ 6 * eps / μ.real Y`. -/
theorem tvDist_cond_le_of_tvDist_le {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {ν μ : Measure S} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (Y : Set S) {eps : ℝ}
    (hY : 0 < μ.real Y) (htv : MeasureTheory.tvDist ν μ ≤ 2 * eps) (heps : eps ≤ μ.real Y / 2) :
    μ.real Y / 2 ≤ ν.real Y ∧ MeasureTheory.tvDist ν[|Y] μ[|Y] ≤ 6 * eps / μ.real Y := by
  classical
  have := Fintype.ofFinite S
  have hY_meas : MeasurableSet Y := MeasurableSet.of_discrete
  have htv_sum : MeasureTheory.tvDist ν μ = ∑ z : S, |ν.real {z} - μ.real {z}| := by
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hYc : ν.real Y - μ.real Y = ∑ z ∈ Finset.univ.filter (· ∈ Y), (ν.real {z} - μ.real {z}) := by
    conv_lhs => rw [show Y = ↑(Finset.univ.filter (· ∈ Y)) from by ext; simp]
    rw [← MeasureTheory.sum_measureReal_singleton, ← MeasureTheory.sum_measureReal_singleton,
      Finset.sum_sub_distrib]
  have hYc' : μ.real Y - ν.real Y =
      ∑ z ∈ Finset.univ.filter (· ∉ Y), (ν.real {z} - μ.real {z}) := by
    have hcomp : ∀ α : Measure S, [IsProbabilityMeasure α] →
        1 - α.real Y = ∑ z ∈ Finset.univ.filter (· ∉ Y), α.real {z} := fun α _ ↦ by
      rw [← probReal_univ (μ := α), ← MeasureTheory.measureReal_compl hY_meas,
        show Yᶜ = ↑(Finset.univ.filter (· ∉ Y)) from by ext; simp,
        ← MeasureTheory.sum_measureReal_singleton]
    rw [Finset.sum_sub_distrib, ← hcomp ν, ← hcomp μ]; ring
  have hdiff : |ν.real Y - μ.real Y| ≤ eps := by
    have h1 : |ν.real Y - μ.real Y| ≤
        ∑ z ∈ Finset.univ.filter (· ∈ Y), |ν.real {z} - μ.real {z}| := by
      rw [hYc]; exact Finset.abs_sum_le_sum_abs _ _
    have h2 : |ν.real Y - μ.real Y| ≤
        ∑ z ∈ Finset.univ.filter (· ∉ Y), |ν.real {z} - μ.real {z}| := by
      rw [← abs_neg, neg_sub, hYc']; exact Finset.abs_sum_le_sum_abs _ _
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Y)
      (fun z ↦ |ν.real {z} - μ.real {z}|)
    rw [← htv_sum] at hsplit; linarith
  have hνY_ge : μ.real Y / 2 ≤ ν.real Y := by linarith [(abs_sub_le_iff.mp hdiff).2]
  have hνY_pos : 0 < ν.real Y := lt_of_lt_of_le (half_pos hY) hνY_ge
  have hμY_ne0 : μ Y ≠ 0 := fun h ↦ by
    have : μ.real Y = 0 := by simp [Measure.real_def, h]
    linarith
  have hνY_ne0 : ν Y ≠ 0 := fun h ↦ by
    have : ν.real Y = 0 := by simp [Measure.real_def, h]
    linarith
  have _ : IsProbabilityMeasure ν[|Y] := ProbabilityTheory.cond_isProbabilityMeasure hνY_ne0
  have _ : IsProbabilityMeasure μ[|Y] := ProbabilityTheory.cond_isProbabilityMeasure hμY_ne0
  refine ⟨hνY_ge, ?_⟩
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hpt : ∀ z : S, |ν[|Y].real {z} - μ[|Y].real {z}| ≤
      if z ∈ Y then |ν.real {z} - μ.real {z}| / ν.real Y +
        μ.real {z} * |ν.real Y - μ.real Y| / (ν.real Y * μ.real Y) else 0 := fun z ↦ by
    by_cases hz : z ∈ Y
    · have hreal : ∀ α : Measure S, α Y ≠ ∞ → α[|Y].real {z} = α.real {z} / α.real Y :=
        fun α _ ↦ by
          rw [Measure.real_def, ProbabilityTheory.cond_apply hY_meas,
            Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz),
            ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← Measure.real_def, ← Measure.real_def, inv_mul_eq_div]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h),
        hreal ν (measure_ne_top _ _), hreal μ (measure_ne_top _ _)]
      have hid : ν.real {z} / ν.real Y - μ.real {z} / μ.real Y =
          (ν.real {z} - μ.real {z}) / ν.real Y +
            μ.real {z} * (μ.real Y - ν.real Y) / (ν.real Y * μ.real Y) := by
        field_simp [hνY_pos.ne', hY.ne']; ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hνY_pos, abs_div, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_sub_comm (μ.real Y), abs_of_pos (mul_pos hνY_pos hY)]
    · have h0 : ∀ α : Measure S, α[|Y].real {z} = 0 := fun α ↦ by
        rw [Measure.real_def, ProbabilityTheory.cond_apply hY_meas,
          Set.inter_singleton_eq_empty.mpr hz, measure_empty, mul_zero, ENNReal.toReal_zero]
      simp [hz, h0]
  have hsum1 : ∑ z ∈ Finset.univ.filter (· ∈ Y), |ν.real {z} - μ.real {z}| / ν.real Y ≤
      2 * eps / ν.real Y := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg
      (fun _ ↦ abs_nonneg _)).trans (htv_sum ▸ htv)) hνY_pos.le
  have hsum2 : ∑ z ∈ Finset.univ.filter (· ∈ Y),
        μ.real {z} * |ν.real Y - μ.real Y| / (ν.real Y * μ.real Y) ≤ eps / ν.real Y := by
    have hμ_sub : ∑ z ∈ Finset.univ.filter (· ∈ Y), μ.real {z} = μ.real Y := by
      rw [MeasureTheory.sum_measureReal_singleton]
      congr 1; ext z; simp
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, hμ_sub]
    rw [show μ.real Y * |ν.real Y - μ.real Y| / (ν.real Y * μ.real Y) =
      |ν.real Y - μ.real Y| / ν.real Y from by field_simp [hνY_pos.ne', hY.ne']]
    exact div_le_div_of_nonneg_right hdiff hνY_pos.le
  calc ∑ z : S, |ν[|Y].real {z} - μ[|Y].real {z}|
      ≤ ∑ z ∈ Finset.univ.filter (· ∈ Y), (|ν.real {z} - μ.real {z}| / ν.real Y +
          μ.real {z} * |ν.real Y - μ.real Y| / (ν.real Y * μ.real Y)) := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum fun z _ ↦ hpt z
    _ ≤ 3 * eps / ν.real Y := by
        rw [Finset.sum_add_distrib]
        exact (add_le_add hsum1 hsum2).trans_eq (by ring)
    _ ≤ 3 * eps / (μ.real Y / 2) := by
        have heps_nn : 0 ≤ eps := by linarith [MeasureTheory.tvDist_nonneg (μ := ν) (ν := μ)]
        exact div_le_div_of_nonneg_left (by positivity) (half_pos hY) hνY_ge
    _ = 6 * eps / μ.real Y := by ring

theorem tvDist_stdLazyKernel_pow_cond_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    (hrev : K.IsReversible μ) (Y : Set S) {z₀ : S}
    (hz₀ : 0 < μ.real {z₀}) {c_Y gamma_lb δ : ℝ} (hcY_pos : 0 < c_Y) (hcY_le : c_Y ≤ μ.real Y)
    (hgam_pos : 0 < gamma_lb) (hgam_le : gamma_lb ≤ K.stdLazyKernel.spectralGap μ)
    (hδ : 0 < δ) {T : ℕ}
    (hT : (1 / gamma_lb) *
        Real.log (3 / (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀}))) ≤ (T : ℝ)) :
    (1 / 2) * MeasureTheory.tvDist ((K.stdLazyKernel ^ T) z₀)[|Y] μ[|Y] ≤ δ ∧
      c_Y / 2 ≤ ((K.stdLazyKernel ^ T) z₀).real Y := by
  classical
  let eps : ℝ := min δ 1 * c_Y / 3
  have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hY_pos : 0 < μ.real Y := lt_of_lt_of_le hcY_pos hcY_le
  have heps_le : eps ≤ μ.real Y / 2 := by
    have : min δ 1 ≤ 1 := min_le_right δ 1
    dsimp only [eps]; nlinarith
  have hpow_le : (1 - K.stdLazyKernel.spectralGap μ) ^ T ≤
      (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀})) / 3 := by
    have hmem := hrev.invariant.spectralGap_stdLazyKernel_mem_Icc
    have hbase : 1 - K.stdLazyKernel.spectralGap μ ≤ Real.exp (-gamma_lb) :=
      (by linarith : 1 - K.stdLazyKernel.spectralGap μ ≤ -gamma_lb + 1).trans
        (Real.add_one_le_exp (-gamma_lb))
    have hpow1 : (1 - K.stdLazyKernel.spectralGap μ) ^ T ≤ Real.exp (-((T : ℝ) * gamma_lb)) := by
      calc (1 - K.stdLazyKernel.spectralGap μ) ^ T
          ≤ Real.exp (-gamma_lb) ^ T := pow_le_pow_left₀ (by linarith) hbase T
        _ = Real.exp (-((T : ℝ) * gamma_lb)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hlog : Real.log (3 / (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀}))) ≤
        (T : ℝ) * gamma_lb := by
      have := mul_le_mul_of_nonneg_right hT hgam_pos.le
      rwa [mul_right_comm, one_div_mul_cancel hgam_pos.ne', one_mul] at this
    have harg_pos : 0 < 3 / (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀})) := by positivity
    have hexp : Real.exp (-((T : ℝ) * gamma_lb)) ≤
        (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀})) / 3 := by
      rw [Real.exp_neg, ← inv_div 3 (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀}))]
      refine inv_anti₀ harg_pos ?_
      calc 3 / (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀}))
          = Real.exp (Real.log (3 / (2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀})))) :=
            (Real.exp_log harg_pos).symm
        _ ≤ Real.exp ((T : ℝ) * gamma_lb) := Real.exp_le_exp.mpr hlog
    exact hpow1.trans hexp
  have hsqrt_le : Real.sqrt ((1 - μ.real {z₀}) / μ.real {z₀}) ≤ 1 / Real.sqrt (μ.real {z₀}) := by
    have hle1 : μ.real {z₀} ≤ 1 := by
      have h := measureReal_mono (Set.subset_univ {z₀}) (μ := μ); rwa [probReal_univ] at h
    rw [Real.sqrt_div (by linarith), div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hz₀)]
    exact Real.sqrt_le_one.mpr (by linarith [measureReal_nonneg (μ := μ) (s := {z₀})])
  have htv : MeasureTheory.tvDist ((K.stdLazyKernel ^ T) z₀) μ ≤ 2 * eps := by
    have h1 := hrev.tvDist_stdLazyKernel_pow_le hz₀ T
    have h2 : Real.sqrt ((1 - μ.real {z₀}) / μ.real {z₀}) *
          (1 - K.stdLazyKernel.spectralGap μ) ^ T ≤
        (1 / Real.sqrt (μ.real {z₀})) *
          ((2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀})) / 3) :=
      mul_le_mul hsqrt_le hpow_le
        (pow_nonneg (by linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2]) T)
        (by positivity)
    have h3 : (1 / Real.sqrt (μ.real {z₀})) *
          ((2 * min δ 1 * c_Y * Real.sqrt (μ.real {z₀})) / 3) = 2 * eps := by
      have hsne : Real.sqrt (μ.real {z₀}) ≠ 0 := (Real.sqrt_pos.mpr hz₀).ne'
      dsimp only [eps]; field_simp [hsne]
    linarith
  obtain ⟨hY_ge, htv_cond⟩ := tvDist_cond_le_of_tvDist_le Y hY_pos htv heps_le
  refine ⟨?_, (div_le_div_iff_of_pos_right two_pos).mpr hcY_le |>.trans hY_ge⟩
  have hbound : (1 / 2) * MeasureTheory.tvDist ((K.stdLazyKernel ^ T) z₀)[|Y] μ[|Y] ≤ min δ 1 :=
    calc (1 / 2) * MeasureTheory.tvDist ((K.stdLazyKernel ^ T) z₀)[|Y] μ[|Y]
        ≤ (1 / 2) * (6 * eps / μ.real Y) := by linarith
      _ ≤ (1 / 2) * (6 * eps / c_Y) := by gcongr
      _ = min δ 1 := by dsimp only [eps]; field_simp [hcY_pos.ne']; ring
  exact hbound.trans (min_le_left δ 1)

theorem conductance_lazy_mixing_bounds {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : S → S → ℝ≥0) (S_act : Finset S)
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    (hout : ∀ z ∉ S_act, ∀ u, c z u = 0)
    (hdeg : ∀ z ∈ S_act, 0 < ProbabilityTheory.vertexConductance c z) (hS_ne : S_act.Nonempty)
    {c_bot : ℝ} (hc_pos : 0 < c_bot) (hc_le : c_bot ≤ 1)
    (hbot : c_bot ≤ (ProbabilityTheory.conductanceKernel c).bottleneckRatio
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c)) :
    let K := ProbabilityTheory.conductanceKernel c
    let P := K.stdLazyKernel
    let μ := (ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
      ProbabilityTheory.conductanceMeasure c
    c_bot / 2 ≤ P.bottleneckRatio μ ∧
      c_bot ^ 2 / 4 ≤ P.spectralGap μ ∧
      c_bot ^ 2 / 4 ≤ (conductanceSubMatrix c S_act).lazyChain.absSpectralGap := by
  intro K P μ
  classical
  have htot : 0 < ProbabilityTheory.totalConductance c :=
    let ⟨z₀, hz₀⟩ := hS_ne
    ProbabilityTheory.totalConductance_def c ▸ lt_of_lt_of_le (hdeg z₀ hz₀)
      (Finset.single_le_sum (fun z _ ↦ ProbabilityTheory.vertexConductance_nonneg c z)
        (Finset.mem_univ z₀))
  have _ := ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have hrev : K.IsReversible μ := by
    have h0 := ProbabilityTheory.isReversible_conductanceKernel hc
    rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at h0 ⊢
    exact fun u v ↦ by simp only [μ, K, smul_apply, smul_eq_mul, mul_assoc, h0 u v]
  have hp : c_bot / 2 ≤ P.bottleneckRatio μ := by
    by_cases hne : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty
    · rw [ProbabilityTheory.Kernel.bottleneckRatio_stdLazyKernel K μ hne]; linarith
    · rw [ProbabilityTheory.Kernel.bottleneckRatio_def P μ,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]; linarith
  have hg : c_bot ^ 2 / 4 ≤ P.spectralGap μ := by
    by_cases hne : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty
    · rw [hrev.invariant.spectralGap_stdLazyKernel hne]
      have hsq : c_bot ^ 2 ≤ K.bottleneckRatio μ ^ 2 :=
        pow_le_pow_left₀ hc_pos.le hbot 2
      linarith [hrev.half_sq_bottleneckRatio_le_spectralGap]
    · have hex : ¬ ∃ f : S → ℝ, 0 < ProbabilityTheory.Kernel.stationaryVar μ f :=
        mt (ProbabilityTheory.Kernel.exists_stationaryVar_pos_iff_nonempty_cut μ).mp hne
      rw [ProbabilityTheory.Kernel.spectralGap_def P μ,
        ite_eq_right_iff.mpr fun h ↦ absurd h hex]
      nlinarith
  refine ⟨hp, hg, ?_⟩
  rwa [← spectralGap_stdLazyKernel_eq_absSpectralGap_conductanceSubMatrix hc hout hdeg hS_ne]

theorem ratio_of_sums_ge {ι : Type*} (s : Finset ι) (num den : ι → ℝ) {c : ℝ}
    (_hden_nn : ∀ i ∈ s, 0 ≤ den i) (hden_pos : 0 < ∑ i ∈ s, den i)
    (hle : ∀ i ∈ s, c * den i ≤ num i) :
    c ≤ (∑ i ∈ s, num i) / (∑ i ∈ s, den i) := by
  rw [le_div_iff₀ hden_pos, Finset.mul_sum]
  exact Finset.sum_le_sum hle

end ConditionalTVAndMixing

end Papers.arxiv_2606_28301

end
