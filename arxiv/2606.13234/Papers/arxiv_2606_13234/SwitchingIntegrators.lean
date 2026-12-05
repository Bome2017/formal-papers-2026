module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2606_13234.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ProductMeasure

/-!
# Switching Substep Integrators (`S`-step), Uniformization, Gillespie SSA, and Rank-One Case

This module formalizes the regime-switching substep $\mathscr{S}_h^{\mathrm{S}}$ of the
`[E, B, S]` splitting schemes for switching Hamiltonian Monte Carlo:

1. **Exact matrix-exponential switching kernel** (`sStepMatrixKernel`, `sKernel`): transition
   kernel keeping phase space `(x, v)` fixed and evolving regime `i` via `exp (t • Q x)`,
   together with semigroup composition, `markovStepOp` evaluation, and parallel-composition form.
2. **Uniformization construction and equivalence** (`inverseCdfFin`, `uniformizedStepKernel`,
   `sUniformizedMatrixKernel`, `sUniformizedKernel`): simulation by `Poisson(Λ t)` clock counts
   and discrete uniformized Markov chain steps, proved equal to `sStepMatrixKernel` and `sKernel`.
3. **Gillespie / SSA construction and equivalence** (`ssaStep`, `ssaState`, `ssaTerminal`,
   `sGillespieMatrixKernel`, `sGillespieKernel`): exact stochastic simulation via i.i.d.
   `Exp(1) × U(0, 1)` streams, almost sure finite-time termination, backward Kolmogorov Volterra
   integral equation, and uniqueness proof matching `sStepMatrixKernel` and `sKernel`.
4. **Rank-one exact switching generator** (`rankOneGenerator`): Markov-generator verification,
   idempotency, and closed-form matrix exponential `exp (-c t) I + (1 - exp (-c t)) 1 pᵀ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

variable {d m : ℕ}

/-! ### Private Helpers -/

private lemma measurable_to_fin_iff {α : Type*} [MeasurableSpace α] {m : ℕ}
    (f : α → Fin m) : Measurable f ↔ ∀ j : Fin m, MeasurableSet (f ⁻¹' {j}) := by
  refine ⟨fun hf j ↦ hf (measurableSet_singleton j), fun hf s _ ↦ ?_⟩
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun j _ ↦ hf j
private lemma measurable_uncurry_fin {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} {g : X → Fin m → Y} (hg : ∀ j : Fin m, Measurable (fun x ↦ g x j)) :
    Measurable (fun p : X × Fin m ↦ g p.1 p.2) := by
  intro s hs; rw [show (fun p : X × Fin m ↦ g p.1 p.2) ⁻¹' s =
      ⋃ j : Fin m, ((fun x ↦ g x j) ⁻¹' s) ×ˢ {j} by ext ⟨x, j⟩; simp]
  exact MeasurableSet.iUnion fun j ↦ ((hg j) hs).prod (measurableSet_singleton j)
private lemma measurable_isMarkovGenerator
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) :
    MeasurableSet {x | (Q x).IsMarkovGenerator} := by
  rw [show {x | (Q x).IsMarkovGenerator} =
      (⋂ a : Fin m, ⋂ b : Fin m, if a ≠ b then (fun x ↦ Q x a b) ⁻¹' Set.Ici 0 else Set.univ) ∩
      (⋂ a : Fin m, (fun x ↦ ∑ b : Fin m, Q x a b) ⁻¹' {0}) by
    ext x; simp only [Set.mem_ofPred_eq, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_congr_left' (forall₂_congr fun a b ↦ by by_cases h : a ≠ b <;> simp [h])]
  refine (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_).inter
    (MeasurableSet.iInter fun a ↦ (measurableSet_singleton 0).preimage
      (Finset.measurable_sum _ fun b _ ↦ hQm a b))
  by_cases hab : a ≠ b
  · simpa [hab] using measurableSet_Ici.preimage (hQm a b)
  · simp [hab]
private lemma measurable_matrix_pow_apply
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hAm : ∀ i j, Measurable (fun x ↦ A x i j)) (n : ℕ) (i j : Fin m) :
    Measurable (fun x ↦ (A x ^ n) i j) := by
  induction n generalizing i j with
  | zero => simpa only [pow_zero] using measurable_const
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (ih i k).mul (hAm k j)
private lemma measurable_exp_smul_apply
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) (i j : Fin m) :
    Measurable (fun x ↦ NormedSpace.exp (t • Q x) i j) := by
  let term : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (Matrix.uniformizedChain (Q x) 1 ^ n) i j
  have hsum : ∀ x, HasSum (fun n : ℕ ↦ term n x) (NormedSpace.exp (t • Q x) i j) := fun x ↦ by
    simpa [term, one_mul] using
      Matrix.hasSum_exp_smul_uniformizedChain_apply (Q x) one_ne_zero t i j
  rw [show (fun x ↦ NormedSpace.exp (t • Q x) i j) = fun x ↦ ∑' n : ℕ, term n x from
    funext fun x ↦ (hsum x).tsum_eq.symm]
  refine measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N, term n x)
    (fun N ↦ Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
      (measurable_matrix_pow_apply (fun a b ↦ by
        simp_rw [Matrix.uniformizedChain_apply]
        exact measurable_const.add ((hQm a b).const_mul _)) n i j))
    (tendsto_pi_nhds.mpr fun x ↦ ((hsum x).tsum_eq ▸ hsum x).tendsto_sum_nat)
private lemma prod_dirac_fin_apply {α : Type*} [MeasurableSpace α] {m : ℕ}
    (p : α) (μ : Measure (Fin m))
    {s : Set (α × Fin m)} (hs : MeasurableSet s) :
    ((Measure.dirac p).prod μ) s = ∑ j : Fin m, s.indicator (fun _ ↦ μ {j}) (p, j) := by
  classical
  rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    ← lintegral_indicator_one (hs.preimage measurable_prodMk_left), lintegral_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Set.indicator_apply, Set.indicator_apply]; simp
private lemma measurable_prod_dirac_matrixKernel
    (κ : EuclideanSpace ℝ (Fin d) → Kernel (Fin m) (Fin m))
    (hκ : ∀ i j : Fin m, Measurable (fun x ↦ κ x i {j})) :
    Measurable (fun z : RegimeState d m ↦ (Measure.dirac z.1).prod (κ z.1.1 z.2)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rw [measurable_regimeState_iff]; intro i
  rw [show (fun p : PhaseSpace d ↦ ((Measure.dirac p).prod (κ p.1 i)) s) =
      fun p : PhaseSpace d ↦
        ∑ j : Fin m, κ p.1 i {j} * s.indicator (1 : RegimeState d m → ℝ≥0∞) (p, j) by
    ext p; rw [prod_dirac_fin_apply p (κ p.1 i) hs]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp]
  exact Finset.measurable_sum _ fun j _ ↦ ((hκ i j).comp measurable_fst).mul
    ((measurable_one.indicator hs).comp (measurable_id.prodMk (measurable_const (a := j))))
private lemma dirac_prod_sum_fin {α : Type*} [MeasurableSpace α] {m : ℕ}
    (p : α) (c : Fin m → ℝ≥0∞) (hc : ∀ j, c j ≠ ∞) :
    (Measure.dirac p).prod (Measure.sum fun j ↦ c j • Measure.dirac j) =
      Measure.sum fun j ↦ c j • Measure.dirac (p, j) := by
  classical
  let μ : Measure (Fin m) := Measure.sum fun j ↦ c j • Measure.dirac j
  have hfin : IsFiniteMeasure μ := ⟨by
    simp [μ, ENNReal.sum_lt_top.mpr fun j _ ↦ (hc j).lt_top]⟩
  ext s hs; rw [prod_dirac_fin_apply p μ hs, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsing : μ {j} = c j := Measure.sum_smul_dirac_singleton
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
    Set.indicator_apply, hsing]; split_ifs <;> simp
private lemma ofReal_sum_mul_eq_matrix_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i k : Fin m) :
    ∑ j : Fin m, ENNReal.ofReal (A i j) * ENNReal.ofReal (B j k) =
      ENNReal.ofReal ((A * B) i k) := by
  rw [Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (hA i j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j k), Matrix.mul_apply]

/-! ### 1. Exact Matrix-Exponential Switching Kernel (`S`-step) -/

/-- Matrix-valued switching transition kernel on `Fin m` over step `t`, given by
`exp (t • Q₀)` when `Q₀` is a Markov generator and `0 ≤ t`, and `Kernel.id` otherwise. -/
def sStepMatrixKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Kernel (Fin m) (Fin m) where
  toFun i := by
    classical
    exact if Q₀.IsMarkovGenerator ∧ 0 ≤ t then
      Measure.sum fun j ↦ ENNReal.ofReal (NormedSpace.exp (t • Q₀) i j) • Measure.dirac j
    else Measure.dirac i
  measurable' := measurable_of_countable _
/-- Pointwise evaluation of `sStepMatrixKernel`. -/
@[simp] theorem sStepMatrixKernel_apply (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i : Fin m) :
    sStepMatrixKernel Q₀ t i = by
      classical
      exact if Q₀.IsMarkovGenerator ∧ 0 ≤ t then
        Measure.sum fun j ↦ ENNReal.ofReal (NormedSpace.exp (t • Q₀) i j) • Measure.dirac j
      else Measure.dirac i := by rw [sStepMatrixKernel]; rfl
/-- Definitional unfolding of `sStepMatrixKernel`. -/
theorem sStepMatrixKernel_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    ⇑(sStepMatrixKernel Q₀ t) = fun i ↦ by
      classical
      exact if Q₀.IsMarkovGenerator ∧ 0 ≤ t then
        Measure.sum fun j ↦ ENNReal.ofReal (NormedSpace.exp (t • Q₀) i j) • Measure.dirac j
      else Measure.dirac i := by ext i : 1; exact sStepMatrixKernel_apply Q₀ t i
/-- Evaluation of `sStepMatrixKernel` when `Q₀` is a Markov generator and `0 ≤ t`. -/
theorem sStepMatrixKernel_apply_of_isMarkov {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    sStepMatrixKernel Q₀ t i =
      Measure.sum fun j ↦ ENNReal.ofReal (NormedSpace.exp (t • Q₀) i j) • Measure.dirac j := by
  rw [sStepMatrixKernel_apply]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hQ, ht⟩)
/-- Singleton probability of `sStepMatrixKernel` when `Q₀` is a Markov generator and `0 ≤ t`. -/
theorem sStepMatrixKernel_apply_singleton {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (i j : Fin m) :
    sStepMatrixKernel Q₀ t i {j} = ENNReal.ofReal (NormedSpace.exp (t • Q₀) i j) := by
  rw [sStepMatrixKernel_apply_of_isMarkov hQ ht, Measure.sum_smul_dirac_singleton]
/-- `sStepMatrixKernel Q₀ t` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSStepMatrixKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    IsMarkovKernel (sStepMatrixKernel Q₀ t) := by
  refine ⟨fun i ↦ ?_⟩; rw [sStepMatrixKernel_apply]; split_ifs with h
  · have hst := Matrix.isStochasticMatrix_exp_smul h.1 h.2
    exact HasSum.isProbabilityMeasure_sum_dirac (fun j ↦ hst.nonneg i j)
      (by simpa [hst.row_sum i] using hasSum_fintype fun j ↦ NormedSpace.exp (t • Q₀) i j)
  · infer_instance
/-- At `t = 0`, `sStepMatrixKernel Q₀ 0` reduces to `Kernel.id`. -/
@[simp] theorem sStepMatrixKernel_zero (Q₀ : Matrix (Fin m) (Fin m) ℝ) :
    sStepMatrixKernel Q₀ 0 = Kernel.id := by
  ext i : 1; refine Measure.ext_of_singleton fun j ↦ ?_
  rw [sStepMatrixKernel_apply, Kernel.id_apply]; split_ifs
  · rw [Measure.sum_smul_dirac_singleton, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, Measure.dirac_apply' _ (measurableSet_singleton j)]
  · rfl
/-- Semigroup composition property of `sStepMatrixKernel`. -/
theorem sStepMatrixKernel_comp {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sStepMatrixKernel Q₀ s ∘ₖ sStepMatrixKernel Q₀ t = sStepMatrixKernel Q₀ (s + t) := by
  ext i : 1; refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton k),
    sStepMatrixKernel_apply_of_isMarkov hQ ht,
    sStepMatrixKernel_apply_singleton hQ (add_nonneg hs ht), lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, sStepMatrixKernel_apply_singleton hQ hs,
    tsum_fintype, smul_eq_mul]
  rw [ofReal_sum_mul_eq_matrix_mul _ _ (Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg
    (Matrix.isStochasticMatrix_exp_smul hQ hs).nonneg, ← Matrix.exp_add_smul, add_comm t s]
private lemma measurable_sStepMatrixKernel_singleton
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) (i j : Fin m) :
    Measurable (fun x ↦ sStepMatrixKernel (Q x) t i {j}) := by
  rw [show (fun x ↦ sStepMatrixKernel (Q x) t i {j}) = fun x ↦ by
      classical
      exact if (Q x).IsMarkovGenerator ∧ 0 ≤ t then
        ENNReal.ofReal (NormedSpace.exp (t • Q x) i j) else Measure.dirac i {j} by
    ext x; rw [sStepMatrixKernel_apply]; split_ifs
    · rw [Measure.sum_smul_dirac_singleton]
    · rfl]
  have hset : MeasurableSet {x | (Q x).IsMarkovGenerator ∧ 0 ≤ t} := by
    by_cases ht : 0 ≤ t
    · simpa [ht] using measurable_isMarkovGenerator hQm
    · simp [ht]
  classical
  exact Measurable.ite hset
    (ENNReal.continuous_ofReal.measurable.comp (measurable_exp_smul_apply hQm t i j))
    measurable_const
/-- Exact `S`-step switching Markov kernel on `RegimeState d m`, keeping `(x, v)` fixed and
updating regime `i` via `sStepMatrixKernel (Q x) t i`. -/
def sKernel (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) :
    Kernel (RegimeState d m) (RegimeState d m) where
  toFun z := (Measure.dirac z.1).prod (sStepMatrixKernel (Q z.1.1) t z.2)
  measurable' := measurable_prod_dirac_matrixKernel (fun x ↦ sStepMatrixKernel (Q x) t)
    (measurable_sStepMatrixKernel_singleton hQm t)
/-- Pointwise evaluation of `sKernel`. -/
@[simp] theorem sKernel_apply (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) (p : PhaseSpace d) (i : Fin m) :
    sKernel Q hQm t (p, i) = (Measure.dirac p).prod (sStepMatrixKernel (Q p.1) t i) := by
  rw [sKernel]; rfl
/-- Definitional unfolding of `sKernel`. -/
theorem sKernel_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) :
    ⇑(sKernel Q hQm t) =
      fun z ↦ (Measure.dirac z.1).prod (sStepMatrixKernel (Q z.1.1) t z.2) := by
  ext ⟨p, i⟩ : 1; exact sKernel_apply Q hQm t p i
/-- `sKernel Q hQm t` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSKernel (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) : IsMarkovKernel (sKernel Q hQm t) :=
  ⟨fun ⟨p, i⟩ ↦ by rw [sKernel_apply]; infer_instance⟩
/-- At `t = 0`, `sKernel Q hQm 0` reduces to `Kernel.id`. -/
@[simp] theorem sKernel_zero (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) : sKernel Q hQm 0 = Kernel.id := by
  ext ⟨p, i⟩ : 1; rw [sKernel_apply, sStepMatrixKernel_zero, Kernel.id_apply, Kernel.id_apply,
    Measure.dirac_prod_dirac]
/-- Pointwise sum-of-Diracs form of `sKernel` under `IsMarkovSwitchingMatrix Q` and `0 ≤ t`. -/
theorem sKernel_apply_of_isMarkov {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {t : ℝ} (ht : 0 ≤ t) (p : PhaseSpace d) (i : Fin m) :
    sKernel Q hQm t (p, i) = Measure.sum fun j ↦
      ENNReal.ofReal (NormedSpace.exp (t • Q p.1) i j) • Measure.dirac (p, j) := by
  rw [sKernel_apply, sStepMatrixKernel_apply_of_isMarkov (hQ p.1) ht]
  exact dirac_prod_sum_fin p _ (fun _ ↦ ENNReal.ofReal_ne_top)
/-- For constant `Q₀`, `sKernel` equals the parallel product `Kernel.id ∥ₖ sStepMatrixKernel`. -/
theorem sKernel_const_eq_parallelComp (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    sKernel (d := d) (fun _ ↦ Q₀) (fun _ _ ↦ measurable_const) t =
      Kernel.id ∥ₖ sStepMatrixKernel Q₀ t := by
  ext ⟨p, i⟩ : 1; rw [sKernel_apply, Kernel.parallelComp_apply, Kernel.id_apply]
/-- Transition expectation operator `markovStepOp (sKernel Q hQm t)` expressed as the exact
matrix-exponential sum over regimes. -/
theorem markovStepOp_sKernel_eq_sum {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {t : ℝ} (ht : 0 ≤ t) (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    markovStepOp (sKernel Q hQm t) f (p, i) =
      ∑ j : Fin m, NormedSpace.exp (t • Q p.1) i j * f (p, j) := by
  rw [markovStepOp_apply, sKernel_apply_of_isMarkov hQm hQ ht,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal ((Matrix.isStochasticMatrix_exp_smul (hQ p.1) ht).nonneg i j)]
/-- Any observable depending only on `(x, v)` is fixed by `markovStepOp (sKernel Q hQm t)`. -/
theorem markovStepOp_sKernel_const_regime
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ)
    (g : PhaseSpace d → ℝ) (z : RegimeState d m) :
    markovStepOp (sKernel Q hQm t) (fun z' ↦ g z'.1) z = g z.1 := by
  rcases z with ⟨p, i⟩; rw [markovStepOp_apply, sKernel_apply]
  by_cases h : (Q p.1).IsMarkovGenerator ∧ 0 ≤ t
  · rw [sStepMatrixKernel_apply_of_isMarkov h.1 h.2,
      dirac_prod_sum_fin p _ (fun _ ↦ ENNReal.ofReal_ne_top),
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
    have hst := Matrix.isStochasticMatrix_exp_smul h.1 h.2
    simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (hst.nonneg i _), ← Finset.sum_mul,
      hst.row_sum i, one_mul]
  · rw [sStepMatrixKernel_apply]; split_ifs; rw [Measure.dirac_prod_dirac, integral_dirac]
/-- Semigroup composition property of `sKernel`. -/
theorem sKernel_comp {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sKernel Q hQm s ∘ₖ sKernel Q hQm t = sKernel Q hQm (s + t) := by
  ext ⟨p, i⟩ : 1; refine Measure.ext fun A hA ↦ ?_
  rw [Kernel.comp_apply' _ _ _ hA, sKernel_apply_of_isMarkov hQm hQ ht, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac,
    sKernel_apply_of_isMarkov hQm hQ hs, Measure.sum_apply _ hA, smul_apply,
    Measure.dirac_apply' _ hA, tsum_fintype, smul_eq_mul]
  rw [sKernel_apply_of_isMarkov hQm hQ (add_nonneg hs ht), Measure.sum_apply _ hA, tsum_fintype]
  simp_rw [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
  rw [ofReal_sum_mul_eq_matrix_mul _ _ (Matrix.isStochasticMatrix_exp_smul (hQ p.1) ht).nonneg
    (Matrix.isStochasticMatrix_exp_smul (hQ p.1) hs).nonneg, ← Matrix.exp_add_smul, add_comm t s]

/-! ### 2. Uniformization Construction and Equivalence -/

/-- Inverse CDF quantile map on `Fin m` for a row probability vector `row : Fin m → ℝ`:
returns the least `j : Fin m` whose cumulative prefix sum `∑ l ≤ j, row l` is at least `u`,
defaulting to `0` if none exists. -/
def inverseCdfFin {m : ℕ} [NeZero m] (row : Fin m → ℝ) (u : ℝ) : Fin m := by
  classical
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun j : Fin m ↦ u ≤ ∑ l ∈ Finset.univ.filter (· ≤ j), row l)
  exact if h : S.Nonempty then S.min' h else 0
/-- Definitional unfolding of `inverseCdfFin`. -/
theorem inverseCdfFin_def {m : ℕ} [NeZero m] (row : Fin m → ℝ) (u : ℝ) :
    inverseCdfFin row u = by
      classical
      let S : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m ↦ u ≤ ∑ l ∈ Finset.univ.filter (· ≤ j), row l)
      exact if h : S.Nonempty then S.min' h else 0 := by rw [inverseCdfFin]
private lemma inverseCdfFin_eq_iff {m : ℕ} [NeZero m] (row : Fin m → ℝ) (u : ℝ) (j : Fin m) :
    inverseCdfFin row u = j ↔
      ((u ≤ ∑ l ∈ Finset.univ.filter (· ≤ j), row l) ∧
        ∀ k < j, ¬ u ≤ ∑ l ∈ Finset.univ.filter (· ≤ k), row l) ∨
      (j = 0 ∧ ∀ k : Fin m, ¬ u ≤ ∑ l ∈ Finset.univ.filter (· ≤ k), row l) := by
  classical
  rw [inverseCdfFin_def]
  let S := Finset.univ.filter (fun k : Fin m ↦ u ≤ ∑ l ∈ Finset.univ.filter (· ≤ k), row l)
  change (if h : S.Nonempty then S.min' h else 0) = j ↔ _; by_cases hS : S.Nonempty
  · rw [show (if h : S.Nonempty then S.min' h else 0) = S.min' hS by split_ifs; rfl]
    refine ⟨fun hmin ↦ ?_, ?_⟩
    · have hjmem : j ∈ S := hmin ▸ Finset.min'_mem S hS
      exact Or.inl ⟨(Finset.mem_filter.mp hjmem).2,
        fun k hkj hkA ↦ absurd (hmin ▸ Finset.min'_le S k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkA⟩)) (not_le.mpr hkj)⟩
    · rintro (⟨hjA, hlt⟩ | ⟨_, hall⟩)
      · refine le_antisymm (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjA⟩))
          (Finset.le_min' S hS j fun k hkS ↦ ?_)
        by_contra! hkj; exact hlt k hkj (Finset.mem_filter.mp hkS).2
      · obtain ⟨k₀, hk₀⟩ := hS; exact False.elim (hall k₀ (Finset.mem_filter.mp hk₀).2)
  · rw [show (if h : S.Nonempty then S.min' h else 0) = 0 by split_ifs; rfl]
    have hall : ∀ k : Fin m, ¬ u ≤ ∑ l ∈ Finset.univ.filter (· ≤ k), row l :=
      fun k hkA ↦ hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkA⟩⟩
    exact ⟨fun h0 ↦ Or.inr ⟨h0.symm, hall⟩,
      fun h ↦ h.elim (fun ⟨hjA, _⟩ ↦ False.elim (hall j hjA)) (fun ⟨hj0, _⟩ ↦ hj0.symm)⟩
/-- Joint measurability of `(a, u) ↦ inverseCdfFin (row a) u` whenever each coordinate of `row`
is measurable. -/
theorem measurable_uncurry_inverseCdfFin {m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
    {row : α → Fin m → ℝ} (hrow : ∀ j, Measurable (fun a ↦ row a j)) :
    Measurable (fun p : α × ℝ ↦ inverseCdfFin (row p.1) p.2) := by
  refine (measurable_to_fin_iff _).mpr fun j ↦ ?_
  let A : Fin m → Set (α × ℝ) := fun k ↦ {p | p.2 ≤ ∑ l ∈ Finset.univ.filter (· ≤ k), row p.1 l}
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ by
    rw [show A k = (fun p : α × ℝ ↦
        (∑ l ∈ Finset.univ.filter (· ≤ k), row p.1 l) - p.2) ⁻¹' Set.Ici 0 by
      ext p; simp [A, sub_nonneg]]
    exact measurableSet_Ici.preimage
      (((Finset.measurable_sum _ fun l _ ↦ hrow l).comp measurable_fst).sub measurable_snd)
  have hpre : (fun p : α × ℝ ↦ inverseCdfFin (row p.1) p.2) ⁻¹' {j} =
      (A j ∩ ⋂ k : Fin m, if k < j then (A k)ᶜ else Set.univ) ∪
      (if j = 0 then ⋂ k : Fin m, (A k)ᶜ else ∅) := by
    ext ⟨a, u⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_inter_iff, Set.mem_iInter, inverseCdfFin_eq_iff, A, Set.mem_ofPred_eq]
    by_cases hj0 : j = 0 <;> simp [hj0]
  rw [hpre]; refine (MeasurableSet.inter (hAm j) (MeasurableSet.iInter fun k ↦ ?_)).union ?_
  · by_cases h : k < j <;> simp [h, (hAm k).compl]
  · by_cases h : j = 0
    · simp only [h, ↓reduceIte]; exact MeasurableSet.iInter fun k ↦ (hAm k).compl
    · simp [h]
/-- Measurability of `inverseCdfFin row` for every `row : Fin m → ℝ`. -/
@[fun_prop] theorem measurable_inverseCdfFin {m : ℕ} [NeZero m] (row : Fin m → ℝ) :
    Measurable (inverseCdfFin row) :=
  (measurable_uncurry_inverseCdfFin (α := Unit) (row := fun _ ↦ row)
    fun _ ↦ measurable_const).comp ((measurable_const (a := ())).prodMk measurable_id)
private lemma inverseCdfFin_preimage_singleton_inter_Ioc {m : ℕ} [NeZero m] {row : Fin m → ℝ}
    (hnn : ∀ j, 0 ≤ row j) (hsum : ∑ j : Fin m, row j = 1) (j : Fin m) :
    inverseCdfFin row ⁻¹' {j} ∩ Set.Ioc 0 1 =
      Set.Ioc (∑ l ∈ Finset.univ.filter (· < j), row l)
        (∑ l ∈ Finset.univ.filter (· ≤ j), row l) := by
  let cum : Fin m → ℝ := fun k ↦ ∑ l ∈ Finset.univ.filter (· ≤ k), row l
  let prevCum : Fin m → ℝ := fun k ↦ ∑ l ∈ Finset.univ.filter (· < k), row l
  have hlt_le : ∀ {a b : Fin m}, a < b → cum a ≤ prevCum b := fun hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact lt_of_le_of_lt hl hab) (fun l _ _ ↦ hnn l)
  have htop : cum ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ = 1 := by
    have huniv : Finset.univ.filter
        (· ≤ (⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ : Fin m)) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
      exact Nat.le_sub_one_of_lt l.isLt
    simp only [cum, huniv, hsum]
  ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc,
    inverseCdfFin_eq_iff]
  change ((u ≤ cum j ∧ ∀ k < j, ¬ u ≤ cum k) ∨
    (j = 0 ∧ ∀ k, ¬ u ≤ cum k)) ∧ (0 < u ∧ u ≤ 1) ↔ prevCum j < u ∧ u ≤ cum j
  constructor
  · rintro ⟨(⟨hucum, hlt⟩ | ⟨_, hall⟩), hu0, hu1⟩
    · refine ⟨?_, hucum⟩; by_cases hj0 : j.1 = 0
      · have hp0 : prevCum j = 0 := Finset.sum_eq_zero fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl; omega
        rw [hp0]; exact hu0
      · let j₀ : Fin m := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        have hfil : Finset.univ.filter (· < j) = Finset.univ.filter (· ≤ j₀) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, j₀]
          omega
        simpa [prevCum, cum, hfil] using hlt j₀ (by simp only [j₀, Fin.lt_def]; omega)
    · exact False.elim (hall ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ (htop ▸ hu1))
  · rintro ⟨hprev, hucum⟩
    exact ⟨Or.inl ⟨hucum, fun k hkj huck ↦ not_lt.mpr (huck.trans (hlt_le hkj)) hprev⟩,
      lt_of_le_of_lt (Finset.sum_nonneg fun l _ ↦ hnn l) hprev,
      hucum.trans (hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ ↦ hnn l)⟩
/-- Pushforward of `uniformMeasure 0 1` along `inverseCdfFin row` equals the discrete categorical
measure with weights `row`. -/
theorem map_uniformMeasure_inverseCdfFin {m : ℕ} [NeZero m] {row : Fin m → ℝ}
    (hnn : ∀ j, 0 ≤ row j) (hsum : ∑ j : Fin m, row j = 1) :
    (TauCeti.Probability.uniformMeasure 0 1).map (inverseCdfFin row) =
      Measure.sum fun j ↦ ENNReal.ofReal (row j) • Measure.dirac j := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply (measurable_inverseCdfFin row) (measurableSet_singleton j),
    TauCeti.Probability.uniformMeasure_apply,
    inverseCdfFin_preimage_singleton_inter_Ioc hnn hsum j, Real.volume_Ioc]
  have hins : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hsub : (∑ l ∈ Finset.univ.filter (· ≤ j), row l) -
      (∑ l ∈ Finset.univ.filter (· < j), row l) = row j := by
    rw [hins, Finset.sum_insert (by simp)]; ring
  rw [hsub, Measure.sum_smul_dirac_singleton]; simp
/-- One-step discrete uniformized Markov transition kernel generated by inverse-CDF sampling on
`Matrix.uniformizedChain Q₀ Λ`. -/
def uniformizedStepKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ : ℝ) : Kernel (Fin m) (Fin m) where
  toFun i := have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
    (TauCeti.Probability.uniformMeasure 0 1).map
      (fun u ↦ inverseCdfFin (Matrix.uniformizedChain Q₀ Λ i) u)
  measurable' := measurable_of_countable _
/-- Pointwise evaluation of `uniformizedStepKernel`. -/
@[simp] theorem uniformizedStepKernel_apply (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ : ℝ) (i : Fin m) :
    uniformizedStepKernel Q₀ Λ i = have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
      (TauCeti.Probability.uniformMeasure 0 1).map
        (fun u ↦ inverseCdfFin (Matrix.uniformizedChain Q₀ Λ i) u) := by
  rw [uniformizedStepKernel]; rfl
/-- Definitional unfolding of `uniformizedStepKernel`. -/
theorem uniformizedStepKernel_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ : ℝ) :
    ⇑(uniformizedStepKernel Q₀ Λ) = fun i ↦ have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
      (TauCeti.Probability.uniformMeasure 0 1).map
        (fun u ↦ inverseCdfFin (Matrix.uniformizedChain Q₀ Λ i) u) := by
  ext i : 1; exact uniformizedStepKernel_apply Q₀ Λ i
/-- `uniformizedStepKernel Q₀ Λ` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelUniformizedStepKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ : ℝ) :
    IsMarkovKernel (uniformizedStepKernel Q₀ Λ) := by
  refine ⟨fun i ↦ ?_⟩; have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
  rw [uniformizedStepKernel_apply]; infer_instance
/-- When `Matrix.uniformizedChain Q₀ Λ` is row-stochastic, `uniformizedStepKernel Q₀ Λ`
matches the row entries of `Matrix.uniformizedChain Q₀ Λ`. -/
theorem uniformizedStepKernel_apply_of_isStochastic {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, Matrix.departureRate Q₀ i ≤ Λ) (i : Fin m) :
    uniformizedStepKernel Q₀ Λ i = Measure.sum fun j ↦
      ENNReal.ofReal (Matrix.uniformizedChain Q₀ Λ i j) • Measure.dirac j := by
  have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
  have hst := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hbound
  rw [uniformizedStepKernel_apply]
  exact map_uniformMeasure_inverseCdfFin (hst.nonneg i) (hst.row_sum i)
/-- Singleton probability of the `n`-step iterate of `uniformizedStepKernel Q₀ Λ`. -/
theorem uniformizedStepKernel_pow_apply_singleton {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, Matrix.departureRate Q₀ i ≤ Λ) (n : ℕ) (i j : Fin m) :
    (uniformizedStepKernel Q₀ Λ ^ n) i {j} =
      ENNReal.ofReal ((Matrix.uniformizedChain Q₀ Λ ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    change Kernel.id i {j} = ENNReal.ofReal ((1 : Matrix (Fin m) (Fin m) ℝ) i j)
    rw [Kernel.id_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, Measure.dirac_apply' _ (measurableSet_singleton j)]
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ n i (measurableSet_singleton j), lintegral_fintype]
    have hstep : ∀ k : Fin m, uniformizedStepKernel Q₀ Λ k {j} =
        ENNReal.ofReal (Matrix.uniformizedChain Q₀ Λ k j) := fun k ↦ by
      rw [uniformizedStepKernel_apply_of_isStochastic hQ hΛ hbound k,
        Measure.sum_smul_dirac_singleton]
    simp_rw [hstep, ih, mul_comm]
    rw [ofReal_sum_mul_eq_matrix_mul _ _
      (Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n).nonneg
      (Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hbound).nonneg, ← pow_succ]
/-- Uniformized matrix switching kernel on `Fin m`, mixing `(uniformizedStepKernel Q₀ Λ ^ n)`
against `poissonMeasure (Λ * t).toNNReal`. -/
def sUniformizedMatrixKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ t : ℝ) :
    Kernel (Fin m) (Fin m) where
  toFun i := (poissonMeasure (Λ * t).toNNReal).bind (fun n ↦ (uniformizedStepKernel Q₀ Λ ^ n) i)
  measurable' := measurable_of_countable _
/-- Pointwise evaluation of `sUniformizedMatrixKernel`. -/
@[simp] theorem sUniformizedMatrixKernel_apply (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ t : ℝ)
    (i : Fin m) :
    sUniformizedMatrixKernel Q₀ Λ t i =
      (poissonMeasure (Λ * t).toNNReal).bind (fun n ↦ (uniformizedStepKernel Q₀ Λ ^ n) i) := by
  rw [sUniformizedMatrixKernel]; rfl
/-- Definitional unfolding of `sUniformizedMatrixKernel`. -/
theorem sUniformizedMatrixKernel_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ t : ℝ) :
    ⇑(sUniformizedMatrixKernel Q₀ Λ t) = fun i ↦
      (poissonMeasure (Λ * t).toNNReal).bind (fun n ↦ (uniformizedStepKernel Q₀ Λ ^ n) i) := by
  ext i : 1; exact sUniformizedMatrixKernel_apply Q₀ Λ t i
/-- `sUniformizedMatrixKernel Q₀ Λ t` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSUniformizedMatrixKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (Λ t : ℝ) :
    IsMarkovKernel (sUniformizedMatrixKernel Q₀ Λ t) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  rw [sUniformizedMatrixKernel_apply,
    Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]; simp
/-- Exact equivalence of the uniformized matrix kernel and the matrix-exponential kernel. -/
theorem sUniformizedMatrixKernel_eq_sStepMatrixKernel {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {Λ t : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, Matrix.departureRate Q₀ i ≤ Λ) (ht : 0 ≤ t) :
    sUniformizedMatrixKernel Q₀ Λ t = sStepMatrixKernel Q₀ t := by
  ext i : 1; refine Measure.ext_of_singleton fun j ↦ ?_
  rw [sUniformizedMatrixKernel_apply,
    Measure.bind_apply (measurableSet_singleton j) Measurable.of_discrete.aemeasurable,
    sStepMatrixKernel_apply_singleton hQ ht]
  simp_rw [uniformizedStepKernel_pow_apply_singleton hQ hΛ hbound]
  have hstn := fun n ↦ (Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n).nonneg i j
  have hr : ((Λ * t).toNNReal : ℝ) = Λ * t := Real.coe_toNNReal _ (mul_nonneg hΛ.le ht)
  exact TauCeti.Probability.lintegral_ofReal_poissonMeasure hstn _
    ((Matrix.hasSum_exp_smul_uniformizedChain_apply Q₀ hΛ.ne' t i j).congr_fun fun k ↦ by
      rw [hr, mul_div_assoc])
private lemma measurable_uniformizedStepKernel_singleton
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ : ℝ) (i j : Fin m) :
    Measurable (fun x ↦ uniformizedStepKernel (Q x) Λ i {j}) := by
  have : NeZero m := ⟨Nat.ne_of_gt i.pos⟩
  let row : EuclideanSpace ℝ (Fin d) → Fin m → ℝ := fun x k ↦ Matrix.uniformizedChain (Q x) Λ i k
  have hrow : ∀ k : Fin m, Measurable (fun x ↦ row x k) := fun k ↦ by
    rw [show (fun x ↦ row x k) = fun x ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i k + Λ⁻¹ * Q x i k from
      funext fun x ↦ Matrix.uniformizedChain_apply (Q x) Λ i k]
    exact measurable_const.add ((hQm i k).const_mul Λ⁻¹)
  have hSm : MeasurableSet ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      inverseCdfFin (row p.1) p.2) ⁻¹' {j}) :=
    (measurable_uncurry_inverseCdfFin hrow) (measurableSet_singleton j)
  rw [show (fun x ↦ uniformizedStepKernel (Q x) Λ i {j}) = fun x ↦
      TauCeti.Probability.uniformMeasure 0 1
        (Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          inverseCdfFin (row p.1) p.2) ⁻¹' {j})) from funext fun x ↦ by
      rw [uniformizedStepKernel_apply,
        Measure.map_apply (measurable_inverseCdfFin (row x)) (measurableSet_singleton j)]; rfl]
  exact measurable_measure_prodMk_left hSm
private lemma measurable_uniformizedStepKernel_pow_singleton
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ : ℝ) (n : ℕ) (i j : Fin m) :
    Measurable (fun x ↦ (uniformizedStepKernel (Q x) Λ ^ n) i {j}) := by
  induction n generalizing i j with
  | zero => exact measurable_const
  | succ n ih =>
    rw [show (fun x ↦ (uniformizedStepKernel (Q x) Λ ^ (n + 1)) i {j}) = fun x ↦
        ∑ k : Fin m, uniformizedStepKernel (Q x) Λ k {j} *
          (uniformizedStepKernel (Q x) Λ ^ n) i {k} from funext fun x ↦ by
      rw [Kernel.pow_succ_apply_eq_lintegral _ n i (measurableSet_singleton j),
        lintegral_fintype]]
    exact Finset.measurable_sum _ fun k _ ↦
      (measurable_uniformizedStepKernel_singleton hQm Λ k j).mul (ih i k)
private lemma measurable_sUniformizedMatrixKernel_singleton
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ t : ℝ) (i j : Fin m) :
    Measurable (fun x ↦ sUniformizedMatrixKernel (Q x) Λ t i {j}) := by
  rw [show (fun x ↦ sUniformizedMatrixKernel (Q x) Λ t i {j}) = fun x ↦ ∑' n : ℕ,
      (uniformizedStepKernel (Q x) Λ ^ n) i {j} * poissonMeasure (Λ * t).toNNReal {n} from
    funext fun x ↦ by
      rw [sUniformizedMatrixKernel_apply,
        Measure.bind_apply (measurableSet_singleton j) Measurable.of_discrete.aemeasurable,
        lintegral_countable']]
  exact Measurable.tsum fun n ↦
    (measurable_uniformizedStepKernel_pow_singleton hQm Λ n i j).mul measurable_const
/-- Uniformized `S`-step switching kernel on `RegimeState d m` with clock rate `Λ`. -/
def sUniformizedKernel (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ t : ℝ) :
    Kernel (RegimeState d m) (RegimeState d m) where
  toFun z := (Measure.dirac z.1).prod (sUniformizedMatrixKernel (Q z.1.1) Λ t z.2)
  measurable' := measurable_prod_dirac_matrixKernel
    (fun x ↦ sUniformizedMatrixKernel (Q x) Λ t)
    (measurable_sUniformizedMatrixKernel_singleton hQm Λ t)
/-- Pointwise evaluation of `sUniformizedKernel`. -/
@[simp] theorem sUniformizedKernel_apply (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ t : ℝ) (p : PhaseSpace d) (i : Fin m) :
    sUniformizedKernel Q hQm Λ t (p, i) =
      (Measure.dirac p).prod (sUniformizedMatrixKernel (Q p.1) Λ t i) := by
  rw [sUniformizedKernel]; rfl
/-- Definitional unfolding of `sUniformizedKernel`. -/
theorem sUniformizedKernel_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ t : ℝ) :
    ⇑(sUniformizedKernel Q hQm Λ t) =
      fun z ↦ (Measure.dirac z.1).prod (sUniformizedMatrixKernel (Q z.1.1) Λ t z.2) := by
  ext ⟨p, i⟩ : 1; exact sUniformizedKernel_apply Q hQm Λ t p i
/-- `sUniformizedKernel Q hQm Λ t` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSUniformizedKernel
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (Λ t : ℝ) :
    IsMarkovKernel (sUniformizedKernel Q hQm Λ t) :=
  ⟨fun ⟨p, i⟩ ↦ by rw [sUniformizedKernel_apply]; infer_instance⟩
/-- Distributional equivalence of `sUniformizedKernel` and `sKernel` on `RegimeState d m`. -/
theorem sUniformizedKernel_eq_sKernel {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {Λ t : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x i, Matrix.departureRate (Q x) i ≤ Λ) (ht : 0 ≤ t) :
    sUniformizedKernel Q hQm Λ t = sKernel Q hQm t := by
  ext ⟨p, i⟩ : 1; rw [sUniformizedKernel_apply, sKernel_apply,
    sUniformizedMatrixKernel_eq_sStepMatrixKernel (hQ p.1) hΛ (hbound p.1) ht]

/-! ### 3. Gillespie / SSA Construction and Equivalence -/

/-- Sample space of i.i.d. `(Exp(1), U(0, 1))` proposals for the Gillespie SSA simulation. -/
abbrev Ω_ssa : Type := ℕ → ℝ × ℝ
/-- Single-step product law `(expMeasure 1).prod (uniformMeasure 0 1)` on `ℝ × ℝ`. -/
def ssaStepMeasure : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.expMeasure 1).prod (TauCeti.Probability.uniformMeasure 0 1)
/-- `ssaStepMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSsaStepMeasure : IsProbabilityMeasure ssaStepMeasure := by
  have := isProbabilityMeasure_expMeasure zero_lt_one; rw [ssaStepMeasure]; infer_instance
/-- Canonical infinite-product probability measure on `Ω_ssa`. -/
def P_ssa : Measure Ω_ssa := Measure.infinitePi (fun _ : ℕ ↦ ssaStepMeasure)
/-- `P_ssa` is a probability measure. -/
instance instIsProbabilityMeasureP_ssa : IsProbabilityMeasure P_ssa := by
  rw [P_ssa]; infer_instance
private lemma map_coord_fst_P_ssa (k : ℕ) :
    P_ssa.map (fun ω : Ω_ssa ↦ (ω k).1) = ProbabilityTheory.expMeasure 1 := by
  rw [show (fun ω : Ω_ssa ↦ (ω k).1) = Prod.fst ∘ (fun ω : Ω_ssa ↦ ω k) from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply k),
    P_ssa, Measure.infinitePi_map_eval, ssaStepMeasure, Measure.map_fst_prod]; simp [measure_univ]
private lemma ae_pos_coord_P_ssa (k : ℕ) : ∀ᵐ ω ∂P_ssa, 0 < (ω k).1 := by
  have hm : Measurable (fun ω : Ω_ssa ↦ (ω k).1) := measurable_fst.comp (measurable_pi_apply k)
  rw [ae_iff, show {ω : Ω_ssa | ¬ 0 < (ω k).1} =
      (fun ω : Ω_ssa ↦ (ω k).1) ⁻¹' (Set.Ioi 0)ᶜ from rfl,
    ← Measure.map_apply hm measurableSet_Ioi.compl, map_coord_fst_P_ssa k]
  exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
/-- Normalized off-diagonal jump probability row `j ↦ 1_{j ≠ s} Q₀ s j / departureRate Q₀ s`. -/
def offDiagRow (Q₀ : Matrix (Fin m) (Fin m) ℝ) (s j : Fin m) : ℝ :=
  if j = s then 0 else Q₀ s j / Matrix.departureRate Q₀ s
/-- Definitional unfolding of `offDiagRow`. -/
theorem offDiagRow_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (s j : Fin m) :
    offDiagRow Q₀ s j = if j = s then 0 else Q₀ s j / Matrix.departureRate Q₀ s := by
  rw [offDiagRow]
/-- When `Q₀` is a Markov generator and `0 < departureRate Q₀ s`, `offDiagRow Q₀ s` is a valid
probability distribution on `Fin m` putting zero mass on `s`. -/
theorem offDiagRow_nonneg_and_sum_eq_one {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {s : Fin m} (hq : 0 < Matrix.departureRate Q₀ s) :
    (∀ j, 0 ≤ offDiagRow Q₀ s j) ∧ ∑ j : Fin m, offDiagRow Q₀ s j = 1 := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [offDiagRow_def]; split_ifs with hjs
    · exact le_rfl
    · exact div_nonneg (hQ.offDiag (Ne.symm hjs)) hq.le
  · simp_rw [offDiagRow_def]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add,
      show ∑ j ∈ Finset.univ.erase s,
          (if j = s then (0 : ℝ) else Q₀ s j / Matrix.departureRate Q₀ s) =
        (∑ j ∈ Finset.univ.erase s, Q₀ s j) / Matrix.departureRate Q₀ s by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj),
      ← Matrix.departureRate_def, div_self hq.ne']
/-- Off-diagonal next-state inverse-CDF map used in the Gillespie SSA step. -/
def offDiagInverseCdf (Q₀ : Matrix (Fin m) (Fin m) ℝ) (s : Fin m) (u : ℝ) : Fin m :=
  have : NeZero m := ⟨Nat.ne_of_gt s.pos⟩; inverseCdfFin (offDiagRow Q₀ s) u
/-- Definitional unfolding of `offDiagInverseCdf`. -/
theorem offDiagInverseCdf_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (s : Fin m) (u : ℝ) :
    offDiagInverseCdf Q₀ s u = have : NeZero m := ⟨Nat.ne_of_gt s.pos⟩
      inverseCdfFin (offDiagRow Q₀ s) u := by rw [offDiagInverseCdf]
/-- Measurability of `offDiagInverseCdf Q₀ s`. -/
@[fun_prop] theorem measurable_offDiagInverseCdf (Q₀ : Matrix (Fin m) (Fin m) ℝ) (s : Fin m) :
    Measurable (offDiagInverseCdf Q₀ s) := by
  have : NeZero m := ⟨Nat.ne_of_gt s.pos⟩
  rw [show offDiagInverseCdf Q₀ s = fun u ↦ inverseCdfFin (offDiagRow Q₀ s) u from
    funext fun u ↦ offDiagInverseCdf_def Q₀ s u]
  exact measurable_inverseCdfFin (offDiagRow Q₀ s)
/-- Distribution of `offDiagInverseCdf Q₀ s` under `uniformMeasure 0 1`. -/
theorem map_uniformMeasure_offDiagInverseCdf {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {s : Fin m} (hq : 0 < Matrix.departureRate Q₀ s) :
    (TauCeti.Probability.uniformMeasure 0 1).map (offDiagInverseCdf Q₀ s) =
      Measure.sum fun j ↦ ENNReal.ofReal (offDiagRow Q₀ s j) • Measure.dirac j := by
  have : NeZero m := ⟨Nat.ne_of_gt s.pos⟩
  obtain ⟨hnn, hsum⟩ := offDiagRow_nonneg_and_sum_eq_one hQ hq
  rw [show offDiagInverseCdf Q₀ s = fun u ↦ inverseCdfFin (offDiagRow Q₀ s) u from
    funext fun u ↦ offDiagInverseCdf_def Q₀ s u]
  exact map_uniformMeasure_inverseCdfFin hnn hsum
/-- One step of the Gillespie SSA state machine on `(rem, s) : ℝ × Fin m`. When `rem < 0`
the trajectory has already stopped; when `0 ≤ rem` and either `departureRate Q₀ s ≤ 0` or
`rem < e / departureRate Q₀ s`, it stops at `(-1, s)`; otherwise it jumps to
`offDiagInverseCdf Q₀ s u` with remaining horizon `rem - e / departureRate Q₀ s`. -/
def ssaStep (Q₀ : Matrix (Fin m) (Fin m) ℝ) (eu : ℝ × ℝ) (st : ℝ × Fin m) : ℝ × Fin m :=
  let q := Matrix.departureRate Q₀ st.2; if st.1 < 0 then st
  else if q ≤ 0 then (-1, st.2) else if st.1 < eu.1 / q then (-1, st.2)
  else (st.1 - eu.1 / q, offDiagInverseCdf Q₀ st.2 eu.2)
/-- Definitional unfolding of `ssaStep`. -/
theorem ssaStep_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (eu : ℝ × ℝ) (st : ℝ × Fin m) :
    ssaStep Q₀ eu st = let q := Matrix.departureRate Q₀ st.2; if st.1 < 0 then st
      else if q ≤ 0 then (-1, st.2) else if st.1 < eu.1 / q then (-1, st.2)
      else (st.1 - eu.1 / q, offDiagInverseCdf Q₀ st.2 eu.2) := by rw [ssaStep]
/-- `ssaStep` fixes every state with negative remaining time `st.1 < 0`. -/
theorem ssaStep_of_neg (Q₀ : Matrix (Fin m) (Fin m) ℝ) (eu : ℝ × ℝ) {st : ℝ × Fin m}
    (hst : st.1 < 0) : ssaStep Q₀ eu st = st := by
  rw [ssaStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hst h]
/-- Iterated Gillespie SSA state `(rem_n, s_n)` after `n` steps from `(t, s)`. -/
def ssaState (Q₀ : Matrix (Fin m) (Fin m) ℝ) (ω : Ω_ssa) (t : ℝ) (s : Fin m) : ℕ → ℝ × Fin m
  | 0 => (t, s)
  | n + 1 => ssaStep Q₀ (ω n) (ssaState Q₀ ω t s n)
/-- Once `ssaState` has negative remaining time at step `n`, it stays constant for `k ≥ n`. -/
theorem ssaState_eq_of_le_of_neg (Q₀ : Matrix (Fin m) (Fin m) ℝ) (ω : Ω_ssa) (t : ℝ) (s : Fin m)
    {n k : ℕ} (hnk : n ≤ k) (hneg : (ssaState Q₀ ω t s n).1 < 0) :
    ssaState Q₀ ω t s k = ssaState Q₀ ω t s n := by
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    change ssaStep Q₀ (ω k) (ssaState Q₀ ω t s k) = _; rw [ih, ssaStep_of_neg _ _ hneg]
/-- Time-shift recurrence for `ssaState`: stepping once by `ω 0` shifts `ω` to
`fun k ↦ ω (k + 1)`. -/
theorem ssaState_succ_eq_shift (Q₀ : Matrix (Fin m) (Fin m) ℝ) (ω : Ω_ssa) (t : ℝ) (s : Fin m)
    (n : ℕ) :
    ssaState Q₀ ω t s (n + 1) =
      ssaState Q₀ (fun k ↦ ω (k + 1)) (ssaStep Q₀ (ω 0) (t, s)).1
        (ssaStep Q₀ (ω 0) (t, s)).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ssaStep Q₀ (ω (n + 1)) (ssaState Q₀ ω t s (n + 1)) = ssaStep Q₀ (ω (n + 1)) _; rw [ih]
/-- Terminal regime produced by the Gillespie SSA trajectory (returning `s` on the null event
of non-termination). -/
def ssaTerminal (Q₀ : Matrix (Fin m) (Fin m) ℝ) (ω : Ω_ssa) (t : ℝ) (s : Fin m) : Fin m := by
  classical
  exact if h : ∃ n, (ssaState Q₀ ω t s n).1 < 0 then
    (ssaState Q₀ ω t s (Nat.find h)).2 else s
/-- Definitional unfolding of `ssaTerminal`. -/
theorem ssaTerminal_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (ω : Ω_ssa) (t : ℝ) (s : Fin m) :
    ssaTerminal Q₀ ω t s = by
      classical
      exact if h : ∃ n, (ssaState Q₀ ω t s n).1 < 0 then
        (ssaState Q₀ ω t s (Nat.find h)).2 else s := by rw [ssaTerminal]
/-- If `(ssaState Q₀ ω t s n).1 < 0`, then `ssaTerminal Q₀ ω t s = (ssaState Q₀ ω t s n).2`. -/
theorem ssaTerminal_eq_of_neg (Q₀ : Matrix (Fin m) (Fin m) ℝ) (ω : Ω_ssa) (t : ℝ) (s : Fin m)
    {n : ℕ} (hn : (ssaState Q₀ ω t s n).1 < 0) :
    ssaTerminal Q₀ ω t s = (ssaState Q₀ ω t s n).2 := by
  have hex : ∃ k, (ssaState Q₀ ω t s k).1 < 0 := ⟨n, hn⟩; rw [ssaTerminal_def]; split_ifs
  exact congrArg Prod.snd
    (ssaState_eq_of_le_of_neg Q₀ ω t s (Nat.find_min' hex hn) (Nat.find_spec hex)).symm
private lemma measurable_ssaStep_family {α : Type*} [MeasurableSpace α]
    {Q : α → Matrix (Fin m) (Fin m) ℝ} (hQm : ∀ i j, Measurable (fun a ↦ Q a i j)) :
    Measurable (fun q : α × (ℝ × ℝ) × (ℝ × Fin m) ↦ ssaStep (Q q.1) q.2.1 q.2.2) := by
  let g : (α × (ℝ × ℝ) × ℝ) → Fin m → ℝ × Fin m := fun r s ↦ ssaStep (Q r.1) r.2.1 (r.2.2, s)
  have hg : Measurable (fun p : (α × (ℝ × ℝ) × ℝ) × Fin m ↦ g p.1 p.2) := by
    refine measurable_uncurry_fin fun s ↦ ?_; have : NeZero m := ⟨Nat.ne_of_gt s.pos⟩
    have hq0 : Measurable (fun a : α ↦ Matrix.departureRate (Q a) s) := by
      simp_rw [Matrix.departureRate_def]; exact Finset.measurable_sum _ fun k _ ↦ hQm s k
    have hq : Measurable (fun r : α × (ℝ × ℝ) × ℝ ↦ Matrix.departureRate (Q r.1) s) :=
      hq0.comp measurable_fst
    have hrow : ∀ j : Fin m, Measurable (fun a : α ↦ offDiagRow (Q a) s j) := fun j ↦ by
      rw [show (fun a : α ↦ offDiagRow (Q a) s j) = fun a ↦
          if j = s then 0 else Q a s j / Matrix.departureRate (Q a) s from
        funext fun a ↦ offDiagRow_def (Q a) s j]
      by_cases hjs : j = s
      · simp only [hjs, ↓reduceIte]; exact measurable_const
      · simp only [hjs, ↓reduceIte]; exact (hQm s j).div hq0
    have hoff : Measurable (fun r : α × (ℝ × ℝ) × ℝ ↦ offDiagInverseCdf (Q r.1) s r.2.1.2) := by
      rw [show (fun r : α × (ℝ × ℝ) × ℝ ↦ offDiagInverseCdf (Q r.1) s r.2.1.2) =
          (fun p : α × ℝ ↦ inverseCdfFin (offDiagRow (Q p.1) s) p.2) ∘
            fun r : α × (ℝ × ℝ) × ℝ ↦ (r.1, r.2.1.2) from
        funext fun r ↦ offDiagInverseCdf_def (Q r.1) s r.2.1.2]
      exact (measurable_uncurry_inverseCdfFin hrow).comp
        (measurable_fst.prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have hr : Measurable (fun r : α × (ℝ × ℝ) × ℝ ↦ r.2.2) := measurable_snd.comp measurable_snd
    have he : Measurable (fun r : α × (ℝ × ℝ) × ℝ ↦ r.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    rw [show (fun r : α × (ℝ × ℝ) × ℝ ↦ g r s) = fun r ↦
        if r.2.2 < 0 then (r.2.2, s)
        else if Matrix.departureRate (Q r.1) s ≤ 0 then (-1, s)
        else if r.2.2 < r.2.1.1 / Matrix.departureRate (Q r.1) s then (-1, s)
        else (r.2.2 - r.2.1.1 / Matrix.departureRate (Q r.1) s,
          offDiagInverseCdf (Q r.1) s r.2.1.2) from
        funext fun r ↦ ssaStep_def (Q r.1) r.2.1 (r.2.2, s)]
    refine Measurable.ite (measurableSet_lt hr measurable_const) (hr.prodMk measurable_const) ?_
    refine Measurable.ite (measurableSet_le hq measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_lt hr (he.div hq)) measurable_const ?_
    exact (hr.sub (he.div hq)).prodMk hoff
  exact hg.comp (((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))))
private lemma measurable_ssaState_family {α : Type*} [MeasurableSpace α]
    {Q : α → Matrix (Fin m) (Fin m) ℝ} (hQm : ∀ i j, Measurable (fun a ↦ Q a i j))
    (s : Fin m) (n : ℕ) :
    Measurable (fun q : α × ℝ × Ω_ssa ↦ ssaState (Q q.1) q.2.2 q.2.1 s n) := by
  induction n with
  | zero => exact (measurable_fst.comp measurable_snd).prodMk measurable_const
  | succ n ih =>
    have hωn : Measurable (fun q : α × ℝ × Ω_ssa ↦ q.2.2 n) :=
      (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
    exact (measurable_ssaStep_family hQm).comp (measurable_fst.prodMk (hωn.prodMk ih))
private lemma measurable_ssaTerminal_family {α : Type*} [MeasurableSpace α]
    {Q : α → Matrix (Fin m) (Fin m) ℝ} (hQm : ∀ i j, Measurable (fun a ↦ Q a i j))
    (s : Fin m) :
    Measurable (fun q : α × ℝ × Ω_ssa ↦ ssaTerminal (Q q.1) q.2.2 q.2.1 s) := by
  refine (measurable_to_fin_iff _).mpr fun j ↦ ?_
  rw [show (fun q : α × ℝ × Ω_ssa ↦ ssaTerminal (Q q.1) q.2.2 q.2.1 s) ⁻¹' {j} =
      (⋃ n : ℕ, {q : α × ℝ × Ω_ssa | (ssaState (Q q.1) q.2.2 q.2.1 s n).1 < 0 ∧
        (ssaState (Q q.1) q.2.2 q.2.1 s n).2 = j}) ∪
      (if s = j then ⋂ n : ℕ, {q : α × ℝ × Ω_ssa | 0 ≤ (ssaState (Q q.1) q.2.2 q.2.1 s n).1}
       else ∅) by
    ext ⟨a, t, ω⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases hex : ∃ n, (ssaState (Q a) ω t s n).1 < 0
    · obtain ⟨n, hn⟩ := hex; have hterm := ssaTerminal_eq_of_neg (Q a) ω t s hn
      refine ⟨fun hj ↦ Or.inl ⟨n, hn, hterm.symm.trans hj⟩, ?_⟩
      rintro (⟨k, hk, hkj⟩ | h)
      · exact (ssaTerminal_eq_of_neg (Q a) ω t s hk).trans hkj
      · by_cases hsj : s = j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsj h, Set.mem_iInter] at h
          exact False.elim (not_lt.mpr (h n) hn)
        · simp [hsj] at h
    · have hterm : ssaTerminal (Q a) ω t s = s := by rw [ssaTerminal_def]; split_ifs; rfl
      have hall : ∀ n, 0 ≤ (ssaState (Q a) ω t s n).1 := fun n ↦ not_lt.mp fun h ↦ hex ⟨n, h⟩
      refine ⟨fun hj ↦ Or.inr ?_, ?_⟩
      · have hsj : s = j := hterm.symm.trans hj
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsj h]; exact Set.mem_iInter.mpr hall
      · rintro (⟨n, hn, _⟩ | h)
        · exact False.elim (hex ⟨n, hn⟩)
        · by_cases hsj : s = j
          · exact hterm.trans hsj
          · simp [hsj] at h]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n ↦ ?_) ?_
  · have hm := measurable_ssaState_family hQm s n
    exact (measurableSet_lt (measurable_fst.comp hm) measurable_const).inter
      ((measurableSet_singleton j).preimage (measurable_snd.comp hm))
  · by_cases hsj : s = j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsj h]
      exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const
        (measurable_fst.comp (measurable_ssaState_family hQm s n))
    · simp [hsj]
/-- Measurability of `ω ↦ ssaTerminal Q₀ ω t s`. -/
@[fun_prop] theorem measurable_ssaTerminal (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (s : Fin m) :
    Measurable (fun ω : Ω_ssa ↦ ssaTerminal Q₀ ω t s) :=
  (measurable_ssaTerminal_family (α := Unit) (Q := fun _ ↦ Q₀)
    (fun _ _ ↦ measurable_const) s).comp
      ((measurable_const (a := ())).prodMk ((measurable_const (a := t)).prodMk measurable_id))
private lemma integral_exp_neg_max_zero_expMeasure :
    ∫ x : ℝ, Real.exp (-max x 0) ∂ProbabilityTheory.expMeasure 1 = 1 / 2 := by
  have hae : (fun x : ℝ ↦ Real.exp (-max x 0)) =ᵐ[ProbabilityTheory.expMeasure 1]
      fun x ↦ Real.exp (-1 * x) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [max_eq_left hx.le]; ring_nf
  rw [integral_congr_ae hae]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -1) zero_lt_one (by norm_num)
  rw [mgf] at hmgf; simpa [id] using hmgf.trans (by norm_num)
/-- Almost sure finite-time termination of the Gillespie SSA trajectory under `P_ssa`. -/
theorem ae_termination_ssa (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (s : Fin m) :
    ∀ᵐ ω ∂P_ssa, ∃ n : ℕ, (ssaState Q₀ ω t s n).1 < 0 := by
  let qMax : ℝ := 1 + ∑ k : Fin m, |Matrix.departureRate Q₀ k|
  have hqMax_pos : 0 < qMax := by positivity
  have hq_le : ∀ k : Fin m, Matrix.departureRate Q₀ k ≤ qMax := fun k ↦ by
    have hk := Finset.single_le_sum (f := fun j : Fin m ↦ |Matrix.departureRate Q₀ j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
    linarith [le_abs_self (Matrix.departureRate Q₀ k)]
  let B : ℝ := qMax * max t 0
  let F : Set Ω_ssa := {ω | ∀ n : ℕ, ∑ k ∈ Finset.range n, max (ω k).1 0 ≤ B}
  have hF_null : P_ssa F = 0 := by
    let X : ℕ → Ω_ssa → ℝ := fun k ω ↦ Real.exp (-max (ω k).1 0)
    have hX_meas : ∀ k, Measurable (X k) := fun k ↦ Real.continuous_exp.measurable.comp
      ((measurable_fst.comp (measurable_pi_apply k)).max measurable_const).neg
    have hindep : iIndepFun (fun k ω ↦ X k ω) P_ssa := by
      rw [P_ssa]
      exact iIndepFun_infinitePi (X := fun (_ : ℕ) (eu : ℝ × ℝ) ↦ Real.exp (-max eu.1 0))
        fun _ ↦ Real.continuous_exp.measurable.comp (measurable_fst.max measurable_const).neg
    have hX_int : ∀ k, ∫ ω, X k ω ∂P_ssa = 1 / 2 := fun k ↦ by
      have hm : Measurable (fun ω : Ω_ssa ↦ (ω k).1) :=
        measurable_fst.comp (measurable_pi_apply k)
      have hf : Measurable (fun x : ℝ ↦ Real.exp (-max x 0)) :=
        Real.continuous_exp.measurable.comp (measurable_id.max measurable_const).neg
      have hmap := integral_map (μ := P_ssa) hm.aemeasurable hf.aestronglyMeasurable
      rw [map_coord_fst_P_ssa k] at hmap
      exact hmap.symm.trans integral_exp_neg_max_zero_expMeasure
    have hbound_n : ∀ n : ℕ, P_ssa.real F ≤ Real.exp B * (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hF_sub : F ⊆ {ω | Real.exp (-B) ≤ ∏ k ∈ Finset.range n, X k ω} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, X]; rw [← Real.exp_sum, Finset.sum_neg_distrib]
        exact Real.exp_le_exp.mpr (neg_le_neg (hω n))
      have hint_prod : Integrable (fun ω ↦ ∏ k ∈ Finset.range n, X k ω) P_ssa := by
        refine Integrable.of_bound
          (Finset.measurable_prod _ fun k _ ↦ hX_meas k).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)]
        simp only [← Real.exp_sum, Real.exp_le_one_iff]
        exact Finset.sum_nonpos fun k _ ↦ neg_nonpos.mpr (le_max_right _ _)
      have hI : ∫ ω, (∏ k ∈ Finset.range n, X k ω) ∂P_ssa = (1 / 2 : ℝ) ^ n := by
        rw [show (fun ω ↦ ∏ k ∈ Finset.range n, X k ω) = fun ω ↦ ∏ k : Fin n, X k.1 ω from
          funext fun ω ↦ (Fin.prod_univ_eq_prod_range (fun k ↦ X k ω) n).symm,
          (hindep.precomp Fin.val_injective).integral_fun_prod_eq_prod_integral
            fun k ↦ (hX_meas k.1).aestronglyMeasurable]
        simp_rw [hX_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
        hint_prod (Real.exp (-B))
      calc P_ssa.real F = Real.exp B * (Real.exp (-B) * P_ssa.real F) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp B * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (measureReal_mono hF_sub) (Real.exp_pos _).le).trans
              (hmarkov.trans_eq hI)) (Real.exp_pos _).le
    exact (measureReal_eq_zero_iff (measure_ne_top P_ssa F)).mp (le_antisymm (ge_of_tendsto (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (Real.exp B))
      (Eventually.of_forall hbound_n)) measureReal_nonneg)
  have hae_nF : ∀ᵐ ω ∂P_ssa, ω ∉ F := by rw [ae_iff]; simpa [F] using hF_null
  filter_upwards [ae_all_iff.mpr ae_pos_coord_P_ssa, hae_nF] with ω hω_pos hω_nF
  by_contra hno; apply hω_nF
  have hrem_le : ∀ n : ℕ, 0 ≤ (ssaState Q₀ ω t s n).1 ∧
      (ssaState Q₀ ω t s n).1 ≤ max t 0 - (∑ k ∈ Finset.range n, max (ω k).1 0) / qMax := by
    intro n; induction n with
    | zero => exact ⟨not_lt.mp fun h ↦ hno ⟨0, h⟩, by simp [ssaState]⟩
    | succ n ih =>
      have hsucc : ¬ (ssaState Q₀ ω t s (n + 1)).1 < 0 := fun h ↦ hno ⟨n + 1, h⟩
      refine ⟨not_lt.mp hsucc, ?_⟩; have hst_n := not_lt.mpr ih.1
      have hq_pos : 0 < Matrix.departureRate Q₀ (ssaState Q₀ ω t s n).2 := by
        by_contra! hq0; exact hsucc (by simp [ssaState, ssaStep_def, hst_n, hq0])
      have hlt_tau : ¬ (ssaState Q₀ ω t s n).1 <
          (ω n).1 / Matrix.departureRate Q₀ (ssaState Q₀ ω t s n).2 := fun hlt ↦
        hsucc (by simp [ssaState, ssaStep_def, hst_n, not_le.mpr hq_pos, hlt])
      rw [show (ssaState Q₀ ω t s (n + 1)).1 = (ssaState Q₀ ω t s n).1 -
          (ω n).1 / Matrix.departureRate Q₀ (ssaState Q₀ ω t s n).2 by
        simp [ssaState, ssaStep_def, hst_n, not_le.mpr hq_pos, hlt_tau],
        Finset.sum_range_succ, add_div, max_eq_left (hω_pos n).le]
      have hdiv := div_le_div_of_nonneg_left (hω_pos n).le hq_pos (hq_le (ssaState Q₀ ω t s n).2)
      linarith [ih.2]
  intro n
  have hdiv_le : (∑ k ∈ Finset.range n, max (ω k).1 0) / qMax ≤ max t 0 := by
    linarith [(hrem_le n).1, (hrem_le n).2]
  exact ((div_le_iff₀ hqMax_pos).mp hdiv_le).trans_eq (by simp [B, mul_comm])
/-- Gillespie / SSA switching transition kernel on `Fin m` over step `t`. -/
def sGillespieMatrixKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Kernel (Fin m) (Fin m) :=
  ⟨fun s ↦ P_ssa.map (fun ω ↦ ssaTerminal Q₀ ω t s), measurable_of_countable _⟩
/-- Pointwise evaluation of `sGillespieMatrixKernel`. -/
@[simp] theorem sGillespieMatrixKernel_apply (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (s : Fin m) :
    sGillespieMatrixKernel Q₀ t s = P_ssa.map (fun ω ↦ ssaTerminal Q₀ ω t s) := by
  rw [sGillespieMatrixKernel]; rfl
/-- Definitional unfolding of `sGillespieMatrixKernel`. -/
theorem sGillespieMatrixKernel_def (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    ⇑(sGillespieMatrixKernel Q₀ t) = fun s ↦ P_ssa.map (fun ω ↦ ssaTerminal Q₀ ω t s) := by
  ext s : 1; exact sGillespieMatrixKernel_apply Q₀ t s
/-- `sGillespieMatrixKernel Q₀ t` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSGillespieMatrixKernel (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    IsMarkovKernel (sGillespieMatrixKernel Q₀ t) :=
  ⟨fun s ↦ by rw [sGillespieMatrixKernel_apply]; infer_instance⟩
/-- At `t ≤ 0`, `sGillespieMatrixKernel Q₀ t` reduces to `Kernel.id`. -/
theorem sGillespieMatrixKernel_of_nonpos (Q₀ : Matrix (Fin m) (Fin m) ℝ) {t : ℝ} (ht : t ≤ 0) :
    sGillespieMatrixKernel Q₀ t = Kernel.id := by
  ext s : 1; rw [sGillespieMatrixKernel_apply, Kernel.id_apply]
  refine Measure.ext_of_singleton fun j ↦ ?_; by_cases hneg : t < 0
  · rw [show (fun ω : Ω_ssa ↦ ssaTerminal Q₀ ω t s) = fun _ ↦ s from funext fun ω ↦
      ssaTerminal_eq_of_neg Q₀ ω t s (n := 0) hneg, Measure.map_const, measure_univ, one_smul]
  · have ht0 : t = 0 := le_antisymm ht (not_lt.mp hneg); subst ht0
    have hae : (fun ω : Ω_ssa ↦ ssaTerminal Q₀ ω 0 s) =ᵐ[P_ssa] fun _ ↦ s := by
      filter_upwards [ae_pos_coord_P_ssa 0] with ω hω
      have h1 : ssaState Q₀ ω 0 s 1 = (-1, s) := by
        change ssaStep Q₀ (ω 0) (0, s) = (-1, s)
        rw [ssaStep_def]; simp only [lt_self_iff_false, ↓reduceIte]
        by_cases hq : Matrix.departureRate Q₀ s ≤ 0
        · simp [hq]
        · push Not at hq; simp [not_le.mpr hq, div_pos hω hq]
      exact (ssaTerminal_eq_of_neg Q₀ ω 0 s (n := 1) (by rw [h1]; norm_num)).trans (by rw [h1])
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
private def optNatEquiv : Option ℕ ≃ ℕ where
  toFun | none => 0 | some k => k + 1
  invFun | 0 => none | k + 1 => some k
  left_inv o := by cases o <;> rfl
  right_inv n := by cases n <;> rfl
private def splitSsaEquiv : Ω_ssa ≃ᵐ (ℝ × ℝ) × Ω_ssa where
  toFun ω := (ω 0, fun k ↦ ω (k + 1))
  invFun p n := match n with | 0 => p.1 | k + 1 => p.2 k
  left_inv ω := by funext n; cases n <;> rfl
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  measurable_toFun := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  measurable_invFun := measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
private lemma map_split_P_ssa : P_ssa.map splitSsaEquiv = ssaStepMeasure.prod P_ssa := by
  let X : Option ℕ → Type := fun _ ↦ ℝ × ℝ
  let μ : ∀ _ : Option ℕ, Measure (ℝ × ℝ) := fun _ ↦ ssaStepMeasure
  have h1 : P_ssa.map (MeasurableEquiv.piCongrLeft X optNatEquiv.symm) = Measure.infinitePi μ :=
    by simpa [P_ssa, μ] using Measure.infinitePi_map_piCongrLeft μ optNatEquiv.symm
  rw [show ⇑splitSsaEquiv = (fun x : ∀ _ : Option ℕ, ℝ × ℝ ↦ (x none, fun i ↦ x (some i))) ∘
        (MeasurableEquiv.piCongrLeft X optNatEquiv.symm) from funext fun _ ↦ rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), h1,
    TauCeti.MeasureTheory.Measure.infinitePi_map_none_some μ]; rfl
private lemma measurable_sGillespieMatrixKernel_singleton_family {α : Type*} [MeasurableSpace α]
    {Q : α → Matrix (Fin m) (Fin m) ℝ} (hQm : ∀ i j, Measurable (fun a ↦ Q a i j))
    (i j : Fin m) :
    Measurable (fun q : α × ℝ ↦ (sGillespieMatrixKernel (Q q.1) q.2 i {j}).toReal) := by
  let S : Set ((α × ℝ) × Ω_ssa) :=
    (fun r : (α × ℝ) × Ω_ssa ↦ ssaTerminal (Q r.1.1) r.2 r.1.2 i) ⁻¹' {j}
  have hm : Measurable (fun r : (α × ℝ) × Ω_ssa ↦ ssaTerminal (Q r.1.1) r.2 r.1.2 i) :=
    (measurable_ssaTerminal_family hQm i).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [show (fun q : α × ℝ ↦ (sGillespieMatrixKernel (Q q.1) q.2 i {j}).toReal) =
      fun q ↦ (P_ssa (Prod.mk q ⁻¹' S)).toReal from funext fun ⟨a, t⟩ ↦ by
    rw [sGillespieMatrixKernel_apply,
      Measure.map_apply (measurable_ssaTerminal (Q a) t i) (measurableSet_singleton j)]; rfl]
  exact (measurable_measure_prodMk_left ((measurableSet_singleton j).preimage hm)).ennreal_toReal
private lemma sGillespieMatrixKernel_singleton_measurable_t
    (Q₀ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    Measurable (fun t : ℝ ↦ (sGillespieMatrixKernel Q₀ t i {j}).toReal) :=
  (measurable_sGillespieMatrixKernel_singleton_family (α := Unit) (Q := fun _ ↦ Q₀)
    (fun _ _ ↦ measurable_const) i j).comp
      ((measurable_const (a := ())).prodMk (measurable_id (α := ℝ)))
private lemma sGillespieMatrixKernel_singleton_le_one
    (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i j : Fin m) :
    0 ≤ (sGillespieMatrixKernel Q₀ t i {j}).toReal ∧
      (sGillespieMatrixKernel Q₀ t i {j}).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
private lemma sGillespieMatrixKernel_toReal_eq_integral
    (Q₀ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i j : Fin m) :
    (sGillespieMatrixKernel Q₀ t i {j}).toReal =
      ∫ ω : Ω_ssa, (if ssaTerminal Q₀ ω t i = j then (1 : ℝ) else 0) ∂P_ssa := by
  rw [sGillespieMatrixKernel_apply,
    Measure.map_apply (measurable_ssaTerminal Q₀ t i) (measurableSet_singleton j),
    ← measureReal_def, ← integral_indicator_one
      ((measurableSet_singleton j).preimage (measurable_ssaTerminal Q₀ t i))]
  congr 1; funext ω; by_cases h : ssaTerminal Q₀ ω t i = j <;> simp [h]
/-- Backward Kolmogorov Volterra integral equation for `sGillespieMatrixKernel`. -/
theorem sGillespieMatrixKernel_volterra {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (i j : Fin m) :
    (sGillespieMatrixKernel Q₀ t i {j}).toReal =
      Real.exp (-Matrix.departureRate Q₀ i * t) * (if i = j then 1 else 0) +
        ∫ u in (0 : ℝ)..t, Real.exp (-Matrix.departureRate Q₀ i * (t - u)) *
          ∑ k ∈ Finset.univ.erase i, Q₀ i k * (sGillespieMatrixKernel Q₀ u k {j}).toReal := by
  let q := Matrix.departureRate Q₀ i
  let P (u : ℝ) (a b : Fin m) : ℝ := (sGillespieMatrixKernel Q₀ u a {b}).toReal
  rcases eq_or_lt_of_le (Matrix.departureRate_nonneg hQ.isMetzler i) with hq0 | hq_pos
  · have hoff0 : ∀ k ∈ Finset.univ.erase i, Q₀ i k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ hQ.offDiag (Finset.ne_of_mem_erase hk).symm).mp
        (by rw [← Matrix.departureRate_def, ← hq0])
    have hdirac : sGillespieMatrixKernel Q₀ t i = Measure.dirac i := by
      rw [sGillespieMatrixKernel_apply,
        show (fun ω : Ω_ssa ↦ ssaTerminal Q₀ ω t i) = fun _ ↦ i from funext fun ω ↦ by
          have h1 : ssaState Q₀ ω t i 1 = (-1, i) := by
            change ssaStep Q₀ (ω 0) (t, i) = (-1, i)
            rw [ssaStep_def]; simp [not_lt.mpr ht, hq0.symm]
          exact (ssaTerminal_eq_of_neg Q₀ ω t i (n := 1) (by rw [h1]; norm_num)).trans
            (by rw [h1]),
        Measure.map_const, measure_univ, one_smul]
    change P t i j = _; rw [intervalIntegral.integral_congr fun u _ ↦ by
      rw [Finset.sum_eq_zero fun k hk ↦ by rw [hoff0 k hk, zero_mul], mul_zero],
      intervalIntegral.integral_zero, show P t i j = if i = j then 1 else 0 by
        simp only [P, hdirac]; by_cases hij : i = j <;>
          simp [hij, Measure.dirac_apply' _ (measurableSet_singleton j)], ← hq0]; simp
  · have := isProbabilityMeasure_expMeasure zero_lt_one
    let ind : (ℝ × ℝ) × Ω_ssa → ℝ :=
      fun p ↦ if ssaTerminal Q₀ (splitSsaEquiv.symm p) t i = j then (1 : ℝ) else 0
    have hind_int : Integrable ind (ssaStepMeasure.prod P_ssa) :=
      Integrable.of_bound (Measurable.ite
        (p := fun p ↦ ssaTerminal Q₀ (splitSsaEquiv.symm p) t i = j)
        ((measurableSet_singleton j).preimage
          ((measurable_ssaTerminal Q₀ t i).comp splitSsaEquiv.symm.measurable))
        measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by dsimp only [ind]; split_ifs <;> norm_num)
    have hP_eq : P t i j = ∫ p : (ℝ × ℝ) × Ω_ssa, ind p ∂(ssaStepMeasure.prod P_ssa) := by
      dsimp only [P]; rw [sGillespieMatrixKernel_toReal_eq_integral, ← map_split_P_ssa,
        splitSsaEquiv.measurableEmbedding.integral_map]
      congr 1; funext ω; dsimp only [ind]; rw [splitSsaEquiv.symm_apply_apply ω]
    let stepFn : ℝ × ℝ → ℝ := fun eu ↦ if t < eu.1 / q then (if i = j then 1 else 0)
      else P (t - eu.1 / q) (offDiagInverseCdf Q₀ i eu.2) j
    have hstepFn_m : Measurable stepFn := Measurable.ite
      (measurableSet_lt measurable_const (measurable_fst.div_const q)) measurable_const
      ((measurable_uncurry_fin fun k ↦
        sGillespieMatrixKernel_singleton_measurable_t Q₀ k j).comp
          ((measurable_const.sub (measurable_fst.div_const q)).prodMk
            ((measurable_offDiagInverseCdf Q₀ i).comp measurable_snd)))
    have hinner : ∀ eu : ℝ × ℝ, (∫ ω' : Ω_ssa, ind (eu, ω') ∂P_ssa) = stepFn eu := fun ⟨e, u⟩ ↦ by
      dsimp only [ind, stepFn]; by_cases hlt : t < e / q
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        have hterm : ∀ ω' : Ω_ssa, ssaTerminal Q₀ (splitSsaEquiv.symm ((e, u), ω')) t i = i :=
          fun ω' ↦ by
            have h1 : ssaState Q₀ (splitSsaEquiv.symm ((e, u), ω')) t i 1 = (-1, i) := by
              change ssaStep Q₀ (e, u) (t, i) = (-1, i)
              rw [ssaStep_def]; simp [not_lt.mpr ht, not_le.mpr hq_pos, q, hlt]
            exact (ssaTerminal_eq_of_neg Q₀ _ t i (n := 1) (by rw [h1]; norm_num)).trans
              (by rw [h1])
        simp_rw [hterm]; simp [measureReal_def]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        have hae_term : ∀ᵐ ω' ∂P_ssa, ssaTerminal Q₀ (splitSsaEquiv.symm ((e, u), ω')) t i =
            ssaTerminal Q₀ ω' (t - e / q) (offDiagInverseCdf Q₀ i u) := by
          filter_upwards [ae_termination_ssa Q₀ (t - e / q) (offDiagInverseCdf Q₀ i u)]
            with ω' ⟨n, hn⟩
          have h1 : ssaStep Q₀ ((splitSsaEquiv.symm ((e, u), ω')) 0) (t, i) =
              (t - e / q, offDiagInverseCdf Q₀ i u) := by
            change ssaStep Q₀ (e, u) (t, i) = _
            rw [ssaStep_def]; simp [not_lt.mpr ht, not_le.mpr hq_pos, q, hlt]
          have hshift : ∀ k, ssaState Q₀ (splitSsaEquiv.symm ((e, u), ω')) t i (k + 1) =
              ssaState Q₀ ω' (t - e / q) (offDiagInverseCdf Q₀ i u) k := fun k ↦ by
            rw [ssaState_succ_eq_shift, h1]; rfl
          rw [ssaTerminal_eq_of_neg Q₀ _ t i (n := n + 1) (by rw [hshift]; exact hn),
            ssaTerminal_eq_of_neg Q₀ ω' (t - e / q) (offDiagInverseCdf Q₀ i u) hn, hshift]
        rw [integral_congr_ae (hae_term.mono fun ω' hω' ↦ by rw [hω']),
          ← sGillespieMatrixKernel_toReal_eq_integral]
    change P t i j = _; rw [hP_eq, integral_prod ind hind_int]
    simp_rw [hinner]
    rw [ssaStepMeasure, integral_prod _ (Integrable.of_bound hstepFn_m.aestronglyMeasurable 1
      (ae_of_all _ fun eu ↦ by
        dsimp only [stepFn]; split_ifs
        · norm_num
        · norm_num
        · exact (Real.norm_of_nonneg
            (sGillespieMatrixKernel_singleton_le_one Q₀ _ _ _).1).trans_le
            (sGillespieMatrixKernel_singleton_le_one Q₀ _ _ _).2))]
    let h (τ : ℝ) : ℝ := ∑ k ∈ Finset.univ.erase i, (Q₀ i k / q) * P (t - τ) k j
    simp_rw [show ∀ e : ℝ, (∫ u : ℝ, stepFn (e, u) ∂TauCeti.Probability.uniformMeasure 0 1) =
        if t < e / q then (if i = j then 1 else 0) else h (e / q) from fun e ↦ by
      dsimp only [stepFn]; by_cases hlt : t < e / q
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        rw [(integral_map (measurable_offDiagInverseCdf Q₀ i).aemeasurable
          (Measurable.of_discrete
            (f := fun k : Fin m ↦ P (t - e / q) k j)).aestronglyMeasurable).symm,
          map_uniformMeasure_offDiagInverseCdf hQ hq_pos,
          integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
        simp_rw [smul_eq_mul, ENNReal.toReal_ofReal
          ((offDiagRow_nonneg_and_sum_eq_one hQ hq_pos).1 _), offDiagRow_def]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), zero_mul, zero_add]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.ne_of_mem_erase hk)]]
    let g₁ : ℝ → ℝ := fun e ↦ if t < e / q then (if i = j then 1 else 0) else 0
    let g₂ : ℝ → ℝ := fun e ↦ if e / q ≤ t then h (e / q) else 0
    have hg₁_int : Integrable g₁ (ProbabilityTheory.expMeasure 1) :=
      Integrable.of_bound (Measurable.ite
        (measurableSet_lt measurable_const (measurable_id.div_const q))
        measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by dsimp only [g₁]; split_ifs <;> norm_num)
    have hg₂_int : Integrable g₂ (ProbabilityTheory.expMeasure 1) :=
      Integrable.of_bound (Measurable.ite
        (measurableSet_le (measurable_id.div_const q) measurable_const)
        (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
          ((sGillespieMatrixKernel_singleton_measurable_t Q₀ k j).comp
            (measurable_const.sub (measurable_id.div_const q))))
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        dsimp only [g₂]; split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
            (div_nonneg (hQ.offDiag (Finset.ne_of_mem_erase hk).symm) hq_pos.le)
            (sGillespieMatrixKernel_singleton_le_one Q₀ _ k j).1)]
          exact ((Finset.sum_le_sum fun k hk ↦ mul_le_of_le_one_right
            (div_nonneg (hQ.offDiag (Finset.ne_of_mem_erase hk).symm) hq_pos.le)
            (sGillespieMatrixKernel_singleton_le_one Q₀ _ k j).2).trans_eq
            (by rw [← Finset.sum_div, ← Matrix.departureRate_def, div_self hq_pos.ne']))
        · norm_num)
    rw [show (fun e ↦ if t < e / q then (if i = j then 1 else 0) else h (e / q)) =
        fun e ↦ g₁ e + g₂ e from funext fun e ↦ by
      dsimp only [g₁, g₂]; by_cases hlt : t < e / q <;> simp [hlt], integral_add hg₁_int hg₂_int]
    have hg₁_val : ∫ e, g₁ e ∂ProbabilityTheory.expMeasure 1 =
        Real.exp (-q * t) * (if i = j then 1 else 0) := by
      rw [show g₁ = (Set.Ioi (q * t)).indicator (fun _ ↦ if i = j then 1 else 0) from
          funext fun e ↦ by
            have hiff : t < e / q ↔ q * t < e := by rw [lt_div_iff₀ hq_pos, mul_comm t q]
            dsimp only [g₁]; simp only [Set.indicator_apply, Set.mem_Ioi, hiff],
        integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (q * t),
        ite_eq_left_iff.mpr fun h ↦ absurd (mul_nonneg hq_pos.le ht) h, one_mul]; ring_nf
    have hg₂_val : ∫ e, g₂ e ∂ProbabilityTheory.expMeasure 1 =
        ∫ u in (0 : ℝ)..t, Real.exp (-q * (t - u)) *
          ∑ k ∈ Finset.univ.erase i, Q₀ i k * P u k j := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) • g₂ x)
          ((Set.Ioc 0 (q * t)).indicator fun e ↦ Real.exp (-e) * h (e / q)) (Set.Ioi 0) := by
        intro e he0
        have hiff : e / q ≤ t ↔ e ≤ q * t := by rw [div_le_iff₀ hq_pos, mul_comm t q]
        dsimp only [g₂]
        simp only [one_mul, smul_eq_mul, Set.indicator_apply, Set.mem_Ioc, hiff,
          show (0 : ℝ) < e from he0, true_and]
        split_ifs <;> ring
      rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one,
        setIntegral_congr_fun measurableSet_Ioi hcongr,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
        ← intervalIntegral.integral_of_le (mul_nonneg hq_pos.le ht)]
      have hscale : ∫ e in (0 : ℝ)..(q * t), Real.exp (-e) * h (e / q) =
          q * ∫ τ in (0 : ℝ)..t, Real.exp (-q * τ) * h τ := by
        have hs := intervalIntegral.integral_comp_mul_left
          (fun e ↦ Real.exp (-e) * h (e / q)) (a := 0) (b := t) hq_pos.ne'
        simp only [mul_zero, smul_eq_mul] at hs
        have hcong : ∫ τ in (0 : ℝ)..t, Real.exp (-(q * τ)) * h (q * τ / q) =
            ∫ τ in (0 : ℝ)..t, Real.exp (-q * τ) * h τ :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [mul_div_cancel_left₀ _ hq_pos.ne', neg_mul]
        rw [hcong] at hs
        calc ∫ e in (0 : ℝ)..(q * t), Real.exp (-e) * h (e / q)
            = q * (q⁻¹ * ∫ e in (0 : ℝ)..(q * t), Real.exp (-e) * h (e / q)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
          _ = q * ∫ τ in (0 : ℝ)..t, Real.exp (-q * τ) * h τ := by rw [hs]
      let G : ℝ → ℝ := fun u ↦
        Real.exp (-q * (t - u)) * ∑ k ∈ Finset.univ.erase i, Q₀ i k * P u k j
      have hsub := intervalIntegral.integral_comp_sub_left G t (a := 0) (b := t)
      rw [sub_self, sub_zero] at hsub
      rw [hscale, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans hsub
      have hqh : q * h τ = ∑ k ∈ Finset.univ.erase i, Q₀ i k * P (t - τ) k j := by
        dsimp only [h]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
      dsimp only [G]; rw [sub_sub_cancel, ← hqh]; ring
    rw [hg₁_val, hg₂_val]
/-- Backward Kolmogorov Volterra integral equation for `NormedSpace.exp (t • Q₀)`. -/
theorem exp_smul_volterra {Q₀ : Matrix (Fin m) (Fin m) ℝ} (hQ : Q₀.IsMarkovGenerator)
    (t : ℝ) (i j : Fin m) :
    NormedSpace.exp (t • Q₀) i j =
      Real.exp (-Matrix.departureRate Q₀ i * t) * (if i = j then 1 else 0) +
        ∫ u in (0 : ℝ)..t, Real.exp (-Matrix.departureRate Q₀ i * (t - u)) *
          ∑ k ∈ Finset.univ.erase i, Q₀ i k * NormedSpace.exp (u • Q₀) k j := by
  let q := Matrix.departureRate Q₀ i
  let F : ℝ → ℝ := fun u ↦ Real.exp (q * u) * NormedSpace.exp (u • Q₀) i j
  let F' : ℝ → ℝ := fun u ↦
    Real.exp (q * u) * ∑ k ∈ Finset.univ.erase i, Q₀ i k * NormedSpace.exp (u • Q₀) k j
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    refine (((by simpa [mul_comm] using ((hasDerivAt_id u).const_mul q).exp :
        HasDerivAt (fun s ↦ Real.exp (q * s)) (q * Real.exp (q * u)) u)).mul
      (HasFDerivAtFilter.of_isLittleOTVS
        ((((Matrix.hasDerivAt_exp_smul_left Q₀ u).isLittleOTVS).proj i).proj j))).congr_deriv ?_
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      hQ.diag_eq_neg_departureRate i]; dsimp only [F']; ring
  have hcont : Continuous F' :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        ((continuous_apply_apply k j).comp (Matrix.continuous_exp_smul Q₀)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont.intervalIntegrable 0 t)
  rw [show F 0 = if i = j then 1 else 0 by simp [F, Matrix.one_apply]] at hftc
  have hmul : Real.exp (-q * t) * F t = Real.exp (-q * t) * (if i = j then 1 else 0) +
      Real.exp (-q * t) * ∫ u in (0 : ℝ)..t, F' u := by
    rw [show F t = (if i = j then 1 else 0) + ∫ u in (0 : ℝ)..t, F' u by linarith [hftc], mul_add]
  rw [show Real.exp (-q * t) * F t = NormedSpace.exp (t • Q₀) i j by
    dsimp only [F]; rw [← mul_assoc, ← Real.exp_add]; simp,
    ← intervalIntegral.integral_const_mul] at hmul; rw [hmul]; congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by
    dsimp only [F']; rw [← mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring
/-- **Exact equivalence of Gillespie / SSA and matrix-exponential switching** on `Fin m`. -/
theorem sGillespieMatrixKernel_eq_sStepMatrixKernel {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    sGillespieMatrixKernel Q₀ t = sStepMatrixKernel Q₀ t := by
  let qMax : ℝ := ∑ i : Fin m, Matrix.departureRate Q₀ i
  have hqMax_nn : 0 ≤ qMax :=
    Finset.sum_nonneg fun i _ ↦ Matrix.departureRate_nonneg hQ.isMetzler i
  have hq_le_qMax : ∀ i : Fin m, Matrix.departureRate Q₀ i ≤ qMax := fun i ↦
    Finset.single_le_sum (f := fun l : Fin m ↦ Matrix.departureRate Q₀ l)
      (fun l _ ↦ Matrix.departureRate_nonneg hQ.isMetzler l) (Finset.mem_univ i)
  let Δ (u : ℝ) (i j : Fin m) : ℝ :=
    |(sGillespieMatrixKernel Q₀ u i {j}).toReal - NormedSpace.exp (u • Q₀) i j|
  have hbound : ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → ∀ i j : Fin m,
      Δ u i j ≤ 2 * (qMax * u) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro u hu i j; have h1 := sGillespieMatrixKernel_singleton_le_one Q₀ u i j
      have hst := Matrix.isStochasticMatrix_exp_smul hQ hu
      have h2_le : NormedSpace.exp (u • Q₀) i j ≤ 1 := hst.row_sum i ▸
        Finset.single_le_sum (f := fun l : Fin m ↦ NormedSpace.exp (u • Q₀) i l)
          (fun l _ ↦ hst.nonneg i l) (Finset.mem_univ j)
      dsimp only [Δ]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h1.1, abs_of_nonneg (hst.nonneg i j)]; linarith
    | succ n ih =>
      intro u hu i j; let q := Matrix.departureRate Q₀ i
      have hq_nn : 0 ≤ q := Matrix.departureRate_nonneg hQ.isMetzler i
      have hexp : ∀ s ≤ u, Real.exp (-q * (u - s)) ≤ 1 := fun s hs ↦ Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq_nn) (sub_nonneg.mpr hs))
      let f₁ : ℝ → ℝ := fun s ↦ Real.exp (-q * (u - s)) *
        ∑ k ∈ Finset.univ.erase i, Q₀ i k * (sGillespieMatrixKernel Q₀ s k {j}).toReal
      let f₂ : ℝ → ℝ := fun s ↦ Real.exp (-q * (u - s)) *
        ∑ k ∈ Finset.univ.erase i, Q₀ i k * NormedSpace.exp (s • Q₀) k j
      have hint1 : IntervalIntegrable f₁ volume 0 u := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
        refine (integrableOn_const (C := q) (hs := measure_Ioc_lt_top.ne)).mono'
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).measurable.mul
            (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
              (sGillespieMatrixKernel_singleton_measurable_t Q₀ k j))).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
        have hsum_abs : |∑ k ∈ Finset.univ.erase i,
            Q₀ i k * (sGillespieMatrixKernel Q₀ s k {j}).toReal| ≤ q := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
            (hQ.offDiag (Finset.ne_of_mem_erase hk).symm)
            (sGillespieMatrixKernel_singleton_le_one Q₀ s k j).1)]
          exact (Finset.sum_le_sum fun k hk ↦ mul_le_of_le_one_right
            (hQ.offDiag (Finset.ne_of_mem_erase hk).symm)
            (sGillespieMatrixKernel_singleton_le_one Q₀ s k j).2).trans_eq
            (Matrix.departureRate_def Q₀ i).symm
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul (hexp s hs.2) hsum_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul q)
      have hint2 : IntervalIntegrable f₂ volume 0 u :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).mul (continuous_finsetSum _ fun k _ ↦
            continuous_const.mul ((continuous_apply_apply k j).comp
              (Matrix.continuous_exp_smul Q₀)))).intervalIntegrable 0 u
      have hdiff : (sGillespieMatrixKernel Q₀ u i {j}).toReal - NormedSpace.exp (u • Q₀) i j =
          ∫ s in (0 : ℝ)..u, (f₁ s - f₂ s) := by
        rw [sGillespieMatrixKernel_volterra hQ hu i j, exp_smul_volterra hQ u i j]
        have heq_int := (intervalIntegral.integral_sub hint1 hint2).symm
        change (_ + ∫ s in (0 : ℝ)..u, f₁ s) - (_ + ∫ s in (0 : ℝ)..u, f₂ s) = _; linarith
      let B (s : ℝ) : ℝ := (2 * qMax ^ (n + 1) / (n.factorial : ℝ)) * s ^ n
      have hB_le : ∀ s ∈ Set.Icc 0 u, |f₁ s - f₂ s| ≤ B s := fun s hs ↦ by
        rw [show f₁ s - f₂ s = Real.exp (-q * (u - s)) *
            ∑ k ∈ Finset.univ.erase i, Q₀ i k *
              ((sGillespieMatrixKernel Q₀ s k {j}).toReal - NormedSpace.exp (s • Q₀) k j) by
          dsimp only [f₁, f₂]; simp_rw [← mul_sub, ← Finset.sum_sub_distrib, mul_sub],
          abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        have hsum_le : |∑ k ∈ Finset.univ.erase i, Q₀ i k *
            ((sGillespieMatrixKernel Q₀ s k {j}).toReal - NormedSpace.exp (s • Q₀) k j)| ≤
            q * (2 * (qMax * s) ^ n / (n.factorial : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∑ k ∈ Finset.univ.erase i, |Q₀ i k *
              ((sGillespieMatrixKernel Q₀ s k {j}).toReal - NormedSpace.exp (s • Q₀) k j)| ≤
              ∑ k ∈ Finset.univ.erase i, Q₀ i k * (2 * (qMax * s) ^ n / (n.factorial : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hqk := hQ.offDiag (Finset.ne_of_mem_erase hk).symm
              rw [abs_mul, abs_of_nonneg hqk]
              exact mul_le_mul_of_nonneg_left (ih s hs.1 k j) hqk
          exact hterm.trans_eq (by rw [← Finset.sum_mul, ← Matrix.departureRate_def])
        exact ((mul_le_mul (hexp s hs.2) hsum_le (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)).trans ((mul_le_mul_of_nonneg_right (hq_le_qMax i)
            (div_nonneg (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg hqMax_nn hs.1) n))
              (Nat.cast_nonneg n.factorial))).trans_eq
            (by dsimp only [B]; rw [mul_pow, pow_succ']; ring))
      have hnorm : Δ u i j ≤ ∫ s in (0 : ℝ)..u, |f₁ s - f₂ s| := by
        dsimp only [Δ]; rw [hdiff]
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ f₁ s - f₂ s) hu
      have hB_int :
          ∫ s in (0 : ℝ)..u, B s = 2 * (qMax * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        dsimp only [B]; rw [intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
      exact hnorm.trans ((intervalIntegral.integral_mono_on hu (hint1.sub hint2).abs
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 u) hB_le).trans_eq hB_int)
  have htend : Tendsto (fun n : ℕ ↦ 2 * ((n.factorial : ℝ)⁻¹ * (qMax * t) ^ n))
      atTop (nhds 0) := by
    simpa [smul_eq_mul] using
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (qMax * t)).summable.tendsto_atTop_zero
        ).const_mul 2
  have hΔ0 : ∀ i j, Δ t i j = 0 := fun i j ↦ le_antisymm
    (ge_of_tendsto htend (Eventually.of_forall fun n ↦ by
      simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hbound n t ht i j))
    (abs_nonneg _)
  ext i : 1; refine Measure.ext_of_singleton fun j ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (sGillespieMatrixKernel Q₀ t i) {j}),
    sub_eq_zero.mp (abs_eq_zero.mp (hΔ0 i j)), sStepMatrixKernel_apply_singleton hQ ht]
/-- Gillespie / SSA `S`-step switching kernel on `RegimeState d m`. -/
def sGillespieKernel (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) :
    Kernel (RegimeState d m) (RegimeState d m) where
  toFun z := (Measure.dirac z.1).prod (sGillespieMatrixKernel (Q z.1.1) t z.2)
  measurable' := measurable_prod_dirac_matrixKernel
    (fun x ↦ sGillespieMatrixKernel (Q x) t) fun i j ↦ by
      rw [show (fun x ↦ sGillespieMatrixKernel (Q x) t i {j}) =
          fun x ↦ ENNReal.ofReal (sGillespieMatrixKernel (Q x) t i {j}).toReal from funext fun x ↦
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
      exact ENNReal.continuous_ofReal.measurable.comp
        ((measurable_sGillespieMatrixKernel_singleton_family hQm i j).comp
          (measurable_id.prodMk (measurable_const (a := t))))
/-- Pointwise evaluation of `sGillespieKernel`. -/
@[simp] theorem sGillespieKernel_apply (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) (p : PhaseSpace d) (i : Fin m) :
    sGillespieKernel Q hQm t (p, i) =
      (Measure.dirac p).prod (sGillespieMatrixKernel (Q p.1) t i) := by
  rw [sGillespieKernel]; rfl
/-- Definitional unfolding of `sGillespieKernel`. -/
theorem sGillespieKernel_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) :
    ⇑(sGillespieKernel Q hQm t) =
      fun z ↦ (Measure.dirac z.1).prod (sGillespieMatrixKernel (Q z.1.1) t z.2) := by
  ext ⟨p, i⟩ : 1; exact sGillespieKernel_apply Q hQm t p i
/-- `sGillespieKernel Q hQm t` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSGillespieKernel
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) :
    IsMarkovKernel (sGillespieKernel Q hQm t) :=
  ⟨fun ⟨p, i⟩ ↦ by rw [sGillespieKernel_apply]; infer_instance⟩
/-- Exact distributional equivalence of `sGillespieKernel` and `sKernel` on `RegimeState d m`. -/
theorem sGillespieKernel_eq_sKernel {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {t : ℝ} (ht : 0 ≤ t) :
    sGillespieKernel Q hQm t = sKernel Q hQm t := by
  ext ⟨p, i⟩ : 1; rw [sGillespieKernel_apply, sKernel_apply,
    sGillespieMatrixKernel_eq_sStepMatrixKernel (hQ p.1) ht]

/-! ### 4. Rank-One Exact Switching Generator -/

/-- Rank-one switching generator `c • (1_m pᵀ - I)` of rate `c` and target distribution `p`. -/
def rankOneGenerator (c : ℝ) (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  c • (Matrix.of (fun _ j ↦ p j) - 1)
/-- Definitional unfolding of `rankOneGenerator`. -/
theorem rankOneGenerator_def (c : ℝ) (p : Fin m → ℝ) :
    rankOneGenerator c p = c • (Matrix.of (fun _ j ↦ p j) - 1) := by rw [rankOneGenerator]
/-- Entrywise evaluation of `rankOneGenerator`. -/
@[simp] theorem rankOneGenerator_apply (c : ℝ) (p : Fin m → ℝ) (i j : Fin m) :
    rankOneGenerator c p i j = c * (p j - if i = j then 1 else 0) := by
  rw [rankOneGenerator_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
/-- `rankOneGenerator c p` is a Markov generator when `0 ≤ c`, `0 ≤ p j`, and `∑ j, p j = 1`. -/
theorem isMarkovGenerator_rankOneGenerator {c : ℝ} {p : Fin m → ℝ} (hc : 0 ≤ c)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin m, p j = 1) :
    (rankOneGenerator c p).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [rankOneGenerator_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero]
    exact mul_nonneg hc (hp_nn j)
  · simp_rw [rankOneGenerator_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum,
      Finset.sum_ite_eq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, sub_self, mul_zero]
/-- Idempotency of the rank-one projection matrix `1_m pᵀ` when `∑ j, p j = 1`. -/
theorem rankOneMatrix_mul_self {p : Fin m → ℝ} (hp_sum : ∑ j : Fin m, p j = 1) :
    (Matrix.of fun _ j : Fin m ↦ p j) * (Matrix.of fun _ j : Fin m ↦ p j) =
      Matrix.of fun _ j : Fin m ↦ p j := by
  ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, hp_sum, one_mul]
/-- Closed-form matrix exponential `exp (t • rankOneGenerator c p)` for rank-one switching. -/
theorem exp_smul_rankOneGenerator_eq (c : ℝ) {p : Fin m → ℝ} (hp_sum : ∑ j : Fin m, p j = 1)
    (t : ℝ) :
    NormedSpace.exp (t • rankOneGenerator c p) =
      Real.exp (-c * t) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (1 - Real.exp (-c * t)) • Matrix.of (fun _ j ↦ p j) := by
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ j ↦ p j
  have hJ : J * J = J := rankOneMatrix_mul_self hp_sum
  have hpow : ∀ n : ℕ, J ^ (n + 1) = J := Nat.rec (by simp) fun n ih ↦ by rw [pow_succ, ih, hJ]
  have hexp_J (a : ℝ) : NormedSpace.exp (a • J) = 1 + (Real.exp a - 1) • J := by
    have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * a ^ n) (Real.exp a) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
    have hs_sub := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      mul_one] at hs_sub
    have hser : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((a • J) ^ n))
        ((1 : Matrix (Fin m) (Fin m) ℝ) + (Real.exp a - 1) • J) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_smul, add_sub_cancel_left]
      exact (hs_sub.smul_const J).congr_fun fun n ↦ by rw [smul_pow, hpow n, smul_smul]
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (a • J)).unique hser
  rw [show t • rankOneGenerator c p =
      (-(c * t)) • (1 : Matrix (Fin m) (Fin m) ℝ) + (c * t) • J by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        rankOneGenerator_apply, smul_eq_mul, J, Matrix.of_apply]; ring,
    Matrix.exp_add_of_commute _ _ (((Commute.one_left J).smul_left _).smul_right _),
    Matrix.exp_smul_one, hexp_J (c * t), Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul,
    mul_sub, mul_one, show Real.exp (-(c * t)) * Real.exp (c * t) = 1 by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]; simp only [neg_mul, J]
/-- Entrywise closed-form formula for `NormedSpace.exp (t • rankOneGenerator c p) i j`. -/
theorem exp_smul_rankOneGenerator_apply (c : ℝ) {p : Fin m → ℝ} (hp_sum : ∑ j : Fin m, p j = 1)
    (t : ℝ) (i j : Fin m) :
    NormedSpace.exp (t • rankOneGenerator c p) i j =
      (if i = j then Real.exp (-c * t) else 0) + (1 - Real.exp (-c * t)) * p j := by
  rw [exp_smul_rankOneGenerator_eq c hp_sum t]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

end Papers.arxiv_2606_13234
