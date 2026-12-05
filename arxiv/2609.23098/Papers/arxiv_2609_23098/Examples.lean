module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.MatrixHoeffding
public import Papers.arxiv_2609_23098.ScalarHoeffding
public import Papers.arxiv_2609_23098.ScalarSecular

import Mathlib.Probability.Kernel.Basic

/-!
# Non-Vacuous Instantiations on a Two-State Reversible Markov Chain

Concrete intended-domain instantiations verifying that all standing hypotheses of the scalar and
matrix Markov-chain Hoeffding theorems in Oleksii Kachaiev, *"A short operator proof of Hoeffding
inequalities for Markov chains"* (`arXiv:2609.23098v1`) hold jointly on a non-trivial reversible
Markov chain with non-constant scalar and non-commuting Hermitian matrix observables.

## Main declarations

* `twoStateUniform`, `twoStateKernel`, `twoStateKernel_invariant`, and
  `norm_twoStateMarkovOp_sub_constProj_eq`: two-state reversible Markov chain on `Bool` with
  holding probability `(1 + λ)/2`, flip probability `(1 - λ)/2`, uniform stationary measure `π`,
  and exact spectral radius `‖P - Π‖ = λ` for `0 ≤ λ < 1`.
* `twoState_scalar_hoeffding_example` and `twoState_scalar_secular_example`: joint instantiation
  of `scalar_markov_hoeffding_upper` and `one_step_norm_eq_sInf_secular` at `λ = 1/2` with
  `f_t(x) = ±1`, `n = 2`, and `ε = 1`.
* `pauliX`, `pauliZ`, `pauliObservables`, `pauliObservables_noncomm`,
  `twoState_matrix_op_product_example`, and `twoState_matrix_hoeffding_example`: non-commuting
  Hermitian Pauli observables in `[-I_2, I_2]` with zero `π`-mean jointly instantiating
  `matrix_operator_product_bound` and `matrix_markov_hoeffding`.

## Source correspondence

* Intended-domain consistency verification for Section 2 (`\label{thm:scalar-hoeffding}`,
  `\label{prop:secular}`) and Section 3 (`\label{lem:matrix-op-bound}`,
  `\label{thm:matrix-hoeffding}`) of `main.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct Matrix MatrixOrder ComplexOrder Matrix.Norms.Elementwise

section TwoStateChain

private lemma measurable_bool {α : Type*} [MeasurableSpace α] (g : Bool → α) : Measurable g := by
  have heq : g = Set.piecewise {true} (fun _ ↦ g true) (fun _ ↦ g false) := by
    ext x
    cases x <;> simp
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton true) measurable_const

/-- The uniform probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
def twoStateUniform : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.count

/-- Definition lemma for `twoStateUniform`. -/
theorem twoStateUniform_def :
    twoStateUniform = (1 / 2 : ℝ≥0∞) • Measure.count :=
  (rfl)

instance instIsProbabilityMeasureTwoStateUniform : IsProbabilityMeasure twoStateUniform where
  measure_univ := by
    rw [twoStateUniform_def, smul_apply, smul_eq_mul, Measure.count_univ]
    simp only [one_div, ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

private lemma twoStateUniform_singleton (x : Bool) : twoStateUniform {x} = 1 / 2 := by
  rw [twoStateUniform_def, smul_apply, smul_eq_mul, Measure.count_singleton]
  simp

private lemma integral_twoStateUniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ x, g x ∂twoStateUniform = (1 / 2 : ℝ) • (g true + g false) := by
  rw [twoStateUniform_def, integral_smul_measure, integral_count, Fintype.sum_bool]
  norm_num

/-- One-step transition law on `Bool` staying at `x` with probability `(1 + lam)/2` and
flipping to `!x` with probability `(1 - lam)/2`. -/
def twoStateMeasure (lam : ℝ) (x : Bool) : Measure Bool :=
  ENNReal.ofReal ((1 + lam) / 2) • Measure.dirac x +
    ENNReal.ofReal ((1 - lam) / 2) • Measure.dirac (!x)

/-- Definition lemma for `twoStateMeasure`. -/
theorem twoStateMeasure_def (lam : ℝ) (x : Bool) :
    twoStateMeasure lam x =
      ENNReal.ofReal ((1 + lam) / 2) • Measure.dirac x +
        ENNReal.ofReal ((1 - lam) / 2) • Measure.dirac (!x) :=
  (rfl)

private lemma twoStateMeasure_univ {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (x : Bool) :
    twoStateMeasure lam x Set.univ = 1 := by
  rw [twoStateMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have hsum : (1 + lam) / 2 + (1 - lam) / 2 = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Reversible two-state Markov kernel on `Bool` with second eigenvalue `lam ∈ [0, 1)`. -/
def twoStateKernel (lam : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam < 1) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable (twoStateMeasure lam)

/-- Definition lemma for `twoStateKernel`. -/
theorem twoStateKernel_def (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    twoStateKernel lam hlam0 hlam1 = Kernel.ofFunOfCountable (twoStateMeasure lam) :=
  (rfl)

/-- Application lemma for `twoStateKernel`. -/
@[simp]
theorem twoStateKernel_apply (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (x : Bool) :
    twoStateKernel lam hlam0 hlam1 x = twoStateMeasure lam x :=
  (rfl)

instance instIsMarkovKernelTwoStateKernel {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    IsMarkovKernel (twoStateKernel lam hlam0 hlam1) where
  isProbabilityMeasure x := ⟨twoStateMeasure_univ hlam0 hlam1 x⟩

private lemma integral_twoStateKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (x : Bool) (g : Bool → E) :
    ∫ y, g y ∂(twoStateKernel lam hlam0 hlam1 x) =
      ((1 + lam) / 2) • g x + ((1 - lam) / 2) • g (!x) := by
  rw [twoStateKernel_apply, twoStateMeasure_def]
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal ((1 + lam) / 2) • Measure.dirac x) := by
    refine ⟨?_⟩
    simp
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal ((1 - lam) / 2) • Measure.dirac (!x)) := by
    refine ⟨?_⟩
    simp
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- The uniform measure `twoStateUniform` is stationary for `twoStateKernel lam hlam0 hlam1`. -/
theorem twoStateKernel_invariant {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (twoStateKernel lam hlam0 hlam1).Invariant twoStateUniform := by
  rw [Kernel.Invariant]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y)
    (twoStateKernel lam hlam0 hlam1).aemeasurable, twoStateUniform_def,
    lintegral_smul_measure, lintegral_count, tsum_bool]
  cases y
  · simp only [twoStateKernel_apply, twoStateMeasure_def, add_apply, smul_apply,
      Bool.not_true, Bool.not_false, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_singleton_iff, reduceCtorEq, ↓reduceIte, Pi.one_apply,
      Measure.count_singleton, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    have h : (1 + lam) / 2 + (1 - lam) / 2 = 1 := by ring
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), h, ENNReal.ofReal_one, mul_one]
  · simp only [twoStateKernel_apply, twoStateMeasure_def, add_apply, smul_apply,
      Bool.not_true, Bool.not_false, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_singleton_iff, reduceCtorEq, ↓reduceIte, Pi.one_apply,
      Measure.count_singleton, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    have h : (1 - lam) / 2 + (1 + lam) / 2 = 1 := by ring
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), h, ENNReal.ofReal_one, mul_one]

private lemma norm_sq_Lp_twoStateUniform (h : Lp ℂ 2 twoStateUniform) :
    ‖h‖ ^ 2 = (1 / 2 : ℝ) * (‖h true‖ ^ 2 + ‖h false‖ ^ 2) := by
  rw [← RCLike.ofReal_inj (K := ℂ)]
  push_cast
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  norm_cast
  rw [integral_twoStateUniform (fun x ↦ ‖h x‖ ^ 2), smul_eq_mul]
  push_cast
  rfl

/-- Exact `L^2(π)` spectral radius of `twoStateKernel lam hlam0 hlam1`:
`‖markovOp P π hπ - constProj π‖ = lam`. -/
theorem norm_twoStateMarkovOp_sub_constProj_eq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ‖markovOp (twoStateKernel lam hlam0 hlam1) twoStateUniform
        (twoStateKernel_invariant hlam0 hlam1) - constProj twoStateUniform‖ = lam := by
  set P := twoStateKernel lam hlam0 hlam1
  set hπ := twoStateKernel_invariant hlam0 hlam1
  set D := markovOp P twoStateUniform hπ - constProj twoStateUniform
  have hD_ae (h : Lp ℂ 2 twoStateUniform) :
      (D h : Bool → ℂ) =ᵐ[twoStateUniform]
        fun x ↦ if x then ((lam / 2 : ℝ) : ℂ) * (h true - h false)
          else -(((lam / 2 : ℝ) : ℂ) * (h true - h false)) := by
    have hPi_ae : (constProj twoStateUniform h : Bool → ℂ) =ᵐ[twoStateUniform]
        fun _ ↦ ∫ y, h y ∂twoStateUniform := by
      rw [constProj_apply_eq_integral]
      filter_upwards [Lp.coeFn_smul (∫ y, h y ∂twoStateUniform) (constOne twoStateUniform),
        constOne_ae_eq twoStateUniform] with x hsm h1
      rw [hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    have hsub_ae : (D h : Bool → ℂ) =ᵐ[twoStateUniform]
        fun x ↦ (markovOp P twoStateUniform hπ h) x - (constProj twoStateUniform h) x :=
      Lp.coeFn_sub (markovOp P twoStateUniform hπ h) (constProj twoStateUniform h)
    filter_upwards [hsub_ae, markovOp_ae_eq P twoStateUniform hπ h, hPi_ae] with x hsub hP hPi
    rw [hsub, hP, hPi, integral_twoStateKernel hlam0 hlam1, integral_twoStateUniform]
    simp only [Complex.real_smul]
    cases x <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte] <;> push_cast <;> ring
  have hle : ‖D‖ ≤ lam := by
    refine ContinuousLinearMap.opNorm_le_bound _ hlam0 fun h ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam0 (norm_nonneg _))).mp ?_
    rw [norm_sq_Lp_twoStateUniform (D h), mul_pow, norm_sq_Lp_twoStateUniform h]
    have h0_t : twoStateUniform {true} ≠ 0 := by
      rw [twoStateUniform_singleton]; norm_num
    have h0_f : twoStateUniform {false} ≠ 0 := by
      rw [twoStateUniform_singleton]; norm_num
    have hae_true : (D h : Bool → ℂ) true = ((lam / 2 : ℝ) : ℂ) * (h true - h false) :=
      ae_iff_of_countable.mp (hD_ae h) true h0_t
    have hae_false : (D h : Bool → ℂ) false = -(((lam / 2 : ℝ) : ℂ) * (h true - h false)) :=
      ae_iff_of_countable.mp (hD_ae h) false h0_f
    rw [hae_true, hae_false, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    have hpar : ‖h true - h false‖ ^ 2 ≤ 2 * (‖h true‖ ^ 2 + ‖h false‖ ^ 2) := by
      have h1 := norm_add_sq_real (h true) (h false)
      have h2 := norm_sub_sq_real (h true) (h false)
      nlinarith [sq_nonneg ‖h true + h false‖]
    calc
      (1 / 2 : ℝ) * (((lam / 2) * ‖h true - h false‖) ^ 2 +
          ((lam / 2) * ‖h true - h false‖) ^ 2) =
        lam ^ 2 * ((1 / 4 : ℝ) * ‖h true - h false‖ ^ 2) := by ring
      _ ≤ lam ^ 2 * ((1 / 2 : ℝ) * (‖h true‖ ^ 2 + ‖h false‖ ^ 2)) := by nlinarith [sq_nonneg lam]
  have hge : lam ≤ ‖D‖ := by
    let f₀ : Bool → ℂ := fun x ↦ if x then 1 else -1
    have hf₀_mem : MemLp f₀ 2 twoStateUniform :=
      MemLp.of_bound (measurable_bool f₀).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by cases x <;> simp [f₀])
    let h₀ : Lp ℂ 2 twoStateUniform := hf₀_mem.toLp f₀
    have hh₀_ae : (h₀ : Bool → ℂ) =ᵐ[twoStateUniform] f₀ := hf₀_mem.coeFn_toLp
    have h0_t : twoStateUniform {true} ≠ 0 := by rw [twoStateUniform_singleton]; norm_num
    have h0_f : twoStateUniform {false} ≠ 0 := by rw [twoStateUniform_singleton]; norm_num
    have hh₀_t : (h₀ : Bool → ℂ) true = 1 := ae_iff_of_countable.mp hh₀_ae true h0_t
    have hh₀_f : (h₀ : Bool → ℂ) false = -1 := ae_iff_of_countable.mp hh₀_ae false h0_f
    have hnorm_h₀ : ‖h₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_Lp_twoStateUniform h₀, hh₀_t, hh₀_f]
      norm_num
    have hDh₀_t : (D h₀ : Bool → ℂ) true = (lam : ℂ) := by
      rw [ae_iff_of_countable.mp (hD_ae h₀) true h0_t, hh₀_t, hh₀_f]
      simp only [↓reduceIte]
      push_cast
      ring
    have hDh₀_f : (D h₀ : Bool → ℂ) false = -(lam : ℂ) := by
      rw [ae_iff_of_countable.mp (hD_ae h₀) false h0_f, hh₀_t, hh₀_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    have hnorm_Dh₀ : ‖D h₀‖ = lam := by
      refine (sq_eq_sq₀ (norm_nonneg _) hlam0).mp ?_
      rw [norm_sq_Lp_twoStateUniform (D h₀), hDh₀_t, hDh₀_f, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hlam0]
      ring
    calc
      lam = ‖D h₀‖ := hnorm_Dh₀.symm
      _ ≤ ‖D‖ * ‖h₀‖ := D.le_opNorm h₀
      _ = ‖D‖ := by rw [hnorm_h₀, mul_one]
  exact le_antisymm hle hge

end TwoStateChain

section JointInstantiations

/-- Joint instantiation of `scalar_markov_hoeffding_upper` on the canonical stationary Markov
chain `markovChainLaw twoStateUniform (twoStateKernel (1/2))` with `f_t(x) = ±1`, `n = 2`,
and `ε = 1`, proving that all hypotheses hold simultaneously and yielding the explicit tail
bound `exp(-(1/3) * (1/4))`. -/
theorem twoState_scalar_hoeffding_example :
    let P := twoStateKernel (1 / 2) (by norm_num) (by norm_num)
    let μ := TauCeti.Probability.markovChainLaw twoStateUniform P
    let f : ℕ → Bool → ℝ := fun _ x ↦ if x then 1 else -1
    (∀ t, ∫ x, f (t + 1) x ∂twoStateUniform = 0) ∧
      μ.real {ω | (1 : ℝ) ≤ ∑ t ∈ Finset.range 2, f (t + 1) (ω (t + 1)) -
        ∑ t ∈ Finset.range 2, ∫ x, f (t + 1) x ∂twoStateUniform} ≤
          Real.exp (-(1 / 3 : ℝ) * (1 / 4 : ℝ)) := by
  intro P μ f
  have hπ : P.Invariant twoStateUniform :=
    twoStateKernel_invariant (lam := 1 / 2) (by norm_num) (by norm_num)
  have hmean : ∀ t, ∫ x, f (t + 1) x ∂twoStateUniform = 0 := fun _ ↦ by
    rw [integral_twoStateUniform]
    simp [f]
  refine ⟨hmean, ?_⟩
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw twoStateUniform P
  have hp0 : μ.map (fun ω : ℕ → Bool ↦ ω 0) = twoStateUniform :=
    TauCeti.Probability.markovChainLaw_map_eval_zero twoStateUniform P
  have hlam : ‖markovOp P twoStateUniform hπ - constProj twoStateUniform‖ ≤ 1 / 2 :=
    (norm_twoStateMarkovOp_sub_constProj_eq (lam := 1 / 2) (by norm_num) (by norm_num)).le
  have hbound := scalar_markov_hoeffding_upper hMC hπ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hlam hp0 (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ by norm_num)
    f (fun t ↦ measurable_bool (f t))
    (fun _ x ↦ by cases x <;> simp [f]) (n := 2) (by norm_num) (ε := 1) (by norm_num)
  refine hbound.trans_eq ?_
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Joint instantiation of `one_step_norm_eq_sInf_secular` on `twoStateUniform` at `lam = 1/2`
for the exponential weight `m(x) = exp(if x then 1 else -1)`, together with the explicit
two-point formula for `secularFunc`. -/
theorem twoState_scalar_secular_example :
    let m : Bool → ℝ := fun x ↦ Real.exp (if x then 1 else -1)
    let u : Bool → ℝ := fun x ↦ Real.sqrt (m x)
    have hm : Measurable m := measurable_from_top
    have hmb : ∃ C : ℝ, ∀ x, m x ≤ C :=
      ⟨Real.exp 1, fun x ↦ by cases x <;> simp [m]⟩
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    (∀ R : ℝ, secularFunc twoStateUniform (1 / 2) m R =
      (1 / 4 : ℝ) * (Real.exp 1 / (R - (1 / 2) * Real.exp 1) +
        Real.exp (-1) / (R - (1 / 2) * Real.exp (-1)))) ∧
    ‖realMulOp twoStateUniform u (hf := hu_meas) (hb := hu_bdd) *
        leonPerronOp twoStateUniform (1 / 2) *
        realMulOp twoStateUniform u (hf := hu_meas) (hb := hu_bdd)‖ =
      sInf {R : ℝ | (1 / 2 : ℝ) * essSup m twoStateUniform < R ∧
        secularFunc twoStateUniform (1 / 2) m R ≤ 1} := by
  intro m u hm hmb hu_meas hu_bdd
  have hm0 : ∀ x, 0 ≤ m x := fun _ ↦ Real.exp_nonneg _
  refine ⟨fun R ↦ ?_, one_step_norm_eq_sInf_secular twoStateUniform m hm hm0 hmb
    (by norm_num) (by norm_num)⟩
  rw [secularFunc_def, integral_twoStateUniform]
  simp only [m, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

/-- The Pauli-X Hermitian matrix `σ_x = !![0, 1; 1, 0]` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Definition lemma for `pauliX`. -/
theorem pauliX_def : pauliX = !![(0 : ℂ), 1; 1, 0] :=
  (rfl)

/-- The Pauli-Z Hermitian matrix `σ_z = !![1, 0; 0, -1]` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Definition lemma for `pauliZ`. -/
theorem pauliZ_def : pauliZ = !![(1 : ℂ), 0; 0, -1] :=
  (rfl)

/-- Alternating non-commuting Pauli observables `F_t(x) = (±1) • σ_x` (for odd `t`) and
`F_t(x) = (±1) • σ_z` (for even `t`) on `Bool`. -/
def pauliObservables (t : ℕ) (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if x then (1 : ℂ) else -1) • (if Odd t then pauliX else pauliZ)

/-- Definition lemma for `pauliObservables`. -/
theorem pauliObservables_def (t : ℕ) (x : Bool) :
    pauliObservables t x = (if x then (1 : ℂ) else -1) • (if Odd t then pauliX else pauliZ) :=
  (rfl)

/-- `pauliX` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- `pauliZ` is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- The Pauli observables at steps `t = 1` and `t = 2` do not commute. -/
theorem pauliObservables_noncomm :
    pauliObservables 1 true * pauliObservables 2 true ≠
      pauliObservables 2 true * pauliObservables 1 true := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  have hodd1 : Odd 1 := by decide
  have hodd2 : ¬ Odd 2 := by decide
  simp only [pauliObservables_def, ↓reduceIte, one_smul, hodd1, hodd2,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  simp only [pauliX, pauliZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one] at h01
  norm_num at h01

private lemma pauliX_loewner :
    -(1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ pauliX ∧ pauliX ≤ 1 := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have h1 : pauliX - -1 = (!![(1 : ℂ), 1; 0, 0])ᴴ * !![(1 : ℂ), 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : 1 - pauliX = (!![(1 : ℂ), -1; 0, 0])ᴴ * !![(1 : ℂ), -1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h1 ▸ Matrix.posSemidef_conjTranspose_mul_self _,
    h2 ▸ Matrix.posSemidef_conjTranspose_mul_self _⟩

private lemma pauliZ_loewner :
    -(1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ pauliZ ∧ pauliZ ≤ 1 := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have h1 : pauliZ - -1 =
      (!![(1 : ℂ), 0; 0, 0])ᴴ * !![(1 : ℂ), 0; 0, 0] +
        (!![(1 : ℂ), 0; 0, 0])ᴴ * !![(1 : ℂ), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : 1 - pauliZ =
      (!![(0 : ℂ), 0; 0, 1])ᴴ * !![(0 : ℂ), 0; 0, 1] +
        (!![(0 : ℂ), 0; 0, 1])ᴴ * !![(0 : ℂ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h1 ▸ (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _),
    h2 ▸ (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _)⟩

/-- Every `pauliObservables t x` is Hermitian, satisfies `-I_2 ≤ F_t(x) ≤ I_2`, and has
entrywise `twoStateUniform`-mean zero. -/
theorem pauliObservables_properties (t : ℕ) :
    (∀ x, (pauliObservables t x).IsHermitian) ∧
    (∀ x, -(1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ pauliObservables t x ∧ pauliObservables t x ≤ 1) ∧
    (∀ i j, ∫ x, pauliObservables t x i j ∂twoStateUniform = 0) := by
  have hM_herm : (if Odd t then pauliX else pauliZ).IsHermitian := by
    split_ifs
    · exact isHermitian_pauliX
    · exact isHermitian_pauliZ
  have hM_loew : -(1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ (if Odd t then pauliX else pauliZ) ∧
      (if Odd t then pauliX else pauliZ) ≤ 1 := by
    split_ifs
    · exact pauliX_loewner
    · exact pauliZ_loewner
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun i j ↦ ?_⟩
  · cases x
    · simp only [pauliObservables_def, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
      exact hM_herm.neg
    · simp only [pauliObservables_def, ↓reduceIte, one_smul]
      exact hM_herm
  · cases x
    · simp only [pauliObservables_def, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
      rw [Matrix.le_iff, Matrix.le_iff] at hM_loew ⊢
      have heq1 : -(if Odd t then pauliX else pauliZ) - -1 =
          1 - (if Odd t then pauliX else pauliZ) := by abel
      have heq2 : 1 - -(if Odd t then pauliX else pauliZ) =
          (if Odd t then pauliX else pauliZ) - -1 := by abel
      rw [heq1, heq2]
      exact ⟨hM_loew.2, hM_loew.1⟩
    · simp only [pauliObservables_def, ↓reduceIte, one_smul]
      exact hM_loew
  · rw [integral_twoStateUniform]
    simp [pauliObservables_def]

/-- Joint instantiation of `matrix_operator_product_bound` (`\label{lem:matrix-op-bound}`) on
`markovChainLaw twoStateUniform (twoStateKernel (1/2))` with `d = Fin 2` and the non-commuting
Hermitian Pauli observables `pauliObservables`. -/
theorem twoState_matrix_op_product_example :
    let P := twoStateKernel (1 / 2) (by norm_num) (by norm_num)
    let μ := TauCeti.Probability.markovChainLaw twoStateUniform P
    have hF_meas : ∀ t i j, Measurable (fun x ↦ pauliObservables t x i j) :=
      fun _ _ _ ↦ measurable_from_top
    have hF_bound : ∀ t, ∃ C : ℝ, ∀ x, ‖pauliObservables t x‖ ≤ C :=
      fun t ↦ ⟨max ‖pauliObservables t true‖ ‖pauliObservables t false‖,
        fun x ↦ by cases x <;> simp⟩
    noncommMGF μ (Fin 2) (fun n ω ↦ ω n) pauliObservables 0 1 2 ≤
      (2 : ℝ) * ∏ t ∈ Finset.range 2,
        ‖stepExpMulOp (Fin 2) twoStateUniform pauliObservables (t + 1) 0 (1 / 2)
            (hF_meas := hF_meas) (hF_bound := hF_bound) *
          liftedLeonPerronOp (Fin 2) twoStateUniform (1 / 2) *
          stepExpMulOp (Fin 2) twoStateUniform pauliObservables (t + 1) 0 (1 / 2)
            (hF_meas := hF_meas) (hF_bound := hF_bound)‖ := by
  intro P μ hF_meas hF_bound
  have hπ : P.Invariant twoStateUniform :=
    twoStateKernel_invariant (lam := 1 / 2) (by norm_num) (by norm_num)
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw twoStateUniform P
  have hp0 : μ.map (fun ω : ℕ → Bool ↦ ω 0) = twoStateUniform :=
    TauCeti.Probability.markovChainLaw_map_eval_zero twoStateUniform P
  have hlam :
      ‖liftedMarkovOp (Fin 2) P twoStateUniform hπ - liftedConstProj (Fin 2) twoStateUniform‖ ≤
        1 / 2 := by
    rw [norm_liftedMarkovOp_sub_liftedConstProj_eq]
    exact (norm_twoStateMarkovOp_sub_constProj_eq (lam := 1 / 2) (by norm_num) (by norm_num)).le
  have hres := matrix_operator_product_bound hMC (Fin 2) hπ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hlam hp0 pauliObservables hF_meas (fun t ↦ (pauliObservables_properties t).1) hF_bound 0 1 2
  simpa using hres

/-- Joint instantiation of `matrix_markov_hoeffding` (`\label{thm:matrix-hoeffding}`) on
`markovChainLaw twoStateUniform (twoStateKernel (1/2))` with `d = Fin 2`, non-commuting Hermitian
Pauli observables `pauliObservables`, `n = 2`, and `ε = 1`. -/
theorem twoState_matrix_hoeffding_example :
    let P := twoStateKernel (1 / 2) (by norm_num) (by norm_num)
    let μ := TauCeti.Probability.markovChainLaw twoStateUniform P
    let hsum_herm : ∀ ω : ℕ → Bool,
        (∑ t ∈ Finset.range 2, pauliObservables (t + 1) (ω (t + 1))).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ (pauliObservables_properties (t + 1)).1 (ω (t + 1))
    μ.real {ω | (1 : ℝ) ≤ (hsum_herm ω).maxEigenvalue} ≤
      (2 : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-Real.pi ^ 2 / 192) := by
  intro P μ hsum_herm
  have hπ : P.Invariant twoStateUniform :=
    twoStateKernel_invariant (lam := 1 / 2) (by norm_num) (by norm_num)
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw twoStateUniform P
  have hp0 : μ.map (fun ω : ℕ → Bool ↦ ω 0) = twoStateUniform :=
    TauCeti.Probability.markovChainLaw_map_eval_zero twoStateUniform P
  have hlam : ‖markovOp P twoStateUniform hπ - constProj twoStateUniform‖ ≤ 1 / 2 :=
    (norm_twoStateMarkovOp_sub_constProj_eq (lam := 1 / 2) (by norm_num) (by norm_num)).le
  have hres := matrix_markov_hoeffding hMC (Fin 2) hπ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hlam hp0 (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ by norm_num) pauliObservables (fun _ _ _ ↦ measurable_from_top)
    (fun t ↦ (pauliObservables_properties (t + 1)).1)
    (fun t ↦ (pauliObservables_properties (t + 1)).2.2)
    (fun t x ↦ by simpa using (pauliObservables_properties (t + 1)).2.1 x |>.1)
    (fun t x ↦ by simpa using (pauliObservables_properties (t + 1)).2.1 x |>.2)
    (n := 2) (by norm_num) (ε := 1) (by norm_num)
  refine hres.trans_eq ?_
  simp only [Fintype.card_fin, Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero]
  congr 2
  field_simp
  ring

end JointInstantiations

end

end Papers.arxiv_2609_23098
