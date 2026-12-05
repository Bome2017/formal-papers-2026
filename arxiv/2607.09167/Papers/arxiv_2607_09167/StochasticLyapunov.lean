module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2607_09167.Defs
public import Papers.arxiv_2607_09167.ScheduleAndLyapunov

import PaperLib.Probability.StochasticApproximation.RandomizedStopping
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp

/-!
# Harmonic Bounds, Stochastic Filtration, and Expected Lyapunov Descent for `SF-SGD`

Formalization of the harmonic sum bound and stochastic noise second-moment bound
(`lemmata_bag.tex`, Appendix A.1), noise filtration measurability and conditional-expectation
bounds, and expected discrete Lyapunov descent lemmas (`prop:appx-lyapunov-descent` in Appendix E
and `prop:lyapunov-descent` in Section 4) from Chae and Kim (`arXiv:2607.09167v1`), proved in Lean
under standard Lean axioms.

## Main declarations

* Harmonic sum bounds: `harmonic_sum_Icc_le_log`, `harmonic_sum_range_le_one_add_log`.
* Stochastic noise bound, noise filtration, square-integrability, and conditional expectations:
  `expected_norm_sq_oracle_le`, `sfNoiseFiltration`, `sfNoiseFiltration_apply`,
  `sfNoiseFiltration_mono`, `sfNoiseFiltration_le`, `indep_rv_sfNoiseFiltration`,
  `indep_sup_right_of_indep_of_indep_sup`, `memLp_grad_of_hasLipschitzGrad`,
  `integrable_lyapPotential`, `stronglyMeasurable_and_memLp_of_step`, `stronglyMeasurable_sfsgdX`,
  `stronglyMeasurable_sfsgdZ`, `stronglyMeasurable_sfsgdY`, `memLp_sfsgdX`, `memLp_sfsgdZ`,
  `memLp_sfsgdY`, `memLp_sfsgd_oracle`, `condExp_sfsgd_oracle_ae_eq`,
  `condExp_sfsgd_oracle_norm_sq_ae_le`, `condExp_sfsgd_oracle_sub_grad_norm_sq_ae_le`,
  `integral_inner_eq_zero_of_condExp_zero`.
* Expected discrete Lyapunov descent: `sfsgdLyapPotential`, `sfsgdLyapPotential_def`,
  `sfsgdLyapPotential_apply`, `sfStep_expected_lyap_descent_of_ge`,
  `sfsgd_lyapunov_descent_general_of_ge`, `sfsgd_lyapunov_descent_general_of_lt`,
  `sfsgd_lyapunov_descent_general`, `sfsgd_lyapunov_descent_of_ge`,
  `sfsgd_lyapunov_descent_of_lt`, `sfsgd_lyapunov_descent`.

## Source correspondence

From `lemmata_bag.tex`, `main.tex`, and `appx.tex`:
* `\Cref{lem:harmonic-bound}` (`lemmata_bag.tex`, Appendix A.1): `harmonic_sum_Icc_le_log`,
  `harmonic_sum_range_le_one_add_log`.
* `\Cref{lem:noise-bound}` (`lemmata_bag.tex`, Appendix A.1): `expected_norm_sq_oracle_le`,
  `condExp_sfsgd_oracle_norm_sq_ae_le`.
* `\Cref{prop:appx-lyapunov-descent}` (`\eqref{eqn:lyapunov-descent}`, `\eqref{eqn:simple-descent}`,
  `appx.tex`, Appendix E): `sfsgd_lyapunov_descent_general_of_ge`,
  `sfsgd_lyapunov_descent_general_of_lt`, `sfsgd_lyapunov_descent_general`.
* `\Cref{prop:lyapunov-descent}` (`main.tex`, Section 4): `sfsgd_lyapunov_descent_of_ge`,
  `sfsgd_lyapunov_descent_of_lt`, `sfsgd_lyapunov_descent`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_09167

open Filter Finset MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Harmonic Sum Bounds -/

section HarmonicBounds

/-- Logarithmic upper bound on the shifted harmonic sum from `1` to `K` for `K ≥ 1`:
`∑ k ∈ Finset.Icc 1 K, 1 / (k + 1) ≤ Real.log (K + 1)`. -/
theorem harmonic_sum_Icc_le_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, 1 / ((k : ℝ) + 1) ≤ Real.log ((K : ℝ) + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2_pos hk1_pos)
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne', inv_div] at hlog
    have hdiff :
        1 - ((k : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1) = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      field_simp [hk2_pos.ne']
      ring
    linarith

/-- Logarithmic upper bound on the harmonic partial sum over `Finset.range T` for `T ≥ 1`:
`∑ k ∈ Finset.range T, 1 / (k + 1) ≤ 1 + Real.log T`. -/
theorem harmonic_sum_range_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 1) ≤ 1 + Real.log (T : ℝ) := by
  have h := ProbabilityTheory.sum_inv_succ_le_one_add_log hT
  simpa only [one_div] using h

end HarmonicBounds

/-! ### 2. Noise Second-Moment Bound, Filtration, and Conditional Expectations -/

section FiltrationAndOracleBound

/-- Pointwise second-moment bound for an unbiased stochastic gradient oracle with variance bound
`σ ^ 2`: `∫ ω, ‖gradOracle x (Z ω)‖ ^ 2 ∂ℙ ≤ ‖gradient f x‖ ^ 2 + σ ^ 2`. -/
theorem expected_norm_sq_oracle_le {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {f : E → ℝ} {gradOracle : E → Ξ → E} {σ : ℝ} {Z : Ω → Ξ}
    (hZ : IsUnbiasedBoundedVarOracle ℙ f gradOracle σ Z) (x : E) :
    ∫ ω, ‖gradOracle x (Z ω)‖ ^ 2 ∂ℙ ≤ ‖gradient f x‖ ^ 2 + σ ^ 2 := by
  set g : Ω → E := fun ω ↦ gradOracle x (Z ω)
  set v : E := gradient f x
  set e : Ω → E := fun ω ↦ g ω - v
  have hg_L2 : MemLp g 2 ℙ := hZ.memLp x
  have hv_L2 : MemLp (fun _ : Ω ↦ v) 2 ℙ := memLp_const v
  have he_L2 : MemLp e 2 ℙ := hg_L2.sub hv_L2
  have hg_int : Integrable g ℙ := hg_L2.integrable one_le_two
  have hv_int : Integrable (fun _ : Ω ↦ v) ℙ := integrable_const v
  have he_int : Integrable e ℙ := he_L2.integrable one_le_two
  have he_mean : ∫ ω, e ω ∂ℙ = 0 := by
    have hsub : ∫ ω, (g ω - v) ∂ℙ = (∫ ω, g ω ∂ℙ) - (∫ _ : Ω, v ∂ℙ) :=
      integral_sub hg_int hv_int
    rw [hZ.unbiased x, integral_const, probReal_univ, one_smul, sub_self] at hsub
    exact hsub
  have hinner_int : Integrable (fun ω ↦ ⟪v, e ω⟫) ℙ :=
    (innerSL ℝ v).integrable_comp he_int
  have hinner_zero : ∫ ω, ⟪v, e ω⟫ ∂ℙ = 0 := by
    have hcomm := (innerSL ℝ v).integral_comp_comm he_int
    simp only [innerSL_apply_apply, he_mean, inner_zero_right] at hcomm
    exact hcomm
  have hsq_eq : (fun ω ↦ ‖g ω‖ ^ 2) =
      fun ω ↦ ‖v‖ ^ 2 + 2 * ⟪v, e ω⟫ + ‖e ω‖ ^ 2 := by
    ext ω
    have hdecomp : g ω = v + e ω := by dsimp only [e]; abel
    rw [hdecomp, norm_add_sq_real]
  have hv2_int : Integrable (fun _ : Ω ↦ ‖v‖ ^ 2) ℙ := integrable_const _
  have h2in_int : Integrable (fun ω ↦ 2 * ⟪v, e ω⟫) ℙ := hinner_int.const_mul 2
  have he2_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) ℙ := he_L2.integrable_norm_pow (by norm_num)
  have hint_eq : ∫ ω, ‖g ω‖ ^ 2 ∂ℙ =
      (∫ _ : Ω, ‖v‖ ^ 2 ∂ℙ) + (∫ ω, 2 * ⟪v, e ω⟫ ∂ℙ) + (∫ ω, ‖e ω‖ ^ 2 ∂ℙ) := by
    rw [hsq_eq,
      integral_add (μ := ℙ) (f := fun ω ↦ ‖v‖ ^ 2 + 2 * ⟪v, e ω⟫) (g := fun ω ↦ ‖e ω‖ ^ 2)
        (hv2_int.add h2in_int) he2_int,
      integral_add (μ := ℙ) (f := fun _ ↦ ‖v‖ ^ 2) (g := fun ω ↦ 2 * ⟪v, e ω⟫)
        hv2_int h2in_int]
  rw [hint_eq, integral_const, probReal_univ, one_smul, integral_const_mul, hinner_zero,
    mul_zero, add_zero]
  linarith [hZ.variance_le x]

/-- Natural filtration `ℱ_k = σ(ζ_0, …, ζ_{k-1})` generated by the stochastic oracle seeds prior
to step `k`. -/
def sfNoiseFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ζ : ℕ → Ω → Ξ) (hζ : ∀ k : ℕ, Measurable (ζ k)) : Filtration ℕ mΩ where
  seq k := ⨆ i ∈ Finset.range k, mΞ.comap (ζ i)
  mono' k₁ k₂ hk := by
    refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
    have hi' : i ∈ Finset.range k₂ :=
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)
    exact le_iSup_of_le i (le_iSup (fun _ ↦ mΞ.comap (ζ i)) hi')
  le' k := iSup₂_le fun i _ ↦ (hζ i).comap_le

/-- Defining formula for `sfNoiseFiltration` at step `k`. -/
theorem sfNoiseFiltration_apply {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ζ : ℕ → Ω → Ξ) (hζ : ∀ k : ℕ, Measurable (ζ k)) (k : ℕ) :
    sfNoiseFiltration ζ hζ k = ⨆ i ∈ Finset.range k, mΞ.comap (ζ i) := rfl

/-- Monotonicity of `sfNoiseFiltration`. -/
theorem sfNoiseFiltration_mono {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ζ : ℕ → Ω → Ξ) (hζ : ∀ k : ℕ, Measurable (ζ k)) :
    Monotone (sfNoiseFiltration ζ hζ) :=
  (sfNoiseFiltration ζ hζ).mono'

/-- Every σ-algebra in `sfNoiseFiltration` is contained in the ambient σ-algebra on `Ω`. -/
theorem sfNoiseFiltration_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ζ : ℕ → Ω → Ξ) (hζ : ∀ k : ℕ, Measurable (ζ k)) (k : ℕ) :
    sfNoiseFiltration ζ hζ k ≤ mΩ :=
  (sfNoiseFiltration ζ hζ).le k

/-- Independence of the `k`-th random seed `ζ k` from the past filtration
`sfNoiseFiltration ζ hζ_meas k`. -/
theorem indep_rv_sfNoiseFiltration {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {ℙ : Measure Ω} {ζ : ℕ → Ω → Ξ} (hζ_indep : ProbabilityTheory.iIndepFun ζ ℙ)
    (hζ_meas : ∀ k : ℕ, Measurable (ζ k)) (k : ℕ) :
    ProbabilityTheory.Indep (mΞ.comap (ζ k)) (sfNoiseFiltration ζ hζ_meas k) ℙ := by
  have hdisj : Disjoint ({k} : Set ℕ) {i : ℕ | i ∈ Finset.range k} := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    rw [Set.mem_singleton_iff] at hi1
    rw [Set.mem_ofPred_eq, Finset.mem_range] at hi2
    omega
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun i ↦ (hζ_meas i).comap_le) hζ_indep.iIndep hdisj
  simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, Set.mem_ofPred_eq,
    sfNoiseFiltration_apply] using hind

end FiltrationAndOracleBound

section IndepSup

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Independence transfer from `(m₂, m₁)` and `(m₃, m₁ ⊔ m₂)` to `(m₂, m₁ ⊔ m₃)`. -/
theorem indep_sup_right_of_indep_of_indep_sup {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : ProbabilityTheory.Indep m₂ m₁ ℙ)
    (h₃ : ProbabilityTheory.Indep m₃ (m₁ ⊔ m₂) ℙ) :
    ProbabilityTheory.Indep m₂ (m₁ ⊔ m₃) ℙ := by
  let p : Set (Set Ω) :=
    {s : Set Ω | ∃ A B : Set Ω, MeasurableSet[m₁] A ∧ MeasurableSet[m₃] B ∧ s = A ∩ B}
  let q : Set (Set Ω) := {s : Set Ω | MeasurableSet[m₂] s}
  have hp_pi : IsPiSystem p := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    ext ω; simp [and_left_comm, and_assoc]
  have hq_pi : IsPiSystem q := fun _ hA _ hB _ ↦ hA.inter hB
  have hq_le : m₂ ≤ MeasurableSpace.generateFrom q :=
    fun _ hs ↦ MeasurableSpace.measurableSet_generateFrom hs
  have hq_gen : m₂ = MeasurableSpace.generateFrom q :=
    le_antisymm hq_le (MeasurableSpace.generateFrom_le fun _ hs ↦ hs)
  have hp_gen : m₁ ⊔ m₃ = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (le_sup_left (a := m₁) (b := m₃) A hA).inter (le_sup_right (a := m₁) (b := m₃) B hB)
  have h₁₃ : ProbabilityTheory.Indep m₁ m₃ ℙ :=
    (ProbabilityTheory.indep_of_indep_of_le_right h₃ (le_sup_left (a := m₁) (b := m₂))).symm
  have hsets : ProbabilityTheory.IndepSets q p ℙ := by
    rw [ProbabilityTheory.IndepSets_iff]
    rintro C _ hC ⟨A, B, hA, hB, rfl⟩
    have hCA_meas : MeasurableSet[m₁ ⊔ m₂] (C ∩ A) :=
      (le_sup_right (a := m₁) (b := m₂) C hC).inter (le_sup_left (a := m₁) (b := m₂) A hA)
    have h1 : ℙ ((C ∩ A) ∩ B) = ℙ (C ∩ A) * ℙ B :=
      (h₃.symm.indepSet_of_measurableSet hCA_meas hB).measure_inter_eq_mul
    have h2 : ℙ (C ∩ A) = ℙ C * ℙ A :=
      (h₁₂.indepSet_of_measurableSet hC hA).measure_inter_eq_mul
    have h3 : ℙ (A ∩ B) = ℙ A * ℙ B :=
      (h₁₃.indepSet_of_measurableSet hA hB).measure_inter_eq_mul
    have hset : C ∩ (A ∩ B) = (C ∩ A) ∩ B := (Set.inter_assoc C A B).symm
    rw [hset, h1, h2, mul_assoc, ← h3]
  exact ProbabilityTheory.IndepSets.indep hm₂ (sup_le hm₁ hm₃) hq_pi hp_pi hq_gen hp_gen hsets

end IndepSup

section LipschitzIntegrability

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Square-integrability of `∇f(Y)` when `f` has `L`-Lipschitz gradient and `Y ∈ L²`. -/
theorem memLp_grad_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {Y : Ω → E} (hY : MemLp Y 2 ℙ) :
    MemLp (fun ω ↦ gradf (Y ω)) 2 ℙ := by
  have hbd : MemLp (fun ω ↦ ‖gradf 0‖ + L * ‖Y ω‖) 2 ℙ :=
    (memLp_const ‖gradf 0‖).add (hY.norm.const_mul L)
  refine hbd.mono' (hf.continuous_grad.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hf.lipschitz (Y ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradf (Y ω)) (gradf 0)]

private lemma integrable_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {Y : Ω → E} (hY : MemLp Y 2 ℙ) :
    Integrable (fun ω ↦ f (Y ω)) ℙ := by
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradf 0‖ * ‖Y ω‖ + (L / 2) * ‖Y ω‖ ^ 2) ℙ :=
    ((integrable_const |f 0|).add ((hY.integrable one_le_two).norm.const_mul ‖gradf 0‖)).add
      ((hY.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le 0 (Y ω)
  rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradf 0) (Y ω)
  have h1 : |f (Y ω)| ≤ |f (Y ω) - f 0 - ⟪gradf 0, Y ω⟫| + |f 0 + ⟪gradf 0, Y ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (f (Y ω) - f 0 - ⟪gradf 0, Y ω⟫) (f 0 + ⟪gradf 0, Y ω⟫)
  linarith [abs_add_le (f 0) ⟪gradf 0, Y ω⟫]

/-- Bochner integrability of the discrete Lyapunov potential `lyapPotential` for `L`-smooth `f`
and `L²` iterates `(X, Y, Z)`. -/
theorem integrable_lyapPotential {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (f_star α : ℝ) {X Y Z : Ω → E}
    (hX : MemLp X 2 ℙ) (hY : MemLp Y 2 ℙ) (hZ : MemLp Z 2 ℙ) :
    Integrable (fun ω ↦ lyapPotential f f_star α (X ω) (Y ω) (Z ω)) ℙ := by
  have heq : (fun ω ↦ lyapPotential f f_star α (X ω) (Y ω) (Z ω)) =
      fun ω ↦ (f (Y ω) - f_star) + α * ‖Z ω - X ω‖ ^ 2 := by
    ext ω; rw [lyapPotential_apply]
  rw [heq]
  exact ((integrable_of_hasLipschitzGrad hf hY).sub (integrable_const f_star)).add
    (((hZ.sub hX).integrable_norm_pow (by norm_num)).const_mul α)

end LipschitzIntegrability

section StochasticIterates

variable {Ω Ξ E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [mE : MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

private lemma memLp_oracle_comp_of_indep (hm : m ≤ mΩ)
    {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {Z : Ω → Ξ} {Y : Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    (hZ_meas : Measurable[mΩ] Z) (hZ : IsUnbiasedBoundedVarOracle ℙ f gradOracle σ Z)
    (hY_meas : StronglyMeasurable[m] Y) (hY_L2 : MemLp Y 2 ℙ)
    (hindep : ProbabilityTheory.Indep (mΞ.comap Z) m ℙ) :
    MemLp (fun ω ↦ gradOracle (Y ω) (Z ω)) 2 ℙ := by
  have hY_m : Measurable[m] Y := hY_meas.measurable
  have hY_amb : Measurable[mΩ] Y := hY_m.mono hm le_rfl
  have hYZ : @Measurable Ω (E × Ξ) mΩ _ (fun ω ↦ (Y ω, Z ω)) := hY_amb.prodMk hZ_meas
  have hg_meas : Measurable[mΩ] (fun ω ↦ gradOracle (Y ω) (Z ω)) := horacle_meas.comp hYZ
  rw [memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable]
  refine ⟨(hg_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let φ : E × Ξ → ℝ := fun p ↦ ‖gradOracle p.1 p.2‖ ^ 2
  have hφ_meas : Measurable φ := (horacle_meas.norm).pow_const 2
  have hprod : ℙ.map (fun ω ↦ (Y ω, Z ω)) = (ℙ.map Y).prod (ℙ.map Z) := by
    simpa only [Measure.restrict_univ] using
      TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep hm hY_m hZ_meas hindep
        MeasurableSet.univ
  have hstep1 :
      ∫⁻ ω, ‖‖gradOracle (Y ω) (Z ω)‖ ^ 2‖ₑ ∂ℙ =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (φ (x, y)) ∂(ℙ.map Z)) ∂(ℙ.map Y) := by
    have heq : (fun ω ↦ ‖‖gradOracle (Y ω) (Z ω)‖ ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal (φ (Y ω, Z ω)) := by
      ext ω; simp [φ, Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq, ← lintegral_map (hφ_meas.ennreal_ofReal) hYZ, hprod,
      MeasureTheory.lintegral_prod _ hφ_meas.ennreal_ofReal.aemeasurable]
  have hinner_le : ∀ x : E,
      (∫⁻ y, ENNReal.ofReal (φ (x, y)) ∂(ℙ.map Z)) ≤
        ENNReal.ofReal (‖gradient f x‖ ^ 2 + σ ^ 2) := by
    intro x
    have hx_meas : Measurable (fun y : Ξ ↦ ENNReal.ofReal (φ (x, y))) :=
      (hφ_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [lintegral_map hx_meas hZ_meas]
    have hx_int : Integrable (fun ω ↦ ‖gradOracle x (Z ω)‖ ^ 2) ℙ :=
      (hZ.memLp x).integrable_norm_pow (by norm_num)
    have hofReal := ofReal_integral_eq_lintegral_ofReal hx_int
      (Eventually.of_forall fun ω ↦ sq_nonneg _)
    change ∫⁻ ω, ENNReal.ofReal (‖gradOracle x (Z ω)‖ ^ 2) ∂ℙ ≤ _
    rw [← hofReal]
    exact ENNReal.ofReal_le_ofReal (expected_norm_sq_oracle_le hZ x)
  have hbound_int : Integrable (fun ω ↦ ‖gradient f (Y ω)‖ ^ 2 + σ ^ 2) ℙ :=
    ((memLp_grad_of_hasLipschitzGrad hf hY_L2).integrable_norm_pow (by norm_num)).add
      (integrable_const _)
  have hbound_meas : Measurable (fun x : E ↦ ENNReal.ofReal (‖gradient f x‖ ^ 2 + σ ^ 2)) :=
    ((hf.continuous_grad.measurable.norm.pow_const 2).add measurable_const).ennreal_ofReal
  have hlt : ∫⁻ ω, ENNReal.ofReal (‖gradient f (Y ω)‖ ^ 2 + σ ^ 2) ∂ℙ < ⊤ := by
    have hfin := hbound_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    have heq : (fun ω ↦ ENNReal.ofReal (‖gradient f (Y ω)‖ ^ 2 + σ ^ 2)) =
        (fun ω ↦ ‖‖gradient f (Y ω)‖ ^ 2 + σ ^ 2‖ₑ) := by
      ext ω; rw [Real.eNorm_eq_ofReal (by positivity)]
    rwa [heq]
  calc
    ∫⁻ ω, ‖‖gradOracle (Y ω) (Z ω)‖ ^ 2‖ₑ ∂ℙ
        = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (φ (x, y)) ∂(ℙ.map Z)) ∂(ℙ.map Y) := hstep1
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖gradient f x‖ ^ 2 + σ ^ 2) ∂(ℙ.map Y) :=
        lintegral_mono hinner_le
    _ = ∫⁻ ω, ENNReal.ofReal (‖gradient f (Y ω)‖ ^ 2 + σ ^ 2) ∂ℙ :=
        lintegral_map hbound_meas hY_amb
    _ < ⊤ := hlt

private lemma condExp_oracle_comp_ae_eq (hm : m ≤ mΩ)
    {f : E → ℝ} {gradOracle : E → Ξ → E} {σ : ℝ} {Z : Ω → Ξ} {Y : Ω → E}
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    (hZ_meas : Measurable[mΩ] Z) (hZ : IsUnbiasedBoundedVarOracle ℙ f gradOracle σ Z)
    (hY_meas : StronglyMeasurable[m] Y)
    (hint : Integrable (fun ω ↦ gradOracle (Y ω) (Z ω)) ℙ)
    (hindep : ProbabilityTheory.Indep (mΞ.comap Z) m ℙ) :
    ℙ[fun ω ↦ gradOracle (Y ω) (Z ω) | m] =ᵐ[ℙ] fun ω ↦ gradient f (Y ω) := by
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hY_meas.measurable hZ_meas hindep horacle_meas.stronglyMeasurable hint
  filter_upwards [hcond] with ω hω
  dsimp only [Function.uncurry] at hω
  rw [hω]
  have hx_meas : StronglyMeasurable (fun y : Ξ ↦ gradOracle (Y ω) y) :=
    (horacle_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  rw [integral_map hZ_meas.aemeasurable hx_meas.aestronglyMeasurable]
  exact hZ.unbiased (Y ω)

private lemma condExp_oracle_sub_grad_norm_sq_ae_le (hm : m ≤ mΩ)
    {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {Z : Ω → Ξ} {Y : Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    (hZ_meas : Measurable[mΩ] Z) (hZ : IsUnbiasedBoundedVarOracle ℙ f gradOracle σ Z)
    (hY_meas : StronglyMeasurable[m] Y) (hY_L2 : MemLp Y 2 ℙ)
    (hg_L2 : MemLp (fun ω ↦ gradOracle (Y ω) (Z ω)) 2 ℙ)
    (hindep : ProbabilityTheory.Indep (mΞ.comap Z) m ℙ) :
    ℙ[fun ω ↦ ‖gradOracle (Y ω) (Z ω) - gradient f (Y ω)‖ ^ 2 | m] ≤ᵐ[ℙ]
      fun _ ↦ σ ^ 2 := by
  let ψ : E × Ξ → ℝ := fun p ↦ ‖gradOracle p.1 p.2 - gradient f p.1‖ ^ 2
  have hψ_meas : Measurable ψ :=
    ((horacle_meas.sub (hf.continuous_grad.measurable.comp measurable_fst)).norm).pow_const 2
  have he_L2 : MemLp (fun ω ↦ gradOracle (Y ω) (Z ω) - gradient f (Y ω)) 2 ℙ :=
    hg_L2.sub (memLp_grad_of_hasLipschitzGrad hf hY_L2)
  have hint : Integrable (fun ω ↦ ψ (Y ω, Z ω)) ℙ :=
    he_L2.integrable_norm_pow (by norm_num)
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hY_meas.measurable hZ_meas hindep hψ_meas.stronglyMeasurable hint
  filter_upwards [hcond] with ω hω
  rw [hω]
  have hx_meas : StronglyMeasurable (fun y : Ξ ↦ ψ (Y ω, y)) :=
    (hψ_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  rw [integral_map hZ_meas.aemeasurable hx_meas.aestronglyMeasurable]
  exact hZ.variance_le (Y ω)

omit [SecondCountableTopology E] in
private lemma condExp_oracle_norm_sq_ae_le (hm : m ≤ mΩ)
    {f : E → ℝ} {gradOracle : E → Ξ → E} {σ : ℝ} {Z : Ω → Ξ} {Y : Ω → E}
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    (hZ_meas : Measurable[mΩ] Z) (hZ : IsUnbiasedBoundedVarOracle ℙ f gradOracle σ Z)
    (hY_meas : StronglyMeasurable[m] Y)
    (hg_L2 : MemLp (fun ω ↦ gradOracle (Y ω) (Z ω)) 2 ℙ)
    (hindep : ProbabilityTheory.Indep (mΞ.comap Z) m ℙ) :
    ℙ[fun ω ↦ ‖gradOracle (Y ω) (Z ω)‖ ^ 2 | m] ≤ᵐ[ℙ]
      fun ω ↦ ‖gradient f (Y ω)‖ ^ 2 + σ ^ 2 := by
  let ψ : E × Ξ → ℝ := fun p ↦ ‖gradOracle p.1 p.2‖ ^ 2
  have hψ_meas : Measurable ψ := (horacle_meas.norm).pow_const 2
  have hint : Integrable (fun ω ↦ ψ (Y ω, Z ω)) ℙ :=
    hg_L2.integrable_norm_pow (by norm_num)
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hY_meas.measurable hZ_meas hindep hψ_meas.stronglyMeasurable hint
  filter_upwards [hcond] with ω hω
  rw [hω]
  have hx_meas : StronglyMeasurable (fun y : Ξ ↦ ψ (Y ω, y)) :=
    (hψ_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  rw [integral_map hZ_meas.aemeasurable hx_meas.aestronglyMeasurable]
  exact expected_norm_sq_oracle_le hZ (Y ω)

/-- Inductive propagation of `ℱ_k`-strong measurability and `L²` integrability along any
Schedule-Free stochastic recursion from a starting index `m_start`. -/
theorem stronglyMeasurable_and_memLp_of_step {ℱ : Filtration ℕ mΩ}
    {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (hindep : ∀ k : ℕ, ProbabilityTheory.Indep (mΞ.comap (ζ k)) (ℱ k) ℙ)
    (hζ_adapted : ∀ k : ℕ, Measurable[ℱ (k + 1)] (ζ k))
    (β : ℝ) (γ c : ℕ → ℝ) (m_start : ℕ) (X Z : ℕ → Ω → E)
    (hX0_m : StronglyMeasurable[ℱ m_start] (X m_start))
    (hZ0_m : StronglyMeasurable[ℱ m_start] (Z m_start))
    (hX0_L2 : MemLp (X m_start) 2 ℙ) (hZ0_L2 : MemLp (Z m_start) 2 ℙ)
    (hstep : ∀ k : ℕ, m_start ≤ k → ∀ ω : Ω,
      (X (k + 1) ω, Z (k + 1) ω) =
        sfStep (γ k) (c k) (gradOracle ((1 - β) • Z k ω + β • X k ω) (ζ k ω)) (X k ω, Z k ω))
    {k : ℕ} (hk : m_start ≤ k) :
    StronglyMeasurable[ℱ k] (X k) ∧ StronglyMeasurable[ℱ k] (Z k) ∧
      MemLp (X k) 2 ℙ ∧ MemLp (Z k) 2 ℙ := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨hX0_m, hZ0_m, hX0_L2, hZ0_L2⟩
  | succ k hk ih =>
    rcases ih with ⟨hXk_m, hZk_m, hXk_L2, hZk_L2⟩
    let Yk : Ω → E := fun ω ↦ (1 - β) • Z k ω + β • X k ω
    have hYk_eq : Yk = (1 - β) • Z k + β • X k := rfl
    have hYk_m : StronglyMeasurable[ℱ k] Yk := by
      rw [hYk_eq]; exact (hZk_m.const_smul (1 - β)).add (hXk_m.const_smul β)
    have hYk_L2 : MemLp Yk 2 ℙ := by
      rw [hYk_eq]; exact (hZk_L2.const_smul (1 - β)).add (hXk_L2.const_smul β)
    have hg_L2 : MemLp (fun ω ↦ gradOracle (Yk ω) (ζ k ω)) 2 ℙ :=
      memLp_oracle_comp_of_indep (ℱ.le k) hf hseq.measurable_oracle
        (hseq.measurable_rv k) (hseq.oracle k) hYk_m hYk_L2 (hindep k)
    have hYk_m1 : Measurable[ℱ (k + 1)] Yk :=
      (hYk_m.mono (ℱ.mono (Nat.le_succ k))).measurable
    have hg_m1 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gradOracle (Yk ω) (ζ k ω)) :=
      (hseq.measurable_oracle.comp (hYk_m1.prodMk (hζ_adapted k))).stronglyMeasurable
    have hXk_m1 : StronglyMeasurable[ℱ (k + 1)] (X k) := hXk_m.mono (ℱ.mono (Nat.le_succ k))
    have hZk_m1 : StronglyMeasurable[ℱ (k + 1)] (Z k) := hZk_m.mono (ℱ.mono (Nat.le_succ k))
    have hZ1_eq : Z (k + 1) = Z k - γ k • (fun ω ↦ gradOracle (Yk ω) (ζ k ω)) := by
      ext ω
      have hs := congrArg Prod.snd (hstep k hk ω)
      simpa only [sfStep_apply, Yk, Pi.sub_apply, Pi.smul_apply] using hs
    have hX1_eq : X (k + 1) = (1 - c k) • X k + c k • Z (k + 1) := by
      ext ω
      have hs := congrArg Prod.fst (hstep k hk ω)
      have hz := congrArg Prod.snd (hstep k hk ω)
      simp only [sfStep_apply] at hs hz
      simp only [Pi.add_apply, Pi.smul_apply, hs, hz]
    have hZ1_m : StronglyMeasurable[ℱ (k + 1)] (Z (k + 1)) := by
      rw [hZ1_eq]; exact hZk_m1.sub (hg_m1.const_smul (γ k))
    have hZ1_L2 : MemLp (Z (k + 1)) 2 ℙ := by
      rw [hZ1_eq]; exact hZk_L2.sub (hg_L2.const_smul (γ k))
    have hX1_m : StronglyMeasurable[ℱ (k + 1)] (X (k + 1)) := by
      rw [hX1_eq]; exact (hXk_m1.const_smul (1 - c k)).add (hZ1_m.const_smul (c k))
    have hX1_L2 : MemLp (X (k + 1)) 2 ℙ := by
      rw [hX1_eq]; exact (hXk_L2.const_smul (1 - c k)).add (hZ1_L2.const_smul (c k))
    exact ⟨hX1_m, hZ1_m, hX1_L2, hZ1_L2⟩

private lemma stronglyMeasurable_and_memLp_sfsgd {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[sfNoiseFiltration ζ hseq.measurable_rv k]
        (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω k) ∧
      StronglyMeasurable[sfNoiseFiltration ζ hseq.measurable_rv k]
        (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω k) ∧
      MemLp (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω k) 2 ℙ ∧
      MemLp (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω k) 2 ℙ := by
  let ℱ := sfNoiseFiltration ζ hseq.measurable_rv
  have hζ_ad : ∀ j : ℕ, Measurable[ℱ (j + 1)] (ζ j) := by
    intro j
    have hle : mΞ.comap (ζ j) ≤ ℱ (j + 1) := by
      rw [sfNoiseFiltration_apply]
      exact le_iSup_of_le j (le_iSup (fun _ ↦ mΞ.comap (ζ j))
        (Finset.mem_range.2 (Nat.lt_succ_self j)))
    exact (comap_measurable (ζ j)).mono hle le_rfl
  have hX0 : (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω 0) = fun _ ↦ x₀ := by
    ext ω; exact sfsgdX_zero gradOracle x₀ β γ c ζ ω
  have hZ0 : (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω 0) = fun _ ↦ x₀ := by
    ext ω; exact sfsgdZ_zero gradOracle x₀ β γ c ζ ω
  exact stronglyMeasurable_and_memLp_of_step hf hseq
    (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv) hζ_ad β γ c 0
    (fun j ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω j) (fun j ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω j)
    (hX0 ▸ stronglyMeasurable_const) (hZ0 ▸ stronglyMeasurable_const)
    (hX0 ▸ memLp_const x₀) (hZ0 ▸ memLp_const x₀)
    (fun j _ ω ↦ sfsgdXZ_succ gradOracle x₀ β γ c ζ ω j) (Nat.zero_le k)

/-- Measurability of `sfsgdX ... k` with respect to `sfNoiseFiltration ζ hseq.measurable_rv k`. -/
theorem stronglyMeasurable_sfsgdX {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[sfNoiseFiltration ζ hseq.measurable_rv k]
      (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω k) :=
  (stronglyMeasurable_and_memLp_sfsgd hf hseq x₀ β γ c k).1

/-- Measurability of `sfsgdZ ... k` with respect to `sfNoiseFiltration ζ hseq.measurable_rv k`. -/
theorem stronglyMeasurable_sfsgdZ {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[sfNoiseFiltration ζ hseq.measurable_rv k]
      (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω k) :=
  (stronglyMeasurable_and_memLp_sfsgd hf hseq x₀ β γ c k).2.1

/-- Measurability of `sfsgdY ... k` with respect to `sfNoiseFiltration ζ hseq.measurable_rv k`. -/
theorem stronglyMeasurable_sfsgdY {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[sfNoiseFiltration ζ hseq.measurable_rv k]
      (fun ω ↦ sfsgdY gradOracle x₀ β γ c ζ ω k) := by
  have heq : (fun ω ↦ sfsgdY gradOracle x₀ β γ c ζ ω k) =
      (1 - β) • (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω k) +
        β • (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω k) := by
    ext ω; exact sfsgdY_apply gradOracle x₀ β γ c ζ ω k
  rw [heq]
  exact ((stronglyMeasurable_sfsgdZ hf hseq x₀ β γ c k).const_smul (1 - β)).add
    ((stronglyMeasurable_sfsgdX hf hseq x₀ β γ c k).const_smul β)

/-- Square-integrability (`MemLp · 2 ℙ`) of the `SF-SGD` evaluation iterate `sfsgdX ... k`. -/
theorem memLp_sfsgdX {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    MemLp (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω k) 2 ℙ :=
  (stronglyMeasurable_and_memLp_sfsgd hf hseq x₀ β γ c k).2.2.1

/-- Square-integrability (`MemLp · 2 ℙ`) of the `SF-SGD` auxiliary iterate `sfsgdZ ... k`. -/
theorem memLp_sfsgdZ {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    MemLp (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω k) 2 ℙ :=
  (stronglyMeasurable_and_memLp_sfsgd hf hseq x₀ β γ c k).2.2.2

/-- Square-integrability (`MemLp · 2 ℙ`) of the `SF-SGD` gradient-location iterate
`sfsgdY ... k`. -/
theorem memLp_sfsgdY {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    MemLp (fun ω ↦ sfsgdY gradOracle x₀ β γ c ζ ω k) 2 ℙ := by
  have heq : (fun ω ↦ sfsgdY gradOracle x₀ β γ c ζ ω k) =
      (1 - β) • (fun ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω k) +
        β • (fun ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω k) := by
    ext ω; exact sfsgdY_apply gradOracle x₀ β γ c ζ ω k
  rw [heq]
  exact ((memLp_sfsgdZ hf hseq x₀ β γ c k).const_smul (1 - β)).add
    ((memLp_sfsgdX hf hseq x₀ β γ c k).const_smul β)

/-- Square-integrability (`MemLp · 2 ℙ`) of the `SF-SGD` stochastic gradient evaluation
at step `k`. -/
theorem memLp_sfsgd_oracle {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    MemLp (fun ω ↦ gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω)) 2 ℙ :=
  memLp_oracle_comp_of_indep ((sfNoiseFiltration ζ hseq.measurable_rv).le k) hf
    hseq.measurable_oracle (hseq.measurable_rv k) (hseq.oracle k)
    (stronglyMeasurable_sfsgdY hf hseq x₀ β γ c k) (memLp_sfsgdY hf hseq x₀ β γ c k)
    (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv k)

/-- Conditional unbiasedness of the `SF-SGD` stochastic gradient given the past noise filtration:
`ℙ[gradOracle (y_k) (ζ_k) | ℱ_k] =ᵐ[ℙ] gradient f (y_k)`. -/
theorem condExp_sfsgd_oracle_ae_eq {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    ℙ[fun ω ↦ gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω) |
        sfNoiseFiltration ζ hseq.measurable_rv k] =ᵐ[ℙ]
      fun ω ↦ gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k) :=
  condExp_oracle_comp_ae_eq ((sfNoiseFiltration ζ hseq.measurable_rv).le k)
    hseq.measurable_oracle (hseq.measurable_rv k) (hseq.oracle k)
    (stronglyMeasurable_sfsgdY hf hseq x₀ β γ c k)
    ((memLp_sfsgd_oracle hf hseq x₀ β γ c k).integrable one_le_two)
    (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv k)

/-- Conditional second-moment bound for the `SF-SGD` stochastic gradient given the past noise
filtration: `ℙ[‖gradOracle (y_k) (ζ_k)‖ ^ 2 | ℱ_k] ≤ᵐ[ℙ] ‖gradient f (y_k)‖ ^ 2 + σ ^ 2`. -/
theorem condExp_sfsgd_oracle_norm_sq_ae_le {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    ℙ[fun ω ↦ ‖gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω)‖ ^ 2 |
        sfNoiseFiltration ζ hseq.measurable_rv k] ≤ᵐ[ℙ]
      fun ω ↦ ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 + σ ^ 2 :=
  condExp_oracle_norm_sq_ae_le ((sfNoiseFiltration ζ hseq.measurable_rv).le k)
    hseq.measurable_oracle (hseq.measurable_rv k) (hseq.oracle k)
    (stronglyMeasurable_sfsgdY hf hseq x₀ β γ c k)
    (memLp_sfsgd_oracle hf hseq x₀ β γ c k)
    (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv k)

/-- Conditional variance bound for the `SF-SGD` gradient noise given the past noise filtration:
`ℙ[‖gradOracle (y_k) (ζ_k) - gradient f (y_k)‖ ^ 2 | ℱ_k] ≤ᵐ[ℙ] σ ^ 2`. -/
theorem condExp_sfsgd_oracle_sub_grad_norm_sq_ae_le {L σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (x₀ : E) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    ℙ[fun ω ↦ ‖gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω) -
        gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 |
        sfNoiseFiltration ζ hseq.measurable_rv k] ≤ᵐ[ℙ]
      fun _ ↦ σ ^ 2 :=
  condExp_oracle_sub_grad_norm_sq_ae_le ((sfNoiseFiltration ζ hseq.measurable_rv).le k) hf
    hseq.measurable_oracle (hseq.measurable_rv k) (hseq.oracle k)
    (stronglyMeasurable_sfsgdY hf hseq x₀ β γ c k) (memLp_sfsgdY hf hseq x₀ β γ c k)
    (memLp_sfsgd_oracle hf hseq x₀ β γ c k)
    (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv k)

/-! ### 3. Expected Discrete Lyapunov Descent Lemmas -/

end StochasticIterates

section CondExpInner

variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Vanishing of `𝔼[⟪D, e⟫]` when `D` is `m`-measurable in `L²` and `𝔼[e | m] = 0` a.s. -/
theorem integral_inner_eq_zero_of_condExp_zero (hm : m ≤ mΩ) {D e : Ω → E}
    (hD_meas : StronglyMeasurable[m] D) (hD_L2 : MemLp D 2 ℙ)
    (he_L2 : MemLp e 2 ℙ) (he_zero : ℙ[e | m] =ᵐ[ℙ] 0) :
    ∫ ω, ⟪D ω, e ω⟫ ∂ℙ = 0 := by
  have hint : Integrable (fun ω ↦ ⟪D ω, e ω⟫) ℙ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hD_L2 he_L2)
  have hpull : ℙ[fun ω ↦ ⟪D ω, e ω⟫ | m] =ᵐ[ℙ] fun ω ↦ ⟪D ω, ℙ[e | m] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hD_meas hint (he_L2.integrable one_le_two)
  have hae : ℙ[fun ω ↦ ⟪D ω, e ω⟫ | m] =ᵐ[ℙ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hpull, he_zero] with ω hp hz
    simp only [Pi.zero_apply] at hz
    rw [hp, hz, inner_zero_right]
  rw [← integral_condExp hm, integral_congr_ae hae, integral_zero]

end CondExpInner

section SfsgdLyapPotential

variable {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discrete Lyapunov potential evaluated along the `SF-SGD` iterate sequence `(X_j, Y_j, Z_j)`. -/
def sfsgdLyapPotential (L β f_star : ℝ) (f : E → ℝ) (gradOracle : E → Ξ → E) (x₀ : E)
    (γ c : ℕ → ℝ) (ζ : ℕ → Ω → Ξ) (m₀ j : ℕ) (ω : Ω) : ℝ :=
  lyapPotential f f_star (lyapCoeff L β γ c m₀ j)
    (sfsgdX gradOracle x₀ β γ c ζ ω j) (sfsgdY gradOracle x₀ β γ c ζ ω j)
    (sfsgdZ gradOracle x₀ β γ c ζ ω j)

/-- Defining formula for `sfsgdLyapPotential`. -/
theorem sfsgdLyapPotential_def (L β f_star : ℝ) (f : E → ℝ) (gradOracle : E → Ξ → E) (x₀ : E)
    (γ c : ℕ → ℝ) (ζ : ℕ → Ω → Ξ) (m₀ j : ℕ) (ω : Ω) :
    sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ j ω =
      lyapPotential f f_star (lyapCoeff L β γ c m₀ j)
        (sfsgdX gradOracle x₀ β γ c ζ ω j) (sfsgdY gradOracle x₀ β γ c ζ ω j)
        (sfsgdZ gradOracle x₀ β γ c ζ ω j) :=
  rfl

/-- Unfolding lemma for `sfsgdLyapPotential`. -/
@[simp, grind =]
theorem sfsgdLyapPotential_apply (L β f_star : ℝ) (f : E → ℝ) (gradOracle : E → Ξ → E) (x₀ : E)
    (γ c : ℕ → ℝ) (ζ : ℕ → Ω → Ξ) (m₀ j : ℕ) (ω : Ω) :
    sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ j ω =
      lyapPotential f f_star (lyapCoeff L β γ c m₀ j)
        (sfsgdX gradOracle x₀ β γ c ζ ω j) (sfsgdY gradOracle x₀ β γ c ζ ω j)
        (sfsgdZ gradOracle x₀ β γ c ζ ω j) :=
  rfl

end SfsgdLyapPotential

section ExpectedDescent

variable {Ω Ξ E : Type*} [mΩ : MeasurableSpace Ω]
  [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [mE : MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Active-phase (`m₀ ≤ k`) one-step expected discrete Lyapunov descent for any adapted `L²`
sequence `(X, Z)` satisfying the `SF-SGD` recursion at step `k`. -/
theorem sfStep_expected_lyap_descent_of_ge {ℱ : Filtration ℕ mΩ}
    {L β σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, m₀ ≤ j → 0 < γ j) (hγ_le : ∀ j : ℕ, m₀ ≤ j → γ j ≤ 1 / L)
    (hγ_mono : MonotoneOn γ (Set.Ici m₀))
    (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀))
    (hk : m₀ ≤ k) (f_star : ℝ)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (hindep : ProbabilityTheory.Indep (mΞ.comap (ζ k)) (ℱ k) ℙ)
    {X Z : ℕ → Ω → E}
    (hXk_m : StronglyMeasurable[ℱ k] (X k)) (hZk_m : StronglyMeasurable[ℱ k] (Z k))
    (hXk_L2 : MemLp (X k) 2 ℙ) (hZk_L2 : MemLp (Z k) 2 ℙ)
    (hstep : ∀ ω : Ω, (X (k + 1) ω, Z (k + 1) ω) =
      sfStep (γ k) (c k) (gradOracle ((1 - β) • Z k ω + β • X k ω) (ζ k ω)) (X k ω, Z k ω)) :
    let Y := fun j ω ↦ (1 - β) • Z j ω + β • X j ω
    let V := fun j ω ↦ lyapPotential f f_star (lyapCoeff L β γ c m₀ j) (X j ω) (Y j ω) (Z j ω)
    ∫ ω, V (k + 1) ω ∂ℙ - ∫ ω, V k ω ∂ℙ ≤
      -(γ k * (1 - β) / 2) * ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ +
        (γ k * σ ^ 2 / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2) := by
  dsimp only
  set Y : ℕ → Ω → E := fun j ω ↦ (1 - β) • Z j ω + β • X j ω
  set V : ℕ → Ω → ℝ := fun j ω ↦
    lyapPotential f f_star (lyapCoeff L β γ c m₀ j) (X j ω) (Y j ω) (Z j ω)
  have hYk_m : StronglyMeasurable[ℱ k] (Y k) :=
    (hZk_m.const_smul (1 - β)).add (hXk_m.const_smul β)
  have hYk_L2 : MemLp (Y k) 2 ℙ :=
    (hZk_L2.const_smul (1 - β)).add (hXk_L2.const_smul β)
  have hg_L2 : MemLp (fun ω ↦ gradOracle (Y k ω) (ζ k ω)) 2 ℙ :=
    memLp_oracle_comp_of_indep (ℱ.le k) hf hseq.measurable_oracle (hseq.measurable_rv k)
      (hseq.oracle k) hYk_m hYk_L2 hindep
  have hZ1_eq : Z (k + 1) = fun ω ↦ Z k ω - γ k • gradOracle (Y k ω) (ζ k ω) := by
    ext ω
    have hs := congrArg Prod.snd (hstep ω)
    simpa only [sfStep_apply] using hs
  have hX1_eq : X (k + 1) = fun ω ↦ (1 - c k) • X k ω + c k • Z (k + 1) ω := by
    ext ω
    have hs := congrArg Prod.fst (hstep ω)
    have hz := congrArg Prod.snd (hstep ω)
    simp only [sfStep_apply] at hs hz
    rw [hs, hz]
  have hZ1_L2 : MemLp (Z (k + 1)) 2 ℙ := by
    rw [hZ1_eq]; exact hZk_L2.sub (hg_L2.const_smul (γ k))
  have hX1_L2 : MemLp (X (k + 1)) 2 ℙ := by
    rw [hX1_eq]; exact (hXk_L2.const_smul (1 - c k)).add (hZ1_L2.const_smul (c k))
  have hY1_L2 : MemLp (Y (k + 1)) 2 ℙ :=
    (hZ1_L2.const_smul (1 - β)).add (hX1_L2.const_smul β)
  have hV1_int : Integrable (V (k + 1)) ℙ :=
    integrable_lyapPotential hf f_star _ hX1_L2 hY1_L2 hZ1_L2
  have hV0_int : Integrable (V k) ℙ :=
    integrable_lyapPotential hf f_star _ hXk_L2 hYk_L2 hZk_L2
  have hgrad_m : StronglyMeasurable[ℱ k] (fun ω ↦ gradient f (Y k ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hYk_m
  have hgrad_L2 : MemLp (fun ω ↦ gradient f (Y k ω)) 2 ℙ :=
    memLp_grad_of_hasLipschitzGrad hf hYk_L2
  set e : Ω → E := fun ω ↦ gradOracle (Y k ω) (ζ k ω) - gradient f (Y k ω)
  have he_L2 : MemLp e 2 ℙ := hg_L2.sub hgrad_L2
  have he_cond_zero : ℙ[e | ℱ k] =ᵐ[ℙ] 0 := by
    have hcond_g := condExp_oracle_comp_ae_eq (ℱ.le k) hseq.measurable_oracle
      (hseq.measurable_rv k) (hseq.oracle k) hYk_m (hg_L2.integrable one_le_two) hindep
    have hcond_grad : ℙ[fun ω ↦ gradient f (Y k ω) | ℱ k] = fun ω ↦ gradient f (Y k ω) :=
      condExp_of_stronglyMeasurable (ℱ.le k) hgrad_m (hgrad_L2.integrable one_le_two)
    filter_upwards [condExp_sub (hg_L2.integrable one_le_two) (hgrad_L2.integrable one_le_two)
      (ℱ k), hcond_g] with ω hsub hgω
    change ℙ[(fun ω ↦ gradOracle (Y k ω) (ζ k ω)) - fun ω ↦ gradient f (Y k ω) | ℱ k] ω = 0
    rw [hsub]
    dsimp only [Pi.sub_apply]
    rw [hgω, hcond_grad, sub_self]
  set dir : Ω → E := fun ω ↦ lyapNoiseDir f L β γ c m₀ (X k ω) (Y k ω) (Z k ω) k
  have hdir_eq : dir =
      (-(β * c k)) • (Z k - X k) +
        (2 * lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)) • (fun ω ↦ gradient f (Y k ω)) := by
    ext ω; exact lyapNoiseDir_apply f L β γ c m₀ (X k ω) (Y k ω) (Z k ω) k
  have hdir_m : StronglyMeasurable[ℱ k] dir := by
    rw [hdir_eq]
    exact ((hZk_m.sub hXk_m).const_smul (-(β * c k))).add
      (hgrad_m.const_smul (2 * lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)))
  have hdir_L2 : MemLp dir 2 ℙ := by
    rw [hdir_eq]
    exact ((hZk_L2.sub hXk_L2).const_smul (-(β * c k))).add
      (hgrad_L2.const_smul (2 * lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)))
  have hdir_inner_int : Integrable (fun ω ↦ ⟪dir ω, e ω⟫) ℙ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hdir_L2 he_L2)
  have hdir_inner_zero : ∫ ω, ⟪dir ω, e ω⟫ ∂ℙ = 0 :=
    integral_inner_eq_zero_of_condExp_zero (ℱ.le k) hdir_m hdir_L2 he_L2 he_cond_zero
  have he_var_cond := condExp_oracle_sub_grad_norm_sq_ae_le (ℱ.le k) hf hseq.measurable_oracle
    (hseq.measurable_rv k) (hseq.oracle k) hYk_m hYk_L2 hg_L2 hindep
  have he_var_int : ∫ ω, ‖e ω‖ ^ 2 ∂ℙ ≤ σ ^ 2 := by
    have hle := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) he_var_cond
    rwa [integral_condExp (ℱ.le k), integral_const, probReal_univ, one_smul] at hle
  have hpath : ∀ ω : Ω,
      V (k + 1) ω - V k ω ≤
        -(γ k * (1 - β) / 2) * ‖gradient f (Y k ω)‖ ^ 2 +
          lyapS L β γ c m₀ k * ‖e ω‖ ^ 2 + ⟪dir ω, e ω⟫ := by
    intro ω
    have h := lyapPotential_step_le_of_ge hf hL hβ₀ hβ₁ hγ_pos hγ_le hγ_mono hc hc_anti hk
      f_star (X k ω) (Z k ω) (gradOracle (Y k ω) (ζ k ω))
    dsimp only at h
    have hxz : sfStep (γ k) (c k) (gradOracle (Y k ω) (ζ k ω)) (X k ω, Z k ω) =
        (X (k + 1) ω, Z (k + 1) ω) := (hstep ω).symm
    rw [hxz] at h
    exact h
  have hgrad2_int : Integrable (fun ω ↦ ‖gradient f (Y k ω)‖ ^ 2) ℙ :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have he2_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) ℙ := he_L2.integrable_norm_pow (by norm_num)
  have h1_int : Integrable (fun ω ↦ -(γ k * (1 - β) / 2) * ‖gradient f (Y k ω)‖ ^ 2) ℙ :=
    hgrad2_int.const_mul _
  have h2_int : Integrable (fun ω ↦ lyapS L β γ c m₀ k * ‖e ω‖ ^ 2) ℙ :=
    he2_int.const_mul _
  have h12_int : Integrable (fun ω ↦
      -(γ k * (1 - β) / 2) * ‖gradient f (Y k ω)‖ ^ 2 + lyapS L β γ c m₀ k * ‖e ω‖ ^ 2) ℙ :=
    h1_int.add h2_int
  have hint_le := integral_mono (hV1_int.sub hV0_int) (h12_int.add hdir_inner_int) hpath
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint_le
  rw [integral_sub hV1_int hV0_int, integral_add h12_int hdir_inner_int,
    integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
    hdir_inner_zero, add_zero] at hint_le
  have hS_eq := lyapS_eq (L := L) (β := β) (hγ_pos k hk) (hc k hk).2 hk
  have hS_nn : 0 ≤ lyapS L β γ c m₀ k := by
    rw [hS_eq]
    have hγk : 0 < γ k := hγ_pos k hk
    have hck : 0 ≤ c k := (hc k hk).1
    have h1β : 0 ≤ 1 - β := sub_nonneg.2 hβ₁.le
    positivity
  have hS_term : lyapS L β γ c m₀ k * ∫ ω, ‖e ω‖ ^ 2 ∂ℙ ≤
      (γ k * σ ^ 2 / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2) := by
    calc
      lyapS L β γ c m₀ k * ∫ ω, ‖e ω‖ ^ 2 ∂ℙ
          ≤ lyapS L β γ c m₀ k * σ ^ 2 := mul_le_mul_of_nonneg_left he_var_int hS_nn
      _ = ((γ k / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2)) * σ ^ 2 := by
          rw [hS_eq]
      _ = (γ k * σ ^ 2 / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2) := by
          ring
  linarith

/-- Active-phase (`m₀ ≤ k`) expected discrete Lyapunov descent for `SF-SGD` under general
monotone learning rates and antitone averaging rates. -/
theorem sfsgd_lyapunov_descent_general_of_ge {L β σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, 0 < γ j) (hγ_le : ∀ j : ℕ, γ j ≤ 1 / L)
    (hγ_mono : Monotone γ)
    (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀))
    (hk : m₀ ≤ k) (f_star : ℝ)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ (k + 1) ω ∂ℙ -
        ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ k ω ∂ℙ ≤
      -(γ k * (1 - β) / 2) *
          ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 ∂ℙ +
        (γ k * σ ^ 2 / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2) := by
  have h := sfStep_expected_lyap_descent_of_ge hf hL hβ₀ hβ₁ (fun j _ ↦ hγ_pos j)
    (fun j _ ↦ hγ_le j) (hγ_mono.monotoneOn _) hc hc_anti hk f_star hseq
    (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv k)
    (X := fun j ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω j)
    (Z := fun j ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω j)
    (stronglyMeasurable_sfsgdX hf hseq x₀ β γ c k)
    (stronglyMeasurable_sfsgdZ hf hseq x₀ β γ c k)
    (memLp_sfsgdX hf hseq x₀ β γ c k)
    (memLp_sfsgdZ hf hseq x₀ β γ c k)
    (fun ω ↦ sfsgdXZ_succ gradOracle x₀ β γ c ζ ω k)
  dsimp only at h
  simp_rw [← sfsgdY_apply] at h
  simpa only [sfsgdLyapPotential_apply] using h

/-- Inactive-phase (`k < m₀`) expected discrete Lyapunov descent for `SF-SGD` under general
learning rates and `c j = 1` for `j < m₀`. -/
theorem sfsgd_lyapunov_descent_general_of_lt {L β σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ_pos : ∀ j : ℕ, 0 < γ j) (hγ_le : ∀ j : ℕ, γ j ≤ 1 / L)
    (hc_lt : ∀ j : ℕ, j < m₀ → c j = 1)
    (hk : k < m₀) (f_star : ℝ)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ (k + 1) ω ∂ℙ -
        ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ k ω ∂ℙ ≤
      -(γ k / 2) * ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 ∂ℙ +
        ((γ k) ^ 2 * L * σ ^ 2 / 2) := by
  simp only [sfsgdLyapPotential_apply]
  let ℱ := sfNoiseFiltration ζ hseq.measurable_rv
  set X : ℕ → Ω → E := fun j ω ↦ sfsgdX gradOracle x₀ β γ c ζ ω j
  set Y : ℕ → Ω → E := fun j ω ↦ sfsgdY gradOracle x₀ β γ c ζ ω j
  set Z : ℕ → Ω → E := fun j ω ↦ sfsgdZ gradOracle x₀ β γ c ζ ω j
  set V : ℕ → Ω → ℝ := fun j ω ↦
    lyapPotential f f_star (lyapCoeff L β γ c m₀ j) (X j ω) (Y j ω) (Z j ω)
  have hV1_int : Integrable (V (k + 1)) ℙ :=
    integrable_lyapPotential hf f_star _ (memLp_sfsgdX hf hseq x₀ β γ c (k + 1))
      (memLp_sfsgdY hf hseq x₀ β γ c (k + 1)) (memLp_sfsgdZ hf hseq x₀ β γ c (k + 1))
  have hV0_int : Integrable (V k) ℙ :=
    integrable_lyapPotential hf f_star _ (memLp_sfsgdX hf hseq x₀ β γ c k)
      (memLp_sfsgdY hf hseq x₀ β γ c k) (memLp_sfsgdZ hf hseq x₀ β γ c k)
  have hYk_m : StronglyMeasurable[ℱ k] (Y k) := stronglyMeasurable_sfsgdY hf hseq x₀ β γ c k
  have hYk_L2 : MemLp (Y k) 2 ℙ := memLp_sfsgdY hf hseq x₀ β γ c k
  have hg_L2 : MemLp (fun ω ↦ gradOracle (Y k ω) (ζ k ω)) 2 ℙ :=
    memLp_sfsgd_oracle hf hseq x₀ β γ c k
  have hgrad_m : StronglyMeasurable[ℱ k] (fun ω ↦ gradient f (Y k ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable hYk_m
  have hgrad_L2 : MemLp (fun ω ↦ gradient f (Y k ω)) 2 ℙ :=
    memLp_grad_of_hasLipschitzGrad hf hYk_L2
  set e : Ω → E := fun ω ↦ gradOracle (Y k ω) (ζ k ω) - gradient f (Y k ω)
  have he_L2 : MemLp e 2 ℙ := hg_L2.sub hgrad_L2
  have he_cond_zero : ℙ[e | ℱ k] =ᵐ[ℙ] 0 := by
    have hcond_g : ℙ[fun ω ↦ gradOracle (Y k ω) (ζ k ω) | ℱ k] =ᵐ[ℙ]
        fun ω ↦ gradient f (Y k ω) :=
      condExp_sfsgd_oracle_ae_eq hf hseq x₀ β γ c k
    have hcond_grad : ℙ[fun ω ↦ gradient f (Y k ω) | ℱ k] = fun ω ↦ gradient f (Y k ω) :=
      condExp_of_stronglyMeasurable (ℱ.le k) hgrad_m (hgrad_L2.integrable one_le_two)
    filter_upwards [condExp_sub (hg_L2.integrable one_le_two) (hgrad_L2.integrable one_le_two)
      (ℱ k), hcond_g] with ω hsub hgω
    change ℙ[(fun ω ↦ gradOracle (Y k ω) (ζ k ω)) - fun ω ↦ gradient f (Y k ω) | ℱ k] ω = 0
    rw [hsub]
    dsimp only [Pi.sub_apply]
    rw [hgω, hcond_grad, sub_self]
  have hinner_int : Integrable (fun ω ↦ ⟪gradient f (Y k ω), e ω⟫) ℙ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 he_L2)
  have hinner_zero : ∫ ω, ⟪gradient f (Y k ω), e ω⟫ ∂ℙ = 0 :=
    integral_inner_eq_zero_of_condExp_zero (ℱ.le k) hgrad_m hgrad_L2 he_L2 he_cond_zero
  have he_var_cond := condExp_sfsgd_oracle_sub_grad_norm_sq_ae_le hf hseq x₀ β γ c k
  have he_var_int : ∫ ω, ‖e ω‖ ^ 2 ∂ℙ ≤ σ ^ 2 := by
    have hle := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) he_var_cond
    rwa [integral_condExp (ℱ.le k), integral_const, probReal_univ, one_smul] at hle
  have hpath : ∀ ω : Ω,
      V (k + 1) ω - V k ω ≤
        -(γ k / 2) * ‖gradient f (Y k ω)‖ ^ 2 +
          ((γ k) ^ 2 * L / 2) * ‖e ω‖ ^ 2 - γ k * (1 - γ k * L) * ⟪gradient f (Y k ω), e ω⟫ := by
    intro ω
    exact sfsgd_lyapPotential_succ_sub_le_of_lt hf hL (hγ_pos k) (hγ_le k) hk
      (fun j hj ↦ hc_lt j (lt_of_le_of_lt hj hk)) f_star gradOracle x₀ ζ ω
  have hgrad2_int : Integrable (fun ω ↦ ‖gradient f (Y k ω)‖ ^ 2) ℙ :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have he2_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) ℙ := he_L2.integrable_norm_pow (by norm_num)
  have h1_int : Integrable (fun ω ↦ -(γ k / 2) * ‖gradient f (Y k ω)‖ ^ 2) ℙ :=
    hgrad2_int.const_mul _
  have h2_int : Integrable (fun ω ↦ ((γ k) ^ 2 * L / 2) * ‖e ω‖ ^ 2) ℙ :=
    he2_int.const_mul _
  have h3_int : Integrable (fun ω ↦ γ k * (1 - γ k * L) * ⟪gradient f (Y k ω), e ω⟫) ℙ :=
    hinner_int.const_mul _
  have h12_int : Integrable (fun ω ↦
      -(γ k / 2) * ‖gradient f (Y k ω)‖ ^ 2 + ((γ k) ^ 2 * L / 2) * ‖e ω‖ ^ 2) ℙ :=
    h1_int.add h2_int
  have hint_le := integral_mono (hV1_int.sub hV0_int) (h12_int.sub h3_int) hpath
  dsimp only [Pi.sub_apply] at hint_le
  rw [integral_sub hV1_int hV0_int, integral_sub h12_int h3_int,
    integral_add h1_int h2_int, integral_const_mul, integral_const_mul, integral_const_mul,
    hinner_zero, mul_zero, sub_zero] at hint_le
  have hcoeff_nn : 0 ≤ (γ k) ^ 2 * L / 2 := by positivity
  have hvar_term : ((γ k) ^ 2 * L / 2) * ∫ ω, ‖e ω‖ ^ 2 ∂ℙ ≤ (γ k) ^ 2 * L * σ ^ 2 / 2 := by
    calc
      ((γ k) ^ 2 * L / 2) * ∫ ω, ‖e ω‖ ^ 2 ∂ℙ
          ≤ ((γ k) ^ 2 * L / 2) * σ ^ 2 := mul_le_mul_of_nonneg_left he_var_int hcoeff_nn
      _ = (γ k) ^ 2 * L * σ ^ 2 / 2 := by ring
  linarith

/-- General expected discrete Lyapunov descent lemma for `SF-SGD` covering both active (`m₀ ≤ k`)
and inactive (`k < m₀`) phases. -/
theorem sfsgd_lyapunov_descent_general {L β σ : ℝ} {f : E → ℝ} {gradOracle : E → Ξ → E}
    {ζ : ℕ → Ω → Ξ} {γ c : ℕ → ℝ} {m₀ : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, 0 < γ j) (hγ_le : ∀ j : ℕ, γ j ≤ 1 / L)
    (hγ_mono : Monotone γ)
    (hc_lt : ∀ j : ℕ, j < m₀ → c j = 1)
    (hc_ge : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀))
    (f_star : ℝ) (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) (k : ℕ) :
    (m₀ ≤ k →
      ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ (k + 1) ω ∂ℙ -
          ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ k ω ∂ℙ ≤
        -(γ k * (1 - β) / 2) *
            ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 ∂ℙ +
          (γ k * σ ^ 2 / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2)) ∧
    (k < m₀ →
      ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ (k + 1) ω ∂ℙ -
          ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γ c ζ m₀ k ω ∂ℙ ≤
        -(γ k / 2) * ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 ∂ℙ +
          ((γ k) ^ 2 * L * σ ^ 2 / 2)) :=
  ⟨fun hk ↦ sfsgd_lyapunov_descent_general_of_ge hf hL hβ₀ hβ₁ hγ_pos hγ_le hγ_mono hc_ge
      hc_anti hk f_star hseq x₀,
   fun hk ↦ sfsgd_lyapunov_descent_general_of_lt hf hL hγ_pos hγ_le hc_lt hk f_star hseq x₀⟩

/-- Active-phase (`inactivePhaseEnd β C Tw ≤ k`) expected discrete Lyapunov descent for `SF-SGD`
with warmup learning rates `warmupLr γ₀ Tw` and decoupled averaging rates
`avgRate (warmupLr γ₀ Tw) β C`. -/
theorem sfsgd_lyapunov_descent_of_ge {L γ₀ β C σ : ℝ} {Tw k : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ 1 / L)
    (hTw : 1 ≤ Tw) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hk : inactivePhaseEnd β C Tw ≤ k) (f_star : ℝ)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
        (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) (k + 1) ω ∂ℙ -
      ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
        (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) k ω ∂ℙ ≤
      -(warmupLr γ₀ Tw k * (1 - β) / 2) *
          ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β (warmupLr γ₀ Tw)
            (avgRate (warmupLr γ₀ Tw) β C) ζ ω k)‖ ^ 2 ∂ℙ +
        (warmupLr γ₀ Tw k * σ ^ 2 / 2) *
          (β * (1 + warmupLr γ₀ Tw k * L * (1 - β)) * avgRate (warmupLr γ₀ Tw) β C k +
            warmupLr γ₀ Tw k * L * (1 - β) ^ 2) :=
  sfsgd_lyapunov_descent_general_of_ge hf hL hβ₀ hβ₁
    (warmupLr_pos hγ₀_pos hTw) (fun j ↦ (warmupLr_le hγ₀_pos.le Tw j).trans hγ₀_le)
    (warmupLr_monotone hγ₀_pos.le Tw)
    (fun j hj ↦ ⟨avgRate_nonneg _ hβ₁ hC j,
      avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le hγ₀_pos hTw hβ₁ hC hj⟩)
    ((antitone_avgRate_warmupLr hγ₀_pos hTw hβ₁ hC).antitoneOn _) hk f_star hseq x₀

/-- Inactive-phase (`k < inactivePhaseEnd β C Tw`) expected discrete Lyapunov descent for `SF-SGD`
with warmup learning rates `warmupLr γ₀ Tw` and decoupled averaging rates
`avgRate (warmupLr γ₀ Tw) β C`. -/
theorem sfsgd_lyapunov_descent_of_lt {L γ₀ β C σ : ℝ} {Tw k : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ 1 / L)
    (hTw : 1 ≤ Tw) (hβ₁ : β < 1) (hC : 0 < C)
    (hk : k < inactivePhaseEnd β C Tw) (f_star : ℝ)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
        (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) (k + 1) ω ∂ℙ -
      ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
        (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) k ω ∂ℙ ≤
      -(warmupLr γ₀ Tw k / 2) *
          ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β (warmupLr γ₀ Tw)
            (avgRate (warmupLr γ₀ Tw) β C) ζ ω k)‖ ^ 2 ∂ℙ +
        ((warmupLr γ₀ Tw k) ^ 2 * L * σ ^ 2 / 2) :=
  sfsgd_lyapunov_descent_general_of_lt hf hL
    (warmupLr_pos hγ₀_pos hTw) (fun j ↦ (warmupLr_le hγ₀_pos.le Tw j).trans hγ₀_le)
    (fun _j hj ↦ avgRate_warmupLr_eq_one_of_lt_inactivePhaseEnd hγ₀_pos hTw hβ₁ hC hj)
    hk f_star hseq x₀

/-- Expected discrete Lyapunov descent lemma for `SF-SGD` under the warmup learning-rate schedule
`warmupLr γ₀ Tw` and decoupled averaging schedule `avgRate (warmupLr γ₀ Tw) β C`. -/
theorem sfsgd_lyapunov_descent {L γ₀ β C σ : ℝ} {Tw : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ 1 / L)
    (hTw : 1 ≤ Tw) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (f_star : ℝ) (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) (k : ℕ) :
    (inactivePhaseEnd β C Tw ≤ k →
      ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
          (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) (k + 1) ω ∂ℙ -
        ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
          (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) k ω ∂ℙ ≤
        -(warmupLr γ₀ Tw k * (1 - β) / 2) *
            ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β (warmupLr γ₀ Tw)
              (avgRate (warmupLr γ₀ Tw) β C) ζ ω k)‖ ^ 2 ∂ℙ +
          (warmupLr γ₀ Tw k * σ ^ 2 / 2) *
            (β * (1 + warmupLr γ₀ Tw k * L * (1 - β)) * avgRate (warmupLr γ₀ Tw) β C k +
              warmupLr γ₀ Tw k * L * (1 - β) ^ 2)) ∧
    (k < inactivePhaseEnd β C Tw →
      ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
          (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) (k + 1) ω ∂ℙ -
        ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ (warmupLr γ₀ Tw)
          (avgRate (warmupLr γ₀ Tw) β C) ζ (inactivePhaseEnd β C Tw) k ω ∂ℙ ≤
        -(warmupLr γ₀ Tw k / 2) *
            ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β (warmupLr γ₀ Tw)
              (avgRate (warmupLr γ₀ Tw) β C) ζ ω k)‖ ^ 2 ∂ℙ +
          ((warmupLr γ₀ Tw k) ^ 2 * L * σ ^ 2 / 2)) :=
  ⟨fun hk ↦ sfsgd_lyapunov_descent_of_ge hf hL hγ₀_pos hγ₀_le hTw hβ₀ hβ₁ hC hk f_star hseq x₀,
   fun hk ↦ sfsgd_lyapunov_descent_of_lt hf hL hγ₀_pos hγ₀_le hTw hβ₁ hC hk f_star hseq x₀⟩

end ExpectedDescent

end Papers.arxiv_2607_09167

end
