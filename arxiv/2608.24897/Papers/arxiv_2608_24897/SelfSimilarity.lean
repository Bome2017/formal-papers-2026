module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_24897.DigitalGenus
public import Papers.arxiv_2608_24897.Model
public import Papers.arxiv_2608_24897.Multifractal
public import Papers.arxiv_2608_24897.TransferOperator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.VecNotation

/-!
# Width-Dial Self-Similarity, Standardized Thresholds, and Non-Collapse

Formalizes Section V.B, Figures 1, 3, and 4, and the smoothing non-commutativity remark of
Section VI of `arXiv:2608.24897v1` under standard Lean axioms:

1. **Transfer-operator Euler density & permutation invariance**: `transferEulerDensity` and
   invariance of `logLaw`, `psi1`, `psi2`, `phiAll`, `tailSmooth`, `pairFunctional`,
   `plaquetteFunctional`, and `transferEulerDensity` under any `e : β₁ ≃ β₂`.
2. **Affine scale–shift equivariance**: equivariance of `pairAvg (logLaw ...)`, `tailSmooth`,
   `pairFunctional`, `plaquetteFunctional`, and `transferEulerDensity` under `c_i = s + a u_i`.
3. **Log-density moments & standardized threshold**: `incrementMean`, `incrementVar`,
   `integral_cascadeLogDensity_eq`, `variance_cascadeLogDensity_eq`, `stdThreshold`, and affine
   invariance of standardized Euler density curves.
4. **Geometric weight ladder & exact width-dial self-similarity**: `geometricWeights`,
   `geometricLogInc`, `geometricWeights2D`, `Δα = (n - 1) |log_b r|`, linear scaling of
   `√(j Var(c))` with `Δα`, exact `r`-invariance of standardized curves, and `r`-invariant
   positive-threshold image, `sSup`, and `sInf`.
5. **Non-collapse, benchmarks & smoothing non-commutativity**: `skewedWeights` (`1/4 ≠ 1/6`),
   `narrowBenchWeights`/`wideBenchWeights`, `exp(∑ K_i Γ_i) < ∑ K_i exp(Γ_i)`, and direct
   excursion-set `eulerDensity` self-similarity, non-collapse, and Fig. 3 joint instantiation.

## Source correspondence
- `paper1_letter.tex`: Eq. `\eqref{eq:cubchi}`,
  , , , ,
  .

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_24897

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

section TransferEulerAndPermutationInvariance

/-- Transfer-operator cubical Euler density `χ_j / A = p_1 - 2 p_E + p_F` at threshold `ν`. -/
def transferEulerDensity {β : Type*} [Fintype β] [Nonempty β] (c : β → ℝ) (j : ℕ) (ν : ℝ) : ℝ :=
  pairAvg (logLaw c j) (thresholdTest ν) -
    2 * pairFunctional 2 c j (thresholdTest ν) + plaquetteFunctional c j (thresholdTest ν)
theorem transferEulerDensity_def {β : Type*} [Fintype β] [Nonempty β]
    (c : β → ℝ) (j : ℕ) (ν : ℝ) :
    transferEulerDensity c j ν = pairAvg (logLaw c j) (thresholdTest ν) -
      2 * pairFunctional 2 c j (thresholdTest ν) + plaquetteFunctional c j (thresholdTest ν) := by
  rw [transferEulerDensity]

@[simp]
theorem transferEulerDensity_zero {β : Type*} [Fintype β] [Nonempty β] (c : β → ℝ) (ν : ℝ) :
    transferEulerDensity c 0 ν = thresholdTest ν 0 := by
  have hp0 : plaquetteFunctional c 0 (thresholdTest ν) = 0 := rfl
  rw [transferEulerDensity_def, hp0]; simp [pairFunctional_def]

/-- Branch-label relabeling invariance of `transferOp`, `logLaw`, and topological functionals. -/
theorem transferOp_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [Nonempty β₁] [Nonempty β₂] (e : β₁ ≃ β₂) (c : β₂ → ℝ) (P : PMF ℝ) :
    transferOp (c ∘ e) P = transferOp c P := by
  ext x; rw [transferOp_apply, transferOp_apply, Fintype.card_congr e]
  simp only [Function.comp_apply]; rw [Equiv.sum_comp e (fun i ↦ P (x - c i))]
theorem logLaw_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [Nonempty β₁] [Nonempty β₂] (e : β₁ ≃ β₂) (c : β₂ → ℝ) (j : ℕ) :
    logLaw (c ∘ e) j = logLaw c j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [logLaw_succ, ih, transferOp_comp_equiv e c]
theorem psi1_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (c : β₂ → ℝ) (ϕ : ℝ → ℝ) : psi1 (c ∘ e) ϕ = psi1 c ϕ := by
  ext x; simp only [psi1_def, Function.comp_apply, Fintype.card_congr e]
  rw [Equiv.sum_comp e fun i ↦ ϕ (x + c i)]
theorem psi2_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (c : β₂ → ℝ) (ϕ : ℝ → ℝ) : psi2 (c ∘ e) ϕ = psi2 c ϕ := by
  ext x; simp only [psi2_def, Function.comp_apply, Fintype.card_congr e]
  rw [(Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e fun i' ↦ ϕ (x + c (e i)) * ϕ (x + c i')
      ).trans (Equiv.sum_comp e fun i ↦ ∑ i' : β₂, ϕ (x + c i) * ϕ (x + c i')),
    Equiv.sum_comp e fun i ↦ ϕ (x + c i) * ϕ (x + c i)]
theorem phiAll_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (c : β₂ → ℝ) (ϕ : ℝ → ℝ) : phiAll (c ∘ e) ϕ = phiAll c ϕ := by
  ext x; simp only [phiAll_def, Function.comp_apply]; exact Equiv.prod_comp e fun i ↦ ϕ (x + c i)
theorem tailSmooth_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [Nonempty β₁] [Nonempty β₂] (e : β₁ ≃ β₂) (c : β₂ → ℝ) (m : ℕ) (ϕ : ℝ → ℝ) :
    tailSmooth (c ∘ e) m ϕ = tailSmooth c m ϕ := by
  ext x; rw [tailSmooth_def, tailSmooth_def, logLaw_comp_equiv e c m]
theorem pairFunctional_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [Nonempty β₁] [Nonempty β₂] (e : β₁ ≃ β₂) (b : ℕ) (c : β₂ → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairFunctional b (c ∘ e) j ϕ = pairFunctional b c j ϕ := by
  simp only [pairFunctional_def, logLaw_comp_equiv, psi2_comp_equiv, tailSmooth_comp_equiv]
theorem plaquetteFunctional_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [Nonempty β₁] [Nonempty β₂] (e : β₁ ≃ β₂) (c : β₂ → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    plaquetteFunctional (c ∘ e) j ϕ = plaquetteFunctional c j ϕ := by
  induction j generalizing ϕ with
  | zero => rfl
  | succ j ih =>
    rcases j with _ | m
    · rw [plaquetteFunctional_one, plaquetteFunctional_one, logLaw_comp_equiv, phiAll_comp_equiv]
    · simp only [plaquetteFunctional_succ_succ, logLaw_comp_equiv, phiAll_comp_equiv,
        pairFunctional_comp_equiv, psi2_comp_equiv, psi1_comp_equiv, ih]
theorem transferEulerDensity_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [Nonempty β₁] [Nonempty β₂] (e : β₁ ≃ β₂) (c : β₂ → ℝ) (j : ℕ) (ν : ℝ) :
    transferEulerDensity (c ∘ e) j ν = transferEulerDensity c j ν := by
  rw [transferEulerDensity_def, transferEulerDensity_def, logLaw_comp_equiv,
    pairFunctional_comp_equiv, plaquetteFunctional_comp_equiv]

end TransferEulerAndPermutationInvariance

section AffineEquivariance

variable {β : Type*} [Fintype β]

/-- Affine equivariance of `psi1`, `psi2`, and `phiAll` under `c_i = s + a u_i`. -/
theorem psi1_affine (u : β → ℝ) (s a x₀ : ℝ) (k : ℕ) (ϕ : ℝ → ℝ) (y : ℝ) :
    psi1 (fun i ↦ s + a * u i) ϕ (x₀ + (k : ℝ) * s + a * y) =
      psi1 u (fun z ↦ ϕ (x₀ + ((k + 1 : ℕ) : ℝ) * s + a * z)) y := by
  simp only [psi1_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring_nf
theorem psi2_affine (u : β → ℝ) (s a x₀ : ℝ) (k : ℕ) (ϕ : ℝ → ℝ) (y : ℝ) :
    psi2 (fun i ↦ s + a * u i) ϕ (x₀ + (k : ℝ) * s + a * y) =
      psi2 u (fun z ↦ ϕ (x₀ + ((k + 1 : ℕ) : ℝ) * s + a * z)) y := by
  simp only [psi2_def]; simp_rw [show ∀ i : β, x₀ + (k : ℝ) * s + a * y + (s + a * u i) =
    x₀ + ((k + 1 : ℕ) : ℝ) * s + a * (y + u i) from fun _ ↦ by
      rw [Nat.cast_add, Nat.cast_one]; ring]
theorem phiAll_affine (u : β → ℝ) (s a x₀ : ℝ) (k : ℕ) (ϕ : ℝ → ℝ) (y : ℝ) :
    phiAll (fun i ↦ s + a * u i) ϕ (x₀ + (k : ℝ) * s + a * y) =
      phiAll u (fun z ↦ ϕ (x₀ + ((k + 1 : ℕ) : ℝ) * s + a * z)) y := by
  simp only [phiAll_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring_nf

variable [Nonempty β]

/-- Affine equivariance of `pairAvg (logLaw c j) ϕ`, `tailSmooth`, `pairFunctional`,
and `plaquetteFunctional`. -/
theorem pairAvg_logLaw_affine (u : β → ℝ) (s a : ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairAvg (logLaw (fun i ↦ s + a * u i) j) ϕ =
      pairAvg (logLaw u j) (fun y ↦ ϕ ((j : ℝ) * s + a * y)) := by
  rw [pairAvg_logLaw_eq_avg, pairAvg_logLaw_eq_avg]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
theorem tailSmooth_affine (u : β → ℝ) (s a x₀ : ℝ) (k m : ℕ) (ϕ : ℝ → ℝ) (y : ℝ) :
    tailSmooth (fun i ↦ s + a * u i) m ϕ (x₀ + (k : ℝ) * s + a * y) =
      tailSmooth u m (fun z ↦ ϕ (x₀ + ((k + m : ℕ) : ℝ) * s + a * z)) y := by
  rw [tailSmooth_def, tailSmooth_def, pairAvg_logLaw_affine]; congr 1; ext z
  rw [Nat.cast_add]; ring_nf
theorem pairFunctional_affine (b : ℕ) (u : β → ℝ) (s a : ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairFunctional b (fun i ↦ s + a * u i) j ϕ =
      pairFunctional b u j (fun y ↦ ϕ ((j : ℝ) * s + a * y)) := by
  rw [pairFunctional_def, pairFunctional_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k < j := Finset.mem_range.mp hk
  congr 1; rw [pairAvg_logLaw_affine]; congr 1; ext y
  rw [show (k : ℝ) * s + a * y = 0 + (k : ℝ) * s + a * y by ring, psi2_affine]; congr 1; ext z
  rw [tailSmooth_affine, show k + 1 + (j - 1 - k) = j by omega, zero_add]
theorem plaquetteFunctional_affine (u : β → ℝ) (s a : ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    plaquetteFunctional (fun i ↦ s + a * u i) j ϕ =
      plaquetteFunctional u j (fun y ↦ ϕ ((j : ℝ) * s + a * y)) := by
  induction j generalizing ϕ with
  | zero => rfl
  | succ j ih =>
    rcases j with _ | m
    · rw [plaquetteFunctional_one, plaquetteFunctional_one, pairAvg_logLaw_affine]
      congr 1; ext y; simpa using phiAll_affine u s a 0 0 ϕ y
    · rw [plaquetteFunctional_succ_succ, plaquetteFunctional_succ_succ]
      have hm : m + 1 + 1 = m + 2 := rfl
      have hpa : (fun y ↦ phiAll (fun i ↦ s + a * u i) ϕ (((m + 1 : ℕ) : ℝ) * s + a * y)) =
          phiAll u (fun z ↦ ϕ (((m + 2 : ℕ) : ℝ) * s + a * z)) :=
        funext fun y ↦ by simpa [hm] using phiAll_affine u s a 0 (m + 1) ϕ y
      have hp2 : (fun y ↦ psi2 (fun i ↦ s + a * u i) ϕ (((m + 1 : ℕ) : ℝ) * s + a * y)) =
          psi2 u (fun z ↦ ϕ (((m + 2 : ℕ) : ℝ) * s + a * z)) :=
        funext fun y ↦ by simpa [hm] using psi2_affine u s a 0 (m + 1) ϕ y
      have hp1 : (fun y ↦ psi1 (fun i ↦ s + a * u i) ϕ (((m + 1 : ℕ) : ℝ) * s + a * y)) =
          psi1 u (fun z ↦ ϕ (((m + 2 : ℕ) : ℝ) * s + a * z)) :=
        funext fun y ↦ by simpa [hm] using psi1_affine u s a 0 (m + 1) ϕ y
      rw [pairAvg_logLaw_affine, hpa, pairFunctional_affine, hp2, ih, hp1]

private lemma thresholdTest_affine_shift {a : ℝ} (ha : 0 < a) (shift ν' y : ℝ) :
    thresholdTest (Real.exp (shift + a * Real.log ν')) (shift + a * y) = thresholdTest ν' y := by
  simp [thresholdTest_def, Real.log_exp, add_lt_add_iff_left, mul_lt_mul_iff_right₀ ha]

/-- Affine scale–shift invariance of `p_1`, `p_E`, `p_F`, and `transferEulerDensity`. -/
theorem pairAvg_logLaw_thresholdTest_affine (u : β → ℝ) (s : ℝ) {a : ℝ} (ha : 0 < a)
    (j : ℕ) (ν' : ℝ) :
    pairAvg (logLaw (fun i ↦ s + a * u i) j)
        (thresholdTest (Real.exp ((j : ℝ) * s + a * Real.log ν'))) =
      pairAvg (logLaw u j) (thresholdTest ν') := by
  rw [pairAvg_logLaw_affine]; congr 1; ext y; exact thresholdTest_affine_shift ha _ ν' y
theorem pairFunctional_thresholdTest_affine (b : ℕ) (u : β → ℝ) (s : ℝ) {a : ℝ} (ha : 0 < a)
    (j : ℕ) (ν' : ℝ) :
    pairFunctional b (fun i ↦ s + a * u i) j
        (thresholdTest (Real.exp ((j : ℝ) * s + a * Real.log ν'))) =
      pairFunctional b u j (thresholdTest ν') := by
  rw [pairFunctional_affine]; congr 1; ext y; exact thresholdTest_affine_shift ha _ ν' y
theorem plaquetteFunctional_thresholdTest_affine (u : β → ℝ) (s : ℝ) {a : ℝ} (ha : 0 < a)
    (j : ℕ) (ν' : ℝ) :
    plaquetteFunctional (fun i ↦ s + a * u i) j
        (thresholdTest (Real.exp ((j : ℝ) * s + a * Real.log ν'))) =
      plaquetteFunctional u j (thresholdTest ν') := by
  rw [plaquetteFunctional_affine]; congr 1; ext y; exact thresholdTest_affine_shift ha _ ν' y
theorem transferEulerDensity_affine (u : β → ℝ) (s : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) (ν' : ℝ) :
    transferEulerDensity (fun i ↦ s + a * u i) j (Real.exp ((j : ℝ) * s + a * Real.log ν')) =
      transferEulerDensity u j ν' := by
  rw [transferEulerDensity_def, transferEulerDensity_def,
    pairAvg_logLaw_thresholdTest_affine u s ha j ν',
    pairFunctional_thresholdTest_affine 2 u s ha j ν',
    plaquetteFunctional_thresholdTest_affine u s ha j ν']

end AffineEquivariance

section MeanVarianceAndStandardization

/-- Uniform single-level log-increment mean `⟨c⟩ = n⁻¹ ∑_i c_i`. -/
def incrementMean {β : Type*} [Fintype β] (c : β → ℝ) : ℝ :=
  (Fintype.card β : ℝ)⁻¹ * ∑ i : β, c i
theorem incrementMean_def {β : Type*} [Fintype β] (c : β → ℝ) :
    incrementMean c = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, c i := by rw [incrementMean]

/-- Uniform single-level log-increment variance `Var(c) = n⁻¹ ∑_i (c_i - ⟨c⟩)^2`. -/
def incrementVar {β : Type*} [Fintype β] (c : β → ℝ) : ℝ :=
  (Fintype.card β : ℝ)⁻¹ * ∑ i : β, (c i - incrementMean c) ^ 2
theorem incrementVar_def {β : Type*} [Fintype β] (c : β → ℝ) :
    incrementVar c = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, (c i - incrementMean c) ^ 2 := by
  rw [incrementVar]

@[simp] theorem incrementMean_const {β : Type*} [Fintype β] [Nonempty β] (a : ℝ) :
    incrementMean (fun _ : β ↦ a) = a := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [incrementMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hβ]

@[simp] theorem incrementVar_const {β : Type*} [Fintype β] (a : ℝ) :
    incrementVar (fun _ : β ↦ a) = 0 := by
  rcases isEmpty_or_nonempty β with _ | _ <;> simp [incrementVar_def, Fintype.card_eq_zero]

/-- Relabeling invariance and affine laws for `incrementMean` and `incrementVar`. -/
theorem incrementMean_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (c : β₂ → ℝ) : incrementMean (c ∘ e) = incrementMean c := by
  rw [incrementMean_def, incrementMean_def, Fintype.card_congr e, ← Equiv.sum_comp e c]; rfl
theorem incrementVar_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (c : β₂ → ℝ) : incrementVar (c ∘ e) = incrementVar c := by
  rw [incrementVar_def, incrementVar_def, Fintype.card_congr e, incrementMean_comp_equiv e c]
  simp only [Function.comp_apply]; rw [Equiv.sum_comp e fun i ↦ (c i - incrementMean c) ^ 2]
theorem incrementMean_affine {β : Type*} [Fintype β] [Nonempty β] (u : β → ℝ) (s a : ℝ) :
    incrementMean (fun i ↦ s + a * u i) = s + a * incrementMean u := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [incrementMean_def, incrementMean_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, mul_add]; field_simp [hβ]
theorem incrementVar_affine {β : Type*} [Fintype β] [Nonempty β] (u : β → ℝ) (s a : ℝ) :
    incrementVar (fun i ↦ s + a * u i) = a ^ 2 * incrementVar u := by
  rw [incrementVar_def, incrementVar_def, incrementMean_affine]
  have hsq : ∑ i : β, (s + a * u i - (s + a * incrementMean u)) ^ 2 =
      a ^ 2 * ∑ i : β, (u i - incrementMean u) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq]; ring

theorem incrementVar_nonneg {β : Type*} [Fintype β] (c : β → ℝ) : 0 ≤ incrementVar c := by
  rw [incrementVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem incrementVar_pos_of_ne {β : Type*} [Fintype β] {c : β → ℝ}
    (hnc : ∃ i₁ i₂ : β, c i₁ ≠ c i₂) : 0 < incrementVar c := by
  rcases hnc with ⟨i₁, i₂, hne⟩; have _ : Nonempty β := ⟨i₁⟩
  rw [incrementVar_def]; refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  obtain ⟨k₀, hk₀⟩ : ∃ k : β, c k ≠ incrementMean c := by
    by_contra! hall; exact hne ((hall i₁).trans (hall i₂).symm)
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (c i - incrementMean c))
    ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀)⟩

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂)
    {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) : ∫ ω, g (f ω) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg), hf.map_eq]
private lemma integrable_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂)
    {g : Ω₂ → ℝ} (hg : Integrable g μ₂) : Integrable (fun ω ↦ g (f ω)) μ₁ :=
  (integrable_map_measure (hf.map_eq.symm ▸ hg.aestronglyMeasurable) hf.measurable.aemeasurable
    ).mp (hf.map_eq.symm ▸ hg)
private lemma memLp_two_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂)
    {g : Ω₂ → ℝ} (hg : MemLp g 2 μ₂) : MemLp (fun ω ↦ g (f ω)) 2 μ₁ := by
  have hae : AEStronglyMeasurable (fun ω ↦ g (f ω)) μ₁ :=
    (hf.map_eq ▸ hg.aestronglyMeasurable).comp_measurable hf.measurable
  rw [memLp_two_iff_integrable_sq hae]
  exact integrable_comp_mp hf ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)
private lemma variance_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂)
    {g : Ω₂ → ℝ} (hgm : Measurable g) : Var[fun ω ↦ g (f ω); μ₁] = Var[g; μ₂] := by
  have hae : AEMeasurable (fun ω ↦ g (f ω)) μ₁ := (hgm.comp hf.measurable).aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hae,
    ProbabilityTheory.variance_eq_integral hgm.aemeasurable,
    integral_comp_mp hf hgm.aestronglyMeasurable]
  exact integral_comp_mp hf ((hgm.sub measurable_const).pow_const 2).aestronglyMeasurable

section CascadeLogMoments

open PaperLib.ProbabilityTheory

variable {β : Type*} [Fintype β]

/-- `cascadeLogDensity p j u` belongs to `L^2` and is integrable under `cascadePermMeasure β`. -/
theorem memLp_two_cascadeLogDensity (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    MemLp (cascadeLogDensity p j u) 2 (cascadePermMeasure β) := by
  induction j with
  | zero =>
    rw [show cascadeLogDensity p 0 u = fun _ ↦ 0 from
      funext fun _ ↦ by simp [cascadeLogDensity_def]]
    exact memLp_const 0
  | succ j ih =>
    rw [show cascadeLogDensity p (j + 1) u =
        (fun ω ↦ Real.log ((Fintype.card β : ℝ) * cascadePermWeight p (u 0) (ω []))) +
          (fun ω ↦ cascadeLogDensity p j (fun r ↦ u r.succ) (subtreeShift [u 0] ω)) from
        funext (cascadeLogDensity_succ p j u), cascadePermMeasure_def]
    exact MemLp.add
      (memLp_two_comp_mp (measurePreserving_eval_treeProductMeasure β (uniformPermMeasure β) [])
        (MemLp.of_discrete (f := fun σ : Equiv.Perm β ↦
          Real.log ((Fintype.card β : ℝ) * cascadePermWeight p (u 0) σ))
          (μ := uniformPermMeasure β)))
      (memLp_two_comp_mp (measurePreserving_subtreeShift (uniformPermMeasure β) [u 0])
        (ih fun r ↦ u r.succ))
theorem integrable_cascadeLogDensity (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Integrable (cascadeLogDensity p j u) (cascadePermMeasure β) :=
  (memLp_two_cascadeLogDensity p j u).integrable one_le_two

/-- Exact expectation `𝔼[ln ρ] = j ⟨c⟩` of the level-`j` log-density along word `u`. -/
theorem integral_cascadeLogDensity_eq (p : β → ℝ) (j : ℕ) (u : Fin j → β) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ ω, cascadeLogDensity p j u ω ∂(cascadePermMeasure β) =
      (j : ℝ) * incrementMean (fun i ↦ Real.log ((Fintype.card β : ℝ) * p i)) := by
  let c : β → ℝ := fun i ↦ Real.log ((Fintype.card β : ℝ) * p i)
  let pref : Fin j → List β := fun r ↦ List.ofFn fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩
  let mp := fun r : Fin j ↦
    measurePreserving_eval_treeProductMeasure β (uniformPermMeasure β) (pref r)
  have hfun : cascadeLogDensity p j u = fun ω ↦ ∑ r : Fin j, c (ω (pref r) (u r)) :=
    funext fun ω ↦ by rw [cascadeLogDensity_def]; rfl
  rw [hfun, integral_finsetSum Finset.univ fun r _ ↦ cascadePermMeasure_def β ▸
    integrable_comp_mp (mp r) (Integrable.of_finite (f := fun σ ↦ c (σ (u r))))]
  have hterm : ∀ r : Fin j, ∫ ω, c (ω (pref r) (u r)) ∂(cascadePermMeasure β) =
      incrementMean c := fun r ↦ by
    rw [cascadePermMeasure_def, integral_comp_mp (mp r)
      (measurable_of_finite (fun σ : Equiv.Perm β ↦ c (σ (u r)))).aestronglyMeasurable,
      integral_uniformPermMeasure_eval (u r) c, incrementMean_def]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

/-- Exact variance `Var(ln ρ) = j Var(c)` of the level-`j` log-density along word `u`. -/
theorem variance_cascadeLogDensity_eq (p : β → ℝ) (j : ℕ) (u : Fin j → β) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Var[cascadeLogDensity p j u; cascadePermMeasure β] =
      (j : ℝ) * incrementVar (fun i ↦ Real.log ((Fintype.card β : ℝ) * p i)) := by
  let c : β → ℝ := fun i ↦ Real.log ((Fintype.card β : ℝ) * p i)
  induction j with
  | zero =>
    rw [show cascadeLogDensity p 0 u = (0 : (List β → Equiv.Perm β) → ℝ) from
      funext fun _ ↦ by simp [cascadeLogDensity_def], ProbabilityTheory.variance_zero]; simp
  | succ j ih =>
    let g₀ : Equiv.Perm β → ℝ := fun σ ↦ c (σ (u 0))
    let f₀ : (List β → Equiv.Perm β) → ℝ := cascadeLogDensity p j (fun r ↦ u r.succ)
    have hg₀m : Measurable g₀ := measurable_of_finite g₀
    have hf₀m : Measurable f₀ := measurable_cascadeLogDensity p j (fun r ↦ u r.succ)
    let mp0 := measurePreserving_eval_treeProductMeasure β (uniformPermMeasure β) []
    let mpS := measurePreserving_subtreeShift (uniformPermMeasure β) [u 0]
    let X : (List β → Equiv.Perm β) → ℝ := fun ω ↦ g₀ (ω [])
    let Y : (List β → Equiv.Perm β) → ℝ := fun ω ↦ f₀ (subtreeShift [u 0] ω)
    have hX2 : MemLp X 2 (cascadePermMeasure β) :=
      (cascadePermMeasure_def β).symm ▸ memLp_two_comp_mp mp0 .of_discrete
    have hY2 : MemLp Y 2 (cascadePermMeasure β) :=
      (cascadePermMeasure_def β).symm ▸ memLp_two_comp_mp mpS (memLp_two_cascadeLogDensity p j _)
    have hVX : Var[X; cascadePermMeasure β] = incrementVar c := by
      rw [cascadePermMeasure_def, variance_comp_mp mp0 hg₀m,
        variance_eq_integral hg₀m.aemeasurable,
        show ∫ σ, g₀ σ ∂(uniformPermMeasure β) = incrementMean c from
          by rw [integral_uniformPermMeasure_eval (u 0) c, incrementMean_def],
        integral_uniformPermMeasure_eval (u 0) fun i ↦ (c i - incrementMean c) ^ 2,
        incrementVar_def]
    have hVY : Var[Y; cascadePermMeasure β] = (j : ℝ) * incrementVar c := by
      rw [cascadePermMeasure_def, variance_comp_mp mpS hf₀m]; exact ih (fun r ↦ u r.succ)
    have hadd : cascadeLogDensity p (j + 1) u = fun ω ↦ X ω + Y ω := funext fun ω ↦ by
      rw [cascadeLogDensity_succ]; simp [X, Y, g₀, f₀, c, cascadePermWeight_apply]
    have hInd : IndepFun X Y (cascadePermMeasure β) := (cascadePermMeasure_def β).symm ▸
      indepFun_eval_nil_subtreeShift_singleton (uniformPermMeasure β) hg₀m hf₀m _
    rw [hadd, IndepFun.variance_fun_add hX2 hY2 hInd, hVX, hVY, Nat.cast_succ]; ring

end CascadeLogMoments

/-- Standardized threshold `ν(νhat) = exp(j ⟨c⟩ + √(j Var(c)) νhat)`. -/
def stdThreshold {β : Type*} [Fintype β] (c : β → ℝ) (j : ℕ) (νhat : ℝ) : ℝ :=
  Real.exp ((j : ℝ) * incrementMean c + Real.sqrt ((j : ℝ) * incrementVar c) * νhat)
theorem stdThreshold_def {β : Type*} [Fintype β] (c : β → ℝ) (j : ℕ) (νhat : ℝ) :
    stdThreshold c j νhat =
      Real.exp ((j : ℝ) * incrementMean c + Real.sqrt ((j : ℝ) * incrementVar c) * νhat) := by
  rw [stdThreshold]
@[simp] theorem stdThreshold_pos {β : Type*} [Fintype β] (c : β → ℝ) (j : ℕ) (νhat : ℝ) :
    0 < stdThreshold c j νhat := by rw [stdThreshold_def]; exact Real.exp_pos _

/-- Relabeling invariance, standardized inversion, and affine law for `stdThreshold`. -/
theorem stdThreshold_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (c : β₂ → ℝ) (j : ℕ) (νhat : ℝ) :
    stdThreshold (c ∘ e) j νhat = stdThreshold c j νhat := by
  rw [stdThreshold_def, stdThreshold_def, incrementMean_comp_equiv, incrementVar_comp_equiv]
theorem stdThreshold_standardized {β : Type*} [Fintype β] {c : β → ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hvar : 0 < incrementVar c) (νhat : ℝ) :
    (Real.log (stdThreshold c j νhat) - (j : ℝ) * incrementMean c) /
        Real.sqrt ((j : ℝ) * incrementVar c) = νhat := by
  have hden : Real.sqrt ((j : ℝ) * incrementVar c) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hj) hvar)).ne'
  rw [stdThreshold_def, Real.log_exp]; field_simp [hden]; ring
theorem stdThreshold_affine {β : Type*} [Fintype β] [Nonempty β]
    (u : β → ℝ) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (νhat : ℝ) :
    stdThreshold (fun i ↦ s + a * u i) j νhat =
      Real.exp ((j : ℝ) * s + a * Real.log (stdThreshold u j νhat)) := by
  rw [stdThreshold_def, stdThreshold_def, incrementMean_affine, incrementVar_affine, Real.log_exp,
    show (j : ℝ) * (a ^ 2 * incrementVar u) = a ^ 2 * ((j : ℝ) * incrementVar u) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]; congr 1; ring

/-- Standardized transfer-operator Euler density is invariant under positive affine rescaling. -/
theorem transferEulerDensity_stdThreshold_affine {β : Type*} [Fintype β] [Nonempty β]
    (u : β → ℝ) (s : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) (νhat : ℝ) :
    transferEulerDensity (fun i ↦ s + a * u i) j
        (stdThreshold (fun i ↦ s + a * u i) j νhat) =
      transferEulerDensity u j (stdThreshold u j νhat) := by
  rw [stdThreshold_affine u s ha.le j νhat]
  exact transferEulerDensity_affine u s ha j (stdThreshold u j νhat)

end MeanVarianceAndStandardization

section GeometricWeightsAndSelfSimilarity

/-- Geometric weight family `p_i = r ^ i / ∑_{k=0}^{n-1} r ^ k` on `Fin n`. -/
def geometricWeights (n : ℕ) (r : ℝ) (i : Fin n) : ℝ := r ^ (i : ℕ) / ∑ k : Fin n, r ^ (k : ℕ)
theorem geometricWeights_def (n : ℕ) (r : ℝ) (i : Fin n) :
    geometricWeights n r i = r ^ (i : ℕ) / ∑ k : Fin n, r ^ (k : ℕ) := by rw [geometricWeights]

/-- Geometric log-density increments `c_i = ln(n p_i)`. -/
def geometricLogInc (n : ℕ) (r : ℝ) (i : Fin n) : ℝ := Real.log ((n : ℝ) * geometricWeights n r i)
theorem geometricLogInc_def (n : ℕ) (r : ℝ) (i : Fin n) :
    geometricLogInc n r i = Real.log ((n : ℝ) * geometricWeights n r i) := by rw [geometricLogInc]

/-- Two-dimensional (`n = 4`) geometric weights on `Fin 2 × Fin 2`. -/
def geometricWeights2D (r : ℝ) : Fin 2 × Fin 2 → ℝ := geometricWeights 4 r ∘ finProdFinEquiv
theorem geometricWeights2D_def (r : ℝ) :
    geometricWeights2D r = geometricWeights 4 r ∘ finProdFinEquiv := by rw [geometricWeights2D]
@[simp] theorem geometricWeights2D_apply (r : ℝ) (p : Fin 2 × Fin 2) :
    geometricWeights2D r p = geometricWeights 4 r (finProdFinEquiv p) := by
  rw [geometricWeights2D_def, Function.comp_apply]

private lemma sum_pow_pos {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    0 < ∑ k : Fin n, r ^ (k : ℕ) :=
  Finset.sum_pos (fun k _ ↦ pow_pos hr (k : ℕ)) Finset.univ_nonempty

/-- Strict positivity and normalization of `geometricWeights n r` and `geometricWeights2D r`. -/
theorem geometricWeights_pos {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) (i : Fin n) :
    0 < geometricWeights n r i := by
  rw [geometricWeights_def]; exact div_pos (pow_pos hr (i : ℕ)) (sum_pow_pos hr)
theorem sum_geometricWeights_eq_one {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    ∑ i : Fin n, geometricWeights n r i = 1 := by
  simp_rw [geometricWeights_def, ← Finset.sum_div]; exact div_self (sum_pow_pos hr).ne'
theorem geometricWeights2D_pos {r : ℝ} (hr : 0 < r) (p : Fin 2 × Fin 2) :
    0 < geometricWeights2D r p := geometricWeights_pos hr (finProdFinEquiv p)
theorem sum_geometricWeights2D_eq_one {r : ℝ} (hr : 0 < r) :
    ∑ p : Fin 2 × Fin 2, geometricWeights2D r p = 1 := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  rw [show ∑ p : Fin 2 × Fin 2, geometricWeights2D r p = ∑ i : Fin 4, geometricWeights 4 r i from
    by simp_rw [geometricWeights2D_apply]; exact Equiv.sum_comp e (geometricWeights 4 r)]
  exact sum_geometricWeights_eq_one hr

/-- Equal log-spacing of the geometric family: `c_i = ln(n / ∑ r^k) + (ln r) · i`. -/
theorem geometricLogInc_eq_affine {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) (i : Fin n) :
    geometricLogInc n r i =
      Real.log ((n : ℝ) / ∑ k : Fin n, r ^ (k : ℕ)) + Real.log r * (i : ℝ) := by
  have hq : 0 < (n : ℝ) / ∑ k : Fin n, r ^ (k : ℕ) :=
    div_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sum_pow_pos hr)
  rw [geometricLogInc_def, geometricWeights_def, mul_div_left_comm, mul_comm (r ^ (i : ℕ)),
    Real.log_mul hq.ne' (pow_pos hr (i : ℕ)).ne', Real.log_pow]; ring

/-- Reversal symmetry `p_{n-1-i}(r⁻¹) = p_i(r)` and `c_{n-1-i}(r⁻¹) = c_i(r)`. -/
theorem geometricWeights_inv_rev {n : ℕ} {r : ℝ} (hr : r ≠ 0) (i : Fin n) :
    geometricWeights n r⁻¹ (Fin.rev i) = geometricWeights n r i := by
  have hrev : ∀ k : Fin n, (r⁻¹) ^ (Fin.rev k : ℕ) = (r ^ (n - 1))⁻¹ * r ^ (k : ℕ) := fun k ↦ by
    have hadd : (k : ℕ) + (Fin.rev k : ℕ) = n - 1 := by rw [Fin.val_rev]; omega
    have hmul : r ^ (k : ℕ) * r ^ (Fin.rev k : ℕ) = r ^ (n - 1) := by rw [← pow_add, hadd]
    rw [inv_pow]
    calc (r ^ (Fin.rev k : ℕ))⁻¹ = r ^ (k : ℕ) * (r ^ (k : ℕ) * r ^ (Fin.rev k : ℕ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]
      _ = (r ^ (n - 1))⁻¹ * r ^ (k : ℕ) := by rw [hmul, mul_comm]
  have hsum : ∑ k : Fin n, (r⁻¹) ^ (k : ℕ) = (r ^ (n - 1))⁻¹ * ∑ k : Fin n, r ^ (k : ℕ) := by
    rw [← Equiv.sum_comp Fin.revPerm fun k : Fin n ↦ (r⁻¹) ^ (k : ℕ)]
    simp_rw [Fin.revPerm_apply, hrev, ← Finset.mul_sum]
  rw [geometricWeights_def, geometricWeights_def, hrev i, hsum,
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ hr))]
theorem geometricLogInc_inv_rev {n : ℕ} {r : ℝ} (hr : r ≠ 0) (i : Fin n) :
    geometricLogInc n r⁻¹ (Fin.rev i) = geometricLogInc n r i := by
  rw [geometricLogInc_def, geometricLogInc_def, geometricWeights_inv_rev hr i]

private lemma maxPosWeight_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (p : β₂ → ℝ) : maxPosWeight (p ∘ e) = maxPosWeight p := by
  by_cases hp : ∃ j : β₂, 0 < p j
  · have hp1 : ∃ i : β₁, 0 < (p ∘ e) i := let ⟨j, hj⟩ := hp; ⟨e.symm j, by simpa using hj⟩
    refine le_antisymm ?_ ?_
    · rcases exists_eq_maxPosWeight hp1 with ⟨i, hi, hiEq⟩
      exact hiEq ▸ le_maxPosWeight (show 0 < p (e i) from hi)
    · rcases exists_eq_maxPosWeight hp with ⟨j, hj, hjEq⟩
      exact hjEq ▸ (by simpa using le_maxPosWeight (by simpa using hj : 0 < (p ∘ e) (e.symm j)))
  · have h1 : ¬ (posWeightFinset (p ∘ e)).Nonempty :=
      fun ⟨i, hi⟩ ↦ hp ⟨e i, (mem_posWeightFinset (p := p ∘ e)).mp hi⟩
    have h2 : ¬ (posWeightFinset p).Nonempty := fun ⟨j, hj⟩ ↦ hp ⟨j, mem_posWeightFinset.mp hj⟩
    simp [maxPosWeight_def, h1, h2]

private lemma minPosWeight_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (p : β₂ → ℝ) : minPosWeight (p ∘ e) = minPosWeight p := by
  by_cases hp : ∃ j : β₂, 0 < p j
  · have hp1 : ∃ i : β₁, 0 < (p ∘ e) i := let ⟨j, hj⟩ := hp; ⟨e.symm j, by simpa using hj⟩
    refine le_antisymm ?_ ?_
    · rcases exists_eq_minPosWeight hp with ⟨j, hj, hjEq⟩
      exact hjEq ▸ (by simpa using minPosWeight_le (by simpa using hj : 0 < (p ∘ e) (e.symm j)))
    · rcases exists_eq_minPosWeight hp1 with ⟨i, hi, hiEq⟩
      exact hiEq ▸ minPosWeight_le (show 0 < p (e i) from hi)
  · have h1 : ¬ (posWeightFinset (p ∘ e)).Nonempty :=
      fun ⟨i, hi⟩ ↦ hp ⟨e i, (mem_posWeightFinset (p := p ∘ e)).mp hi⟩
    have h2 : ¬ (posWeightFinset p).Nonempty := fun ⟨j, hj⟩ ↦ hp ⟨j, mem_posWeightFinset.mp hj⟩
    simp [minPosWeight_def, h1, h2]

/-- Relabeling invariance of `spectrumWidth`. -/
theorem spectrumWidth_comp_equiv {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (b : ℝ) (p : β₂ → ℝ) : spectrumWidth b (p ∘ e) = spectrumWidth b p := by
  rw [spectrumWidth_def, spectrumWidth_def, maxPosWeight_comp_equiv, minPosWeight_comp_equiv]

private lemma spectrumWidth_geometricWeights_ge_one (b : ℝ) {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 1 ≤ r) :
    spectrumWidth b (geometricWeights n r) = ((n - 1 : ℕ) : ℝ) * Real.logb b r := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hden : 0 < ∑ k : Fin n, r ^ (k : ℕ) := sum_pow_pos hrpos
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hmax : maxPosWeight (geometricWeights n r) = geometricWeights n r lastIdx := by
    rcases exists_eq_maxPosWeight ⟨(0 : Fin n), geometricWeights_pos hrpos 0⟩ with ⟨i, _, hiEq⟩
    refine le_antisymm (hiEq ▸ ?_) (le_maxPosWeight (geometricWeights_pos hrpos lastIdx))
    rw [geometricWeights_def, geometricWeights_def]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hr (by change (i : ℕ) ≤ n - 1; omega)) hden.le
  have hmin : minPosWeight (geometricWeights n r) = geometricWeights n r 0 := by
    rcases exists_eq_minPosWeight ⟨(0 : Fin n), geometricWeights_pos hrpos 0⟩ with ⟨i, _, hiEq⟩
    refine le_antisymm (minPosWeight_le (geometricWeights_pos hrpos 0)) (hiEq ▸ ?_)
    rw [geometricWeights_def, geometricWeights_def]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr (Nat.zero_le _)) hden.le
  rw [spectrumWidth_def, hmax, hmin, geometricWeights_def, geometricWeights_def,
    div_div_div_cancel_right₀ hden.ne',
    show r ^ (lastIdx : ℕ) / r ^ ((0 : Fin n) : ℕ) = r ^ (n - 1) by simp [lastIdx], Real.logb_pow]

/-- Exact singularity-spectrum width `Δα = (n - 1) |log_b r|` of `geometricWeights n r`. -/
theorem spectrumWidth_geometricWeights {b : ℝ} (hb : 1 < b) {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 < r) :
    spectrumWidth b (geometricWeights n r) = ((n - 1 : ℕ) : ℝ) * |Real.logb b r| := by
  by_cases hr1 : 1 ≤ r
  · rw [spectrumWidth_geometricWeights_ge_one b hr1, abs_of_nonneg (Real.logb_nonneg hb hr1)]
  · have hrlt : r < 1 := lt_of_not_ge hr1
    have hcomp : geometricWeights n r = geometricWeights n r⁻¹ ∘ Fin.revPerm := by
      ext i; simp only [Function.comp_apply, Fin.revPerm_apply]
      exact (geometricWeights_inv_rev hr.ne' i).symm
    rw [hcomp, spectrumWidth_comp_equiv Fin.revPerm,
      spectrumWidth_geometricWeights_ge_one b ((one_le_inv₀ hr).mpr hrlt.le),
      show Real.logb b r = -Real.logb b r⁻¹ by rw [Real.logb_inv, neg_neg], abs_neg,
      abs_of_pos (Real.logb_pos hb ((one_lt_inv₀ hr).mpr hrlt))]

/-- Exact 2D (`n = 4`) geometric singularity-spectrum width `Δα = 3 |log_b r|`. -/
theorem spectrumWidth_geometricWeights2D {b : ℝ} (hb : 1 < b) {r : ℝ} (hr : 0 < r) :
    spectrumWidth b (geometricWeights2D r) = (3 : ℝ) * |Real.logb b r| := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  rw [show geometricWeights2D r = geometricWeights 4 r ∘ e from rfl,
    spectrumWidth_comp_equiv e, spectrumWidth_geometricWeights hb hr]; norm_num

/-- Exact linear scaling of `√(j Var(c))` with `Δα` for `geometricLogInc n r`. -/
theorem sqrt_mul_incrementVar_geometricLogInc {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) (j : ℕ) :
    Real.sqrt ((j : ℝ) * incrementVar (geometricLogInc n r)) =
      (Real.log b / ((n - 1 : ℕ) : ℝ)) *
        Real.sqrt ((j : ℝ) * incrementVar (fun i : Fin n ↦ (i : ℝ))) *
        spectrumWidth b (geometricWeights n r) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [show geometricLogInc n r = fun i : Fin n ↦
      Real.log ((n : ℝ) / ∑ k : Fin n, r ^ (k : ℕ)) + Real.log r * (i : ℝ) from
      funext (geometricLogInc_eq_affine hr), incrementVar_affine,
    spectrumWidth_geometricWeights hb hr,
    show (j : ℝ) * ((Real.log r) ^ 2 * incrementVar (fun i : Fin n ↦ (i : ℝ))) =
      (Real.log r) ^ 2 * ((j : ℝ) * incrementVar (fun i : Fin n ↦ (i : ℝ))) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habs : Real.log b * |Real.logb b r| = |Real.log r| := by
    rw [← Real.log_div_log, abs_div, abs_of_pos hlogb]; field_simp [hlogb.ne']
  rw [← habs]; field_simp [hn1]

/-- Canonical equally-spaced increment vector `i ↦ i` on `Fin n`. -/
def canonicalLadder (n : ℕ) (i : Fin n) : ℝ := (i : ℝ)
theorem canonicalLadder_def (n : ℕ) (i : Fin n) : canonicalLadder n i = (i : ℝ) := by
  rw [canonicalLadder]

/-- Reduction of the standardized geometric Euler density to `canonicalLadder n`. -/
theorem transferEulerDensity_stdThreshold_geometricLogInc_eq_canonical {n : ℕ} [NeZero n]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (j : ℕ) (νhat : ℝ) :
    transferEulerDensity (geometricLogInc n r) j (stdThreshold (geometricLogInc n r) j νhat) =
      transferEulerDensity (canonicalLadder n) j (stdThreshold (canonicalLadder n) j νhat) := by
  have hgt : ∀ {q : ℝ}, 1 < q →
      transferEulerDensity (geometricLogInc n q) j (stdThreshold (geometricLogInc n q) j νhat) =
        transferEulerDensity (canonicalLadder n) j (stdThreshold (canonicalLadder n) j νhat) := by
    intro q hq; rw [show geometricLogInc n q = fun i : Fin n ↦
        Real.log ((n : ℝ) / ∑ k : Fin n, q ^ (k : ℕ)) + Real.log q * canonicalLadder n i from
        funext fun i ↦ by
          rw [canonicalLadder_def, geometricLogInc_eq_affine (zero_lt_one.trans hq)]]
    exact transferEulerDensity_stdThreshold_affine (canonicalLadder n) _ (Real.log_pos hq) j νhat
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · have hcomp : geometricLogInc n r = geometricLogInc n r⁻¹ ∘ Fin.revPerm := funext fun i ↦ by
      simp only [Function.comp_apply, Fin.revPerm_apply]
      exact (geometricLogInc_inv_rev hr0.ne' i).symm
    rw [hcomp, stdThreshold_comp_equiv Fin.revPerm, transferEulerDensity_comp_equiv Fin.revPerm]
    exact hgt ((one_lt_inv₀ hr0).mpr hr_lt)
  · exact hgt hr_gt

/-- **Exact Width-Dial Self-Similarity Theorem**: under standardized threshold `νhat`, the
transfer-operator Euler density of `geometricLogInc n r` is invariant across all `r₁, r₂ > 0`
(`r₁, r₂ ≠ 1`) at every level `j`. -/
theorem transferEulerDensity_stdThreshold_geometricLogInc {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1)
    (j : ℕ) (νhat : ℝ) :
    transferEulerDensity (geometricLogInc n r₁) j (stdThreshold (geometricLogInc n r₁) j νhat) =
      transferEulerDensity (geometricLogInc n r₂) j
        (stdThreshold (geometricLogInc n r₂) j νhat) :=
  (transferEulerDensity_stdThreshold_geometricLogInc_eq_canonical hr₁0 hr₁1 j νhat).trans
    (transferEulerDensity_stdThreshold_geometricLogInc_eq_canonical hr₂0 hr₂1 j νhat).symm

/-- Two-dimensional (`n = 4`) specialization of width-dial self-similarity on `Fin 2 × Fin 2`. -/
theorem transferEulerDensity_stdThreshold_geometricWeights2D
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1)
    (j : ℕ) (νhat : ℝ) :
    let c₁ : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * geometricWeights2D r₁ p)
    let c₂ : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * geometricWeights2D r₂ p)
    transferEulerDensity c₁ j (stdThreshold c₁ j νhat) =
      transferEulerDensity c₂ j (stdThreshold c₂ j νhat) := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  have hc : ∀ r : ℝ, (fun p : Fin 2 × Fin 2 ↦ Real.log (4 * geometricWeights2D r p)) =
      geometricLogInc 4 r ∘ e := fun r ↦ funext fun p ↦ by
    simp [e, geometricLogInc_def, geometricWeights2D_apply]
  dsimp only; rw [hc r₁, hc r₂, stdThreshold_comp_equiv e, stdThreshold_comp_equiv e,
    transferEulerDensity_comp_equiv e, transferEulerDensity_comp_equiv e]
  exact transferEulerDensity_stdThreshold_geometricLogInc hr₁0 hr₁1 hr₂0 hr₂1 j νhat

private lemma pairAvg_logLaw_mem_Icc {β : Type*} [Fintype β] [Nonempty β] (c : β → ℝ) (j : ℕ)
    {ϕ : ℝ → ℝ} (hϕ : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ 1) :
    0 ≤ pairAvg (logLaw c j) ϕ ∧ pairAvg (logLaw c j) ϕ ≤ 1 := by
  rw [pairAvg_logLaw_eq_avg]
  have hc : (0 : ℝ) < (Fintype.card β : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) j
  exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun _ _ ↦ (hϕ _).1),
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ ↦ (hϕ _).2).trans_eq
      (by simp [Finset.sum_const])) (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel₀ hc.ne')⟩

private lemma psi2_mem_Icc {β : Type*} [Fintype β] (c : β → ℝ)
    {ϕ : ℝ → ℝ} (hϕ : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ 1) (x : ℝ) :
    0 ≤ psi2 c ϕ x ∧ psi2 c ϕ x ≤ 1 := by
  classical
  rw [psi2_eq_sum_filter]
  rcases Nat.lt_or_ge (Fintype.card β) 2 with h1 | h2
  · have : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    simp [show ∀ i : β, (Finset.univ.filter fun i' : β ↦ i ≠ i') = ∅ from
      fun i ↦ by ext i'; simp [Subsingleton.elim i i']]
  · have hcard : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast h2
    have hden : (0 : ℝ) < (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    have ht : ∀ i i' : β, 0 ≤ ϕ (x + c i) * ϕ (x + c i') ∧ ϕ (x + c i) * ϕ (x + c i') ≤ 1 :=
      fun i i' ↦ ⟨mul_nonneg (hϕ _).1 (hϕ _).1,
        (mul_le_mul (hϕ _).2 (hϕ _).2 (hϕ _).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hle : ∑ i : β, ∑ i' ∈ Finset.univ.filter (fun i' ↦ i ≠ i'),
        ϕ (x + c i) * ϕ (x + c i') ≤ (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) :=
      (Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun i' _ ↦ (ht i i').2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          show (Finset.univ.filter fun i' : β ↦ i ≠ i') = Finset.univ.erase i by
            ext i'; simp [ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub (by omega), Nat.cast_one])).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    exact ⟨mul_nonneg (inv_nonneg.mpr hden.le)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦ (ht i i').1),
      (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hden.le)).trans_eq
        (inv_mul_cancel₀ hden.ne')⟩

private lemma pairFunctional_two_mem_Icc {β : Type*} [Fintype β] [Nonempty β] (c : β → ℝ) (j : ℕ)
    {ϕ : ℝ → ℝ} (hϕ : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ 1) :
    0 ≤ pairFunctional 2 c j ϕ ∧ pairFunctional 2 c j ϕ ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pairFunctional_def]
  · rw [pairFunctional_two]
    have hden : 0 < (2 : ℝ) ^ j - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have hw : ∀ k : ℕ, 0 ≤ (2 : ℝ) ^ k / ((2 : ℝ) ^ j - 1) :=
      fun k ↦ div_nonneg (pow_nonneg (by norm_num) k) hden.le
    have hterm : ∀ k : ℕ, 0 ≤ pairAvg (logLaw c k) (psi2 c (tailSmooth c (j - 1 - k) ϕ)) ∧
        pairAvg (logLaw c k) (psi2 c (tailSmooth c (j - 1 - k) ϕ)) ≤ 1 := fun k ↦
      pairAvg_logLaw_mem_Icc c k fun x ↦
        psi2_mem_Icc c (fun y ↦ pairAvg_logLaw_mem_Icc c (j - 1 - k) fun a ↦ hϕ (y + a)) x
    exact ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hterm k).1,
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k).2 (hw k)).trans_eq
        (by simpa only [mul_one, ancestralWeight_two] using
          sum_ancestralWeight_eq_one (b := 2) (j := j) (by norm_num) hj)⟩

private lemma plaquetteFunctional_mem_Icc {β : Type*} [Fintype β] [Nonempty β] (c : β → ℝ) (j : ℕ)
    {ϕ : ℝ → ℝ} (hϕ : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ 1) :
    0 ≤ plaquetteFunctional c j ϕ ∧ plaquetteFunctional c j ϕ ≤ 1 := by
  have hphi : ∀ ψ : ℝ → ℝ, (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      ∀ x, 0 ≤ phiAll c ψ x ∧ phiAll c ψ x ≤ 1 := fun ψ hψ x ↦ by
    rw [phiAll_def]; exact ⟨Finset.prod_nonneg fun _ _ ↦ (hψ _).1,
      Finset.prod_le_one₀ (fun _ _ ↦ (hψ _).1) (fun _ _ ↦ (hψ _).2)⟩
  have hpsi1 : ∀ ψ : ℝ → ℝ, (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      ∀ x, 0 ≤ psi1 c ψ x ∧ psi1 c ψ x ≤ 1 := fun ψ hψ x ↦ by
    rw [psi1_def]; have hc : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun _ _ ↦ (hψ _).1),
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ ↦ (hψ _).2).trans_eq (by simp))
        (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel₀ hc.ne')⟩
  induction j generalizing ϕ with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ j ih =>
    rcases j with _ | m
    · rw [plaquetteFunctional_one]; exact pairAvg_logLaw_mem_Icc c 0 (hphi ϕ hϕ)
    · rw [plaquetteFunctional_succ_succ]
      have hden : 0 < (2 : ℝ) ^ (m + 2) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
      have hpe : 0 ≤ evenCornerProb (m + 2) := div_nonneg (pow_nonneg (by norm_num) _) hden.le
      have hpo : 0 ≤ oddCornerProb (m + 2) :=
        div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hden.le
      have ht1 := pairAvg_logLaw_mem_Icc c (m + 1) (hphi ϕ hϕ)
      have ht2 := pairFunctional_two_mem_Icc c (m + 1) (psi2_mem_Icc c hϕ)
      have ht3 := ih (hpsi1 ϕ hϕ)
      have h2w : (0 : ℝ) ≤ 2 * evenCornerProb (m + 2) * oddCornerProb (m + 2) := by positivity
      refine ⟨add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) ht1.1) (mul_nonneg h2w ht2.1))
        (mul_nonneg (sq_nonneg _) ht3.1), ?_⟩
      linarith [alignmentWeights_sum_eq_one (j := m + 2) (by omega),
        mul_le_mul_of_nonneg_left ht1.2 (sq_nonneg (evenCornerProb (m + 2))),
        mul_le_mul_of_nonneg_left ht2.2 h2w,
        mul_le_mul_of_nonneg_left ht3.2 (sq_nonneg (oddCornerProb (m + 2)))]

/-- Universal topological amplitude bound `-2 ≤ χ_j / A ≤ 2`. -/
theorem transferEulerDensity_mem_Icc {β : Type*} [Fintype β] [Nonempty β]
    (c : β → ℝ) (j : ℕ) (ν : ℝ) :
    -2 ≤ transferEulerDensity c j ν ∧ transferEulerDensity c j ν ≤ 2 := by
  have hν : ∀ x, 0 ≤ thresholdTest ν x ∧ thresholdTest ν x ≤ 1 :=
    fun x ↦ by rw [thresholdTest_def]; split_ifs <;> norm_num
  rw [transferEulerDensity_def]
  have h1 := pairAvg_logLaw_mem_Icc c j hν
  have h2 := pairFunctional_two_mem_Icc c j hν
  have h3 := plaquetteFunctional_mem_Icc c j hν; constructor <;> linarith

/-- Nonemptiness and boundedness of the positive-threshold range of `transferEulerDensity c j`. -/
theorem range_pos_transferEulerDensity_nonempty {β : Type*} [Fintype β] [Nonempty β]
    (c : β → ℝ) (j : ℕ) : (transferEulerDensity c j '' Set.Ioi 0).Nonempty :=
  ⟨transferEulerDensity c j 1, 1, zero_lt_one, rfl⟩
theorem range_pos_transferEulerDensity_bddAbove {β : Type*} [Fintype β] [Nonempty β]
    (c : β → ℝ) (j : ℕ) : BddAbove (transferEulerDensity c j '' Set.Ioi 0) :=
  ⟨2, by rintro _ ⟨ν, _, rfl⟩; exact (transferEulerDensity_mem_Icc c j ν).2⟩
theorem range_pos_transferEulerDensity_bddBelow {β : Type*} [Fintype β] [Nonempty β]
    (c : β → ℝ) (j : ℕ) : BddBelow (transferEulerDensity c j '' Set.Ioi 0) :=
  ⟨-2, by rintro _ ⟨ν, _, rfl⟩; exact (transferEulerDensity_mem_Icc c j ν).1⟩

/-- The positive-threshold image `{ transferEulerDensity (geometricLogInc n r) j ν | ν > 0 }`
coincides with that of `canonicalLadder n`, independent of `r > 0` (`r ≠ 1`). -/
theorem image_Ioi_transferEulerDensity_geometricLogInc_eq {n : ℕ} [NeZero n]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (j : ℕ) :
    transferEulerDensity (geometricLogInc n r) j '' Set.Ioi 0 =
      transferEulerDensity (canonicalLadder n) j '' Set.Ioi 0 := by
  have hgt : ∀ {q : ℝ}, 1 < q → transferEulerDensity (geometricLogInc n q) j '' Set.Ioi 0 =
      transferEulerDensity (canonicalLadder n) j '' Set.Ioi 0 := by
    intro q hq; have ha : 0 < Real.log q := Real.log_pos hq
    set s : ℝ := Real.log ((n : ℝ) / ∑ k : Fin n, q ^ (k : ℕ))
    have haff : geometricLogInc n q = fun i : Fin n ↦ s + Real.log q * canonicalLadder n i :=
      funext fun i ↦ by
        rw [canonicalLadder_def, geometricLogInc_eq_affine (zero_lt_one.trans hq)]
    ext y; constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨Real.exp ((Real.log ν - (j : ℝ) * s) / Real.log q), Real.exp_pos _, ?_⟩
      have hν_eq : Real.exp ((j : ℝ) * s + Real.log q *
          Real.log (Real.exp ((Real.log ν - (j : ℝ) * s) / Real.log q))) = ν := by
        rw [Real.log_exp, show (j : ℝ) * s + Real.log q * ((Real.log ν - (j : ℝ) * s) /
          Real.log q) = Real.log ν by field_simp [ha.ne']; ring, Real.exp_log hν]
      rw [haff, ← hν_eq, transferEulerDensity_affine (canonicalLadder n) s ha j, hν_eq]
    · rintro ⟨ν', _, rfl⟩
      refine ⟨Real.exp ((j : ℝ) * s + Real.log q * Real.log ν'), Real.exp_pos _, ?_⟩
      rw [haff]; exact transferEulerDensity_affine (canonicalLadder n) s ha j ν'
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · have hcomp : geometricLogInc n r = geometricLogInc n r⁻¹ ∘ Fin.revPerm := by
      ext i; simp only [Function.comp_apply, Fin.revPerm_apply]
      exact (geometricLogInc_inv_rev hr0.ne' i).symm
    have himg : transferEulerDensity (geometricLogInc n r) j '' Set.Ioi 0 =
        transferEulerDensity (geometricLogInc n r⁻¹) j '' Set.Ioi 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, hcomp, transferEulerDensity_comp_equiv]
    exact himg.trans (hgt ((one_lt_inv₀ hr0).mpr hr_lt))
  · exact hgt hr_gt

/-- Width-invariance of `sSup` and `sInf` of `transferEulerDensity` over `ν > 0`. -/
theorem sSup_transferEulerDensity_geometricLogInc_eq {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1) (j : ℕ) :
    sSup (transferEulerDensity (geometricLogInc n r₁) j '' Set.Ioi 0) =
      sSup (transferEulerDensity (geometricLogInc n r₂) j '' Set.Ioi 0) := by
  rw [image_Ioi_transferEulerDensity_geometricLogInc_eq hr₁0 hr₁1 j,
    image_Ioi_transferEulerDensity_geometricLogInc_eq hr₂0 hr₂1 j]
theorem sInf_transferEulerDensity_geometricLogInc_eq {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1) (j : ℕ) :
    sInf (transferEulerDensity (geometricLogInc n r₁) j '' Set.Ioi 0) =
      sInf (transferEulerDensity (geometricLogInc n r₂) j '' Set.Ioi 0) := by
  rw [image_Ioi_transferEulerDensity_geometricLogInc_eq hr₁0 hr₁1 j,
    image_Ioi_transferEulerDensity_geometricLogInc_eq hr₂0 hr₂1 j]

end GeometricWeightsAndSelfSimilarity

section NonCollapseBenchmarksAndSmoothing

/-- Non-geometric 4-branch weight vector `[0.70, 0.12, 0.10, 0.08]`. -/
def skewedWeights : Fin 4 → ℝ := ![70 / 100, 12 / 100, 10 / 100, 8 / 100]
theorem skewedWeights_def : skewedWeights = ![70 / 100, 12 / 100, 10 / 100, 8 / 100] := by
  rw [skewedWeights]
theorem skewedWeights_pos (i : Fin 4) : 0 < skewedWeights i := by
  fin_cases i <;> norm_num [skewedWeights_def]
theorem skewedWeights_injective : Function.Injective skewedWeights := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [skewedWeights_def] at h
theorem sum_skewedWeights_eq_one : ∑ i : Fin 4, skewedWeights i = 1 := by
  norm_num [Fin.sum_univ_four, skewedWeights_def]

private lemma transferEulerDensity_fin4_one (c : Fin 4 → ℝ) (ν : ℝ) :
    transferEulerDensity c 1 ν = (4 : ℝ)⁻¹ * (∑ i : Fin 4, thresholdTest ν (c i)) -
      2 * (((4 : ℝ) * 3)⁻¹ *
        ((∑ i : Fin 4, ∑ i' : Fin 4, thresholdTest ν (c i) * thresholdTest ν (c i')) -
          ∑ i : Fin 4, thresholdTest ν (c i) * thresholdTest ν (c i))) +
      ∏ i : Fin 4, thresholdTest ν (c i) := by
  rw [transferEulerDensity_def, pairAvg_logLaw_eq_avg, pairFunctional_two,
    plaquetteFunctional_one]
  have h1 : ((Fintype.card (Fin 4) : ℝ) ^ 1)⁻¹ *
      ∑ u : Fin 1 → Fin 4, thresholdTest ν (∑ r : Fin 1, c (u r)) =
      (4 : ℝ)⁻¹ * ∑ i : Fin 4, thresholdTest ν (c i) := by
    rw [Fintype.card_fin, pow_one, ← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp
      fun u : Fin 1 → Fin 4 ↦ thresholdTest ν (∑ r : Fin 1, c (u r))]
    simp [Equiv.funUnique]
  have h2 : ∑ k ∈ Finset.range 1, ((2 : ℝ) ^ k / ((2 : ℝ) ^ 1 - 1)) *
        pairAvg (logLaw c k) (psi2 c (tailSmooth c (1 - 1 - k) (thresholdTest ν))) =
      ((4 : ℝ) * 3)⁻¹ * ((∑ i : Fin 4, ∑ i' : Fin 4,
          thresholdTest ν (c i) * thresholdTest ν (c i')) -
        ∑ i : Fin 4, thresholdTest ν (c i) * thresholdTest ν (c i)) := by
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, Nat.sub_self,
      tailSmooth_zero, logLaw_zero, pairAvg_pure, psi2_def, Fintype.card_fin]; norm_num
  rw [h1, h2]; simp only [logLaw_zero, pairAvg_pure, phiAll_def, zero_add]

/-- For `skewedWeights = [0.70, 0.12, 0.10, 0.08]` at `j = 1`, `νhat = 0`, `χ_1 / A = 1 / 4`. -/
theorem transferEulerDensity_skewedWeights_one_zero :
    transferEulerDensity (fun i ↦ Real.log (4 * skewedWeights i)) 1
        (stdThreshold (fun i ↦ Real.log (4 * skewedWeights i)) 1 0) = 1 / 4 := by
  let c : Fin 4 → ℝ := fun i ↦ Real.log (4 * skewedWeights i); let ν : ℝ := stdThreshold c 1 0
  have hlogν : Real.log ν = incrementMean c := by simp [ν, stdThreshold_def]
  have hpos : ∀ i : Fin 4, 0 < 4 * skewedWeights i :=
    fun i ↦ mul_pos (by norm_num) (skewedWeights_pos i)
  have hmean : 4 * incrementMean c = Real.log (2.8 * 0.48 * 0.40 * 0.32) := by
    rw [incrementMean_def, Fintype.card_fin, ← mul_assoc, Nat.cast_ofNat,
      mul_inv_cancel₀ (by norm_num), one_mul]
    dsimp only [c]; rw [← Real.log_prod fun i _ ↦ (hpos i).ne']
    congr 1; norm_num [Fin.prod_univ_four, skewedWeights_def]
  have hpow : ∀ i : Fin 4, 4 * c i = Real.log ((4 * skewedWeights i) ^ 4) := fun i ↦ by
    dsimp only [c]; rw [Real.log_pow]; norm_num
  have hc0 : Real.log ν < c 0 := by
    rw [hlogν]; linarith [show 4 * incrementMean c < 4 * c 0 by
      rw [hmean, hpow]; exact Real.log_lt_log (by norm_num) (by norm_num [skewedWeights_def])]
  have hle : ∀ i : Fin 4, i ≠ 0 → c i ≤ Real.log ν := fun i hi ↦ by
    rw [hlogν]; linarith [show 4 * c i < 4 * incrementMean c by
      rw [hmean, hpow]; refine Real.log_lt_log (pow_pos (hpos i) 4) ?_
      fin_cases i <;> simp_all [skewedWeights_def] <;> norm_num]
  change transferEulerDensity c 1 ν = 1 / 4; rw [transferEulerDensity_fin4_one]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, thresholdTest_of_lt hc0,
    thresholdTest_of_le (hle 1 (by decide)), thresholdTest_of_le (hle 2 (by decide)),
    thresholdTest_of_le (hle 3 (by decide))]; norm_num

/-- For `geometricWeights 4 2` at `j = 1` and `νhat = 0`, `χ_1 / A = 1 / 6`. -/
theorem transferEulerDensity_geometricLogInc_four_two_one_zero :
    transferEulerDensity (geometricLogInc 4 2) 1
        (stdThreshold (geometricLogInc 4 2) 1 0) = 1 / 6 := by
  let c : Fin 4 → ℝ := geometricLogInc 4 2; let ν : ℝ := stdThreshold c 1 0
  set s : ℝ := Real.log ((4 : ℝ) / ∑ k : Fin 4, (2 : ℝ) ^ (k : ℕ))
  have hc_aff : ∀ i : Fin 4, c i = s + Real.log 2 * (i : ℝ) :=
    fun i ↦ geometricLogInc_eq_affine (n := 4) (r := 2) (by norm_num) i
  have hmean : incrementMean c = s + (3 / 2 : ℝ) * Real.log 2 := by
    rw [incrementMean_def, Fintype.card_fin, Fin.sum_univ_four]; simp_rw [hc_aff]; norm_num; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogν : Real.log ν = s + (3 / 2 : ℝ) * Real.log 2 := by simp [ν, stdThreshold_def, hmean]
  change transferEulerDensity c 1 ν = 1 / 6; rw [transferEulerDensity_fin4_one]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four,
    thresholdTest_of_le (show c 0 ≤ Real.log ν by rw [hc_aff 0, hlogν]; norm_num; linarith),
    thresholdTest_of_le (show c 1 ≤ Real.log ν by rw [hc_aff 1, hlogν]; norm_num; linarith),
    thresholdTest_of_lt (show Real.log ν < c 2 by rw [hc_aff 2, hlogν]; norm_num; linarith),
    thresholdTest_of_lt (show Real.log ν < c 3 by rw [hc_aff 3, hlogν]; norm_num; linarith)]
  norm_num

/-- Non-collapse of general multisets onto the geometric family (`1 / 4 ≠ 1 / 6`). -/
theorem skewedWeights_non_collapse :
    transferEulerDensity (fun i ↦ Real.log (4 * skewedWeights i)) 1
        (stdThreshold (fun i ↦ Real.log (4 * skewedWeights i)) 1 0) ≠
      transferEulerDensity (geometricLogInc 4 2) 1
        (stdThreshold (geometricLogInc 4 2) 1 0) := by
  rw [transferEulerDensity_skewedWeights_one_zero,
    transferEulerDensity_geometricLogInc_four_two_one_zero]; norm_num

/-- Narrow multifractal benchmark from Figure 1. -/
def narrowBenchWeights : Fin 4 → ℝ := ![40 / 100, 28 / 100, 19 / 100, 13 / 100]
theorem narrowBenchWeights_def :
    narrowBenchWeights = ![40 / 100, 28 / 100, 19 / 100, 13 / 100] := by rw [narrowBenchWeights]
theorem narrowBenchWeights_pos (i : Fin 4) : 0 < narrowBenchWeights i := by
  fin_cases i <;> norm_num [narrowBenchWeights_def]
theorem sum_narrowBenchWeights_eq_one : ∑ i : Fin 4, narrowBenchWeights i = 1 := by
  norm_num [Fin.sum_univ_four, narrowBenchWeights_def]

/-- Wide multifractal benchmark from Figure 1. -/
def wideBenchWeights : Fin 4 → ℝ := ![56 / 100, 28 / 100, 14 / 100, 2 / 100]
theorem wideBenchWeights_def : wideBenchWeights = ![56 / 100, 28 / 100, 14 / 100, 2 / 100] := by
  rw [wideBenchWeights]
theorem wideBenchWeights_pos (i : Fin 4) : 0 < wideBenchWeights i := by
  fin_cases i <;> norm_num [wideBenchWeights_def]
theorem sum_wideBenchWeights_eq_one : ∑ i : Fin 4, wideBenchWeights i = 1 := by
  norm_num [Fin.sum_univ_four, wideBenchWeights_def]

/-- Singularity width ordering `0 < Δα(narrow) < Δα(wide)` for the Figure 1 benchmarks. -/
theorem spectrumWidth_narrow_lt_wide :
    0 < spectrumWidth 2 narrowBenchWeights ∧
      spectrumWidth 2 narrowBenchWeights < spectrumWidth 2 wideBenchWeights := by
  have hmax : ∀ {p : Fin 4 → ℝ} (m : ℝ), (∀ i, 0 < p i) → (∀ i, p i ≤ m) →
      (∃ i, p i = m) → maxPosWeight p = m := fun m hp hle ⟨i, hi⟩ ↦
    le_antisymm (by rcases exists_eq_maxPosWeight ⟨i, hp i⟩ with ⟨k, _, hk⟩; exact hk ▸ hle k)
      (hi ▸ le_maxPosWeight (hp i))
  have hmin : ∀ {p : Fin 4 → ℝ} (m : ℝ), (∀ i, 0 < p i) → (∀ i, m ≤ p i) →
      (∃ i, p i = m) → minPosWeight p = m := fun m hp hle ⟨i, hi⟩ ↦
    le_antisymm (hi ▸ minPosWeight_le (hp i))
      (by rcases exists_eq_minPosWeight ⟨i, hp i⟩ with ⟨k, _, hk⟩; exact hk ▸ hle k)
  have hn : ∀ i, narrowBenchWeights i ≤ 40 / 100 ∧ 13 / 100 ≤ narrowBenchWeights i :=
    fun i ↦ by fin_cases i <;> norm_num [narrowBenchWeights_def]
  have hw : ∀ i, wideBenchWeights i ≤ 56 / 100 ∧ 2 / 100 ≤ wideBenchWeights i :=
    fun i ↦ by fin_cases i <;> norm_num [wideBenchWeights_def]
  rw [show spectrumWidth 2 narrowBenchWeights = Real.logb 2 (40 / 13) by
      rw [spectrumWidth_def,
        hmax (40 / 100) narrowBenchWeights_pos (fun i ↦ (hn i).1)
          ⟨0, by norm_num [narrowBenchWeights_def]⟩,
        hmin (13 / 100) narrowBenchWeights_pos (fun i ↦ (hn i).2)
          ⟨3, by norm_num [narrowBenchWeights_def]⟩]; norm_num,
    show spectrumWidth 2 wideBenchWeights = Real.logb 2 28 by
      rw [spectrumWidth_def,
        hmax (56 / 100) wideBenchWeights_pos (fun i ↦ (hw i).1)
          ⟨0, by norm_num [wideBenchWeights_def]⟩,
        hmin (2 / 100) wideBenchWeights_pos (fun i ↦ (hw i).2)
          ⟨3, by norm_num [wideBenchWeights_def]⟩]; norm_num]
  exact ⟨Real.logb_pos (by norm_num) (by norm_num),
    Real.strictMonoOn_logb (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Smoothing non-commutativity** (, `K * e^Γ ≠ e^{K * Γ}`):
for any strictly positive normalized kernel `K` and any non-constant log-density `Γ`,
`exp(∑_i K_i Γ_i) < ∑_i K_i exp(Γ_i)`. -/
theorem exp_sum_lt_sum_exp {ι : Type*} [Fintype ι] {K Γ : ι → ℝ}
    (hKpos : ∀ i, 0 < K i) (hKsum : ∑ i : ι, K i = 1) (hΓnc : ∃ i₁ i₂ : ι, Γ i₁ ≠ Γ i₂) :
    Real.exp (∑ i : ι, K i * Γ i) < ∑ i : ι, K i * Real.exp (Γ i) := by
  let m : ℝ := ∑ i : ι, K i * Γ i; rcases hΓnc with ⟨i₁, i₂, hne⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, Γ i ≠ m := by
    by_contra! hall; exact hne ((hall i₁).trans (hall i₂).symm)
  have hlt := Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Γ i - m)) (hKpos i).le)
    ⟨i₀, Finset.mem_univ i₀,
      mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hi₀)) (hKpos i₀)⟩
  have hlhs : ∑ i : ι, K i * (Γ i - m + 1) = 1 := by
    have hs : ∑ i : ι, K i * (Γ i - m + 1) =
        (∑ i : ι, K i * Γ i) - m * (∑ i : ι, K i) + ∑ i : ι, K i := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, mul_one]; ring
    rw [hs, hKsum]; change m - m * 1 + 1 = 1; ring
  have hrhs : ∑ i : ι, K i * Real.exp (Γ i - m) =
      (Real.exp m)⁻¹ * ∑ i : ι, K i * Real.exp (Γ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_sub]; ring
  rw [hlhs, hrhs] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos m)
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos m).ne', one_mul] at hmul

theorem sum_exp_ne_exp_sum {ι : Type*} [Fintype ι] {K Γ : ι → ℝ}
    (hKpos : ∀ i, 0 < K i) (hKsum : ∑ i : ι, K i = 1) (hΓnc : ∃ i₁ i₂ : ι, Γ i₁ ≠ Γ i₂) :
    (∑ i : ι, K i * Real.exp (Γ i)) ≠ Real.exp (∑ i : ι, K i * Γ i) :=
  (exp_sum_lt_sum_exp hKpos hKsum hΓnc).ne'

end NonCollapseBenchmarksAndSmoothing

section DigitalGenusSelfSimilarity

/-- Bridge from excursion-set `eulerDensity 2 p j ν` to `transferEulerDensity` (`j ≥ 1`,
positive weights `p`, threshold `ν > 0`). -/
theorem eulerDensity_eq_transferEulerDensity {j : ℕ} (hj : 1 ≤ j)
    {p : Fin 2 × Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {ν : ℝ} (hν : 0 < ν) :
    eulerDensity 2 p j ν = transferEulerDensity (fun i ↦ Real.log (4 * p i)) j ν := by
  rw [exact_digital_genus hj hp hν, transferEulerDensity_def]

/-- **Excursion-set width-dial self-similarity**: for `j ≥ 1`, the
standardized excursion-set Euler density `eulerDensity 2 (geometricWeights2D r) j` is
invariant across all width ratios `r₁, r₂ > 0` (`r₁, r₂ ≠ 1`). -/
theorem eulerDensity_stdThreshold_geometricWeights2D {j : ℕ} (hj : 1 ≤ j)
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1)
    (νhat : ℝ) :
    let c₁ : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * geometricWeights2D r₁ p)
    let c₂ : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * geometricWeights2D r₂ p)
    eulerDensity 2 (geometricWeights2D r₁) j (stdThreshold c₁ j νhat) =
      eulerDensity 2 (geometricWeights2D r₂) j (stdThreshold c₂ j νhat) := by
  dsimp only
  rw [eulerDensity_eq_transferEulerDensity hj (geometricWeights2D_pos hr₁0)
      (stdThreshold_pos _ _ _),
    eulerDensity_eq_transferEulerDensity hj (geometricWeights2D_pos hr₂0)
      (stdThreshold_pos _ _ _)]
  exact transferEulerDensity_stdThreshold_geometricWeights2D hr₁0 hr₁1 hr₂0 hr₂1 j νhat

/-- Positive-threshold image invariance for `eulerDensity 2 (geometricWeights2D r) j` (`j ≥ 1`). -/
theorem image_Ioi_eulerDensity_geometricWeights2D_eq {j : ℕ} (hj : 1 ≤ j)
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1) :
    eulerDensity 2 (geometricWeights2D r₁) j '' Set.Ioi 0 =
      eulerDensity 2 (geometricWeights2D r₂) j '' Set.Ioi 0 := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  have hc : ∀ r : ℝ, (fun p : Fin 2 × Fin 2 ↦ Real.log (4 * geometricWeights2D r p)) =
      geometricLogInc 4 r ∘ e := fun r ↦ funext fun p ↦ by
    simp [e, geometricLogInc_def, geometricWeights2D_apply]
  have himg : ∀ (r : ℝ), 0 < r → r ≠ 1 →
      eulerDensity 2 (geometricWeights2D r) j '' Set.Ioi 0 =
        transferEulerDensity (canonicalLadder 4) j '' Set.Ioi 0 := fun r hr0 hr1 ↦ by
    have h1 : eulerDensity 2 (geometricWeights2D r) j '' Set.Ioi 0 =
        transferEulerDensity (geometricLogInc 4 r ∘ e) j '' Set.Ioi 0 := by
      ext y; constructor
      · rintro ⟨ν, hν, rfl⟩
        exact ⟨ν, hν, (eulerDensity_eq_transferEulerDensity hj (geometricWeights2D_pos hr0) hν
          |>.trans (by rw [hc r])).symm⟩
      · rintro ⟨ν, hν, rfl⟩
        exact ⟨ν, hν, eulerDensity_eq_transferEulerDensity hj (geometricWeights2D_pos hr0) hν
          |>.trans (by rw [hc r])⟩
    rw [h1]
    have h2 : transferEulerDensity (geometricLogInc 4 r ∘ e) j '' Set.Ioi 0 =
        transferEulerDensity (geometricLogInc 4 r) j '' Set.Ioi 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, transferEulerDensity_comp_equiv]
    exact h2.trans (image_Ioi_transferEulerDensity_geometricLogInc_eq hr0 hr1 j)
  exact (himg r₁ hr₁0 hr₁1).trans (himg r₂ hr₂0 hr₂1).symm

/-- Width-invariance of `sSup` and `sInf` of `eulerDensity 2 (geometricWeights2D r) j` over `ν > 0`.
-/
theorem sSup_eulerDensity_geometricWeights2D_eq {j : ℕ} (hj : 1 ≤ j)
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1) :
    sSup (eulerDensity 2 (geometricWeights2D r₁) j '' Set.Ioi 0) =
      sSup (eulerDensity 2 (geometricWeights2D r₂) j '' Set.Ioi 0) :=
  congrArg sSup (image_Ioi_eulerDensity_geometricWeights2D_eq hj hr₁0 hr₁1 hr₂0 hr₂1)

theorem sInf_eulerDensity_geometricWeights2D_eq {j : ℕ} (hj : 1 ≤ j)
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≠ 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≠ 1) :
    sInf (eulerDensity 2 (geometricWeights2D r₁) j '' Set.Ioi 0) =
      sInf (eulerDensity 2 (geometricWeights2D r₂) j '' Set.Ioi 0) :=
  congrArg sInf (image_Ioi_eulerDensity_geometricWeights2D_eq hj hr₁0 hr₁1 hr₂0 hr₂1)

/-- 2D product embedding of `skewedWeights = [0.70, 0.12, 0.10, 0.08]`. -/
def skewedWeights2D : Fin 2 × Fin 2 → ℝ := skewedWeights ∘ finProdFinEquiv
theorem skewedWeights2D_def : skewedWeights2D = skewedWeights ∘ finProdFinEquiv := by
  rw [skewedWeights2D]
theorem skewedWeights2D_pos (p : Fin 2 × Fin 2) : 0 < skewedWeights2D p := by
  rw [skewedWeights2D_def]; exact skewedWeights_pos (finProdFinEquiv p)
theorem sum_skewedWeights2D_eq_one : ∑ p : Fin 2 × Fin 2, skewedWeights2D p = 1 := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  rw [skewedWeights2D_def]
  rw [show ∑ p : Fin 2 × Fin 2, (skewedWeights ∘ finProdFinEquiv) p =
      ∑ i : Fin 4, skewedWeights i from Equiv.sum_comp e skewedWeights]
  exact sum_skewedWeights_eq_one

/-- Direct excursion-set evaluation at `j = 1`, `νhat = 0` for `skewedWeights2D` (`1 / 4`). -/
theorem eulerDensity_skewedWeights2D_one_zero :
    let c : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * skewedWeights2D p)
    eulerDensity 2 skewedWeights2D 1 (stdThreshold c 1 0) = 1 / 4 := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  have hc : (fun p : Fin 2 × Fin 2 ↦ Real.log (4 * skewedWeights2D p)) =
      (fun i : Fin 4 ↦ Real.log (4 * skewedWeights i)) ∘ e := funext fun p ↦ by
    rw [skewedWeights2D_def]; rfl
  dsimp only
  rw [eulerDensity_eq_transferEulerDensity le_rfl skewedWeights2D_pos (stdThreshold_pos _ _ _),
    hc, stdThreshold_comp_equiv e, transferEulerDensity_comp_equiv e]
  exact transferEulerDensity_skewedWeights_one_zero

/-- Direct excursion-set non-collapse: `eulerDensity` for `skewedWeights2D` (`1 / 4`) differs from
the geometric family `geometricWeights2D 2` (`1 / 6`) at standardized threshold `νhat = 0`. -/
theorem eulerDensity_skewedWeights2D_non_collapse :
    let c₁ : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * skewedWeights2D p)
    let c₂ : Fin 2 × Fin 2 → ℝ := fun p ↦ Real.log (4 * geometricWeights2D 2 p)
    eulerDensity 2 skewedWeights2D 1 (stdThreshold c₁ 1 0) ≠
      eulerDensity 2 (geometricWeights2D 2) 1 (stdThreshold c₂ 1 0) := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
  have hc₂ : (fun p : Fin 2 × Fin 2 ↦ Real.log (4 * geometricWeights2D 2 p)) =
      geometricLogInc 4 2 ∘ e := funext fun p ↦ by
    simp [e, geometricLogInc_def, geometricWeights2D_apply]
  dsimp only
  rw [eulerDensity_skewedWeights2D_one_zero,
    eulerDensity_eq_transferEulerDensity le_rfl (geometricWeights2D_pos (by norm_num))
      (stdThreshold_pos _ _ _),
    hc₂, stdThreshold_comp_equiv e, transferEulerDensity_comp_equiv e,
    transferEulerDensity_geometricLogInc_four_two_one_zero]
  norm_num

/-- Joint intended-domain instantiation on the Fig. 3 benchmark `digitalBenchWeights` (`j = 8`). -/
theorem exact_digital_genus_digitalBenchWeights (ν : ℝ) (hν : 0 < ν) :
    eulerDensity 2 digitalBenchWeights 8 ν =
      transferEulerDensity (fun i ↦ Real.log (4 * digitalBenchWeights i)) 8 ν :=
  eulerDensity_eq_transferEulerDensity (by norm_num) digitalBenchWeights_pos hν

end DigitalGenusSelfSimilarity

end
end Papers.arxiv_2608_24897
end
