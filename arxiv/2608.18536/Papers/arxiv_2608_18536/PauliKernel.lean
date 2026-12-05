module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.SecondMomentChain

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Positivity

/-!
# Depth-$T$ Pauli Kernel $Q^T$, Support Lumping, and Trace Probabilities

This module iterates the single-layer reduction $M_{\mathrm{circ}, p_2}[E_x] = \sum_y Q_0(x, y)
E_y$ to arbitrary circuit depths $T \ge 0$, derives the explicit $T$-step second-moment action on
$\sigma_\nu \otimes \sigma_\nu$ for $T \ge 1$, defines the $4^n \times 4^n$ Pauli transition
kernel $Q_p(\nu, \mu)$ (`secondMomentPauliKernel`), establishes the relation $Q^T(\nu, \mu) =
3^{-w(b(\mu))} Q_0^T(b(\nu), b(\mu))$ for $T \ge 1$ and the block-sum lumping $\sum_{b(\mu)=y}
Q^T(\nu, \mu) = Q_0^T(b(\nu), y)$ for all $T \ge 0$ (Section 2.2, lines 438–446), and proves the
Section 2.3 trace-probability identity
$\Pr_{U \sim p}[\mathrm{tr}[\sigma_\mu U \sigma_\nu U^\dagger] \ne 0] = Q_p(\nu, \mu)$
(lines 516–523) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good
Stabilizer Codes from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.secondMomentOp_randomMatchingCircuitDist_secondMomentBasis`,
  `Papers.arxiv_2608_18536.secondMomentOp_randomMatchingCircuitDist_pauliPairTensor_of_pos`:
  depth-$T$ formulas $M_{U_T}[E_x] = \sum_y Q_0^T(x, y) E_y$ and
  $M_{U_T}[\sigma_\nu \otimes \sigma_\nu] = \sum_y Q_0^T(b(\nu), y) E_y$ ($T \ge 1$).
* `Papers.arxiv_2608_18536.secondMomentPauliKernel`,
  `Papers.arxiv_2608_18536.secondMomentPauliKernel_randomMatchingCircuitDist_eq_of_pos`,
  `Papers.arxiv_2608_18536.sum_secondMomentPauliKernel_randomMatchingCircuitDist_eq`:
  the $4^n \times 4^n$ Pauli kernel $Q^T$, its explicit value for $T \ge 1$, and its exact
  binary-support lumping to $Q_0^T$ for all $T \ge 0$.
* `Papers.arxiv_2608_18536.prob_trace_conj_pauliString_ne_zero_eq_secondMomentPauliKernel`:
  Section 2.3 trace-probability identity equating
  $\Pr_{U \sim p}[\mathrm{tr}[\sigma_\mu U \sigma_\nu U^\dagger] \ne 0]$ to $Q_p(\nu, \mu)$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.2 (lines 436–463): `secondMomentOp_randomMatchingCircuitDist_secondMomentBasis`,
    `secondMomentOp_randomMatchingCircuitDist_pauliPairTensor_of_pos`, `secondMomentPauliKernel`,
    `secondMomentPauliKernel_randomMatchingCircuitDist_eq_of_pos`,
    `sum_secondMomentPauliKernel_randomMatchingCircuitDist_eq`.
  - Section 2.3 (lines 516–523): `prob_trace_conj_pauliString_ne_zero_eq_secondMomentPauliKernel`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset MeasureTheory
open scoped ENNReal Kronecker

namespace Papers.arxiv_2608_18536

/-- **$T$-step reduction to $Q_0^T$ on $\{E_x\}$ (`arxiv_ver.tex`, line 408 & lines 436–462)**:
$M_{\mathrm{circ}, p_2}^T[E_x] = \sum_{y \in \{0, 1\}^n} Q_0^T(K_{p_2}; x, y) E_y$ for all
$T \ge 0$. -/
theorem secondMomentOp_randomMatchingCircuitDist_secondMomentBasis
    {n : ℕ} (hn : Even n) {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂) :
    ∀ (T : ℕ) (x : Fin n → Bool),
      secondMomentOp (randomMatchingCircuitDist hn p₂ T) (secondMomentBasis x) =
        ∑ y : Fin n → Bool,
          (stringChainStepProb (twoBitKernelFromDist p₂) T x y : ℂ) • secondMomentBasis y
  | 0, x => by
    simp [stringChainStepProb_zero]
  | T + 1, x => by
    have hp_unit : ∀ G ∈ p₂.support, G ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
      fun G hG ↦ (hp₂.supp_clifford G hG).1
    have hlayer_unit : ∀ U ∈ (randomMatchingLayerDist hn p₂).support,
        U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun U hU ↦
      (isClifford_of_mem_randomMatchingLayerDist_support hn hp₂.supp_clifford hU).1
    rw [secondMomentOp_randomMatchingCircuitDist hn hp_unit (T + 1), Function.iterate_succ_apply',
      ← secondMomentOp_randomMatchingCircuitDist hn hp_unit T,
      secondMomentOp_randomMatchingCircuitDist_secondMomentBasis hn hp₂ T x,
      secondMomentOp_sum _ hlayer_unit]
    simp_rw [secondMomentOp_smul, secondMomentOp_randomMatchingLayerDist_secondMomentBasis hn hp₂,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [stringChainStepProb_succ]
    push_cast
    rw [Finset.sum_smul]

/-- **Action of depth-$T$ random matching circuits on diagonal Pauli tensors for $T \ge 1$**:
$M_{U_T}[\sigma_\nu \otimes \sigma_\nu] = \sum_{y \in \{0,1\}^n} Q_0^T(K_{p_2}; b(\nu), y) E_y$. -/
theorem secondMomentOp_randomMatchingCircuitDist_pauliPairTensor_of_pos
    {n : ℕ} (hn : Even n) {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂) {T : ℕ} (hT : 1 ≤ T) (ν : Fin n → Fin 4) :
    secondMomentOp (randomMatchingCircuitDist hn p₂ T) (pauliPairTensor ν) =
      ∑ y : Fin n → Bool,
        (stringChainStepProb (twoBitKernelFromDist p₂) T (pauliBinarySupport ν) y : ℂ) •
          secondMomentBasis y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  obtain ⟨H, hH_trans, -, hH_right⟩ := hp₂.bi_invariant
  let : Fintype ↥H := Fintype.ofFinite _
  have hp_unit : ∀ G ∈ p₂.support, G ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
    fun G hG ↦ (hp₂.supp_clifford G hG).1
  rw [secondMomentOp_randomMatchingCircuitDist hn hp_unit (t + 1), Function.iterate_succ_apply,
    ← secondMomentOp_randomMatchingLayerDist_multiTwirlOp hn hp₂ H hH_right,
    multiTwirlOp_pauliPairTensor H hH_trans, ← Function.iterate_succ_apply,
    ← secondMomentOp_randomMatchingCircuitDist hn hp_unit (t + 1)]
  exact secondMomentOp_randomMatchingCircuitDist_secondMomentBasis hn hp₂ (t + 1)
    (pauliBinarySupport ν)

/-- The $4^n \times 4^n$ Pauli transition kernel $Q_p(\nu, \mu) =
4^{-n} \mathrm{Re}\,\mathrm{tr}[(\sigma_\mu \otimes \sigma_\mu) M_p[\sigma_\nu \otimes \sigma_\nu]]$
from Section 2.2 (line 439). -/
def secondMomentPauliKernel {n : ℕ}
    (p : PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) (ν μ : Fin n → Fin 4) : ℝ :=
  (((4 : ℂ) ^ n)⁻¹ * (pauliPairTensor μ * secondMomentOp p (pauliPairTensor ν)).trace).re

/-- Definitional unfolding of `secondMomentPauliKernel`. -/
lemma secondMomentPauliKernel_def {n : ℕ}
    (p : PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) (ν μ : Fin n → Fin 4) :
    secondMomentPauliKernel p ν μ =
      (((4 : ℂ) ^ n)⁻¹ *
        (pauliPairTensor μ * secondMomentOp p (pauliPairTensor ν)).trace).re := rfl

private lemma trace_pauliPairTensor_mul_conjPairMatrix_of_isClifford {n : ℕ}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) (ν μ : Fin n → Fin 4) :
    ((4 : ℂ) ^ n)⁻¹ * (pauliPairTensor μ * conjPairMatrix U (pauliPairTensor ν)).trace =
      if (pauliString μ * (U * pauliString ν * Uᴴ)).trace ≠ 0 then (1 : ℂ) else 0 := by
  rw [conjPairMatrix_pauliPairTensor_of_isClifford hU, trace_pauliPairTensor_mul_pauliPairTensor,
    trace_pauliString_mul_conj_pauliString hU]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h4n : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases h : cliffordConjIndex U ν = μ
  · subst h
    have hne : (if cliffordConjSign U ν then (-1 : ℂ) else 1) * (2 : ℂ) ^ n ≠ 0 := by
      cases cliffordConjSign U ν <;> simp [h2n]
    simp only [↓reduceIte, hne, ne_eq, not_false_eq_true, inv_mul_cancel₀ h4n]
  · simp [h, Ne.symm h]

/-- **Relation between $Q^T$ and $Q_0^T$ for $T \ge 1$ (Section 2.2, line 444)**:
$Q^T(\nu, \mu) = 3^{-w(b(\mu))} Q_0^T(b(\nu), b(\mu))$ for all $T \ge 1$. -/
theorem secondMomentPauliKernel_randomMatchingCircuitDist_eq_of_pos
    {n : ℕ} (hn : Even n) {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂) {T : ℕ} (hT : 1 ≤ T) (ν μ : Fin n → Fin 4) :
    secondMomentPauliKernel (randomMatchingCircuitDist hn p₂ T) ν μ =
      ((3 : ℝ) ^ bitStringWeight (pauliBinarySupport μ))⁻¹ *
        stringChainStepProb (twoBitKernelFromDist p₂) T
          (pauliBinarySupport ν) (pauliBinarySupport μ) := by
  rw [secondMomentPauliKernel_def,
    secondMomentOp_randomMatchingCircuitDist_pauliPairTensor_of_pos hn hp₂ hT ν,
    Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  have hterm (y : Fin n → Bool) :
      ((4 : ℂ) ^ n)⁻¹ * (pauliPairTensor μ *
          ((stringChainStepProb (twoBitKernelFromDist p₂) T (pauliBinarySupport ν) y : ℂ) •
            secondMomentBasis y)).trace =
        ((if pauliBinarySupport μ = y then
            ((3 : ℝ) ^ bitStringWeight y)⁻¹ *
              stringChainStepProb (twoBitKernelFromDist p₂) T (pauliBinarySupport ν) y
          else 0 : ℝ) : ℂ) := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_left_comm,
      trace_pauliPairTensor_mul_secondMomentBasis]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [Finset.sum_eq_single (pauliBinarySupport μ)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Block sum of $Q^T$ equals $Q_0^T$ for all $T \ge 0$ (Section 2.2, line 445)**:
$\sum_{\mu : b(\mu) = y} Q^T(\nu, \mu) = Q_0^T(b(\nu), y)$ for all $T \ge 0$. -/
theorem sum_secondMomentPauliKernel_randomMatchingCircuitDist_eq
    {n : ℕ} (hn : Even n) {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂) (T : ℕ) (ν : Fin n → Fin 4) (y : Fin n → Bool) :
    ∑ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦ pauliBinarySupport μ = y),
        secondMomentPauliKernel (randomMatchingCircuitDist hn p₂ T) ν μ =
      stringChainStepProb (twoBitKernelFromDist p₂) T (pauliBinarySupport ν) y := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hzero (μ : Fin n → Fin 4) :
        secondMomentPauliKernel (randomMatchingCircuitDist hn p₂ 0) ν μ =
          if μ = ν then 1 else 0 := by
      rw [secondMomentPauliKernel_def, randomMatchingCircuitDist_zero, secondMomentOp_pure,
        conjPairMatrix_one, trace_pauliPairTensor_mul_pauliPairTensor]
      by_cases h : μ = ν
      · subst h; simp
      · simp [h]
    simp_rw [hzero, stringChainStepProb_zero]
    by_cases hy : pauliBinarySupport ν = y
    · subst hy
      rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hμ; simp [hμ]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      have hne : μ ≠ ν := fun h ↦ hy (h ▸ (Finset.mem_filter.mp hμ).2)
      simp [hne]
  · have hterm : ∀ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦ pauliBinarySupport μ = y),
        secondMomentPauliKernel (randomMatchingCircuitDist hn p₂ T) ν μ =
          ((3 : ℝ) ^ bitStringWeight y)⁻¹ *
            stringChainStepProb (twoBitKernelFromDist p₂) T (pauliBinarySupport ν) y :=
      fun μ hμ ↦ by
        rw [secondMomentPauliKernel_randomMatchingCircuitDist_eq_of_pos hn hp₂ hT ν μ,
          (Finset.mem_filter.mp hμ).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_pauliBinarySupport_eq,
      nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

/-- **Section 2.3 trace-probability identity (lines 516–523)**:
for any distribution `p` supported on $n$-qubit Clifford operators,
$\Pr_{U \sim p}[\mathrm{tr}[\sigma_\mu U \sigma_\nu U^\dagger] \ne 0] = Q_p(\nu, \mu)$. -/
theorem prob_trace_conj_pauliString_ne_zero_eq_secondMomentPauliKernel {n : ℕ}
    {p : PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)} (hp : ∀ U ∈ p.support, IsClifford U)
    (ν μ : Fin n → Fin 4) :
    p.toMeasure.real {U | (pauliString μ * (U * pauliString ν * Uᴴ)).trace ≠ 0} =
      secondMomentPauliKernel p ν μ := by
  let S : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
    {U | (pauliString μ * (U * pauliString ν * Uᴴ)).trace ≠ 0}
  have hm (a b : Fin n → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ U a b := by
    change Measurable fun U : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ ↦ U a b
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hS_fun_meas : Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
      (pauliString μ * (U * pauliString ν * Uᴴ)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦ ?_
    refine measurable_const.mul (Finset.measurable_sum _ fun z _ ↦ ?_)
    refine (Finset.measurable_sum _ fun w _ ↦ ?_).mul ?_
    · exact (hm y w).mul measurable_const
    · exact continuous_star.measurable.comp (hm x z)
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage hS_fun_meas
  have hp_unit : ∀ U ∈ p.support, U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
    fun U hU ↦ (hp U hU).1
  have hprob :
      (p.toMeasure.real S : ℂ) =
        ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          ((p U).toReal : ℂ) *
            if (pauliString μ * (U * pauliString ν * Uᴴ)).trace ≠ 0 then (1 : ℂ) else 0 := by
    rw [Measure.real_def, PMF.toMeasure_apply p hS_meas]
    have hsum_real : Summable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
        (p U).toReal * if U ∈ S then (1 : ℝ) else 0 :=
      summable_pmf_mul_bounded_real p (fun U ↦ if U ∈ S then (1 : ℝ) else 0) 1
        fun _ _ ↦ by split_ifs <;> norm_num
    have htoReal : (∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, S.indicator p U).toReal =
        ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          (p U).toReal * if U ∈ S then (1 : ℝ) else 0 := by
      rw [ENNReal.tsum_toReal_eq fun U ↦ by
        rw [Set.indicator_apply]
        split_ifs <;> [exact p.apply_ne_top U; exact ENNReal.zero_ne_top]]
      refine tsum_congr fun U ↦ ?_
      rw [Set.indicator_apply]; split_ifs <;> simp
    rw [htoReal]
    change (Complex.ofRealCLM
      (∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
        (p U).toReal * if U ∈ S then (1 : ℝ) else 0) : ℂ) = _
    rw [Complex.ofRealCLM.map_tsum hsum_real]
    refine tsum_congr fun U ↦ ?_
    dsimp only [Complex.ofRealCLM_apply]
    change ((((p U).toReal *
      if (pauliString μ * (U * pauliString ν * Uᴴ)).trace ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ) = _
    split_ifs <;> simp
  have htr_sec :
      ((4 : ℂ) ^ n)⁻¹ * (pauliPairTensor μ * secondMomentOp p (pauliPairTensor ν)).trace =
        ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          ((p U).toReal : ℂ) *
            ((4 : ℂ) ^ n)⁻¹ *
              (pauliPairTensor μ * conjPairMatrix U (pauliPairTensor ν)).trace := by
    have hlin : (pauliPairTensor μ * secondMomentOp p (pauliPairTensor ν)).trace =
        ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          ((p U).toReal : ℂ) *
            (pauliPairTensor μ * conjPairMatrix U (pauliPairTensor ν)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, secondMomentOp_apply]
      have hterm (x y : (Fin n → Fin 2) × (Fin n → Fin 2)) :
          pauliPairTensor μ x y *
              (∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
                ((p U).toReal : ℂ) * conjPairMatrix U (pauliPairTensor ν) y x) =
            ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
              ((p U).toReal : ℂ) *
                (pauliPairTensor μ x y * conjPairMatrix U (pauliPairTensor ν) y x) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun U ↦ ?_; ring
      have hs (x y : (Fin n → Fin 2) × (Fin n → Fin 2)) :
          Summable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
            ((p U).toReal : ℂ) *
              (pauliPairTensor μ x y * conjPairMatrix U (pauliPairTensor ν) y x) := by
        have hm := (summable_secondMomentOp hp_unit (pauliPairTensor ν) y x).mul_left
          (pauliPairTensor μ x y)
        refine hm.congr fun U ↦ ?_; ring
      simp_rw [hterm]
      rw [Finset.sum_congr rfl fun x _ ↦
        (Summable.tsum_finsetSum fun y _ ↦ hs x y).symm]
      rw [← Summable.tsum_finsetSum fun x _ ↦ summable_sum fun y _ ↦ hs x y]
      refine tsum_congr fun U ↦ ?_
      rw [Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
    rw [hlin, ← tsum_mul_left]
    refine tsum_congr fun U ↦ ?_; ring
  have heq_c :
      (p.toMeasure.real S : ℂ) =
        ((4 : ℂ) ^ n)⁻¹ * (pauliPairTensor μ * secondMomentOp p (pauliPairTensor ν)).trace := by
    rw [hprob, htr_sec]
    refine tsum_congr fun U ↦ ?_
    by_cases hU : U ∈ p.support
    · rw [mul_assoc ((p U).toReal : ℂ),
        trace_pauliPairTensor_mul_conjPairMatrix_of_isClifford (hp U hU) ν μ]
    · have h0 : p U = 0 := by simpa [PMF.mem_support_iff] using hU
      simp [h0]
  have hre := congrArg Complex.re heq_c
  rw [Complex.ofReal_re] at hre
  exact hre

end Papers.arxiv_2608_18536
