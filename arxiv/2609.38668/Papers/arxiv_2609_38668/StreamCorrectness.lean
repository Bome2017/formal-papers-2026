module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.BlockNoise

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Variance

/-!
# Fixed-Key MGF, Key-Norm Law, and Polynomial Recurrence (`arXiv:2609.38668v1`)

Formalizes the Lemma 6.2 conditional MGF bound, Section 6.2 multi-block Bernstein union bounds,
the exact finite squared-norm law (`\eqref{eq:Slaw}`, Section 6.3), and the polynomial differential
recurrence (`\eqref{eq:recurrence}`, Section 14.1) of Andrea Rondelli, *"Z-Sigil: A Public-Key
Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `fixedKeyError_mgf_le`, `averaged_bernstein_union_64_lt`, `averaged_bernstein_union_16_64_lt`:
  conditional MGF bound `≤ exp(η (S + 1) t^2 / 4)` (Lemma 6.2 proof) and Section 6.2 numerical
  union bounds `< 2 ^ (-173)` and `< 2 ^ (-169)`.
* `keyPairPMF`, `keyNormPoly`, `keyNormPolyInt`, `keyPairCoeffEquiv`,
  `keySqNorm_keyPairCoeffEquiv`, `prob_keySqNorm_two_eq`, `expectation_keySqNorm_two`,
  `expectation_keySqNorm_two_default`, `variance_keySqNorm_two`, `variance_keySqNorm_two_default`:
  exact finite law `Pr(S = s) = 16^(-h) [z^s](6 + 8 z + 2 z^4)^h`, mean `1536`, and variance `2304`
  (`\eqref{eq:Slaw}`).
* `natDegree_keyNormPoly_le`, `sum_coeff_keyNormPoly`, `coeff_zero_keyNormPoly`,
  `keyNormPoly_int_derivative_eq`, `keyNormPoly_coeff_recurrence`, `tail_prob_keySqNorm_two_eq`:
  degree bound, `16^h` normalisation, ODE `(6 + 8 X + 2 X^4) C' = h (8 + 8 X^3) C`, exact integer
  recurrence `\eqref{eq:recurrence}`, and finite tail sum.

## Source correspondence

* Section 6.2 (line 623) & Lemma 6.2 MGF (line 633): `fixedKeyError_mgf_le`,
  `averaged_bernstein_union_64_lt`, `averaged_bernstein_union_16_64_lt`.
* Section 6.3 (`\eqref{eq:Slaw}`, lines 640–644) & Section 14.1 (`\eqref{eq:recurrence}`,
  lines 1123–1127): `keyPairPMF`, `keyNormPoly`, `prob_keySqNorm_two_eq`,
  `expectation_keySqNorm_two`, `variance_keySqNorm_two`, `sum_coeff_keyNormPoly`,
  `coeff_zero_keyNormPoly`, `keyNormPoly_int_derivative_eq`, `keyNormPoly_coeff_recurrence`,
  `tail_prob_keySqNorm_two_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2609_38668

/-! ### Lemma 6.2 conditional MGF and Section 6.2 multi-block union bounds -/

section FixedKeyMGFAndAveragedUnion

/-- Lemma 6.2 conditional MGF bound (`\label{lem:fixedkey}`, line 633):
`𝔼[exp(t * δ_c) | s_int, e_int] ≤ exp(η * (S + 1) * t^2 / 4)`. -/
theorem fixedKeyError_mgf_le {n k : ℕ} (hn : 1 ≤ n) (η : ℕ)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n) (t : ℝ) :
    ∫ coins, Real.exp (t * (intCoeffEquiv n hn
        (unreducedError s_int e_int coins.1 coins.2.1 coins.2.2) c : ℝ))
      ∂(encBlockCoinsPMF n k η hn).toMeasure ≤
      Real.exp ((η : ℝ) * ((keySqNorm k n hn s_int e_int : ℝ) + 1) * t ^ 2 / 4) := by
  rw [encBlockCoinsPMF_toMeasure_eq_map_pi,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [unreducedError_blockCoinsCoeffEquiv hn s_int e_int c]
  let w := fixedKeyNoiseWeight hn s_int e_int c
  let ν : Measure ℤ := (cbdPMF η).toMeasure
  change mgf (fun ω : Fin ((k * n + k * n) + n) → ℤ ↦
    ∑ idx, (w idx : ℝ) * (ω idx : ℝ)) (Measure.pi fun _ ↦ ν) t ≤ _
  rw [TauCeti.mgf_sum_pi (μ := fun _ ↦ ν) (fun idx (z : ℤ) ↦ (w idx : ℝ) * (z : ℝ)) t]
  have hterm : ∀ idx : Fin ((k * n + k * n) + n),
      mgf (fun z : ℤ ↦ (w idx : ℝ) * (z : ℝ)) ν t ≤
        Real.exp ((η : ℝ) * (w idx : ℝ) ^ 2 * t ^ 2 / 4) := fun idx ↦ by
    have hsub := (hasSubgaussianMGF_cbd η).mgf_le (t * (w idx : ℝ))
    have heq : mgf (fun z : ℤ ↦ (w idx : ℝ) * (z : ℝ)) ν t =
        mgf (fun z : ℤ ↦ (z : ℝ)) ν (t * (w idx : ℝ)) := by
      simp only [mgf]; congr 1; ext z; congr 1; ring
    rw [heq]
    refine hsub.trans_eq ?_
    rw [Real.coe_toNNReal ((η : ℝ) / 2) (by positivity)]; ring_nf
  calc ∏ idx : Fin ((k * n + k * n) + n), mgf (fun z : ℤ ↦ (w idx : ℝ) * (z : ℝ)) ν t
      ≤ ∏ idx : Fin ((k * n + k * n) + n), Real.exp ((η : ℝ) * (w idx : ℝ) ^ 2 * t ^ 2 / 4) :=
        Finset.prod_le_prod₀ (fun idx _ ↦ mgf_nonneg) (fun idx _ ↦ hterm idx)
    _ = Real.exp (∑ idx, (η : ℝ) * (w idx : ℝ) ^ 2 * t ^ 2 / 4) := (Real.exp_sum _ _).symm
    _ = Real.exp ((η : ℝ) * (∑ idx, (w idx : ℝ) ^ 2) * t ^ 2 / 4) := by
        congr 1
        calc ∑ idx, (η : ℝ) * (w idx : ℝ) ^ 2 * t ^ 2 / 4
            = ∑ idx, ((η : ℝ) * (t ^ 2 / 4)) * (w idx : ℝ) ^ 2 :=
              Finset.sum_congr rfl fun idx _ ↦ by ring
          _ = ((η : ℝ) * (t ^ 2 / 4)) * ∑ idx, (w idx : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = (η : ℝ) * (∑ idx, (w idx : ℝ) ^ 2) * t ^ 2 / 4 := by ring
    _ = Real.exp ((η : ℝ) * ((keySqNorm k n hn s_int e_int : ℝ) + 1) * t ^ 2 / 4) := by
        rw [sum_sq_fixedKeyNoiseWeight]

private lemma exp_lt_two_zpow_of_lt {x : ℝ} (m : ℤ)
    (hx : x < (m : ℝ) * Real.log 2) : Real.exp x < (2 : ℝ) ^ m := by
  have h2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
  rw [h2]; exact Real.exp_lt_exp.mpr hx

/-- Section 6.2 (line 623): for a 64-block trajectory independent of key generation, the
`64 * 256`-event Bernstein union bound is strictly below `2 ^ (-173)`. -/
theorem averaged_bernstein_union_64_lt :
    2 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3))) <
      (2 : ℝ) ^ (-173 : ℤ) := by
  have hexp : Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3))) < (2 : ℝ) ^ (-188 : ℤ) :=
    exp_lt_two_zpow_of_lt (-188) (by linarith [Real.log_two_lt_d9])
  calc 2 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3)))
      < 2 * 64 * 256 * (2 : ℝ) ^ (-188 : ℤ) := by linarith
    _ = (2 : ℝ) ^ (-173 : ℤ) := by norm_num

/-- Section 6.2 (line 623): conservative union bound over all `T * L * n = 16 * 64 * 256`
position/fibre coefficients is strictly below `2 ^ (-169)`. -/
theorem averaged_bernstein_union_16_64_lt :
    2 * 16 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3))) <
      (2 : ℝ) ^ (-169 : ℤ) := by
  calc 2 * 16 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3)))
      = 16 * (2 * 64 * 256 * Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3)))) := by ring
    _ < 16 * (2 : ℝ) ^ (-173 : ℤ) := by linarith [averaged_bernstein_union_64_lt]
    _ = (2 : ℝ) ^ (-169 : ℤ) := by norm_num

end FixedKeyMGFAndAveragedUnion

/-! ### Exact law of `S = keySqNorm` (`eq:Slaw`) and recurrence (`eq:recurrence`) -/

section KeyNormLawAndRecurrence

/-- Joint distribution of one fibre's integer key pair `(s_int, e_int) ~ CBD_η^k × CBD_η^k`
(Section 4.1 & Section 6.3). -/
def keyPairPMF (n k η : ℕ) (hn : 1 ≤ n) :
    PMF ((Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n)) :=
  (cbdVecPMF n k η hn).bind fun s_int ↦
    (cbdVecPMF n k η hn).map fun e_int ↦ (s_int, e_int)

/-- Definitional expansion of `keyPairPMF`. -/
theorem keyPairPMF_def (n k η : ℕ) (hn : 1 ≤ n) :
    keyPairPMF n k η hn =
      (cbdVecPMF n k η hn).bind fun s_int ↦
        (cbdVecPMF n k η hn).map fun e_int ↦ (s_int, e_int) := by rfl

/-- Generating polynomial `(6 + 8 X + 2 X^4)^h` of the squared Euclidean norm of `h` independent
`CBD_2` samples (`\eqref{eq:Slaw}`, `\eqref{eq:recurrence}`). -/
def keyNormPoly (h : ℕ) : Polynomial ℕ :=
  (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) ^ h

/-- Definitional expansion of `keyNormPoly`. -/
theorem keyNormPoly_def (h : ℕ) :
    keyNormPoly h = (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) ^ h := by rfl

/-- Integer-coefficient generating polynomial `(6 + 8 X + 2 X^4)^h ∈ ℤ[X]`
(`\eqref{eq:recurrence}`). -/
def keyNormPolyInt (h : ℕ) : Polynomial ℤ :=
  (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) ^ h

/-- Definitional expansion of `keyNormPolyInt`. -/
theorem keyNormPolyInt_def (h : ℕ) :
    keyNormPolyInt h = (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) ^ h := by rfl

private def twoMulSplitEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
  (Fin.castOrderIso (two_mul m)).toEquiv.trans finSumFinEquiv.symm

/-- Flattened `(k * n + k * n)` integer-coefficient equivalence for `(s_int, e_int)` pairs. -/
def keyPairCoeffEquiv (k n : ℕ) (hn : 1 ≤ n) :
    (Fin (2 * (k * n)) → ℤ) ≃
      (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) where
  toFun ω :=
    (fun p ↦ (intCoeffEquiv n hn).symm fun j ↦
        ω ((twoMulSplitEquiv (k * n)).symm (Sum.inl (finProdFinEquiv (p, j)))),
     fun p ↦ (intCoeffEquiv n hn).symm fun j ↦
        ω ((twoMulSplitEquiv (k * n)).symm (Sum.inr (finProdFinEquiv (p, j)))))
  invFun se idx :=
    match twoMulSplitEquiv (k * n) idx with
    | Sum.inl a => vecIntCoeff k n hn se.1 a
    | Sum.inr a => vecIntCoeff k n hn se.2 a
  left_inv ω := by
    ext idx
    rcases h : twoMulSplitEquiv (k * n) idx with a | a
    · have hidx : (twoMulSplitEquiv (k * n)).symm (Sum.inl a) = idx :=
        (Equiv.symm_apply_eq _).mpr h.symm
      rw [← hidx]; dsimp only
      rw [Equiv.apply_symm_apply]; dsimp only
      rw [vecIntCoeff_apply, intCoeffEquiv_apply_symm, finProdFinEquiv.apply_symm_apply]
    · have hidx : (twoMulSplitEquiv (k * n)).symm (Sum.inr a) = idx :=
        (Equiv.symm_apply_eq _).mpr h.symm
      rw [← hidx]; dsimp only
      rw [Equiv.apply_symm_apply]; dsimp only
      rw [vecIntCoeff_apply, intCoeffEquiv_apply_symm, finProdFinEquiv.apply_symm_apply]
  right_inv := by
    rintro ⟨s_int, e_int⟩
    ext p <;> apply (intCoeffEquiv n hn).injective <;> ext j <;>
      simp [vecIntCoeff_apply]

/-- `keySqNorm` under `keyPairCoeffEquiv` equals the sum of squared coordinates on `Fin (2*k*n)`. -/
theorem keySqNorm_keyPairCoeffEquiv (k n : ℕ) (hn : 1 ≤ n) (ω : Fin (2 * (k * n)) → ℤ) :
    keySqNorm k n hn (keyPairCoeffEquiv k n hn ω).1 (keyPairCoeffEquiv k n hn ω).2 =
      ∑ idx : Fin (2 * (k * n)), (ω idx).natAbs ^ 2 := by
  have hsymm : (keyPairCoeffEquiv k n hn).symm (keyPairCoeffEquiv k n hn ω) = ω :=
    (keyPairCoeffEquiv k n hn).symm_apply_apply ω
  rw [keySqNorm_def, ← (twoMulSplitEquiv (k * n)).symm.sum_comp, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
  · have h := congrFun hsymm ((twoMulSplitEquiv (k * n)).symm (Sum.inl a))
    dsimp only [keyPairCoeffEquiv, Equiv.coe_fn_symm_mk] at h
    rw [Equiv.apply_symm_apply] at h; dsimp only at h
    change vecIntCoeff k n hn ((keyPairCoeffEquiv k n hn) ω).1 a = _ at h
    rw [h]
  · have h := congrFun hsymm ((twoMulSplitEquiv (k * n)).symm (Sum.inr a))
    dsimp only [keyPairCoeffEquiv, Equiv.coe_fn_symm_mk] at h
    rw [Equiv.apply_symm_apply] at h; dsimp only at h
    change vecIntCoeff k n hn ((keyPairCoeffEquiv k n hn) ω).2 a = _ at h
    rw [h]

private lemma keyPairPMF_eq_map_finPiPMF (n k η : ℕ) (hn : 1 ≤ n) :
    keyPairPMF n k η hn =
      (finPiPMF fun _ : Fin (2 * (k * n)) ↦ cbdPMF η).map (keyPairCoeffEquiv k n hn) := by
  classical
  ext ⟨s_int, e_int⟩
  rw [PMF.map_apply, tsum_eq_single ((keyPairCoeffEquiv k n hn).symm (s_int, e_int))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, finPiPMF_apply]
    rw [keyPairPMF_def, PMF.bind_apply, tsum_eq_single s_int]
    · rw [PMF.map_apply, tsum_eq_single e_int]
      · simp only [↓reduceIte, cbdVecPMF_apply, cbdPolyPMF_apply]
        rw [← (twoMulSplitEquiv (k * n)).symm.prod_comp, Fintype.prod_sum_type]
        simp_rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
        congr 1 <;> refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        · dsimp only [keyPairCoeffEquiv, Equiv.coe_fn_symm_mk]
          rw [Equiv.apply_symm_apply]; dsimp only
          rw [vecIntCoeff_apply, finProdFinEquiv.symm_apply_apply]
        · dsimp only [keyPairCoeffEquiv, Equiv.coe_fn_symm_mk]
          rw [Equiv.apply_symm_apply]; dsimp only
          rw [vecIntCoeff_apply, finProdFinEquiv.symm_apply_apply]
      · intro e' he'; simp [he'.symm]
    · intro s' hs'
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun e' ↦ ?_).trans tsum_zero)
      simp [hs'.symm]
  · intro ω hω
    simp [show (s_int, e_int) ≠ keyPairCoeffEquiv k n hn ω from fun h ↦ hω (by rw [h]; simp)]

private lemma keyPairPMF_toMeasure_eq_map_pi (n k η : ℕ) (hn : 1 ≤ n) :
    (keyPairPMF n k η hn).toMeasure =
      (Measure.pi fun _ : Fin (2 * (k * n)) ↦ (cbdPMF η).toMeasure).map
        (keyPairCoeffEquiv k n hn) := by
  rw [keyPairPMF_eq_map_finPiPMF, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    finPiPMF_toMeasure_eq_pi]

private lemma cbdPMF_two_bind_toMeasure_real {β : Type*} [MeasurableSpace β]
    (K : ℤ → PMF β) {E : Set β} (hE : MeasurableSet E) :
    ((cbdPMF 2).bind K).toMeasure.real E =
      (6 / 16 : ℝ) * (K 0).toMeasure.real E +
      (4 / 16 : ℝ) * (K 1).toMeasure.real E +
      (4 / 16 : ℝ) * (K (-1)).toMeasure.real E +
      (1 / 16 : ℝ) * (K 2).toMeasure.real E +
      (1 / 16 : ℝ) * (K (-2)).toMeasure.real E := by
  rw [Measure.real_def, PMF.toMeasure_bind_apply (cbdPMF 2) K E hE]
  have hsupp : ∀ z : ℤ, z ∉ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      cbdPMF 2 z * (K z).toMeasure E = 0 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases show z < -2 ∨ 2 < z by omega with hlt | hgt
    · simp [cbdPMF_apply_eq_zero_of_lt hlt]
    · simp [cbdPMF_apply_eq_zero_of_gt hgt]
  rw [tsum_eq_sum hsupp, ENNReal.toReal_sum (fun z _ ↦ ENNReal.mul_ne_top
    (PMF.apply_ne_top _ z) (measure_ne_top _ E))]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [ENNReal.toReal_mul, ← Measure.real_def, cbdPMF_two_zero, cbdPMF_two_one,
    cbdPMF_two_neg_one, cbdPMF_two_two, cbdPMF_two_neg_two]
  ring

private lemma coeff_base_mul (Q : Polynomial ℕ) (s : ℕ) :
    ((6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) * Q).coeff s =
      6 * Q.coeff s + (if 1 ≤ s then 8 * Q.coeff (s - 1) else 0) +
        (if 4 ≤ s then 2 * Q.coeff (s - 4) else 0) := by
  have h6 : ((6 : Polynomial ℕ) * Q).coeff s = 6 * Q.coeff s := by
    rw [show (6 : Polynomial ℕ) = Polynomial.C 6 by rfl, Polynomial.coeff_C_mul]
  have h8 : (8 * Polynomial.X * Q).coeff s = if 1 ≤ s then 8 * Q.coeff (s - 1) else 0 := by
    rw [mul_assoc, show (8 : Polynomial ℕ) = Polynomial.C 8 by rfl, Polynomial.coeff_C_mul]
    rcases s with _ | s'
    · simp
    · simp [Polynomial.coeff_X_mul]
  have h2 : (2 * Polynomial.X ^ 4 * Q).coeff s = if 4 ≤ s then 2 * Q.coeff (s - 4) else 0 := by
    rw [mul_assoc, show (2 : Polynomial ℕ) = Polynomial.C 2 by rfl, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
    split_ifs <;> rfl
  calc ((6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) * Q).coeff s
      = ((6 : Polynomial ℕ) * Q + 8 * Polynomial.X * Q + 2 * Polynomial.X ^ 4 * Q).coeff s := by
          ring_nf
    _ = ((6 : Polynomial ℕ) * Q).coeff s + (8 * Polynomial.X * Q).coeff s +
          (2 * Polynomial.X ^ 4 * Q).coeff s := by
          rw [Polynomial.coeff_add, Polynomial.coeff_add]
    _ = _ := by rw [h6, h8, h2]

private lemma finPiPMF_zero_eq' {α : Type*} (p : Fin 0 → PMF α) :
    finPiPMF p = PMF.pure finZeroElim := by
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_zero, PMF.pure_apply,
    ite_eq_left (Subsingleton.elim _ _)]

private lemma finPiPMF_succ_eq' {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPiPMF p = (p 0).bind fun x ↦ (finPiPMF fun i ↦ p i.succ).map (Fin.cons x) := by
  classical
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hpt (x : α) : p 0 x * ((finPiPMF fun i ↦ p i.succ).map (Fin.cons x)) f =
      if x = f 0 then p 0 (f 0) * ∏ i : Fin m, p i.succ (f i.succ) else 0 := by
    rw [PMF.map_apply]
    split_ifs with hx
    · subst hx; congr 1
      refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans ?_
      · simp [show f ≠ Fin.cons (f 0) g from fun h ↦
          hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
      · have hcons : Fin.cons (f 0) (Fin.tail f) = f := by
          ext i; cases i using Fin.cases <;> rfl
        rw [ite_eq_left hcons.symm, finPiPMF_apply]; rfl
    · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
      simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
  simp_rw [hpt]
  rw [tsum_ite_eq]

private lemma prob_sum_sq_finPiPMF_two (h s : ℕ) :
    (finPiPMF fun _ : Fin h ↦ cbdPMF 2).toMeasure.real
        {ω | ∑ i : Fin h, (ω i).natAbs ^ 2 = s} =
      ((keyNormPoly h).coeff s : ℝ) / (16 : ℝ) ^ h := by
  induction h generalizing s with
  | zero =>
    rw [finPiPMF_zero_eq', Measure.real_def,
      PMF.toMeasure_pure_apply finZeroElim _ MeasurableSet.of_discrete,
      keyNormPoly_def, pow_zero, pow_zero, div_one]
    rcases s with _ | s' <;> simp [Polynomial.coeff_one]
  | succ h ih =>
    rw [finPiPMF_succ_eq', cbdPMF_two_bind_toMeasure_real _ MeasurableSet.of_discrete]
    have hmap : ∀ z : ℤ,
        ((finPiPMF fun _ : Fin h ↦ cbdPMF 2).map (Fin.cons z)).toMeasure.real
          {ω' : Fin (h + 1) → ℤ | ∑ i : Fin (h + 1), (ω' i).natAbs ^ 2 = s} =
        if z.natAbs ^ 2 ≤ s then
          ((keyNormPoly h).coeff (s - z.natAbs ^ 2) : ℝ) / (16 : ℝ) ^ h
        else 0 := fun z ↦ by
      rw [Measure.real_def,
        PMF.toMeasure_map_apply (Fin.cons z) (finPiPMF fun _ : Fin h ↦ cbdPMF 2)
          {ω' : Fin (h + 1) → ℤ | ∑ i : Fin (h + 1), (ω' i).natAbs ^ 2 = s}
          Measurable.of_discrete MeasurableSet.of_discrete,
        ← Measure.real_def]
      have hset : (Fin.cons z ⁻¹' {ω' : Fin (h + 1) → ℤ | ∑ i, (ω' i).natAbs ^ 2 = s}) =
          if z.natAbs ^ 2 ≤ s then {ω : Fin h → ℤ | ∑ i, (ω i).natAbs ^ 2 = s - z.natAbs ^ 2}
          else ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        split_ifs with hle <;> simp <;> omega
      rw [hset]; split_ifs with hle
      · exact ih (s - z.natAbs ^ 2)
      · simp
    simp_rw [hmap]
    have hcoeff : (keyNormPoly (h + 1)).coeff s =
        6 * (keyNormPoly h).coeff s + (if 1 ≤ s then 8 * (keyNormPoly h).coeff (s - 1) else 0) +
          (if 4 ≤ s then 2 * (keyNormPoly h).coeff (s - 4) else 0) := by
      rw [keyNormPoly_def, pow_succ', ← keyNormPoly_def, coeff_base_mul]
    rw [hcoeff, pow_succ']
    push_cast
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    split_ifs <;> ring

/-- Exact finite law `\eqref{eq:Slaw}` (line 642): for `η = 2` and `h = 2 * (k * n)`,
`Pr(S = s) = 16^(-h) * [z^s](6 + 8 z + 2 z^4)^h`. -/
theorem prob_keySqNorm_two_eq {n k : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (keyPairPMF n k 2 hn).toMeasure.real {se | keySqNorm k n hn se.1 se.2 = s} =
      ((keyNormPoly (2 * (k * n))).coeff s : ℝ) / (16 : ℝ) ^ (2 * (k * n)) := by
  rw [keyPairPMF_eq_map_finPiPMF, Measure.real_def,
    PMF.toMeasure_map_apply (keyPairCoeffEquiv k n hn) _ _ Measurable.of_discrete
      MeasurableSet.of_discrete,
    ← Measure.real_def]
  simp_rw [Set.preimage_ofPred_eq, keySqNorm_keyPairCoeffEquiv]
  exact prob_sum_sq_finPiPMF_two (2 * (k * n)) s

private lemma ae_mem_support_cbdTwo :
    ∀ᵐ z ∂(cbdPMF 2).toMeasure, -2 ≤ z ∧ z ≤ 2 := by
  rw [ae_iff]
  have hs : MeasurableSet {z : ℤ | ¬(-2 ≤ z ∧ z ≤ 2)} := MeasurableSet.of_discrete
  rw [PMF.toMeasure_apply_eq_zero_iff (cbdPMF 2) hs, Set.disjoint_iff]
  intro z ⟨hz1, hz2⟩
  rw [cbdPMF_support] at hz1; exact hz2 hz1

private lemma integral_cbdTwo (φ : ℤ → ℝ) :
    ∫ z : ℤ, φ z ∂(cbdPMF 2).toMeasure = ∑' z : ℤ, (cbdPMF 2 z).toReal * φ z := by
  have hint : Integrable φ (cbdPMF 2).toMeasure := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ k ∈ Finset.Icc (-2 : ℤ) 2, ‖φ k‖) ?_
    filter_upwards [ae_mem_support_cbdTwo] with z hz
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (φ k)) (Finset.mem_Icc.mpr hz)
  simpa only [smul_eq_mul] using PMF.integral_eq_tsum (cbdPMF 2) φ hint

private lemma memLp_cbdTwo (φ : ℤ → ℝ) : MemLp φ 2 (cbdPMF 2).toMeasure := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ k ∈ Finset.Icc (-2 : ℤ) 2, ‖φ k‖) ?_
  filter_upwards [ae_mem_support_cbdTwo] with z hz
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (φ k)) (Finset.mem_Icc.mpr hz)

/-- Mean `\eqref{eq:Slaw}` (line 642): `𝔼[S] = 2 * k * n` for `η = 2`. -/
theorem expectation_keySqNorm_two {n k : ℕ} (hn : 1 ≤ n) :
    ∫ se, (keySqNorm k n hn se.1 se.2 : ℝ) ∂(keyPairPMF n k 2 hn).toMeasure =
      2 * (k : ℝ) * (n : ℝ) := by
  rw [keyPairPMF_toMeasure_eq_map_pi,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  let h := 2 * (k * n)
  let μ : Measure (Fin h → ℤ) := Measure.pi fun _ : Fin h ↦ (cbdPMF 2).toMeasure
  have hcast : ∀ ω : Fin h → ℤ,
      (keySqNorm k n hn (keyPairCoeffEquiv k n hn ω).1 (keyPairCoeffEquiv k n hn ω).2 : ℝ) =
        ∑ idx : Fin h, (ω idx : ℝ) ^ 2 := fun ω ↦ by
    rw [keySqNorm_keyPairCoeffEquiv]; push_cast
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  simp_rw [hcast]
  have hint : ∀ idx : Fin h, Integrable (fun ω : Fin h → ℤ ↦ (ω idx : ℝ) ^ 2) μ := fun idx ↦
    ((memLp_cbdTwo (fun z : ℤ ↦ (z : ℝ) ^ 2)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin h ↦ (cbdPMF 2).toMeasure) idx)).integrable one_le_two
  rw [integral_finsetSum _ fun idx _ ↦ hint idx]
  have hterm : ∀ idx : Fin h, (∫ ω : Fin h → ℤ, (ω idx : ℝ) ^ 2 ∂μ) = 1 := fun idx ↦ by
    rw [integral_comp_eval (μ := fun _ : Fin h ↦ (cbdPMF 2).toMeasure)
      (f := fun z : ℤ ↦ (z : ℝ) ^ 2) (i := idx) Measurable.of_discrete.aestronglyMeasurable,
      integral_cbdTwo, cbdTwoSqExpectation]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- At default parameters `n = 256, k = 3, η = 2`, `𝔼[S] = 1536` (`\eqref{eq:Slaw}`). -/
theorem expectation_keySqNorm_two_default :
    ∫ se, (keySqNorm defaultK defaultN (by decide) se.1 se.2 : ℝ)
      ∂(keyPairPMF defaultN defaultK 2 (by decide)).toMeasure = 1536 := by
  rw [expectation_keySqNorm_two (n := defaultN) (k := defaultK) (by decide)]; norm_num

/-- Variance `\eqref{eq:Slaw}` (line 642): `Var(S) = 3 * k * n` for `η = 2`. -/
theorem variance_keySqNorm_two {n k : ℕ} (hn : 1 ≤ n) :
    Var[fun se ↦ (keySqNorm k n hn se.1 se.2 : ℝ); (keyPairPMF n k 2 hn).toMeasure] =
      3 * (k : ℝ) * (n : ℝ) := by
  rw [keyPairPMF_toMeasure_eq_map_pi,
    variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  let h := 2 * (k * n)
  let μ : Measure (Fin h → ℤ) := Measure.pi fun _ : Fin h ↦ (cbdPMF 2).toMeasure
  let Y : Fin h → (Fin h → ℤ) → ℝ := fun idx ω ↦ (ω idx : ℝ) ^ 2
  have hfn : ((fun se ↦ (keySqNorm k n hn se.1 se.2 : ℝ)) ∘ keyPairCoeffEquiv k n hn) =
      fun ω : Fin h → ℤ ↦ ∑ idx : Fin h, (1 : ℝ) * Y idx ω := by
    ext ω; dsimp only [Function.comp_apply, Y]
    rw [keySqNorm_keyPairCoeffEquiv]; push_cast
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [one_mul, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [hfn]
  have hY_mem : ∀ idx : Fin h, MemLp (Y idx) 2 μ := fun idx ↦
    (memLp_cbdTwo (fun z : ℤ ↦ (z : ℝ) ^ 2)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin h ↦ (cbdPMF 2).toMeasure) idx)
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_pi (μ := fun _ : Fin h ↦ (cbdPMF 2).toMeasure) (X := fun _ (z : ℤ) ↦ (z : ℝ) ^ 2)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hY_var : ∀ idx : Fin h, Var[Y idx; μ] = 3 / 2 := fun idx ↦ by
    have hmean : ∫ ω, Y idx ω ∂μ = 1 := by
      change ∫ ω, (ω idx : ℝ) ^ 2 ∂μ = 1
      rw [integral_comp_eval (μ := fun _ : Fin h ↦ (cbdPMF 2).toMeasure)
        (f := fun z : ℤ ↦ (z : ℝ) ^ 2) (i := idx) Measurable.of_discrete.aestronglyMeasurable,
        integral_cbdTwo, cbdTwoSqExpectation]
    rw [variance_eq_integral (hY_mem idx).aemeasurable, hmean]
    have hexpand : ∀ ω : Fin h → ℤ, (Y idx ω - 1) ^ 2 = (Y idx ω) ^ 2 - 2 * Y idx ω + 1 :=
      fun _ ↦ by ring
    simp_rw [hexpand]
    have h4 : Integrable (fun ω : Fin h → ℤ ↦ (Y idx ω) ^ 2) μ :=
      ((memLp_cbdTwo (fun z : ℤ ↦ ((z : ℝ) ^ 2) ^ 2)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin h ↦ (cbdPMF 2).toMeasure) idx)).integrable one_le_two
    have h2 : Integrable (Y idx) μ := (hY_mem idx).integrable one_le_two
    have hsub : Integrable (fun ω : Fin h → ℤ ↦ (Y idx ω) ^ 2 - 2 * Y idx ω) μ :=
      h4.sub (h2.const_mul 2)
    change (∫ ω : Fin h → ℤ, ((Y idx ω) ^ 2 - 2 * Y idx ω) + (fun _ : Fin h → ℤ ↦ (1 : ℝ)) ω ∂μ) =
      3 / 2
    rw [integral_add hsub (integrable_const 1), integral_sub h4 (h2.const_mul 2),
      integral_const_mul, hmean, integral_const]
    have hm2 : ∫ ω : Fin h → ℤ, (Y idx ω) ^ 2 ∂μ = 5 / 2 := by
      change ∫ ω : Fin h → ℤ, ((ω idx : ℝ) ^ 2) ^ 2 ∂μ = 5 / 2
      rw [integral_comp_eval (μ := fun _ : Fin h ↦ (cbdPMF 2).toMeasure)
        (f := fun z : ℤ ↦ ((z : ℝ) ^ 2) ^ 2) (i := idx)
        Measurable.of_discrete.aestronglyMeasurable, integral_cbdTwo, cbdTwoSqSecondMoment]
    rw [hm2]; simp; norm_num
  rw [TauCeti.Probability.variance_weighted_coordinate_sum (fun _ : Fin h ↦ (1 : ℝ)) hY_mem
    (fun _ _ hij ↦ hY_indep.indepFun hij)]
  simp only [one_pow, one_mul, hY_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h,
    nsmul_eq_mul]
  push_cast; ring

/-- At default parameters `n = 256, k = 3, η = 2`, `Var(S) = 2304` (`\eqref{eq:Slaw}`). -/
theorem variance_keySqNorm_two_default :
    Var[fun se ↦ (keySqNorm defaultK defaultN (by decide) se.1 se.2 : ℝ);
      (keyPairPMF defaultN defaultK 2 (by decide)).toMeasure] = 2304 := by
  rw [variance_keySqNorm_two (n := defaultN) (k := defaultK) (by decide)]; norm_num

/-- Degree bound `(keyNormPoly h).natDegree ≤ 4 * h`. -/
theorem natDegree_keyNormPoly_le (h : ℕ) : (keyNormPoly h).natDegree ≤ 4 * h := by
  rw [keyNormPoly_def]
  have hbase : (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4 : Polynomial ℕ).natDegree ≤ 4 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left h hbase).trans_eq (mul_comm h 4))

/-- Normalization check `∑_{s=0}^{4h} c_s = 16^h` (Section 14.1, line 1127). -/
theorem sum_coeff_keyNormPoly (h : ℕ) :
    ∑ s ∈ Finset.range (4 * h + 1), (keyNormPoly h).coeff s = 16 ^ h := by
  have hev := Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (natDegree_keyNormPoly_le h)) (1 : ℕ)
  simp only [one_pow, mul_one] at hev
  rw [← hev, keyNormPoly_def, Polynomial.eval_pow]; simp

/-- Initial coefficient `c_0 = 6^h` (`\eqref{eq:recurrence}`, line 1125). -/
theorem coeff_zero_keyNormPoly (h : ℕ) : (keyNormPoly h).coeff 0 = 6 ^ h := by
  rw [Polynomial.coeff_zero_eq_eval_zero, keyNormPoly_def, Polynomial.eval_pow]; simp

/-- Polynomial differential identity `(6 + 8 X + 2 X^4) C' = h (8 + 8 X^3) C` over `ℤ`
(Section 14.1, line 1123). -/
theorem keyNormPoly_int_derivative_eq (h : ℕ) :
    (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) * Polynomial.derivative (keyNormPolyInt h) =
      (h : Polynomial ℤ) * (8 + 8 * Polynomial.X ^ 3) * keyNormPolyInt h := by
  let P : Polynomial ℤ := 6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4
  have hdP : Polynomial.derivative P = 8 + 8 * Polynomial.X ^ 3 := by
    dsimp [P]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_ofNat,
      zero_add, show (8 : Polynomial ℤ) = Polynomial.C 8 by rfl, Polynomial.derivative_C_mul_X,
      show (2 : Polynomial ℤ) = Polynomial.C 2 by rfl, Polynomial.derivative_C_mul_X_pow]
    push_cast; ring
  rcases h with _ | h'
  · simp [keyNormPolyInt_def]
  · rw [keyNormPolyInt_def, Polynomial.derivative_pow, hdP]
    simp only [Nat.add_sub_cancel]
    calc (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) *
          (Polynomial.C ((h' + 1 : ℕ) : ℤ) * P ^ h' * (8 + 8 * Polynomial.X ^ 3))
        = (Polynomial.C ((h' + 1 : ℕ) : ℤ)) * (8 + 8 * Polynomial.X ^ 3) *
            (P ^ h' * (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4)) := by ring
      _ = ((h' + 1 : ℕ) : Polynomial ℤ) * (8 + 8 * Polynomial.X ^ 3) * P ^ (h' + 1) := by
          rw [Polynomial.C_eq_natCast]; dsimp [P]; rw [← pow_succ]

private lemma keyNormPolyInt_coeff_eq (h s : ℕ) :
    (keyNormPolyInt h).coeff s = ((keyNormPoly h).coeff s : ℤ) := by
  have hmap : (keyNormPoly h).map (Nat.castRingHom ℤ) = keyNormPolyInt h := by
    rw [keyNormPoly_def, keyNormPolyInt_def]; simp
  rw [← hmap, Polynomial.coeff_map]; rfl

/-- Exact coefficient recurrence `\eqref{eq:recurrence}` (Section 14.1, line 1125): for `1 ≤ s`,
`6 s c_s = 8 (h - s + 1) c_{s-1} + 2 (4h - s + 4) c_{s-4}` (with `c_{<0} = 0`). -/
theorem keyNormPoly_coeff_recurrence (h : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    6 * (s : ℤ) * ((keyNormPoly h).coeff s : ℤ) =
      8 * ((h : ℤ) - (s : ℤ) + 1) * ((keyNormPoly h).coeff (s - 1) : ℤ) +
        2 * (4 * (h : ℤ) - (s : ℤ) + 4) *
          (if 4 ≤ s then ((keyNormPoly h).coeff (s - 4) : ℤ) else 0) := by
  have hode := congrArg (fun p : Polynomial ℤ ↦ p.coeff (s - 1)) (keyNormPoly_int_derivative_eq h)
  let C := keyNormPolyInt h
  let C' := Polynomial.derivative C
  have hlhs : ((6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) * C').coeff (s - 1) =
      6 * (s : ℤ) * C.coeff s + 8 * ((s : ℤ) - 1) * C.coeff (s - 1) +
        2 * ((s : ℤ) - 4) * (if 4 ≤ s then C.coeff (s - 4) else 0) := by
    have hsplit : (6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) * C' =
        Polynomial.C 6 * C' + Polynomial.C 8 * (Polynomial.X * C') +
          Polynomial.C 2 * (Polynomial.X ^ 4 * C') := by
      simp only [Polynomial.C_ofNat]; ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    have hs1 : s - 1 + 1 = s := by omega
    rw [hs1]
    have hx1 : (Polynomial.X * C').coeff (s - 1) = ((s : ℤ) - 1) * C.coeff (s - 1) := by
      rcases eq_or_lt_of_le hs with rfl | hs2
      · simp
      · obtain ⟨m, hm⟩ : ∃ m, s - 1 = m + 1 := ⟨s - 2, by omega⟩
        rw [hm, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        have hm' : (m : ℤ) + 1 = (s : ℤ) - 1 := by omega
        rw [hm']; ring
    have hx4 : (Polynomial.X ^ 4 * C').coeff (s - 1) =
        ((s : ℤ) - 4) * (if 4 ≤ s then C.coeff (s - 4) else 0) := by
      rw [Polynomial.coeff_X_pow_mul']
      by_cases h5 : 4 ≤ s - 1
      · have h4s : 4 ≤ s := by omega
        rw [ite_eq_left h5, ite_eq_left h4s, Polynomial.coeff_derivative]
        have hsub : s - 1 - 4 + 1 = s - 4 := by omega
        have hcast : ((s - 1 - 4 : ℕ) : ℤ) + 1 = (s : ℤ) - 4 := by omega
        rw [hsub, hcast]; ring
      · rw [ite_eq_right h5]; split_ifs with h4s
        · have hs4 : s = 4 := by omega
          subst hs4; ring
        · ring
    rw [hx1, hx4]
    have hcast_s : ((s - 1 : ℕ) : ℤ) + 1 = (s : ℤ) := by omega
    rw [hcast_s]; ring
  have hrhs : ((h : Polynomial ℤ) * (8 + 8 * Polynomial.X ^ 3) * C).coeff (s - 1) =
      8 * (h : ℤ) * C.coeff (s - 1) +
        8 * (h : ℤ) * (if 4 ≤ s then C.coeff (s - 4) else 0) := by
    have hsplit : (h : Polynomial ℤ) * (8 + 8 * Polynomial.X ^ 3) * C =
        Polynomial.C (8 * (h : ℤ)) * C + Polynomial.C (8 * (h : ℤ)) * (Polynomial.X ^ 3 * C) := by
      have hC : (h : Polynomial ℤ) * (8 + 8 * Polynomial.X ^ 3) =
          Polynomial.C (8 * (h : ℤ)) + Polynomial.C (8 * (h : ℤ)) * Polynomial.X ^ 3 := by
        rw [← Polynomial.C_eq_natCast, mul_add, ← mul_assoc,
          show (8 : Polynomial ℤ) = Polynomial.C 8 by rfl, ← map_mul, mul_comm (h : ℤ) 8]
      rw [hC, add_mul, mul_assoc]
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
    have hiff : (3 ≤ s - 1) ↔ (4 ≤ s) := by omega
    have hsub : s - 1 - 3 = s - 4 := by omega
    by_cases h4 : 4 ≤ s
    · rw [ite_eq_left (hiff.mpr h4), ite_eq_left h4, hsub]
    · rw [ite_eq_right (mt hiff.mp h4), ite_eq_right h4, mul_zero]
  change ((6 + 8 * Polynomial.X + 2 * Polynomial.X ^ 4) * C').coeff (s - 1) =
    ((h : Polynomial ℤ) * (8 + 8 * Polynomial.X ^ 3) * C).coeff (s - 1) at hode
  rw [hlhs, hrhs] at hode
  simp_rw [← keyNormPolyInt_coeff_eq]
  linarith

/-- Exact finite tail sum for `S = keySqNorm` at `η = 2` (Section 14.1, line 1127):
`Pr(S ≥ S₀) = 16^(-2kn) * ∑_{s=S₀}^{8kn} [z^s](6 + 8 z + 2 z^4)^(2kn)`. -/
theorem tail_prob_keySqNorm_two_eq {n k : ℕ} (hn : 1 ≤ n) (S₀ : ℕ) :
    (keyPairPMF n k 2 hn).toMeasure.real {se | S₀ ≤ keySqNorm k n hn se.1 se.2} =
      (∑ s ∈ Finset.Ico S₀ (4 * (2 * (k * n)) + 1),
        ((keyNormPoly (2 * (k * n))).coeff s : ℝ)) / (16 : ℝ) ^ (2 * (k * n)) := by
  let SType := (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n)
  let h := 2 * (k * n)
  let P : PMF SType := keyPairPMF n k 2 hn
  have hmax : ∀ se ∈ P.support, keySqNorm k n hn se.1 se.2 ≤ 4 * h := by
    intro se hse
    have hmem : ∀ idx : Fin h,
        ((keyPairCoeffEquiv k n hn).symm se idx).natAbs ^ 2 ≤ 4 := fun idx ↦ by
      have hsupp : (keyPairCoeffEquiv k n hn).symm se ∈
          (finPiPMF fun _ : Fin h ↦ cbdPMF 2).support := by
        have hmap : P = (finPiPMF fun _ : Fin h ↦ cbdPMF 2).map (keyPairCoeffEquiv k n hn) :=
          keyPairPMF_eq_map_finPiPMF n k 2 hn
        rw [hmap, PMF.mem_support_map_iff] at hse
        rcases hse with ⟨ω, hω, rfl⟩; simpa using hω
      rw [mem_support_finPiPMF] at hsupp
      have hb := (cbdPMF_support 2 _).mp (hsupp idx)
      have hna : ((keyPairCoeffEquiv k n hn).symm se idx).natAbs ≤ 2 := by omega
      exact Nat.pow_le_pow_left hna 2
    have heq := keySqNorm_keyPairCoeffEquiv k n hn ((keyPairCoeffEquiv k n hn).symm se)
    rw [Equiv.apply_symm_apply] at heq
    rw [heq]
    calc ∑ idx : Fin h, ((keyPairCoeffEquiv k n hn).symm se idx).natAbs ^ 2
        ≤ ∑ _idx : Fin h, 4 := Finset.sum_le_sum fun idx _ ↦ hmem idx
      _ = 4 * h := by simp [mul_comm]
  have hzero : P.toMeasure.real {se : SType | 4 * h + 1 ≤ keySqNorm k n hn se.1 se.2} = 0 := by
    rw [Measure.real_def, (PMF.toMeasure_apply_eq_zero_iff P MeasurableSet.of_discrete).mpr]
    · simp
    · rw [Set.disjoint_iff]
      intro se ⟨h1, h2⟩
      exact absurd h2 (not_le_of_gt (Nat.lt_succ_of_le (hmax se h1)))
  have hsplit : {se : SType | S₀ ≤ keySqNorm k n hn se.1 se.2} =
      (⋃ s ∈ Finset.Ico S₀ (4 * h + 1), {se : SType | keySqNorm k n hn se.1 se.2 = s}) ∪
        {se : SType | S₀ ≤ keySqNorm k n hn se.1 se.2 ∧
          4 * h + 1 ≤ keySqNorm k n hn se.1 se.2} := by
    ext se; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · intro hge
      by_cases hlt : keySqNorm k n hn se.1 se.2 < 4 * h + 1
      · exact Or.inl ⟨_, ⟨hge, hlt⟩, rfl⟩
      · exact Or.inr ⟨hge, not_lt.mp hlt⟩
    · rintro (⟨s, ⟨h1, _⟩, rfl⟩ | ⟨h1, _⟩) <;> exact h1
  have hrem_zero : P.toMeasure.real
      {se : SType | S₀ ≤ keySqNorm k n hn se.1 se.2 ∧ 4 * h + 1 ≤ keySqNorm k n hn se.1 se.2} = 0 :=
    le_antisymm
      ((measureReal_mono (Set.inter_subset_right :
        {se : SType | S₀ ≤ keySqNorm k n hn se.1 se.2} ∩
          {se : SType | 4 * h + 1 ≤ keySqNorm k n hn se.1 se.2} ⊆ _)).trans_eq hzero)
      measureReal_nonneg
  have hdisj_union : Disjoint
      (⋃ s ∈ Finset.Ico S₀ (4 * h + 1), {se : SType | keySqNorm k n hn se.1 se.2 = s})
      {se : SType | S₀ ≤ keySqNorm k n hn se.1 se.2 ∧ 4 * h + 1 ≤ keySqNorm k n hn se.1 se.2} := by
    rw [Set.disjoint_iff]
    rintro se ⟨h1, _, h2⟩
    simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_ofPred_eq] at h1
    rcases h1 with ⟨s, ⟨_, hslt⟩, rfl⟩
    exact absurd h2 (not_le_of_gt hslt)
  change P.toMeasure.real {se : SType | S₀ ≤ keySqNorm k n hn se.1 se.2} = _
  rw [hsplit, measureReal_union hdisj_union MeasurableSet.of_discrete
      (measure_ne_top _ _) (measure_ne_top _ _), hrem_zero, add_zero,
    measureReal_biUnion_finset
      (fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun se h1 h2 ↦
        hne (Eq.trans (Set.mem_ofPred_eq.mp h1).symm (Set.mem_ofPred_eq.mp h2)))
      (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
  have hterm : ∀ s ∈ Finset.Ico S₀ (4 * h + 1),
      P.toMeasure.real {se : SType | keySqNorm k n hn se.1 se.2 = s} =
        ((keyNormPoly h).coeff s : ℝ) / (16 : ℝ) ^ h := fun s _ ↦
    prob_keySqNorm_two_eq hn s
  rw [Finset.sum_congr rfl hterm, Finset.sum_div]

end KeyNormLawAndRecurrence

end Papers.arxiv_2609_38668
