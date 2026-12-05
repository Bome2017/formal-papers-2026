module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2603_05452.BooleanEnsemble
public import Papers.arxiv_2603_05452.Hypercube
public import Papers.arxiv_2603_05452.PGMOptimality
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessity of Affine Structure for Greedy Optimality

This module formalizes Section 4 (`sec:necessary`) and Appendix A (`app:boolean-grams`) of
`arXiv:2603.05452`:
1. Explicit purifications `booleanPurification` of `σ₀, σ₁` and the block-Gram decomposition
   `booleanEnsemble_genGramSum_eq_fromBlocks` (`lem:gram-structure`, `eq:G-block`).
2. `gramRelation_of_pgm_optimal` (`thm:gamma-comm`, `eq:gamma-comm`): PGM optimality implies the
   Gram-matrix commutation relation `Γ₀ Γ' = Γ' Γ₁`.
3. `constant_or_balanced_of_gramRelation` (`thm:balanced`): `Γ₀ Γ' = Γ' Γ₁` forces `f` to be
   constant or balanced away from finitely many `s ∈ (0, 1)`.
4. `counting_eq_of_gramRelation` (`thm:counting`, `eq:counting-equality`): for balanced `f`,
   equating powers of `s` yields the hypercube distance-pair counting equality.
5. `exists_xor_form_of_gramRelation` (`thm:function-form`, `eq:function-xor`): combining
   `thm:balanced`, `thm:counting`, and `Hypercube.exists_flipBit_iff_mem` (`lem:hypercube-flip`)
   gives `f(x) = g(x_{-i}) ⊕ x_i` for non-constant `f`.
6. `gramRelation_reduced_of_xor_form` (`lem:reduced-optimality`): `Γ₀ Γ' = Γ' Γ₁` descends from
   `f(x) = g(x_{-i}) ⊕ x_i` to `g` for every `s ∈ (0, 1)`.
7. `greedySuccessProb_lt_globalSuccessProb_of_not_isAffine` (`thm:necessary`): every non-affine
   Boolean function has strictly suboptimal greedy strategy for all but finitely many `s ∈ (0, 1)`,
   yielding the complete characterization `isAffine_iff_forall_greedy_eq_global`.

## Main definitions

* `Papers.arxiv_2603_05452.gramBlock0`, `Papers.arxiv_2603_05452.gramBlock1`,
  `Papers.arxiv_2603_05452.gramCross`: Gram blocks `Γ₀, Γ₁, Γ'` of the Boolean ensemble.
* `Papers.arxiv_2603_05452.GramRelation`: the matrix identity `Γ₀ Γ' = Γ' Γ₁` (`eq:gamma-comm`).
* `Papers.arxiv_2603_05452.IsConstant`, `Papers.arxiv_2603_05452.IsBalanced`: constant and
  balanced Boolean functions.

## Main results

* `Papers.arxiv_2603_05452.booleanEnsemble_genGramSum_eq_fromBlocks`: `lem:gram-structure`.
* `Papers.arxiv_2603_05452.gramRelation_of_pgm_optimal`: `thm:gamma-comm`.
* `Papers.arxiv_2603_05452.constant_or_balanced_of_gramRelation`: `thm:balanced`.
* `Papers.arxiv_2603_05452.counting_eq_of_gramRelation`: `thm:counting`.
* `Papers.arxiv_2603_05452.exists_xor_form_of_gramRelation`: `thm:function-form`.
* `Papers.arxiv_2603_05452.gramRelation_reduced_of_xor_form`: `lem:reduced-optimality`.
* `Papers.arxiv_2603_05452.greedySuccessProb_lt_globalSuccessProb_of_not_isAffine`:
  `thm:necessary`.
* `Papers.arxiv_2603_05452.isAffine_iff_forall_greedy_eq_global`: full affine characterization.
-/

public section

namespace Papers.arxiv_2603_05452

open Matrix Finset Cslib Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section GramStructure

/-- Gram matrix `Γ₀` of the product states in `S₀ = f⁻¹(false)`, with entries `s ^ d(x, y)`. -/
def gramBlock0 (n : ℕ) (f : BooleanFunction n) (s : ℝ) :
    Matrix {x : BitString n // x ∈ preimageSet f false}
      {x : BitString n // x ∈ preimageSet f false} ℂ :=
  Matrix.of fun x y ↦ (s : ℂ) ^ hammingDist x.1 y.1

/-- Gram matrix `Γ₁` of the product states in `S₁ = f⁻¹(true)`, with entries `s ^ d(x, y)`. -/
def gramBlock1 (n : ℕ) (f : BooleanFunction n) (s : ℝ) :
    Matrix {x : BitString n // x ∈ preimageSet f true}
      {x : BitString n // x ∈ preimageSet f true} ℂ :=
  Matrix.of fun x y ↦ (s : ℂ) ^ hammingDist x.1 y.1

/-- Cross-Gram matrix `Γ'` between `S₀` and `S₁`, with entries `s ^ d(x, y)`. -/
def gramCross (n : ℕ) (f : BooleanFunction n) (s : ℝ) :
    Matrix {x : BitString n // x ∈ preimageSet f false}
      {x : BitString n // x ∈ preimageSet f true} ℂ :=
  Matrix.of fun x y ↦ (s : ℂ) ^ hammingDist x.1 y.1

/-- **Equation `eq:gamma-comm`**: the Gram-matrix relation `Γ₀ Γ' = Γ' Γ₁`. -/
def GramRelation (n : ℕ) (f : BooleanFunction n) (s : ℝ) : Prop :=
  gramBlock0 n f s * gramCross n f s = gramCross n f s * gramBlock1 n f s

/-- Explicit purification `|ξ_b⟩_{BB'} = |S_b|^{-1/2} ∑_{x ∈ S_b} |ψ_x⟩_B |x⟩_{B'}` of `σ_b`
(`main.tex:965`). -/
noncomputable def booleanPurification {n : ℕ} (f : BooleanFunction n)
    (ψ : Bool → EuclideanSpace ℂ Bool) (b : Bool) :
    EuclideanSpace ℂ (BitString n × {x : BitString n // x ∈ preimageSet f b}) :=
  WithLp.toLp 2 fun p ↦
    ((Real.sqrt ((preimageSet f b).card : ℝ))⁻¹ : ℂ) * (prodQubitState ψ p.2.1).ofLp p.1

/-- When `S_b` is nonempty, `booleanPurification f ψ b` purifies `booleanState f ψ b`. -/
theorem partialTraceRight_booleanPurification {n : ℕ} (f : BooleanFunction n)
    (ψ : Bool → EuclideanSpace ℂ Bool) {b : Bool} (hne : (preimageSet f b).Nonempty) :
    partialTraceRight (pureState (booleanPurification f ψ b)) = booleanState f ψ b := by
  rw [booleanState_of_nonempty ψ hne]
  have hcard_nn : (0 : ℝ) ≤ ((preimageSet f b).card : ℝ) := Nat.cast_nonneg _
  have hsq : ((Real.sqrt ((preimageSet f b).card : ℝ))⁻¹ : ℂ) *
      star ((Real.sqrt ((preimageSet f b).card : ℝ))⁻¹ : ℂ) =
      (((preimageSet f b).card : ℝ)⁻¹ : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hcard_nn]
    push_cast; rfl
  ext z w
  rw [partialTraceRight_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_coe_sort (preimageSet f b)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [pureState_apply, booleanPurification, star_mul']
  linear_combination ((prodQubitState ψ x.1).ofLp z * star ((prodQubitState ψ x.1).ofLp w)) * hsq

/-- **Lemma `lem:gram-structure`** (`main.tex:555-569`, Appendix A): for any non-constant Boolean
function `f` and qubit encoding `ψ` with inner product `s`, the generalized Gram matrix of the
Boolean ensemble equals `2⁻ⁿ • fromBlocks Γ₀ Γ' Γ'ᴴ Γ₁` (`eq:G-block`). -/
theorem booleanEnsemble_genGramSum_eq_fromBlocks {n : ℕ} {f : BooleanFunction n}
    {s : ℝ} {ψ : Bool → EuclideanSpace ℂ Bool} (hψ : IsQubitEncoding ψ s)
    (h0 : (preimageSet f false).Nonempty) (h1 : (preimageSet f true).Nonempty) :
    genGramMatrixSum (booleanEnsemble f ψ hψ)
        (booleanPurification f ψ false) (booleanPurification f ψ true) =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) •
        Matrix.fromBlocks (gramBlock0 n f s) (gramCross n f s)
          (gramCross n f s)ᴴ (gramBlock1 n f s) := by
  have hinner_sum : ∀ x y : BitString n,
      ∑ z : BitString n, (prodQubitState ψ x).ofLp z * star ((prodQubitState ψ y).ofLp z) =
        (s : ℂ) ^ hammingDist x y := by
    intro x y
    have h := inner_prodQubitState_eq_pow hψ y x
    rw [PiLp.inner_apply, hammingDist_comm] at h
    convert h using 1
  have hc0_pos : (0 : ℝ) < ((preimageSet f false).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr h0)
  have hc1_pos : (0 : ℝ) < ((preimageSet f true).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr h1)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hfac00 :
      ((((preimageSet f false).card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
          star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ)) =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt hc0_pos.le]
    field_simp [hc0_pos.ne', h2n_pos.ne']
  have hfac11 :
      ((((preimageSet f true).card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
          star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ)) =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt hc1_pos.le]
    field_simp [hc1_pos.ne', h2n_pos.ne']
  have hfac01 :
      (Real.sqrt ((((preimageSet f false).card : ℝ) / (2 ^ n : ℝ)) *
          (((preimageSet f true).card : ℝ) / (2 ^ n : ℝ))) : ℂ) *
        (((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
          star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ)) =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsqrt_prod :
        Real.sqrt ((((preimageSet f false).card : ℝ) / (2 ^ n : ℝ)) *
            (((preimageSet f true).card : ℝ) / (2 ^ n : ℝ))) =
          Real.sqrt ((preimageSet f false).card : ℝ) *
            Real.sqrt ((preimageSet f true).card : ℝ) / (2 ^ n : ℝ) := by
      have hrewrite :
          (((preimageSet f false).card : ℝ) / (2 ^ n : ℝ)) *
              (((preimageSet f true).card : ℝ) / (2 ^ n : ℝ)) =
            (((preimageSet f false).card : ℝ) * ((preimageSet f true).card : ℝ)) /
              ((2 ^ n : ℝ) ^ 2) := by ring
      rw [hrewrite, Real.sqrt_div (by positivity), Real.sqrt_mul hc0_pos.le,
        Real.sqrt_sq h2n_pos.le]
    rw [hsqrt_prod]
    have hs0 : Real.sqrt ((preimageSet f false).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc0_pos).ne'
    have hs1 : Real.sqrt ((preimageSet f true).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc1_pos).ne'
    field_simp [hs0, hs1, h2n_pos.ne']
  have hfac10 :
      (Real.sqrt ((((preimageSet f true).card : ℝ) / (2 ^ n : ℝ)) *
          (((preimageSet f false).card : ℝ) / (2 ^ n : ℝ))) : ℂ) *
        (((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
          star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ)) =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm ((((preimageSet f true).card : ℝ) / (2 ^ n : ℝ)))]
    have hcomm :
        ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
            star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) =
          ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
            star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) := by
      simp [mul_comm]
    rw [hcomm, hfac01]
  rw [genGramMatrixSum_eq]
  ext p q
  rcases p with x | x <;> rcases q with y | y
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.of_apply,
      booleanEnsemble_prob, booleanPurification, WithLp.ofLp_toLp, gramBlock0, smul_eq_mul,
      star_mul']
    have hsum :
        ∑ i : BitString n,
            ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) * (prodQubitState ψ x.1).ofLp i *
              (star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
                star ((prodQubitState ψ y.1).ofLp i)) =
          (((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
            star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ)) *
          ∑ i : BitString n,
            (prodQubitState ψ x.1).ofLp i * star ((prodQubitState ψ y.1).ofLp i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hinner_sum, ← mul_assoc, hfac00]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.of_apply,
      booleanEnsemble_prob, booleanPurification, WithLp.ofLp_toLp, gramCross, smul_eq_mul,
      star_mul']
    have hsum :
        ∑ i : BitString n,
            ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) * (prodQubitState ψ x.1).ofLp i *
              (star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
                star ((prodQubitState ψ y.1).ofLp i)) =
          (((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
            star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ)) *
          ∑ i : BitString n,
            (prodQubitState ψ x.1).ofLp i * star ((prodQubitState ψ y.1).ofLp i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hinner_sum, ← mul_assoc, hfac01]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, booleanEnsemble_prob, booleanPurification, WithLp.ofLp_toLp,
      gramCross, smul_eq_mul, star_mul']
    have hsum :
        ∑ i : BitString n,
            ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) * (prodQubitState ψ x.1).ofLp i *
              (star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ) *
                star ((prodQubitState ψ y.1).ofLp i)) =
          (((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
            star ((Real.sqrt ((preimageSet f false).card : ℝ))⁻¹ : ℂ)) *
          ∑ i : BitString n,
            (prodQubitState ψ x.1).ofLp i * star ((prodQubitState ψ y.1).ofLp i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hinner_sum, hammingDist_comm, ← mul_assoc, hfac10, star_pow, Complex.star_def,
      Complex.conj_ofReal]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.of_apply,
      booleanEnsemble_prob, booleanPurification, WithLp.ofLp_toLp, gramBlock1, smul_eq_mul,
      star_mul']
    have hsum :
        ∑ i : BitString n,
            ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) * (prodQubitState ψ x.1).ofLp i *
              (star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
                star ((prodQubitState ψ y.1).ofLp i)) =
          (((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ) *
            star ((Real.sqrt ((preimageSet f true).card : ℝ))⁻¹ : ℂ)) *
          ∑ i : BitString n,
            (prodQubitState ψ x.1).ofLp i * star ((prodQubitState ψ y.1).ofLp i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hinner_sum, ← mul_assoc, hfac11]

/-- **Theorem `thm:gamma-comm`** (`main.tex:575-649`): if the pretty good measurement is globally
optimal for evaluating `f` at inner product `s ∈ (0, 1)`, then `Γ₀ Γ' = Γ' Γ₁`. -/
theorem gramRelation_of_pgm_optimal {n : ℕ} {f : BooleanFunction n}
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hopt : pgmBooleanSuccessProb n f s = globalSuccessProb n f s) :
    GramRelation n f s := by
  by_cases h0 : (preimageSet f false).Nonempty
  · by_cases h1 : (preimageSet f true).Nonempty
    · let ψ := canonicalQubitState s
      have hψ : IsQubitEncoding ψ s :=
        isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
      let E := booleanEnsemble f ψ hψ
      have hEopt : E.pgmSuccessProb = E.optSuccessProb := by
        rw [← pgmBooleanSuccessProb_eq_pgmSuccessProb f hs hψ,
          ← globalSuccessProb_eq_optSuccessProb f hs hψ]
        exact hopt
      let ξ₀ := booleanPurification f ψ false
      let ξ₁ := booleanPurification f ψ true
      have hξ₀ : partialTraceRight (pureState ξ₀) = E.state false := by
        rw [booleanEnsemble_state]
        exact partialTraceRight_booleanPurification f ψ h0
      have hξ₁ : partialTraceRight (pureState ξ₁) = E.state true := by
        rw [booleanEnsemble_state]
        exact partialTraceRight_booleanPurification f ψ h1
      have hcommG := (pgm_optimal_iff_comm_genGramSum E ξ₀ ξ₁ hξ₀ hξ₁).mp hEopt
      let Γ₀ := gramBlock0 n f s
      let Γ₁ := gramBlock1 n f s
      let Γ' := gramCross n f s
      let G₀ := Matrix.fromBlocks Γ₀ Γ' Γ'ᴴ Γ₁
      let c : ℝ := (2 ^ n : ℝ)⁻¹
      have hc_pos : 0 < c := by positivity
      have hG_eq : genGramMatrixSum E ξ₀ ξ₁ = (c : ℂ) • G₀ :=
        booleanEnsemble_genGramSum_eq_fromBlocks hψ h0 h1
      have hG0_psd : G₀.PosSemidef := by
        let B : Matrix (BitString n)
            ({x : BitString n // x ∈ preimageSet f false} ⊕
              {x : BitString n // x ∈ preimageSet f true}) ℂ :=
          Matrix.of fun z p ↦ match p with
            | Sum.inl x => star ((prodQubitState ψ x.1).ofLp z)
            | Sum.inr y => star ((prodQubitState ψ y.1).ofLp z)
        have hG0_fac : G₀ = Bᴴ * B := by
          have hinner_sum : ∀ x y : BitString n,
              ∑ z : BitString n,
                  (prodQubitState ψ x).ofLp z * star ((prodQubitState ψ y).ofLp z) =
                (s : ℂ) ^ hammingDist x y := by
            intro x y
            have h := inner_prodQubitState_eq_pow hψ y x
            rw [PiLp.inner_apply, hammingDist_comm] at h
            convert h using 1
          ext p q
          rcases p with x | x <;> rcases q with y | y
          · simp only [G₀, Γ₀, gramBlock0, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
              Matrix.mul_apply, Matrix.conjTranspose_apply, B, star_star]
            exact (hinner_sum x.1 y.1).symm
          · simp only [G₀, Γ', gramCross, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
              Matrix.mul_apply, Matrix.conjTranspose_apply, B, star_star]
            exact (hinner_sum x.1 y.1).symm
          · simp only [G₀, Γ', gramCross, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
              Matrix.mul_apply, Matrix.conjTranspose_apply, B, star_star]
            rw [star_pow, Complex.star_def, Complex.conj_ofReal, hammingDist_comm]
            exact (hinner_sum x.1 y.1).symm
          · simp only [G₀, Γ₁, gramBlock1, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
              Matrix.mul_apply, Matrix.conjTranspose_apply, B, star_star]
            exact (hinner_sum x.1 y.1).symm
        rw [hG0_fac]
        exact posSemidef_conjTranspose_mul_self B
      have hsqrt_G : CFC.sqrt (genGramMatrixSum E ξ₀ ξ₁) =
          (Real.sqrt c : ℂ) • CFC.sqrt G₀ := by
        rw [hG_eq]
        have hS0_psd : (CFC.sqrt G₀).PosSemidef :=
          Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
        have hR_psd : ((Real.sqrt c : ℂ) • CFC.sqrt G₀).PosSemidef := by
          have h : (Real.sqrt c : ℂ) • CFC.sqrt G₀ = Real.sqrt c • CFC.sqrt G₀ := by
            ext i j; simp [Complex.real_smul]
          rw [h]
          exact hS0_psd.smul (Real.sqrt_nonneg c)
        refine CFC.sqrt_unique ?_ hR_psd.nonneg
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, CFC.sqrt_mul_sqrt_self G₀ hG0_psd.nonneg,
          ← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos.le]
      have hτ_eq : diagBlockSqrtSum (genGramMatrixSum E ξ₀ ξ₁) =
          (Real.sqrt c : ℂ) • diagBlockSqrtSum G₀ := by
        rw [diagBlockSqrtSum_eq, diagBlockSqrtSum_eq, hsqrt_G]
        ext p q
        rcases p with x | x <;> rcases q with y | y <;>
          simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
      have hcomm0 : G₀ * diagBlockSqrtSum G₀ = diagBlockSqrtSum G₀ * G₀ := by
        rw [hτ_eq, hG_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_comm (Real.sqrt c : ℂ) (c : ℂ)] at hcommG
        have hne : ((c : ℂ) * (Real.sqrt c : ℂ)) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
            (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne')
        exact smul_right_injective _ hne hcommG
      let S := CFC.sqrt G₀
      have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hS_sq : S * S = G₀ := CFC.sqrt_mul_sqrt_self G₀ hG0_psd.nonneg
      let X := toBlocks₁₁ S
      let Y := toBlocks₁₂ S
      let Z := toBlocks₂₂ S
      have hS21 : toBlocks₂₁ S = Yᴴ := by
        ext x y
        have hH := congrFun (congrFun hS_psd.isHermitian.eq (Sum.inr x)) (Sum.inl y)
        simpa [Y, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.conjTranspose_apply] using hH.symm
      have hS_blocks : S = Matrix.fromBlocks X Y Yᴴ Z := by
        rw [← hS21]
        exact (Matrix.fromBlocks_toBlocks S).symm
      have hsq_blocks :
          Matrix.fromBlocks (X * X + Y * Yᴴ) (X * Y + Y * Z)
            (Yᴴ * X + Z * Yᴴ) (Yᴴ * Y + Z * Z) = Matrix.fromBlocks Γ₀ Γ' Γ'ᴴ Γ₁ := by
        rw [← Matrix.fromBlocks_multiply, ← hS_blocks, hS_sq]
      have h11 : X * X + Y * Yᴴ = Γ₀ := by
        have h := congrArg Matrix.toBlocks₁₁ hsq_blocks
        simpa using h
      have h12 : X * Y + Y * Z = Γ' := by
        have h := congrArg Matrix.toBlocks₁₂ hsq_blocks
        simpa using h
      have h22 : Yᴴ * Y + Z * Z = Γ₁ := by
        have h := congrArg Matrix.toBlocks₂₂ hsq_blocks
        simpa using h
      have hcomm_blocks :
          Matrix.fromBlocks (Γ₀ * X) (Γ' * Z) (Γ'ᴴ * X) (Γ₁ * Z) =
            Matrix.fromBlocks (X * Γ₀) (X * Γ') (Z * Γ'ᴴ) (Z * Γ₁) := by
        have h1 : G₀ * diagBlockSqrtSum G₀ =
            Matrix.fromBlocks (Γ₀ * X) (Γ' * Z) (Γ'ᴴ * X) (Γ₁ * Z) := by
          rw [diagBlockSqrtSum_eq]
          change Matrix.fromBlocks Γ₀ Γ' Γ'ᴴ Γ₁ * Matrix.fromBlocks X 0 0 Z = _
          rw [Matrix.fromBlocks_multiply]
          simp
        have h2 : diagBlockSqrtSum G₀ * G₀ =
            Matrix.fromBlocks (X * Γ₀) (X * Γ') (Z * Γ'ᴴ) (Z * Γ₁) := by
          rw [diagBlockSqrtSum_eq]
          change Matrix.fromBlocks X 0 0 Z * Matrix.fromBlocks Γ₀ Γ' Γ'ᴴ Γ₁ = _
          rw [Matrix.fromBlocks_multiply]
          simp
        rw [← h1, ← h2, hcomm0]
      have hc11 : Γ₀ * X = X * Γ₀ := by
        have h := congrArg Matrix.toBlocks₁₁ hcomm_blocks; simpa using h
      have hc12 : Γ' * Z = X * Γ' := by
        have h := congrArg Matrix.toBlocks₁₂ hcomm_blocks; simpa using h
      have hc22 : Γ₁ * Z = Z * Γ₁ := by
        have h := congrArg Matrix.toBlocks₂₂ hcomm_blocks; simpa using h
      -- Substitute `Γ' = X Y + Y Z` into `Γ' Z = X Γ'` to get `Y Z^2 = X^2 Y`.
      have hYZ2 : Y * (Z * Z) = (X * X) * Y := by
        have h1 : (X * Y + Y * Z) * Z = X * (X * Y + Y * Z) := by rw [h12, hc12]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc X Y Z, Matrix.mul_assoc Y Z Z,
          ← Matrix.mul_assoc X X Y] at h1
        exact add_left_cancel (h1.trans (add_comm _ _))
      -- Substitute `Z^2 = Γ₁ - Yᴴ Y` and `X^2 = Γ₀ - Y Yᴴ` to get `Γ₀ Y = Y Γ₁`.
      have hYG : Γ₀ * Y = Y * Γ₁ := by
        have hZ2 : Z * Z = Γ₁ - Yᴴ * Y := eq_sub_of_add_eq' h22
        have hX2 : X * X = Γ₀ - Y * Yᴴ := eq_sub_of_add_eq h11
        rw [hZ2, hX2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Y Yᴴ Y] at hYZ2
        exact (sub_left_inj.mp hYZ2).symm
      -- Conclude `Γ₀ Γ' = Γ' Γ₁` (`main.tex:645-647`).
      change Γ₀ * Γ' = Γ' * Γ₁
      calc
        Γ₀ * Γ' = Γ₀ * (X * Y + Y * Z) := by rw [h12]
        _ = (Γ₀ * X) * Y + (Γ₀ * Y) * Z := by
              rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (X * Γ₀) * Y + (Y * Γ₁) * Z := by rw [hc11, hYG]
        _ = X * (Γ₀ * Y) + Y * (Γ₁ * Z) := by simp only [Matrix.mul_assoc]
        _ = X * (Y * Γ₁) + Y * (Z * Γ₁) := by rw [hYG, hc22]
        _ = (X * Y + Y * Z) * Γ₁ := by rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Γ' * Γ₁ := by rw [h12]
    · rw [GramRelation]
      ext x y
      exact (h1 ⟨y.1, y.2⟩).elim
  · rw [GramRelation]
    ext x y
    exact (h0 ⟨x.1, x.2⟩).elim

/-- Greedy-strategy corollary of **Theorem `thm:gamma-comm`**: if the greedy strategy is globally
optimal at `s ∈ (0, 1)`, then `GramRelation n f s` holds. -/
theorem gramRelation_of_greedy_optimal {n : ℕ} {f : BooleanFunction n}
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hopt : greedySuccessProb n f s = globalSuccessProb n f s) :
    GramRelation n f s :=
  gramRelation_of_pgm_optimal hs ((pgm_eq_greedy f hs).trans hopt)

end GramStructure

section PolynomialConsequences

/-- A Boolean function `f : {0,1}^n → {0,1}` is **constant** if one of its preimages `S₀, S₁` is
empty (`|S₀| · |S₁| = 0`). -/
def IsConstant {n : ℕ} (f : BooleanFunction n) : Prop :=
  (preimageSet f false).card = 0 ∨ (preimageSet f true).card = 0

/-- A Boolean function `f : {0,1}^n → {0,1}` is **balanced** if `|S₀| = |S₁|`. -/
def IsBalanced {n : ℕ} (f : BooleanFunction n) : Prop :=
  (preimageSet f false).card = (preimageSet f true).card

/-- Characterization of `IsBalanced f` in terms of preimage cardinalities. -/
theorem isBalanced_iff {n : ℕ} {f : BooleanFunction n} :
    IsBalanced f ↔ (preimageSet f false).card = (preimageSet f true).card := by rfl

/-- `IsConstant f` is equivalent to `∃ c, ∀ x, f x = c`. -/
theorem isConstant_iff_exists {n : ℕ} {f : BooleanFunction n} :
    IsConstant f ↔ ∃ c : Bool, ∀ x : BitString n, f x = c := by
  constructor
  · rintro (h0 | h1)
    · refine ⟨true, fun x ↦ ?_⟩
      cases hfx : f x
      · exfalso
        have hmem : x ∈ preimageSet f false := mem_preimageSet.mpr hfx
        have hpos : 0 < (preimageSet f false).card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      · rfl
    · refine ⟨false, fun x ↦ ?_⟩
      cases hfx : f x
      · rfl
      · exfalso
        have hmem : x ∈ preimageSet f true := mem_preimageSet.mpr hfx
        have hpos : 0 < (preimageSet f true).card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
  · rintro ⟨c, hc⟩
    cases c
    · right
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_preimageSet, hc x] at hx
      exact Bool.false_ne_true hx
    · left
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_preimageSet, hc x] at hx
      exact Bool.false_ne_true hx.symm

/-- Constant Boolean functions are affine. -/
theorem isAffine_of_isConstant {n : ℕ} {f : BooleanFunction n} (h : IsConstant f) :
    IsAffine f := by
  obtain ⟨c, hc⟩ := isConstant_iff_exists.mp h
  refine isAffine_iff.mpr ⟨c, fun _ ↦ false, fun x ↦ ?_⟩
  rw [hc x, evalAffine_eq]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ false = true ∧ x i = true) = ∅ := by
    ext i; simp
  rw [hfilt, Finset.card_empty]
  cases c <;> simp

/-- Real polynomial `P_{x, y}(X) = ∑_{u ∈ S₀} X^{d(x,u) + d(u,y)} - ∑_{v ∈ S₁} X^{d(x,v) + d(v,y)}`
encoding the `(x, y)`-entry difference `(Γ₀ Γ' - Γ' Γ₁)_{x, y}`. -/
private noncomputable def gramDiffPoly {n : ℕ} (f : BooleanFunction n)
    (x y : BitString n) : Polynomial ℝ :=
  (∑ u ∈ preimageSet f false, (Polynomial.X : Polynomial ℝ) ^ (hammingDist x u + hammingDist u y)) -
    (∑ v ∈ preimageSet f true, (Polynomial.X : Polynomial ℝ) ^ (hammingDist x v + hammingDist v y))

private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℝ) (r : ℝ) :
    (∑ i ∈ s, g i).eval r = ∑ i ∈ s, (g i).eval r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private theorem coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℝ) (L : ℕ) :
    (∑ i ∈ s, g i).coeff L = ∑ i ∈ s, (g i).coeff L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [ha]

/-- If `GramRelation n f s` holds, then `s` is a root of `gramDiffPoly f x y` for every `x ∈ S₀`
and `y ∈ S₁`. -/
private theorem isRoot_gramDiffPoly_of_gramRelation {n : ℕ} {f : BooleanFunction n} {s : ℝ}
    (hG : GramRelation n f s) {x y : BitString n}
    (hx : x ∈ preimageSet f false) (hy : y ∈ preimageSet f true) :
    (gramDiffPoly f x y).IsRoot s := by
  have hentry := congrFun (congrFun hG ⟨x, hx⟩) ⟨y, hy⟩
  simp only [gramBlock0, gramBlock1, gramCross, Matrix.mul_apply, Matrix.of_apply,
    ← pow_add] at hentry
  rw [Finset.sum_coe_sort (preimageSet f false)
      (fun u ↦ (s : ℂ) ^ (hammingDist x u + hammingDist u y)),
    Finset.sum_coe_sort (preimageSet f true)
      (fun v ↦ (s : ℂ) ^ (hammingDist x v + hammingDist v y))]
    at hentry
  have hreal :
      (∑ u ∈ preimageSet f false, s ^ (hammingDist x u + hammingDist u y)) =
        ∑ v ∈ preimageSet f true, s ^ (hammingDist x v + hammingDist v y) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, Complex.ofReal_pow] using hentry
  rw [Polynomial.IsRoot, gramDiffPoly, Polynomial.eval_sub, eval_finset_sum_poly,
    eval_finset_sum_poly]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  linarith

/-- Evaluating `gramDiffPoly f x y` at `1` yields `|S₀| - |S₁|`. -/
private theorem eval_one_gramDiffPoly {n : ℕ} (f : BooleanFunction n) (x y : BitString n) :
    (gramDiffPoly f x y).eval 1 =
      ((preimageSet f false).card : ℝ) - ((preimageSet f true).card : ℝ) := by
  rw [gramDiffPoly, Polynomial.eval_sub, eval_finset_sum_poly, eval_finset_sum_poly]
  simp

/-- The `L`-th coefficient of `gramDiffPoly f x y` is the difference of the hypercube path counts
`#{u ∈ S₀ : d(x, u) + d(u, y) = L} - #{v ∈ S₁ : d(x, v) + d(v, y) = L}`. -/
private theorem coeff_gramDiffPoly {n : ℕ} (f : BooleanFunction n) (x y : BitString n) (L : ℕ) :
    (gramDiffPoly f x y).coeff L =
      (((preimageSet f false).filter fun u ↦ hammingDist x u + hammingDist u y = L).card : ℝ) -
        (((preimageSet f true).filter fun v ↦ hammingDist x v + hammingDist v y = L).card : ℝ) := by
  rw [gramDiffPoly, Polynomial.coeff_sub, coeff_finset_sum_poly, coeff_finset_sum_poly]
  simp only [Polynomial.coeff_X_pow]
  congr 1
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : hammingDist x u + hammingDist u y = L
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : hammingDist x v + hammingDist v y = L
    · simp [h]
    · simp [h, Ne.symm h]

/-- A nonzero real polynomial has finitely many roots. -/
private theorem finite_setOf_isRoot {p : Polynomial ℝ} (hp : p ≠ 0) :
    { s : ℝ | p.IsRoot s }.Finite := by
  refine p.roots.toFinset.finite_toSet.subset fun s hs ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact hs

/-- **Theorem `thm:balanced`** (`main.tex:665-674`, set form): if `f` is neither constant nor
balanced, then `GramRelation n f s` can hold for at most finitely many `s ∈ (0, 1)`. -/
theorem finite_gramRelation_of_not_constant_or_balanced {n : ℕ} {f : BooleanFunction n}
    (hf : ¬ (IsConstant f ∨ IsBalanced f)) :
    { s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ GramRelation n f s }.Finite := by
  push Not at hf
  obtain ⟨hnc, hnb⟩ := hf
  rw [IsConstant] at hnc
  push Not at hnc
  have h0 : (preimageSet f false).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hnc.1)
  have h1 : (preimageSet f true).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hnc.2)
  obtain ⟨x, hx⟩ := h0
  obtain ⟨y, hy⟩ := h1
  have hne : gramDiffPoly f x y ≠ 0 := by
    intro hzero
    have hev := congrArg (Polynomial.eval 1) hzero
    rw [eval_one_gramDiffPoly, Polynomial.eval_zero, sub_eq_zero] at hev
    exact hnb (Nat.cast_injective hev)
  refine (finite_setOf_isRoot hne).subset fun s hs ↦ ?_
  exact isRoot_gramDiffPoly_of_gramRelation hs.2 hx hy

/-- **Theorem `thm:balanced`** (`main.tex:665-674`, finite-exception form): for every Boolean
function `f`, outside a finite set `F` of values `s ∈ (0, 1)`, `GramRelation n f s` implies that
`f` is constant or balanced. -/
theorem constant_or_balanced_of_gramRelation {n : ℕ} (f : BooleanFunction n) :
    ∃ F : Set ℝ, F.Finite ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ F → GramRelation n f s → IsConstant f ∨ IsBalanced f := by
  by_cases h : IsConstant f ∨ IsBalanced f
  · exact ⟨∅, Set.finite_empty, fun _ _ _ _ ↦ h⟩
  · refine ⟨{ s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ GramRelation n f s },
      finite_gramRelation_of_not_constant_or_balanced h, fun s hs hnot hG ↦ ?_⟩
    exact (hnot ⟨hs, hG⟩).elim

/-- **Theorem `thm:counting`** (`main.tex:690-719`): for any Boolean function
`f : {0,1}^n → {0,1}` (in particular, any balanced `f`), there exists a finite exception set
`F ⊆ ℝ` such that for all `s ∈ (0, 1) \ F`, `GramRelation n f s` implies
`#{u ∈ S₀ : d(x, u) + d(u, y) = L} = #{v ∈ S₁ : d(x, v) + d(v, y) = L}` (`eq:counting-equality`)
for all `L : ℕ` (in particular all `L ≤ 2n`) and all `x ∈ S₀`, `y ∈ S₁`. -/
theorem counting_eq_of_gramRelation {n : ℕ} (f : BooleanFunction n) :
    ∃ F : Set ℝ, F.Finite ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ F → GramRelation n f s →
        ∀ (L : ℕ) (x : BitString n), x ∈ preimageSet f false →
          ∀ (y : BitString n), y ∈ preimageSet f true →
            ((preimageSet f false).filter fun u ↦ hammingDist x u + hammingDist u y = L).card =
              ((preimageSet f true).filter fun v ↦ hammingDist x v + hammingDist v y = L).card := by
  let F : Set ℝ :=
    ⋃ (x ∈ preimageSet f false) (y ∈ preimageSet f true),
      if gramDiffPoly f x y = 0 then (∅ : Set ℝ) else { s : ℝ | (gramDiffPoly f x y).IsRoot s }
  have hF_fin : F.Finite := by
    refine (preimageSet f false).finite_toSet.biUnion fun x _ ↦
      (preimageSet f true).finite_toSet.biUnion fun y _ ↦ ?_
    by_cases h0 : gramDiffPoly f x y = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact finite_setOf_isRoot h0
  refine ⟨F, hF_fin, fun s _ hsF hG L x hx y hy ↦ ?_⟩
  have hzero : gramDiffPoly f x y = 0 := by
    by_contra hne
    have hroot : (gramDiffPoly f x y).IsRoot s :=
      isRoot_gramDiffPoly_of_gramRelation hG hx hy
    apply hsF
    simp only [F, Set.mem_iUnion, exists_prop]
    exact ⟨x, hx, y, hy, by simp only [hne, ↓reduceIte]; exact hroot⟩
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff L) hzero
  rw [coeff_gramDiffPoly, Polynomial.coeff_zero, sub_eq_zero] at hcoeff
  exact Nat.cast_injective hcoeff

end PolynomialConsequences

section RecursiveReductionAndNecessity

/-- **Theorem `thm:function-form`** (`main.tex:745-785`): for any Boolean function
`f : {0,1}^{m+1} → {0,1}`, outside a finite set of `s ∈ (0, 1)`, `GramRelation (m + 1) f s`
implies that either `f` is constant or there exist an index `i : Fin (m + 1)` and
`g : BooleanFunction m` such that `f x = xor (g (i.removeNth x)) (x i)` (`eq:function-xor`). -/
theorem exists_xor_form_of_gramRelation {m : ℕ} (f : BooleanFunction (m + 1)) :
    ∃ F : Set ℝ, F.Finite ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ F → GramRelation (m + 1) f s →
        IsConstant f ∨
          ∃ (i : Fin (m + 1)) (g : BooleanFunction m),
            ∀ x : BitString (m + 1), f x = xor (g (i.removeNth x)) (x i) := by
  by_cases hconst : IsConstant f
  · exact ⟨∅, Set.finite_empty, fun _ _ _ _ ↦ Or.inl hconst⟩
  · by_cases hbal : IsBalanced f
    · obtain ⟨F, hF_fin, hcount⟩ := counting_eq_of_gramRelation f
      refine ⟨F, hF_fin, fun s hs hsF hG ↦ Or.inr ?_⟩
      have hpart : IsHypercubeFlipPartition (preimageSet f false) (preimageSet f true) := by
        have hsum := card_preimageSet_add f
        have hbal' : (preimageSet f false).card = (preimageSet f true).card := hbal
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · ext x
          simp only [Finset.mem_union, mem_preimageSet, Finset.mem_univ, iff_true]
          cases f x <;> simp
        · rw [Finset.disjoint_left]
          intro x h0 h1
          rw [mem_preimageSet] at h0 h1
          rw [h0] at h1
          exact Bool.false_ne_true h1
        · simp only [Nat.add_sub_cancel]; omega
        · simp only [Nat.add_sub_cancel]; omega
        · intro L x hx y hy
          have hc := hcount s hs hsF hG L x hx y hy
          simpa [SimpleGraph.dist_hypercubeGraph] using hc
      obtain ⟨i, hi⟩ := exists_flipBit_iff_mem hpart
      let g : BooleanFunction m := fun z ↦ f (Fin.insertNth (α := fun _ ↦ Bool) i false z)
      refine ⟨i, g, fun x ↦ ?_⟩
      have hflip : ∀ w : BitString (m + 1), f (flipBit w i) = !f w := by
        intro w
        cases hfw : f w
        · have hw0 : w ∈ preimageSet f false := mem_preimageSet.mpr hfw
          have h1 : flipBit w i ∈ preimageSet f true := (hi w).mp hw0
          rw [mem_preimageSet.mp h1]; rfl
        · have hne0 : flipBit w i ∉ preimageSet f true := by
            intro hmem
            have hw0 : w ∈ preimageSet f false := (hi w).mpr hmem
            rw [mem_preimageSet, hfw] at hw0
            exact Bool.false_ne_true hw0.symm
          cases hff : f (flipBit w i)
          · rfl
          · exact (hne0 (mem_preimageSet.mpr hff)).elim
      cases hxi : x i
      · have hre : Fin.insertNth (α := fun _ ↦ Bool) i false (i.removeNth x) = x := by
          rw [← hxi]; exact Fin.insertNth_self_removeNth i x
        simp [g, hre]
      · have hre : Fin.insertNth (α := fun _ ↦ Bool) i false (i.removeNth x) = flipBit x i := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [flipBit_self, hxi]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
            simp [Fin.insertNth_apply_succAbove, Fin.removeNth, flipBit_ne, hji]
        simp only [g, hre, hflip x, Bool.xor_true, Bool.not_not]
    · refine ⟨{ s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ GramRelation (m + 1) f s },
        finite_gramRelation_of_not_constant_or_balanced (by tauto), fun s hs hsF hG ↦ ?_⟩
      exact (hsF ⟨hs, hG⟩).elim

/-- Hamming distance after inserting coordinate `i` splits into the coordinate difference plus the
`m`-bit Hamming distance. -/
private theorem hammingDist_insertNth {m : ℕ} (i : Fin (m + 1)) (a b : Bool) (u v : BitString m) :
    hammingDist (Fin.insertNth (α := fun _ ↦ Bool) i a u)
        (Fin.insertNth (α := fun _ ↦ Bool) i b v) =
      (if a = b then 0 else 1) + hammingDist u v := by
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j ↦
      Fin.insertNth (α := fun _ ↦ Bool) i a u j ≠ Fin.insertNth (α := fun _ ↦ Bool) i b v j
  let T : Finset (Fin m) := Finset.univ.filter fun k ↦ u k ≠ v k
  have himg : S.erase i = T.map ⟨i.succAbove, i.succAbove_right_injective⟩ := by
    ext j
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      T, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hji, hne⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      refine ⟨k, ?_, rfl⟩
      simpa [Fin.insertNth_apply_succAbove] using hne
    · rintro ⟨k, hne, rfl⟩
      exact ⟨i.succAbove_ne k, by simpa [Fin.insertNth_apply_succAbove] using hne⟩
  have hcard_erase : (S.erase i).card = hammingDist u v := by
    rw [himg, Finset.card_map]
    rfl
  change S.card = (if a = b then 0 else 1) + hammingDist u v
  by_cases hab : a = b
  · have hni : i ∉ S := by simp [S, Fin.insertNth_apply_same, hab]
    rw [Finset.erase_eq_of_notMem hni] at hcard_erase
    simp [hab, hcard_erase]
  · have hi : i ∈ S := by simp [S, Fin.insertNth_apply_same, hab]
    have hadd := Finset.card_erase_add_one hi
    simp only [hab, ↓reduceIte]
    omega

/-- **Lemma `lem:reduced-optimality`** (`main.tex:833-900`): if `f : {0,1}^{m+1} → {0,1}` has the
recursive XOR form `f(x) = g(x_{-i}) ⊕ x_i` and satisfies `GramRelation (m + 1) f s` at
`s ∈ (0, 1)`, then the reduced function `g : {0,1}^m → {0,1}` satisfies `GramRelation m g s`. -/
theorem gramRelation_reduced_of_xor_form {m : ℕ} {f : BooleanFunction (m + 1)}
    {i : Fin (m + 1)} {g : BooleanFunction m}
    (hf : ∀ x : BitString (m + 1), f x = xor (g (i.removeNth x)) (x i))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hG : GramRelation (m + 1) f s) :
    GramRelation m g s := by
  rw [GramRelation]
  ext ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
  have hx₀' : g x₀ = false := mem_preimageSet.mp hx₀
  have hy₀' : g y₀ = true := mem_preimageSet.mp hy₀
  let x : BitString (m + 1) := Fin.insertNth (α := fun _ ↦ Bool) i false x₀
  let y : BitString (m + 1) := Fin.insertNth (α := fun _ ↦ Bool) i false y₀
  have hx_rem : i.removeNth x = x₀ := by
    ext k; simp [x, Fin.removeNth, Fin.insertNth_apply_succAbove]
  have hy_rem : i.removeNth y = y₀ := by
    ext k; simp [y, Fin.removeNth, Fin.insertNth_apply_succAbove]
  have hx_mem : x ∈ preimageSet f false := by
    rw [mem_preimageSet, hf x, hx_rem, hx₀']
    simp [x, Fin.insertNth_apply_same]
  have hy_mem : y ∈ preimageSet f true := by
    rw [mem_preimageSet, hf y, hy_rem, hy₀']
    simp [y, Fin.insertNth_apply_same]
  -- Extract the `(x, y)`-entry of `Γ₀ Γ' = Γ' Γ₁` for `f`.
  have hxy := congrFun (congrFun hG ⟨x, hx_mem⟩) ⟨y, hy_mem⟩
  simp only [gramBlock0, gramBlock1, gramCross, Matrix.mul_apply, Matrix.of_apply] at hxy ⊢
  rw [Finset.sum_coe_sort (preimageSet f false)
      (fun u ↦ (s : ℂ) ^ hammingDist x u * (s : ℂ) ^ hammingDist u y),
    Finset.sum_coe_sort (preimageSet f true)
      (fun v ↦ (s : ℂ) ^ hammingDist x v * (s : ℂ) ^ hammingDist v y)] at hxy
  rw [Finset.sum_coe_sort (preimageSet g false)
      (fun u ↦ (s : ℂ) ^ hammingDist x₀ u * (s : ℂ) ^ hammingDist u y₀),
    Finset.sum_coe_sort (preimageSet g true)
      (fun v ↦ (s : ℂ) ^ hammingDist x₀ v * (s : ℂ) ^ hammingDist v y₀)]
  -- Helper: split a sum over `preimageSet f c` by the value of coordinate `i`.
  have hsplit : ∀ (c : Bool) (φ : BitString (m + 1) → ℂ),
      ∑ w ∈ preimageSet f c, φ w =
        (∑ u ∈ preimageSet g c, φ (Fin.insertNth (α := fun _ ↦ Bool) i false u)) +
          ∑ u ∈ preimageSet g (!c), φ (Fin.insertNth (α := fun _ ↦ Bool) i true u) := by
    intro c φ
    have hdisj :
        Disjoint ((preimageSet f c).filter fun w ↦ w i = false)
          ((preimageSet f c).filter fun w ↦ w i = true) := by
      rw [Finset.disjoint_left]
      intro w hwf hwt
      have h1 := (Finset.mem_filter.mp hwf).2
      have h2 := (Finset.mem_filter.mp hwt).2
      rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion :
        ((preimageSet f c).filter fun w ↦ w i = false) ∪
          ((preimageSet f c).filter fun w ↦ w i = true) = preimageSet f c := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      cases w i <;> simp
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun w _ ↦ i.removeNth w) ?_ ?_ ?_ ?_
      · intro w hw
        have ⟨hwf, hwi⟩ := Finset.mem_filter.mp hw
        rw [mem_preimageSet, hf w, hwi, Bool.xor_false] at hwf
        exact mem_preimageSet.mpr hwf
      · intro w₁ hw₁ w₂ hw₂ hrem
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        calc
          w₁ = i.insertNth (w₁ i) (i.removeNth w₁) := (Fin.insertNth_self_removeNth i w₁).symm
          _ = i.insertNth (w₂ i) (i.removeNth w₂) := by rw [h1, h2, hrem]
          _ = w₂ := Fin.insertNth_self_removeNth i w₂
      · intro u hu
        refine ⟨Fin.insertNth (α := fun _ ↦ Bool) i false u, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_preimageSet, hf, Fin.insertNth_apply_same, Bool.xor_false]
          have hrm : i.removeNth (Fin.insertNth (α := fun _ ↦ Bool) i false u) = u := by
            ext k; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
          rw [hrm]
          exact ⟨mem_preimageSet.mp hu, rfl⟩
        · ext k; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
      · intro w hw
        have hwi := (Finset.mem_filter.mp hw).2
        conv_lhs => rw [← Fin.insertNth_self_removeNth i w, hwi]
    · refine Finset.sum_bij (fun w _ ↦ i.removeNth w) ?_ ?_ ?_ ?_
      · intro w hw
        have ⟨hwf, hwi⟩ := Finset.mem_filter.mp hw
        rw [mem_preimageSet, hf w, hwi, Bool.xor_true] at hwf
        rw [mem_preimageSet]
        cases hc : g (i.removeNth w) <;> cases c <;> simp_all
      · intro w₁ hw₁ w₂ hw₂ hrem
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        calc
          w₁ = i.insertNth (w₁ i) (i.removeNth w₁) := (Fin.insertNth_self_removeNth i w₁).symm
          _ = i.insertNth (w₂ i) (i.removeNth w₂) := by rw [h1, h2, hrem]
          _ = w₂ := Fin.insertNth_self_removeNth i w₂
      · intro u hu
        refine ⟨Fin.insertNth (α := fun _ ↦ Bool) i true u, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_preimageSet, hf, Fin.insertNth_apply_same, Bool.xor_true]
          have hrm : i.removeNth (Fin.insertNth (α := fun _ ↦ Bool) i true u) = u := by
            ext k; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
          rw [hrm, mem_preimageSet.mp hu, Bool.not_not]
          exact ⟨rfl, rfl⟩
        · ext k; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
      · intro w hw
        have hwi := (Finset.mem_filter.mp hw).2
        conv_lhs => rw [← Fin.insertNth_self_removeNth i w, hwi]
  let A : ℂ := ∑ u ∈ preimageSet g false, (s : ℂ) ^ hammingDist x₀ u * (s : ℂ) ^ hammingDist u y₀
  let B : ℂ := ∑ v ∈ preimageSet g true, (s : ℂ) ^ hammingDist x₀ v * (s : ℂ) ^ hammingDist v y₀
  have hterm_false : ∀ u : BitString m,
      (s : ℂ) ^ hammingDist x (Fin.insertNth (α := fun _ ↦ Bool) i false u) *
          (s : ℂ) ^ hammingDist (Fin.insertNth (α := fun _ ↦ Bool) i false u) y =
        (s : ℂ) ^ hammingDist x₀ u * (s : ℂ) ^ hammingDist u y₀ := fun u ↦ by
    simp only [x, y, hammingDist_insertNth, ↓reduceIte, zero_add]
  have hterm_true : ∀ u : BitString m,
      (s : ℂ) ^ hammingDist x (Fin.insertNth (α := fun _ ↦ Bool) i true u) *
          (s : ℂ) ^ hammingDist (Fin.insertNth (α := fun _ ↦ Bool) i true u) y =
        (s : ℂ) ^ 2 * ((s : ℂ) ^ hammingDist x₀ u * (s : ℂ) ^ hammingDist u y₀) := fun u ↦ by
    simp only [x, y, hammingDist_insertNth, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      pow_succ']
    ring
  rw [hsplit false, hsplit true] at hxy
  simp only [Bool.not_false, Bool.not_true, hterm_false, hterm_true, ← Finset.mul_sum] at hxy
  have hAB : A + (s : ℂ) ^ 2 * B = B + (s : ℂ) ^ 2 * A := hxy
  have hfactor : (1 - (s : ℂ) ^ 2) * (A - B) = 0 := by linear_combination hAB
  have hne : (1 - (s : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have hr : 1 - s ^ 2 = 0 := Complex.ofReal_injective (by simpa using h0)
    nlinarith [hs.1, hs.2]
  have heq : A - B = 0 := (mul_eq_zero.mp hfactor).resolve_left hne
  exact sub_eq_zero.mp heq

/-- If `f(x) = g(x_{-i}) ⊕ x_i` and `g` is affine, then `f` is affine. -/
private theorem isAffine_of_xor_form {m : ℕ} {f : BooleanFunction (m + 1)}
    {i : Fin (m + 1)} {g : BooleanFunction m}
    (hf : ∀ x : BitString (m + 1), f x = xor (g (i.removeNth x)) (x i))
    (hg : IsAffine g) : IsAffine f := by
  obtain ⟨c₀, c, hgc⟩ := isAffine_iff.mp hg
  refine isAffine_iff.mpr ⟨c₀, Fin.insertNth (α := fun _ ↦ Bool) i true c, fun x ↦ ?_⟩
  rw [hf x, hgc (i.removeNth x), evalAffine_eq, evalAffine_eq]
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j ↦ Fin.insertNth (α := fun _ ↦ Bool) i true c j = true ∧ x j = true
  let T : Finset (Fin m) :=
    Finset.univ.filter fun k ↦ c k = true ∧ i.removeNth x k = true
  have himg : S.erase i = T.map ⟨i.succAbove, i.succAbove_right_injective⟩ := by
    ext j
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      T, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hji, h1, h2⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · simpa [Fin.insertNth_apply_succAbove] using h1
      · simpa [Fin.removeNth] using h2
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨i.succAbove_ne k, by simpa [Fin.insertNth_apply_succAbove] using h1,
        by simpa [Fin.removeNth] using h2⟩
  have hcard_erase : (S.erase i).card = T.card := by rw [himg, Finset.card_map]
  change xor (xor c₀ (decide (Odd T.card))) (x i) = xor c₀ (decide (Odd S.card))
  cases hxi : x i
  · have hni : i ∉ S := by simp [S, hxi]
    rw [Finset.erase_eq_of_notMem hni] at hcard_erase
    rw [hcard_erase, Bool.xor_false]
  · have hi : i ∈ S := by simp [S, Fin.insertNth_apply_same, hxi]
    have hcard : S.card = T.card + 1 := by
      have h := Finset.card_erase_add_one hi
      omega
    have hdec : decide (Odd S.card) = !decide (Odd T.card) := by
      rw [hcard]
      by_cases hodd : Odd T.card
      · have hnot : ¬ Odd (T.card + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr hodd
        simp [hodd, hnot]
      · have hodd' : Odd (T.card + 1) := by rwa [Nat.odd_add_one]
        simp [hodd, hodd']
    rw [hdec]
    cases c₀ <;> cases decide (Odd T.card) <;> rfl

/-- Core inductive theorem for **Theorem `thm:necessary`**: if `f : {0,1}^n → {0,1}` is not
affine, then `GramRelation n f s` holds for at most finitely many `s ∈ (0, 1)`. -/
theorem finite_gramRelation_of_not_isAffine :
    ∀ {n : ℕ} {f : BooleanFunction n}, ¬ IsAffine f →
      { s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ GramRelation n f s }.Finite
  | 0, f, hf => by
      exfalso
      apply hf
      refine isAffine_iff.mpr ⟨f Fin.elim0, Fin.elim0, fun x ↦ ?_⟩
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [hx, evalAffine_eq]
      have hfilt : (Finset.univ.filter fun i : Fin 0 ↦ Fin.elim0 i = true ∧ Fin.elim0 i = true) =
          ∅ := by ext i; exact Fin.elim0 i
      rw [hfilt, Finset.card_empty]
      cases f Fin.elim0 <;> simp
  | m + 1, f, hf => by
      have hnc : ¬ IsConstant f := fun hc ↦ hf (isAffine_of_isConstant hc)
      by_cases hex : ∃ (i : Fin (m + 1)) (g : BooleanFunction m),
          ∀ x : BitString (m + 1), f x = xor (g (i.removeNth x)) (x i)
      · obtain ⟨i, g, hfg⟩ := hex
        have hng : ¬ IsAffine g := fun hg ↦ hf (isAffine_of_xor_form hfg hg)
        refine (finite_gramRelation_of_not_isAffine hng).subset fun s hs ↦ ?_
        exact ⟨hs.1, gramRelation_reduced_of_xor_form hfg hs.1 hs.2⟩
      · obtain ⟨F, hF_fin, hF⟩ := exists_xor_form_of_gramRelation f
        refine hF_fin.subset fun s hs ↦ ?_
        by_contra hsF
        rcases hF s hs.1 hsF hs.2 with hc | hxor
        · exact hnc hc
        · exact hex hxor

/-- **Theorem `thm:necessary`** (`main.tex:294-302`, set form): if `f` is not affine, then the set
of `s ∈ (0, 1)` where the greedy strategy is NOT strictly worse than the global strategy is
finite. -/
theorem finite_not_greedy_lt_global_of_not_isAffine {n : ℕ} {f : BooleanFunction n}
    (hf : ¬ IsAffine f) :
    { s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ (greedySuccessProb n f s < globalSuccessProb n f s) }.Finite := by
  refine (finite_gramRelation_of_not_isAffine hf).subset fun s hs ↦ ?_
  have hle := greedySuccessProb_le_globalSuccessProb f hs.1
  have heq : greedySuccessProb n f s = globalSuccessProb n f s :=
    le_antisymm hle (not_lt.mp hs.2)
  exact ⟨hs.1, gramRelation_of_greedy_optimal hs.1 heq⟩

/-- **Theorem `thm:necessary` (Necessity)** (`main.tex:294-302`, finite-exception form): for every
non-affine Boolean function `f : {0,1}^n → {0,1}`, there exists a finite set `F ⊆ ℝ` such that
`P(n, f, s, greedy) < P(n, f, s, global)` for all `s ∈ (0, 1) \ F`. -/
theorem greedySuccessProb_lt_globalSuccessProb_of_not_isAffine {n : ℕ} {f : BooleanFunction n}
    (hf : ¬ IsAffine f) :
    ∃ F : Set ℝ, F.Finite ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ F →
        greedySuccessProb n f s < globalSuccessProb n f s := by
  refine ⟨{ s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (greedySuccessProb n f s < globalSuccessProb n f s) },
    finite_not_greedy_lt_global_of_not_isAffine hf, fun s hs hsF ↦ ?_⟩
  by_contra hnot
  exact hsF ⟨hs, hnot⟩

/-- Complete characterization combining **Theorems `thm:sufficient` and `thm:necessary`**: the
greedy strategy is globally optimal for all `s ∈ (0, 1)` if and only if `f` is an affine Boolean
function. -/
theorem isAffine_iff_forall_greedy_eq_global {n : ℕ} (f : BooleanFunction n) :
    IsAffine f ↔ ∀ s ∈ Set.Ioo (0 : ℝ) 1, greedySuccessProb n f s = globalSuccessProb n f s := by
  constructor
  · intro hf s hs
    exact greedySuccessProb_eq_globalSuccessProb_of_isAffine hf hs
  · intro hall
    by_contra hna
    obtain ⟨F, hF_fin, hlt⟩ := greedySuccessProb_lt_globalSuccessProb_of_not_isAffine hna
    have hinf : (Set.Ioo (0 : ℝ) 1 \ F).Infinite :=
      (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff hF_fin
    obtain ⟨s, hsI, hsF⟩ := hinf.nonempty
    exact (hlt s hsI hsF).ne (hall s hsI)

/-- Strengthened characterization: `f` is affine if and only if the greedy strategy is globally
optimal for infinitely many `s ∈ (0, 1)`. -/
theorem isAffine_iff_infinite_greedy_eq_global {n : ℕ} (f : BooleanFunction n) :
    IsAffine f ↔
      { s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
          greedySuccessProb n f s = globalSuccessProb n f s }.Infinite := by
  constructor
  · intro hf
    refine (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono fun s hs ↦ ?_
    exact ⟨hs, greedySuccessProb_eq_globalSuccessProb_of_isAffine hf hs⟩
  · intro hinf
    by_contra hna
    have hfin : { s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
        greedySuccessProb n f s = globalSuccessProb n f s }.Finite :=
      (finite_not_greedy_lt_global_of_not_isAffine hna).subset fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    exact hinf hfin

end RecursiveReductionAndNecessity

end Papers.arxiv_2603_05452

