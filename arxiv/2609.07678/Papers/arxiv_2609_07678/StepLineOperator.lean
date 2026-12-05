module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.RecurrenceStepLine

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Step-Line Mixed Orthogonal Polynomials, Banded Operator, and Gauss–Borel Bridge

Formalization under standard Lean axioms of the Section 3 opening (lines 708–954) and the
rank-one AT bridge to Subsections 3.1–3.4 of Amílcar Branquinho, Juan E. F. Díaz, Ana
Foulquié-Moreno, and Manuel Mañas, *"Piñeiro mixed orthogonal polynomials and bidiagonal
factorization"* (`arXiv:2609.07678`).

## Main declarations

* `stepLineVec`, `stepLineVec_succ_eq_stepMultiIndex`, `stepLineVec_block_succ`: step-line
  multi-index `n^{(r)}` and compatibility with `stepMultiIndex`.
* `existsUnique_stepLineTypeIIPoly`, `stepLineTypeIIPoly`, `stepLineTypeIIForm`,
  `existsUnique_stepLineTypeIPoly`, `stepLineTypeIPoly`, `stepLineTypeIForm`,
  `stepLine_biorthogonality`: monic Type-II and moment-normalized Type-I step-line polynomial
  tuples, linear forms, and step-line biorthogonality `∫_Δ A^{(m)}(x) B^{(n)}(x) dw = δ_{n,m}`.
* `stepPermFS`, `stepPermS`, `stepPermT`, `stepPermFT`, `stepLineVec_add_chainStepVec_stepPermFS`,
  `stepLineVec_sub_chainStepVec_stepPermS`: explicit step-line permutations and forward/backward
  step-line shift identities.
* `stepLineRecurrenceMatrix`, `stepLineFiniteTruncation`: the `(p, q)`-banded recurrence matrix `T`
  and its leading principal truncations `T^{[N]}`.
* `admissibleATMeasure_leadingSubmatrix_momentMatrix_isUnit_det`,
  `stepPolyB_eq_stepLineTypeIIPoly`, `stepPolyA_eq_stepLineTypeIPoly`,
  `recurrenceMatrix_eq_stepLineRecurrenceMatrix`, `stepLineRecurrenceMatrix_isPQBanded`,
  `stepLineRecurrenceMatrix_superdiag_eq_one`, `stepLine_recurrence_typeII`,
  `stepLine_recurrence_typeI`, `stepLineRecurrenceMatrix_pow_apply_eq_integral`: nonsingularity of
  all leading principal moment submatrices under `AdmissibleATMeasure`, identification of the
  Gauss–Borel step-line polynomials `stepPolyB`/`stepPolyA` and `recurrenceMatrix L q` with
  `stepLineTypeIIPoly`/`stepLineTypeIPoly` and `stepLineRecurrenceMatrix`, unit top superdiagonal,
  step-line `(p + q + 1)`-term recurrences (`x B = T B`, `x A = A T`), and power integral identity
  `(T^r)_{n,m} = ∫_Δ x^r A^{(m)}(x) B^{(n)}(x) dw`.
* `cyclicParamExt`, `affineCyclicShift`, `affineCyclicShift_iterate_apply`: affine cyclic parameter
  extension `γ_{s r + a} = γ_a + s` and single-step/iterated affine cyclic shift `𝒞_r^k`.

## Source correspondence

* Section 3 opening (lines 708–954, `\label{SL}`, `\label{NormIISL}`, `\label{NormISL}`,
  `\label{LFSL}`, `\label{BOSL}`, `\label{MixedRIISL}`, `\label{MixedRISL}`,
  `\label{MixedRecurrenceSL}`, `\label{T}`, `\label{TIR}`, `\label{Tfinite}`), Subsection 5.1 affine
  cyclic shifts (`\label{eq:ext_nova}`), and the rank-one AT bridge to Subsections 3.1–3.4: all
  declarations in this module.

-/

@[expose] public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Matrix

/-! ### 1. Step-Line Multi-Indices, Normalizations, and Biorthogonality -/

section StepLineDefs

/-- Step-line multi-index `n^{(r)} : Fin r → ℕ`, equal to `chainStepVec (Equiv.refl (Fin r)) n`. -/
def stepLineVec (r n : ℕ) : Fin r → ℕ :=
  chainStepVec (Equiv.refl (Fin r)) n

theorem stepLineVec_def (r n : ℕ) : stepLineVec r n = chainStepVec (Equiv.refl (Fin r)) n := rfl

@[simp, grind =] theorem stepLineVec_zero (r : ℕ) : stepLineVec r 0 = 0 :=
  chainStepVec_zero (Equiv.refl (Fin r))

theorem stepLineVec_apply {r : ℕ} (hr : 0 < r) (n : ℕ) (a : Fin r) :
    stepLineVec r n a = n / r + if a.1 < n % r then 1 else 0 :=
  chainStepVec_apply_of_pos hr (Equiv.refl (Fin r)) n a

theorem stepLineVec_succ {r : ℕ} (hr : 0 < r) (n : ℕ) :
    stepLineVec r (n + 1) = stepLineVec r n + stdMultiIndex r ⟨n % r, Nat.mod_lt n hr⟩ :=
  chainStepVec_succ hr (Equiv.refl (Fin r)) n

@[simp] theorem multiIndexModulus_stepLineVec {r : ℕ} (hr : 0 < r) (n : ℕ) :
    multiIndexModulus (stepLineVec r n) = n :=
  multiIndexModulus_chainStepVec hr (Equiv.refl (Fin r)) n

theorem stepLineVec_mono {r : ℕ} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    stepLineVec r n₁ ≤ stepLineVec r n₂ :=
  chainStepVec_mono (Equiv.refl (Fin r)) hn

/-- Fundamental index equivalence `k * r + a.1 < N ↔ k < stepLineVec r N a` (`0 < r`). -/
theorem mul_add_lt_iff_lt_stepLineVec {r : ℕ} (hr : 0 < r) (N k : ℕ) (a : Fin r) :
    k * r + a.1 < N ↔ k < stepLineVec r N a := by
  rw [stepLineVec_apply hr]
  have hN : N = (N / r) * r + N % r := by rw [mul_comm]; exact (Nat.div_add_mod N r).symm
  have hrem : N % r < r := Nat.mod_lt N hr
  have ha : a.1 < r := a.2
  split_ifs with hlt
  · constructor <;> intro h
    · by_contra hk; have hk' : N / r + 1 ≤ k := by omega
      have hmul : (N / r + 1) * r ≤ k * r := Nat.mul_le_mul_right r hk'
      nlinarith
    · have hk' : k ≤ N / r := by omega
      have hmul : k * r ≤ (N / r) * r := Nat.mul_le_mul_right r hk'
      omega
  · constructor <;> intro h
    · by_contra hk; have hk' : N / r ≤ k := by omega
      have hmul : (N / r) * r ≤ k * r := Nat.mul_le_mul_right r hk'
      omega
    · have hk' : k + 1 ≤ N / r := by omega
      have hmul : (k + 1) * r ≤ (N / r) * r := Nat.mul_le_mul_right r hk'
      have hsub : k * r + r = (k + 1) * r := by ring
      have hlt' : k * r + a.1 < (k + 1) * r := by omega
      have hlt'' : (k + 1) * r ≤ N := by omega
      exact lt_of_lt_of_le hlt' hlt''

/-- Compatibility identity `stepLineVec r (n + 1) a = stepMultiIndex r n a.1`. -/
theorem stepLineVec_succ_eq_stepMultiIndex {r : ℕ} (hr : 0 < r) (n : ℕ) (a : Fin r) :
    stepLineVec r (n + 1) a = stepMultiIndex r n a.1 := by
  rw [stepMultiIndex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne']
  split_ifs with han
  · let q' := (n - a.1) / r
    have h1 : q' * r + a.1 < n + 1 := by
      have hle : r * q' ≤ n - a.1 := Nat.mul_div_le (n - a.1) r
      rw [mul_comm] at hle; omega
    have h2 : ¬ ((q' + 1) * r + a.1 < n + 1) := by
      have hlt : n - a.1 < r * (q' + 1) := Nat.lt_mul_div_succ (n - a.1) hr
      rw [mul_comm] at hlt; omega
    have hlt1 := (mul_add_lt_iff_lt_stepLineVec hr (n + 1) q' a).mp h1
    have hlt2 := mt (mul_add_lt_iff_lt_stepLineVec hr (n + 1) (q' + 1) a).mpr h2
    omega
  · have hnot : ¬ (0 * r + a.1 < n + 1) := by omega
    have hlt := mt (mul_add_lt_iff_lt_stepLineVec hr (n + 1) 0 a).mpr hnot
    omega

/-- Block formula `(k * r + j + 1)^{(r)}_a = if a ≤ j then k + 1 else k` (`0 ≤ j < r`). -/
theorem stepLineVec_block_succ {r : ℕ} (hr : 0 < r) (k : ℕ) {j : ℕ} (hj : j < r) (a : Fin r) :
    stepLineVec r (k * r + j + 1) a = if a.1 ≤ j then k + 1 else k := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hwrap | hlt
  · have hwrap' : j + 1 = r := hwrap
    have heq : k * r + j + 1 = (k + 1) * r := by
      calc k * r + j + 1 = k * r + (j + 1) := by omega
        _ = k * r + r := by rw [hwrap']
        _ = (k + 1) * r := by ring
    have ha_le : a.1 ≤ j := by have := a.2; omega
    rw [heq, stepLineVec_def, chainStepVec_mul_self hr,
      ite_eq_left_iff.mpr fun h ↦ absurd ha_le h]
  · rw [stepLineVec_apply hr]
    have hdiv : (k * r + (j + 1)) / r = k := by
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (k * r + (j + 1)) % r = j + 1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    rw [show k * r + j + 1 = k * r + (j + 1) by omega, hdiv, hmod]
    split_ifs <;> omega

@[simp] theorem stepLineVec_diag_succ {r : ℕ} (hr : 0 < r) (n : ℕ) :
    stepLineVec r (n + 1) ⟨n % r, Nat.mod_lt n hr⟩ = n / r + 1 := by
  rw [stepLineVec_succ hr, Pi.add_apply, stdMultiIndex_apply_self, stepLineVec_apply hr]
  simp

@[simp] theorem stepLineVec_diag {r : ℕ} (hr : 0 < r) (n : ℕ) :
    stepLineVec r n ⟨n % r, Nat.mod_lt n hr⟩ = n / r := by
  rw [stepLineVec_apply hr]; simp

/-- Existence and uniqueness of the monic step-line Type-II polynomial tuple `B^{(n)}` at
`(n^{(p)}, (n + 1)^{(q)})` (`coeff (n / q) = 1` in component `n mod q`). -/
theorem existsUnique_stepLineTypeIIPoly {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    ∃! B : Fin q → ℝ[X],
      IsRankOneTypeII W (stepLineVec p n) (stepLineVec q (n + 1)) B ∧
        (B ⟨n % q, Nat.mod_lt n hq⟩).coeff (n / q) = 1 := by
  let j₀ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  have hmod : multiIndexModulus (stepLineVec q (n + 1)) =
      multiIndexModulus (stepLineVec p n) + 1 := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  have hdiag : stepLineVec q (n + 1) j₀ = n / q + 1 := stepLineVec_diag_succ hq n
  have hj₀_pos : 0 < stepLineVec q (n + 1) j₀ := by rw [hdiag]; exact Nat.succ_pos _
  have hj₀_pred : stepLineVec q (n + 1) j₀ - 1 = n / q := by rw [hdiag]; simp
  obtain ⟨B₀, hB₀_ne, hB₀⟩ := exists_nontrivial_isRankOneTypeII W _ _ hmod
  have hc_ne : (B₀ j₀).coeff (n / q) ≠ 0 := by
    rw [← hj₀_pred]
    exact isRankOneTypeII_coeff_pred_ne_zero hAT hmod hB₀ hB₀_ne hj₀_pos
  let B₁ : Fin q → ℝ[X] := ((B₀ j₀).coeff (n / q))⁻¹ • B₀
  have hB₁_mem : IsRankOneTypeII W (stepLineVec p n) (stepLineVec q (n + 1)) B₁ :=
    (rankOneTypeIISubmodule W _ _).smul_mem _ hB₀
  have hB₁_norm : (B₁ j₀).coeff (n / q) = 1 := by
    simp [B₁, smul_eq_mul, inv_mul_cancel₀ hc_ne]
  refine ⟨B₁, ⟨hB₁_mem, hB₁_norm⟩, fun B ⟨hB, hnorm⟩ ↦ ?_⟩
  by_contra hne
  have hdiff_ne : B - B₁ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_mem : IsRankOneTypeII W (stepLineVec p n) (stepLineVec q (n + 1)) (B - B₁) :=
    (rankOneTypeIISubmodule W _ _).sub_mem hB hB₁_mem
  have hcoeff_ne := isRankOneTypeII_coeff_pred_ne_zero hAT hmod hdiff_mem hdiff_ne hj₀_pos
  rw [hj₀_pred, Pi.sub_apply, Polynomial.coeff_sub, hnorm, hB₁_norm, sub_self] at hcoeff_ne
  exact hcoeff_ne rfl

/-- Monic step-line Type-II polynomial tuple `B^{(n)} : Fin q → ℝ[X]`. -/
noncomputable def stepLineTypeIIPoly {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) : Fin q → ℝ[X] :=
  Classical.choose (existsUnique_stepLineTypeIIPoly hAT hp hq n).exists

/-- Step-line Type-II linear form `B_{n^{(p)}, (n+1)^{(q)}}(x)`. -/
noncomputable def stepLineTypeIIForm {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) (x : ℝ) : ℝ :=
  typeIILinearForm W.v (stepLineTypeIIPoly hAT hp hq n) x

theorem stepLineTypeIIForm_def {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) (x : ℝ) :
    stepLineTypeIIForm hAT hp hq n x =
      typeIILinearForm W.v (stepLineTypeIIPoly hAT hp hq n) x := rfl

theorem stepLineTypeIIPoly_spec {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    IsRankOneTypeII W (stepLineVec p n) (stepLineVec q (n + 1))
        (stepLineTypeIIPoly hAT hp hq n) ∧
      (stepLineTypeIIPoly hAT hp hq n ⟨n % q, Nat.mod_lt n hq⟩).coeff (n / q) = 1 :=
  Classical.choose_spec (existsUnique_stepLineTypeIIPoly hAT hp hq n).exists

theorem stepLineTypeIIPoly_eq_of_spec {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {B : Fin q → ℝ[X]} (hB : IsRankOneTypeII W (stepLineVec p n) (stepLineVec q (n + 1)) B)
    (hnorm : (B ⟨n % q, Nat.mod_lt n hq⟩).coeff (n / q) = 1) :
    B = stepLineTypeIIPoly hAT hp hq n :=
  (existsUnique_stepLineTypeIIPoly hAT hp hq n).unique ⟨hB, hnorm⟩
    (stepLineTypeIIPoly_spec hAT hp hq n)

theorem stepLineTypeIIPoly_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    stepLineTypeIIPoly hAT hp hq n ≠ 0 := by
  intro h0
  have h1 := (stepLineTypeIIPoly_spec hAT hp hq n).2
  rw [h0, Pi.zero_apply, Polynomial.coeff_zero] at h1; exact zero_ne_one h1

/-- Existence and uniqueness of the moment-normalized step-line Type-I polynomial tuple `A^{(m)}`
at `((m + 1)^{(p)}, m^{(q)})` (`∫_Δ x^{m / q} A^{(m)}(x) v_{m mod q}(x) dw = 1`). -/
theorem existsUnique_stepLineTypeIPoly {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) :
    ∃! A : Fin p → ℝ[X],
      IsRankOneTypeI W (stepLineVec p (m + 1)) (stepLineVec q m) A ∧
        ∫ x in W.Δ,
          x ^ (m / q) * typeILinearForm W.u A x * W.v ⟨m % q, Nat.mod_lt m hq⟩ x ∂W.w = 1 := by
  let j₀ : Fin q := ⟨m % q, Nat.mod_lt m hq⟩
  have hmod : multiIndexModulus (stepLineVec p (m + 1)) =
      multiIndexModulus (stepLineVec q m) + 1 := by
    rw [multiIndexModulus_stepLineVec hp, multiIndexModulus_stepLineVec hq]
  have hj₀_eq : stepLineVec q m j₀ = m / q := stepLineVec_diag hq m
  obtain ⟨A₀, hA₀_ne, hA₀⟩ := exists_nontrivial_isRankOneTypeI W _ _ hmod
  have hc_ne : ∫ x in W.Δ, x ^ (m / q) * typeILinearForm W.u A₀ x * W.v j₀ x ∂W.w ≠ 0 := by
    have hne := isRankOneTypeI_next_moment_ne_zero hAT hmod hA₀ hA₀_ne j₀
    rw [hj₀_eq] at hne
    exact fun h0 ↦ hne ((integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).trans h0)
  let c := ∫ x in W.Δ, x ^ (m / q) * typeILinearForm W.u A₀ x * W.v j₀ x ∂W.w
  let A₁ : Fin p → ℝ[X] := c⁻¹ • A₀
  have hA₁_mem : IsRankOneTypeI W (stepLineVec p (m + 1)) (stepLineVec q m) A₁ :=
    (rankOneTypeISubmodule W _ _).smul_mem _ hA₀
  have hA₁_norm : ∫ x in W.Δ, x ^ (m / q) * typeILinearForm W.u A₁ x * W.v j₀ x ∂W.w = 1 := by
    have hfun : (fun x : ℝ ↦ x ^ (m / q) * typeILinearForm W.u A₁ x * W.v j₀ x) =
        fun x : ℝ ↦ c⁻¹ * (x ^ (m / q) * typeILinearForm W.u A₀ x * W.v j₀ x) := by
      ext x; dsimp only [A₁]; rw [typeILinearForm_smul]; ring
    rw [hfun, integral_const_mul, inv_mul_cancel₀ hc_ne]
  refine ⟨A₁, ⟨hA₁_mem, hA₁_norm⟩, fun A ⟨hA, hnorm⟩ ↦ ?_⟩
  by_contra hne
  have hdiff_ne : A - A₁ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_mem : IsRankOneTypeI W (stepLineVec p (m + 1)) (stepLineVec q m) (A - A₁) :=
    (rankOneTypeISubmodule W _ _).sub_mem hA hA₁_mem
  have hmom_ne := isRankOneTypeI_next_moment_ne_zero hAT hmod hdiff_mem hdiff_ne j₀
  rw [hj₀_eq] at hmom_ne
  apply hmom_ne
  have hfun : (fun x : ℝ ↦ x ^ (m / q) * W.v j₀ x * typeILinearForm W.u (A - A₁) x) =
      fun x : ℝ ↦ (x ^ (m / q) * typeILinearForm W.u A x * W.v j₀ x) -
        (x ^ (m / q) * typeILinearForm W.u A₁ x * W.v j₀ x) := by
    ext x; rw [show A - A₁ = A + (-1 : ℝ) • A₁ by ext; simp [sub_eq_add_neg],
      typeILinearForm_add, typeILinearForm_smul]; ring
  rw [hfun, integral_sub (W.integrableOn_pow_mul_typeILinearForm _ A j₀)
    (W.integrableOn_pow_mul_typeILinearForm _ A₁ j₀), hnorm, hA₁_norm, sub_self]

/-- Moment-normalized step-line Type-I polynomial tuple `A^{(m)} : Fin p → ℝ[X]`. -/
noncomputable def stepLineTypeIPoly {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) : Fin p → ℝ[X] :=
  Classical.choose (existsUnique_stepLineTypeIPoly hAT hp hq m).exists

/-- Step-line Type-I linear form `A_{(m+1)^{(p)}, m^{(q)}}(x)`. -/
noncomputable def stepLineTypeIForm {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) (x : ℝ) : ℝ :=
  typeILinearForm W.u (stepLineTypeIPoly hAT hp hq m) x

theorem stepLineTypeIForm_def {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) (x : ℝ) :
    stepLineTypeIForm hAT hp hq m x =
      typeILinearForm W.u (stepLineTypeIPoly hAT hp hq m) x := rfl

theorem stepLineTypeIPoly_spec {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) :
    IsRankOneTypeI W (stepLineVec p (m + 1)) (stepLineVec q m)
        (stepLineTypeIPoly hAT hp hq m) ∧
      ∫ x in W.Δ, x ^ (m / q) * stepLineTypeIForm hAT hp hq m x *
        W.v ⟨m % q, Nat.mod_lt m hq⟩ x ∂W.w = 1 :=
  Classical.choose_spec (existsUnique_stepLineTypeIPoly hAT hp hq m).exists

theorem stepLineTypeIPoly_eq_of_spec {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ)
    {A : Fin p → ℝ[X]} (hA : IsRankOneTypeI W (stepLineVec p (m + 1)) (stepLineVec q m) A)
    (hnorm : ∫ x in W.Δ,
      x ^ (m / q) * typeILinearForm W.u A x * W.v ⟨m % q, Nat.mod_lt m hq⟩ x ∂W.w = 1) :
    A = stepLineTypeIPoly hAT hp hq m :=
  (existsUnique_stepLineTypeIPoly hAT hp hq m).unique ⟨hA, hnorm⟩
    (stepLineTypeIPoly_spec hAT hp hq m)

theorem stepLineTypeIPoly_ne_zero {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) :
    stepLineTypeIPoly hAT hp hq m ≠ 0 := by
  intro h0
  have h1 := (stepLineTypeIPoly_spec hAT hp hq m).2
  simp [stepLineTypeIForm, h0] at h1

/-- Step-line biorthogonality `∫_Δ A^{(m)}(x) B^{(n)}(x) dw(x) = δ_{n, m}`. -/
theorem stepLine_biorthogonality {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n m : ℕ) :
    ∫ x in W.Δ, stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x ∂W.w =
      if n = m then 1 else 0 := by
  have hB := stepLineTypeIIPoly_spec hAT hp hq n
  have hA := stepLineTypeIPoly_spec hAT hp hq m
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm.ne]
    exact mixed_biorthogonality_eq_zero W hA.1 hB.1 (Or.inr (stepLineVec_mono (by omega)))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    change ∫ x in W.Δ, typeILinearForm W.u (stepLineTypeIPoly hAT hp hq n) x *
      typeIILinearForm W.v (stepLineTypeIIPoly hAT hp hq n) x ∂W.w = 1
    rw [mixed_biorthogonality_pivot_right W hA.1 hB.1.1 ⟨n % q, Nat.mod_lt n hq⟩
      (stepLineVec_succ hq n), stepLineVec_diag hq n, hB.2, one_mul]
    exact (integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [stepLineTypeIForm]; ring)).trans hA.2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmn.ne]
    exact mixed_biorthogonality_eq_zero W hA.1 hB.1 (Or.inl (stepLineVec_mono (by omega)))

/-- Forward step-line permutation `stepPermFS hd n : Equiv.Perm (Fin d)` (`k ↦ (n + k) mod d`). -/
def stepPermFS {d : ℕ} (hd : 0 < d) (n : ℕ) : Equiv.Perm (Fin d) where
  toFun k := ⟨(n + k.1) % d, Nat.mod_lt _ hd⟩
  invFun k := ⟨(k.1 + d - n % d) % d, Nat.mod_lt _ hd⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    have hrem : n % d < d := Nat.mod_lt n hd
    have hmod : (n + k.1) % d = (n % d + k.1) % d := by rw [Nat.add_mod, Nat.mod_eq_of_lt k.2]
    rw [hmod]
    rcases lt_or_ge (n % d + k.1) d with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show n % d + k.1 + d - n % d = k.1 + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    · have hlt2 : n % d + k.1 - d < d := by have := k.2; omega
      have heq : (n % d + k.1) % d = n % d + k.1 - d := by
        have hsplit : n % d + k.1 = d + (n % d + k.1 - d) := by omega
        calc (n % d + k.1) % d = (d + (n % d + k.1 - d)) % d := by congr 1
          _ = (n % d + k.1 - d) % d := Nat.add_mod_left _ _
          _ = n % d + k.1 - d := Nat.mod_eq_of_lt hlt2
      rw [heq, show n % d + k.1 - d + d - n % d = k.1 by omega, Nat.mod_eq_of_lt k.2]
  right_inv k := by
    apply Fin.ext; dsimp only
    have hrem : n % d < d := Nat.mod_lt n hd
    have hmod : (n + (k.1 + d - n % d) % d) % d = (n % d + (k.1 + d - n % d)) % d := by
      calc
        (n + (k.1 + d - n % d) % d) % d
          = (n % d + (k.1 + d - n % d) % d % d) % d := by rw [Nat.add_mod]
        _ = (n % d + (k.1 + d - n % d) % d) % d := by rw [Nat.mod_mod]
        _ = (n % d % d + (k.1 + d - n % d) % d) % d := by rw [Nat.mod_eq_of_lt hrem]
        _ = (n % d + (k.1 + d - n % d)) % d := by rw [← Nat.add_mod]
    rw [hmod, show n % d + (k.1 + d - n % d) = k.1 + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

/-- Backward step-line permutation `stepPermS hd n : Equiv.Perm (Fin d)`
(`k ↦ (n % d + d - 1 - k) mod d`). -/
def stepPermS {d : ℕ} (hd : 0 < d) (n : ℕ) : Equiv.Perm (Fin d) where
  toFun k := ⟨(n % d + d - 1 - k.1) % d, Nat.mod_lt _ hd⟩
  invFun k := ⟨(n % d + d - 1 - k.1) % d, Nat.mod_lt _ hd⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    have hc : n % d < d := Nat.mod_lt n hd
    rcases lt_or_ge k.1 (n % d) with hlt | hge
    · have h1 : n % d + d - 1 - k.1 = 1 * d + (n % d - 1 - k.1) := by omega
      have hlt1 : n % d - 1 - k.1 < d := by omega
      rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt1]
      have h2 : n % d + d - 1 - (n % d - 1 - k.1) = 1 * d + k.1 := by omega
      rw [h2, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.2]
    · have hlt1 : n % d + d - 1 - k.1 < d := by have := k.2; omega
      rw [Nat.mod_eq_of_lt hlt1, show n % d + d - 1 - (n % d + d - 1 - k.1) = k.1 by
        have := k.2; omega, Nat.mod_eq_of_lt k.2]
  right_inv k := by
    apply Fin.ext; dsimp only
    have hc : n % d < d := Nat.mod_lt n hd
    rcases lt_or_ge k.1 (n % d) with hlt | hge
    · have h1 : n % d + d - 1 - k.1 = 1 * d + (n % d - 1 - k.1) := by omega
      have hlt1 : n % d - 1 - k.1 < d := by omega
      rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt1]
      have h2 : n % d + d - 1 - (n % d - 1 - k.1) = 1 * d + k.1 := by omega
      rw [h2, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.2]
    · have hlt1 : n % d + d - 1 - k.1 < d := by have := k.2; omega
      rw [Nat.mod_eq_of_lt hlt1, show n % d + d - 1 - (n % d + d - 1 - k.1) = k.1 by
        have := k.2; omega, Nat.mod_eq_of_lt k.2]

/-- Forward step-line permutation `stepPermT hq n` starting at `(n + 1)^{(q)}`. -/
def stepPermT {q : ℕ} (hq : 0 < q) (n : ℕ) : Equiv.Perm (Fin q) :=
  stepPermFS hq (n + 1)

/-- Backward step-line permutation `stepPermFT hq n` starting at `(n + 1)^{(q)}`. -/
def stepPermFT {q : ℕ} (hq : 0 < q) (n : ℕ) : Equiv.Perm (Fin q) :=
  stepPermS hq (n + 1)

@[simp] theorem val_stepPermFS {d : ℕ} (hd : 0 < d) (n : ℕ) (k : Fin d) :
    (stepPermFS hd n k).1 = (n + k.1) % d := rfl

@[simp] theorem val_stepPermS {d : ℕ} (hd : 0 < d) (n : ℕ) (k : Fin d) :
    (stepPermS hd n k).1 = (n % d + d - 1 - k.1) % d := rfl

theorem stepPermT_def {q : ℕ} (hq : 0 < q) (n : ℕ) :
    stepPermT hq n = stepPermFS hq (n + 1) := rfl

theorem stepPermFT_def {q : ℕ} (hq : 0 < q) (n : ℕ) :
    stepPermFT hq n = stepPermS hq (n + 1) := rfl

/-- Forward step-line shift `n^{(d)} + chainStepVec (stepPermFS hd n) l = (n + l)^{(d)}`. -/
theorem stepLineVec_add_chainStepVec_stepPermFS {d : ℕ} (hd : 0 < d) (n l : ℕ) :
    stepLineVec d n + chainStepVec (stepPermFS hd n) l = stepLineVec d (n + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [chainStepVec_succ hd, ← add_assoc, ih, Nat.add_succ, stepLineVec_succ hd]
    congr 2; apply Fin.ext; dsimp [stepPermFS]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Forward step-line shift
`(n + 1)^{(q)} + chainStepVec (stepPermT hq n) l = (n + 1 + l)^{(q)}`. -/
theorem stepLineVec_add_chainStepVec_stepPermT {q : ℕ} (hq : 0 < q) (n l : ℕ) :
    stepLineVec q (n + 1) + chainStepVec (stepPermT hq n) l = stepLineVec q (n + 1 + l) :=
  stepLineVec_add_chainStepVec_stepPermFS hq (n + 1) l

/-- Backward step-line shift
`n^{(d)} - chainStepVec (stepPermS hd n) l = (n - l)^{(d)}` (`l ≤ n`). -/
theorem stepLineVec_sub_chainStepVec_stepPermS {d : ℕ} (hd : 0 < d) {n l : ℕ} (hl : l ≤ n) :
    stepLineVec d n - chainStepVec (stepPermS hd n) l = stepLineVec d (n - l) := by
  have hadd : stepLineVec d (n - l) + chainStepVec (stepPermS hd n) l = stepLineVec d n := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hstep : stepPermS hd n ⟨l % d, Nat.mod_lt l hd⟩ =
          ⟨(n - 1 - l) % d, Nat.mod_lt _ hd⟩ := by
        apply Fin.ext; dsimp only [stepPermS]
        have h1 : ((n - 1 - l) + (l + 1)) % d = n % d := by
          rw [show n - 1 - l + (l + 1) = n by omega]
        have h2 : ((n % d + d - 1 - l % d) % d + (l + 1)) % d = n % d := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hle : l % d ≤ n % d + d - 1 := by have := Nat.mod_lt l hd; omega
          have heq : (n % d + d - 1 - l % d) + (l % d + 1) = n % d + d := by omega
          have hmod_l : (a : ℕ) → (a + (l + 1)) % d = (a + (l % d + 1)) % d := fun a ↦ by
            have h : (l + 1) % d = (l % d + 1) % d := Nat.ModEq.add_right 1 (Nat.mod_modEq l d).symm
            rw [Nat.add_mod a (l + 1), h, ← Nat.add_mod]
          rw [hmod_l, heq, Nat.add_mod_right, Nat.mod_mod]
        have hlt1 : (n % d + d - 1 - l % d) % d < d := Nat.mod_lt _ hd
        have hlt2 : (n - 1 - l) % d < d := Nat.mod_lt _ hd
        have hcong : ((n % d + d - 1 - l % d) % d + (l + 1)) % d =
            ((n - 1 - l) % d + (l + 1)) % d := by
          rw [h2, ← h1]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hmod_eq := Nat.ModEq.add_right_cancel' (l + 1) hcong
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_eq
      have hnl : stepLineVec d (n - l) =
          stepLineVec d (n - (l + 1)) +
            stdMultiIndex d ⟨(n - 1 - l) % d, Nat.mod_lt _ hd⟩ := by
        have hsub : n - l = (n - (l + 1)) + 1 := by omega
        have hsub' : n - (l + 1) = n - 1 - l := by omega
        conv_lhs => rw [hsub, stepLineVec_succ hd]
        simp only [hsub']
      rw [chainStepVec_succ hd, hstep]
      calc
        stepLineVec d (n - (l + 1)) +
            (chainStepVec (stepPermS hd n) l +
              stdMultiIndex d ⟨(n - 1 - l) % d, Nat.mod_lt _ hd⟩)
          = (stepLineVec d (n - (l + 1)) +
              stdMultiIndex d ⟨(n - 1 - l) % d, Nat.mod_lt _ hd⟩) +
                chainStepVec (stepPermS hd n) l := by ac_rfl
        _ = stepLineVec d (n - l) + chainStepVec (stepPermS hd n) l := by rw [← hnl]
        _ = stepLineVec d n := ih (by omega)
  ext a; have ha := congrFun hadd a; simp only [Pi.add_apply, Pi.sub_apply] at ha ⊢; omega

/-- Backward step-line shift
`(n + 1)^{(q)} - chainStepVec (stepPermFT hq n) l = (n + 1 - l)^{(q)}`. -/
theorem stepLineVec_sub_chainStepVec_stepPermFT {q : ℕ} (hq : 0 < q) {n l : ℕ} (hl : l ≤ n + 1) :
    stepLineVec q (n + 1) - chainStepVec (stepPermFT hq n) l = stepLineVec q (n + 1 - l) :=
  stepLineVec_sub_chainStepVec_stepPermS hq hl

end StepLineDefs

/-! ### 2. Step-Line Recurrence Matrix, Finite Truncations, and Gauss–Borel Bridge -/

section StepLineOperatorAndGaussBorel

/-- The semi-infinite step-line recurrence matrix `T` with entries
`T_{n, m} = ∫_Δ x A^{(m)}(x) B^{(n)}(x) dw(x)`. -/
noncomputable def stepLineRecurrenceMatrix {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n m ↦
    ∫ x in W.Δ, x * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x ∂W.w

theorem stepLineRecurrenceMatrix_def {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) :
    stepLineRecurrenceMatrix hAT hp hq = Matrix.of fun n m ↦
      ∫ x in W.Δ, x * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x ∂W.w :=
  rfl

@[simp, grind =] theorem stepLineRecurrenceMatrix_apply {p q : ℕ} {W : RankOneWeightSystem p q}
    {S : Set ℝ} (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n m : ℕ) :
    stepLineRecurrenceMatrix hAT hp hq n m =
      ∫ x in W.Δ, x * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x ∂W.w :=
  rfl

/-- Leading `N × N` principal truncation `T^{[N]}` of the step-line recurrence matrix. -/
noncomputable def stepLineFiniteTruncation {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  leadingSubmatrix (stepLineRecurrenceMatrix hAT hp hq) N

theorem stepLineFiniteTruncation_def {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    stepLineFiniteTruncation hAT hp hq N =
      leadingSubmatrix (stepLineRecurrenceMatrix hAT hp hq) N := rfl

@[simp, grind =] theorem stepLineFiniteTruncation_apply {p q : ℕ} {W : RankOneWeightSystem p q}
    {S : Set ℝ} (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin N) :
    stepLineFiniteTruncation hAT hp hq N i j = stepLineRecurrenceMatrix hAT hp hq i.1 j.1 := rfl

private theorem stepLineIndexEquiv_right_inv {d : ℕ} (hd : 0 < d) (N : ℕ)
    (p : (i : Fin d) × Fin (stepLineVec d N i)) :
    let a : Fin d := ⟨(p.2.1 * d + p.1.1) % d, Nat.mod_lt _ hd⟩
    let b : Fin (stepLineVec d N a) :=
      ⟨(p.2.1 * d + p.1.1) / d, (mul_add_lt_iff_lt_stepLineVec hd N _ a).mp (by
        have hmod : a.1 = p.1.1 := by
          dsimp only [a]; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt p.1.2]
        have hdiv : (p.2.1 * d + p.1.1) / d = p.2.1 := by
          rw [mul_comm p.2.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.1.2, add_zero]
        rw [hmod, hdiv]; exact (mul_add_lt_iff_lt_stepLineVec hd N p.2.1 p.1).mpr p.2.2)⟩
    (⟨a, b⟩ : (i : Fin d) × Fin (stepLineVec d N i)) = p := by
  rcases p with ⟨i, l⟩
  have hmod : (l.1 * d + i.1) % d = i.1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
  have hdiv : (l.1 * d + i.1) / d = l.1 := by
    rw [mul_comm l.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt i.2, add_zero]
  have hi : (⟨(l.1 * d + i.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = i := Fin.ext hmod
  refine Sigma.ext hi ?_
  have hlen : stepLineVec d N ⟨(l.1 * d + i.1) % d, Nat.mod_lt _ hd⟩ = stepLineVec d N i :=
    congrArg (stepLineVec d N) hi
  exact (Fin.heq_ext_iff hlen).mpr hdiv

/-- Order-preserving index equivalence `Fin N ≃ Fin |stepLineVec d N|` induced by the mixed degree
decomposition `k = l * d + i`. -/
private noncomputable def stepLineIndexEquiv {d : ℕ} (hd : 0 < d) (N : ℕ) :
    Fin N ≃ Fin (multiIndexModulus (stepLineVec d N)) :=
  let e₁ : Fin N ≃ (i : Fin d) × Fin (stepLineVec d N i) :=
    { toFun := fun k ↦
        ⟨⟨k.1 % d, Nat.mod_lt k.1 hd⟩,
         ⟨k.1 / d, (mul_add_lt_iff_lt_stepLineVec hd N (k.1 / d)
           ⟨k.1 % d, Nat.mod_lt k.1 hd⟩).mp (by
             have hk := Nat.div_add_mod k.1 d; rw [mul_comm] at hk
             have hmod : (⟨k.1 % d, Nat.mod_lt k.1 hd⟩ : Fin d).1 = k.1 % d := rfl
             rw [hmod]; omega)⟩⟩
      invFun := fun ⟨i, l⟩ ↦
        ⟨l.1 * d + i.1, (mul_add_lt_iff_lt_stepLineVec hd N l.1 i).mpr l.2⟩
      left_inv := fun k ↦ by
        apply Fin.ext; dsimp only; have hk := Nat.div_add_mod k.1 d; rw [mul_comm] at hk; exact hk
      right_inv := stepLineIndexEquiv_right_inv hd N }
  e₁.trans finSigmaFinEquiv

private theorem stepLineIndexEquiv_symm_apply {d : ℕ} (hd : 0 < d) (N : ℕ)
    (i : Fin d) (l : Fin (stepLineVec d N i)) :
    ((stepLineIndexEquiv hd N).symm (finSigmaFinEquiv ⟨i, l⟩)).1 = l.1 * d + i.1 := by
  simp [stepLineIndexEquiv]

private theorem leadingSubmatrix_momentMatrix_eq_submatrix {p q : ℕ}
    (W : RankOneWeightSystem p q) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    leadingSubmatrix (momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp) N =
      ((mixedMomentMatrix W (stepLineVec p N) (stepLineVec q N)).submatrix
        (stepLineIndexEquiv hq N) (stepLineIndexEquiv hp N)) := by
  ext a b
  rw [leadingSubmatrix_apply, momentMatrix_apply, Matrix.submatrix_apply]
  obtain ⟨⟨j, l⟩, hj⟩ := finSigmaFinEquiv.surjective (stepLineIndexEquiv hq N a)
  obtain ⟨⟨i, k⟩, hi⟩ := finSigmaFinEquiv.surjective (stepLineIndexEquiv hp N b)
  have ha_eq : a.1 = l.1 * q + j.1 := by
    have h : a = (stepLineIndexEquiv hq N).symm (finSigmaFinEquiv ⟨j, l⟩) := by
      rw [hj, Equiv.symm_apply_apply]
    rw [h, stepLineIndexEquiv_symm_apply]
  have hb_eq : b.1 = k.1 * p + i.1 := by
    have h : b = (stepLineIndexEquiv hp N).symm (finSigmaFinEquiv ⟨i, k⟩) := by
      rw [hi, Equiv.symm_apply_apply]
    rw [h, stepLineIndexEquiv_symm_apply]
  have ha_mod : a.1 % q = j.1 := by
    rw [ha_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
  have ha_div : a.1 / q = l.1 := by
    rw [ha_eq, mul_comm l.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt j.2, add_zero]
  have hb_mod : b.1 % p = i.1 := by
    rw [hb_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
  have hb_div : b.1 / p = k.1 := by
    rw [hb_eq, mul_comm k.1 p, Nat.mul_add_div hp, Nat.div_eq_of_lt i.2, add_zero]
  rw [← hj, ← hi, mixedMomentMatrix_apply, W.setIntegral_measureMatrix]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hjf : (⟨a.1 % q, Nat.mod_lt a.1 hq⟩ : Fin q) = j := Fin.ext ha_mod
  have hif : (⟨b.1 % p, Nat.mod_lt b.1 hp⟩ : Fin p) = i := Fin.ext hb_mod
  dsimp only
  rw [atBasisFun_finSigmaFinEquiv W.v (stepLineVec q N) j l x,
    atBasisFun_finSigmaFinEquiv W.u (stepLineVec p N) i k x, hjf, hif, ha_div, hb_div, pow_add]
  ring

/-- Under `AdmissibleATMeasure W S`, every leading principal submatrix `(𝓜(W))^{[N]}` of the
rank-one moment matrix is nonsingular (`IsUnit det`). -/
theorem admissibleATMeasure_leadingSubmatrix_momentMatrix_isUnit_det {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    IsUnit (leadingSubmatrix (momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp) N).det := by
  have hmod : multiIndexModulus (stepLineVec q N) = multiIndexModulus (stepLineVec p N) := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  have hdet_sq := mixedMomentMatrix_det_ne_zero hAT hmod
  rw [leadingSubmatrix_momentMatrix_eq_submatrix W hp hq N]
  let eL : Fin N ≃ Fin (multiIndexModulus (stepLineVec q N)) := stepLineIndexEquiv hq N
  let eR : Fin N ≃ Fin (multiIndexModulus (stepLineVec p N)) := stepLineIndexEquiv hp N
  let σ : Equiv.Perm (Fin (multiIndexModulus (stepLineVec q N))) :=
    (eL.symm.trans eR).trans (finCongr hmod.symm)
  have hsub :
      (mixedMomentMatrix W (stepLineVec p N) (stepLineVec q N)).submatrix eL eR =
        (((mixedMomentMatrix W (stepLineVec p N) (stepLineVec q N)).submatrix
          id (finCongr hmod)).submatrix id σ).submatrix eL eL := by
    ext a b; simp [σ]
  rw [hsub, Matrix.det_submatrix_equiv_self eL, Matrix.det_permute' σ]
  exact ((mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
    hdet_sq)).isUnit

private theorem stepPolyB_eq_zero_of_lt {q : ℕ} (L : Matrix ℕ ℕ ℝ) {n : ℕ}
    {a : Fin q} (ha : n < a.1) : stepPolyB L q n a.1 = 0 := by
  let L' : Matrix ℕ ℕ ℝ := fun i j ↦ if j ≤ i then L i j else 0
  have hL'_tri : IsSemiLowerTriangular L' :=
    fun _ _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd hij (not_lt_of_ge h)
  have hB'_eq : stepPolyB L' q n a.1 = stepPolyB L q n a.1 := by
    change (if _ : a.1 < q then ∑ k ∈ Finset.range (n + 1),
      if k % q = a.1 then Polynomial.C (L' n k) * Polynomial.X ^ (k / q) else 0 else 0) =
      (if _ : a.1 < q then ∑ k ∈ Finset.range (n + 1),
        if k % q = a.1 then Polynomial.C (L n k) * Polynomial.X ^ (k / q) else 0 else 0)
    refine congrArg (if a.1 < q then · else 0) ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [L', show k ≤ n by omega]
  rw [← hB'_eq]
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.eval_zero, stepPolyB_eval hL'_tri, stepPolyBEval_apply,
    semiMul_apply_of_isSemiLowerTriangular_left hL'_tri]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [monomialBlockMatrix_apply]
  have hne : k % q ≠ a.1 := fun hmod ↦ by have hle := hmod ▸ Nat.mod_le k q; omega
  simp [a.2, hne]

private theorem stepPolyB_hasMixedDegreeBound {q : ℕ} (hq : 0 < q) (L : Matrix ℕ ℕ ℝ) (n : ℕ) :
    HasMixedDegreeBound (stepLineVec q (n + 1)) (fun a : Fin q ↦ stepPolyB L q n a.1) := by
  rw [hasMixedDegreeBound_iff_natDegree]; intro a
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have ha_gt : n < a.1 := by
      by_contra hle
      have hmul : 0 * q + a.1 < n + 1 := by omega
      have hpos := (mul_add_lt_iff_lt_stepLineVec hq (n + 1) 0 a).mp hmul
      omega
    exact stepPolyB_eq_zero_of_lt L ha_gt
  · rw [stepLineVec_succ_eq_stepMultiIndex hq n a] at hpos ⊢
    exact Nat.le_sub_one_of_lt (stepPolyB_natDegree_lt hq L n a.1 a.2 hpos)

private theorem stepPolyA_eq_zero_of_lt {p : ℕ} (U : Matrix ℕ ℕ ℝ) {m : ℕ}
    {b : Fin p} (hb : m < b.1) : stepPolyA U p b.1 m = 0 := by
  let U' : Matrix ℕ ℕ ℝ := fun i j ↦ if i ≤ j then U i j else 0
  have hU'_tri : IsSemiUpperTriangular U' :=
    fun _ _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd hij (not_lt_of_ge h)
  have hA'_eq : stepPolyA U' p b.1 m = stepPolyA U p b.1 m := by
    change (if _ : b.1 < p then ∑ k ∈ Finset.range (m + 1),
      if k % p = b.1 then Polynomial.C (U' k m) * Polynomial.X ^ (k / p) else 0 else 0) =
      (if _ : b.1 < p then ∑ k ∈ Finset.range (m + 1),
        if k % p = b.1 then Polynomial.C (U k m) * Polynomial.X ^ (k / p) else 0 else 0)
    refine congrArg (if b.1 < p then · else 0) ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [U', show k ≤ m by omega]
  rw [← hA'_eq]
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.eval_zero, stepPolyA_eval hU'_tri, stepPolyAEval_apply,
    semiMul_apply_of_isSemiUpperTriangular_right hU'_tri]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Matrix.transpose_apply, monomialBlockMatrix_apply]
  have hne : k % p ≠ b.1 := fun hmod ↦ by have hle := hmod ▸ Nat.mod_le k p; omega
  simp [b.2, hne]

private theorem stepPolyA_hasMixedDegreeBound {p : ℕ} (hp : 0 < p) (U : Matrix ℕ ℕ ℝ) (m : ℕ) :
    HasMixedDegreeBound (stepLineVec p (m + 1)) (fun b : Fin p ↦ stepPolyA U p b.1 m) := by
  rw [hasMixedDegreeBound_iff_natDegree]; intro b
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have hb_gt : m < b.1 := by
      by_contra hle
      have hmul : 0 * p + b.1 < m + 1 := by omega
      have hpos := (mul_add_lt_iff_lt_stepLineVec hp (m + 1) 0 b).mp hmul
      omega
    exact stepPolyA_eq_zero_of_lt U hb_gt
  · rw [stepLineVec_succ_eq_stepMultiIndex hp m b] at hpos ⊢
    exact Nat.le_sub_one_of_lt (stepPolyA_natDegree_lt hp U b.1 m b.2 hpos)

private theorem stepPolyB_coeff_diag {q : ℕ} (hq : 0 < q) {L : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (n : ℕ) :
    (stepPolyB L q n (n % q)).coeff (n / q) = 1 := by
  let P : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    if k % q = n % q then Polynomial.C (L n k) * Polynomial.X ^ (k / q) else 0
  have hP_eq : stepPolyB L q n (n % q) = P := by
    refine Polynomial.funext fun x ↦ ?_
    rw [stepPolyB_eval hL.1, stepPolyBEval_apply, semiMul_apply_of_isSemiLowerTriangular_left hL.1]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [monomialBlockMatrix_apply]
    simp only [Nat.mod_lt n hq, true_and]
    split_ifs <;> simp
  rw [hP_eq]
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      (∑ k ∈ s, f k).coeff (n / q) = ∑ k ∈ s, (f k).coeff (n / q) := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  dsimp only [P]
  rw [hsum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [hL.2 n]
  · intro k hk; rw [Finset.mem_range] at hk
    split_ifs with hmod
    · rw [Polynomial.coeff_C_mul_X_pow]
      have hne : n / q ≠ k / q := fun hdiv ↦ by
        have hk' := (Nat.div_add_mod k q).symm
        have hn' := (Nat.div_add_mod n q).symm
        rw [← hdiv, hmod] at hk'; omega
      simp [hne]
    · simp

private theorem integrableOn_pow_measureMatrix {p q : ℕ} (W : RankOneWeightSystem p q)
    (a : Fin q) (b : Fin p) (r : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ r) W.Δ (W.measureMatrix a b) := by
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (W.v a x * W.u b x)
  have hρ_meas : AEMeasurable ρ (W.w.restrict W.Δ) :=
    ((W.aemeasurable_v a).mul (W.aemeasurable_u b)).ennreal_ofReal
  have hρ_top : ∀ᵐ x : ℝ ∂(W.w.restrict W.Δ), ρ x < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ r * (W.v a x * W.u b x)) W.Δ W.w :=
    (W.integrableOn_pow_mul_weights r b a).congr_fun_ae (ae_of_all _ fun _ ↦ by ring)
  rw [RankOneWeightSystem.measureMatrix_apply, IntegrableOn,
    restrict_withDensity W.measurableSet_Δ, Measure.restrict_restrict W.measurableSet_Δ,
    Set.inter_self, integrable_withDensity_iff_integrable_smul₀' hρ_meas hρ_top]
  refine hpow.congr_fun_ae ?_
  filter_upwards [W.u_nonneg_ae b, W.v_nonneg_ae a] with x hu hv
  change x ^ r * (W.v a x * W.u b x) = (ENNReal.ofReal (W.v a x * W.u b x)).toReal • x ^ r
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hv hu), mul_comm]

/-- Identification of the Gauss–Borel Type-II polynomials `stepPolyB L q n` with the monic
step-line Type-II polynomials `stepLineTypeIIPoly`. -/
theorem stepPolyB_eq_stepLineTypeIIPoly {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    {L U : Matrix ℕ ℕ ℝ} (hL : IsSemiLowerUnitriangular L)
    (hGB : momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp =
      semiMul (semiLowerInv L) (semiUpperInv U))
    (n : ℕ) :
    (fun a : Fin q ↦ stepPolyB L q n a.1) = stepLineTypeIIPoly hAT hp hq n := by
  refine stepLineTypeIIPoly_eq_of_spec hAT hp hq n ?_ (stepPolyB_coeff_diag hq hL n)
  refine ⟨stepPolyB_hasMixedDegreeBound hq L n, fun i k hk ↦ ?_⟩
  have hk_lt : k * p + i.1 < n := (mul_add_lt_iff_lt_stepLineVec hp n k i).mpr hk
  have horth := stepPolyB_mixed_orthogonality hq hp W.Δ (fun j i ↦ W.measureMatrix j i)
    (fun a b r ↦ integrableOn_pow_measureMatrix W a b r) rfl hL hGB i hk_lt
  have hsum : ∑ a : Fin q, ∫ x in W.Δ, (stepPolyB L q n a.1).eval x * x ^ k ∂W.measureMatrix a i =
      ∫ x in W.Δ, x ^ k * typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q n a.1) x *
        W.u i x ∂W.w := by
    have heq : (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q n a.1) x *
          W.u i x) =
        fun x : ℝ ↦ ∑ a : Fin q, ((stepPolyB L q n a.1).eval x * x ^ k) * W.u i x * W.v a x := by
      ext x; simp only [typeIILinearForm_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, integral_finsetSum _ fun a _ ↦
      (W.integrableOn_eval_mul_eval (stepPolyB L q n a.1) (Polynomial.X ^ k) i a).congr_fun_ae
        (ae_of_all _ fun x ↦ by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [W.setIntegral_measureMatrix]
  exact hsum.symm.trans horth

/-- Identification of the Gauss–Borel Type-I polynomials `stepPolyA U p · m` with the
moment-normalized step-line Type-I polynomials `stepLineTypeIPoly`. -/
theorem stepPolyA_eq_stepLineTypeIPoly {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    {L U : Matrix ℕ ℕ ℝ} (hL : IsSemiLowerUnitriangular L) (hU : IsSemiNonsingUpper U)
    (hGB : momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp =
      semiMul (semiLowerInv L) (semiUpperInv U))
    (m : ℕ) :
    (fun b : Fin p ↦ stepPolyA U p b.1 m) = stepLineTypeIPoly hAT hp hq m := by
  let A : Fin p → ℝ[X] := fun b ↦ stepPolyA U p b.1 m
  let j₀ : Fin q := ⟨m % q, Nat.mod_lt m hq⟩
  have hA_mem : IsRankOneTypeI W (stepLineVec p (m + 1)) (stepLineVec q m) A := by
    refine ⟨stepPolyA_hasMixedDegreeBound hp U m, fun j k hk ↦ ?_⟩
    have hk_lt : k * q + j.1 < m := (mul_add_lt_iff_lt_stepLineVec hq m k j).mpr hk
    have horth := stepPolyA_mixed_orthogonality hq hp W.Δ (fun j i ↦ W.measureMatrix j i)
      (fun a b r ↦ integrableOn_pow_measureMatrix W a b r) rfl hU hGB j hk_lt
    have hsum : ∑ b : Fin p, ∫ x in W.Δ, x ^ k * (stepPolyA U p b.1 m).eval x ∂W.measureMatrix j b =
        ∫ x in W.Δ, x ^ k * typeILinearForm W.u A x * W.v j x ∂W.w := by
      have heq : (fun x : ℝ ↦ x ^ k * typeILinearForm W.u A x * W.v j x) =
          fun x : ℝ ↦ ∑ b : Fin p, (x ^ k * (stepPolyA U p b.1 m).eval x) * W.u b x * W.v j x := by
        ext x; simp only [typeILinearForm_def, A, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, integral_finsetSum _ fun b _ ↦
        (W.integrableOn_eval_mul_eval (Polynomial.X ^ k) (stepPolyA U p b.1 m) b j).congr_fun_ae
          (ae_of_all _ fun x ↦ by simp)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [W.setIntegral_measureMatrix]
    exact hsum.symm.trans horth
  have hbio_one :
      ∫ x in W.Δ, typeILinearForm W.u A x *
        typeIILinearForm W.v (stepLineTypeIIPoly hAT hp hq m) x ∂W.w = 1 := by
    rw [← stepPolyB_eq_stepLineTypeIIPoly hAT hp hq hL hGB m]
    have hbio := stepPoly_biorthogonal hq hp W.Δ (fun j i ↦ W.measureMatrix j i)
      (fun a b r ↦ integrableOn_pow_measureMatrix W a b r) rfl hL hU hGB m m
    simp only [Matrix.one_apply_eq] at hbio
    have hsum : ∫ x in W.Δ, typeILinearForm W.u A x *
          typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q m a.1) x ∂W.w =
        ∑ a : Fin q, ∑ b : Fin p,
          ∫ x in W.Δ, (stepPolyB L q m a.1).eval x * (stepPolyA U p b.1 m).eval x
            ∂W.measureMatrix a b := by
      have heq : (fun x : ℝ ↦ typeILinearForm W.u A x *
            typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q m a.1) x) =
          fun x : ℝ ↦ ∑ a : Fin q, ∑ b : Fin p,
            ((stepPolyB L q m a.1).eval x * (stepPolyA U p b.1 m).eval x) * W.u b x * W.v a x := by
        ext x
        calc
          typeILinearForm W.u A x * typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q m a.1) x
            = (∑ b : Fin p, (stepPolyA U p b.1 m).eval x * W.u b x) *
                (∑ a : Fin q, (stepPolyB L q m a.1).eval x * W.v a x) := rfl
          _ = ∑ b : Fin p, ∑ a : Fin q,
                ((stepPolyB L q m a.1).eval x * (stepPolyA U p b.1 m).eval x) * W.u b x *
                  W.v a x := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ a : Fin q, ∑ b : Fin p,
                ((stepPolyB L q m a.1).eval x * (stepPolyA U p b.1 m).eval x) * W.u b x *
                  W.v a x := Finset.sum_comm
      rw [heq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        (W.integrableOn_eval_mul_eval (stepPolyB L q m a.1) (stepPolyA U p b.1 m) b a).congr_fun_ae
          (ae_of_all _ fun x ↦ by ring)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦
        (W.integrableOn_eval_mul_eval (stepPolyB L q m a.1) (stepPolyA U p b.1 m) b a).congr_fun_ae
          (ae_of_all _ fun x ↦ by ring)]
      refine Finset.sum_congr rfl fun b _ ↦ (W.setIntegral_measureMatrix a b _).symm
    exact hsum.trans hbio
  have hnorm : ∫ x in W.Δ, x ^ (m / q) * typeILinearForm W.u A x * W.v j₀ x ∂W.w = 1 := by
    have hpiv := mixed_biorthogonality_pivot_right W hA_mem
      (stepLineTypeIIPoly_spec hAT hp hq m).1.1 j₀ (stepLineVec_succ hq m)
    rw [stepLineVec_diag hq m, (stepLineTypeIIPoly_spec hAT hp hq m).2, one_mul] at hpiv
    have hcomm : ∫ x in W.Δ, x ^ (m / q) * typeILinearForm W.u A x * W.v j₀ x ∂W.w =
        ∫ x in W.Δ, x ^ (m / q) * W.v j₀ x * typeILinearForm W.u A x ∂W.w :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hcomm, ← hpiv, hbio_one]
  exact stepLineTypeIPoly_eq_of_spec hAT hp hq m hA_mem hnorm

/-- Identification of the Gauss–Borel recurrence matrix `recurrenceMatrix L q` (`T = L Λ_{[q]} L⁻¹`)
with the step-line integral recurrence matrix `stepLineRecurrenceMatrix`. -/
theorem recurrenceMatrix_eq_stepLineRecurrenceMatrix {p q : ℕ} {W : RankOneWeightSystem p q}
    {S : Set ℝ} (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    {L U : Matrix ℕ ℕ ℝ} (hL : IsSemiLowerUnitriangular L) (hU : IsSemiNonsingUpper U)
    (hGB : momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp =
      semiMul (semiLowerInv L) (semiUpperInv U)) :
    recurrenceMatrix L q = stepLineRecurrenceMatrix hAT hp hq := by
  let T := recurrenceMatrix L q
  have hTB_row : ∀ n (a : Fin q) (x : ℝ),
      ∑ k ∈ Finset.range (n + q + 1), T n k * (stepPolyB L q k a.1).eval x =
        x * (stepPolyB L q n a.1).eval x := by
    intro n a x
    have hPQ : IsPQBanded p q T :=
      recurrenceMatrix_isPQBanded hq hp W.Δ (fun j i ↦ W.measureMatrix j i) hL hU hGB
    have heig := congrFun (congrFun (recurrenceMatrix_mul_stepPolyBEval hq hL x) n) a.1
    rw [Matrix.smul_apply, smul_eq_mul, stepPolyBEval_apply,
      semiMul_apply_eq_sum_finset_left n a.1 (s := Finset.range (n + q + 1)) (fun k hk ↦
        Finset.mem_range.mpr <| by by_contra h; exact hk (hPQ n k (Or.inr (by omega))))] at heig
    simp_rw [← stepPolyBEval_def, ← stepPolyB_eval hL.1] at heig
    exact heig
  ext n m
  rw [stepLineRecurrenceMatrix_apply]
  have hB_id : ∀ k : ℕ, stepLineTypeIIForm hAT hp hq k =
      typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q k a.1) := fun k ↦ by
    funext x; rw [stepLineTypeIIForm, stepPolyB_eq_stepLineTypeIIPoly hAT hp hq hL hGB k]
  have hlin : ∀ x : ℝ,
      x * stepLineTypeIIForm hAT hp hq n x =
        ∑ k ∈ Finset.range (n + q + 1), T n k * stepLineTypeIIForm hAT hp hq k x := by
    intro x
    simp_rw [hB_id, typeIILinearForm_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha := congrArg (· * W.v a x) (hTB_row n a x)
    rw [Finset.sum_mul] at ha
    calc
      x * ((stepPolyB L q n a.1).eval x * W.v a x)
        = (x * (stepPolyB L q n a.1).eval x) * W.v a x := by ring
      _ = ∑ i ∈ Finset.range (n + q + 1),
            T n i * (stepPolyB L q i a.1).eval x * W.v a x := ha.symm
      _ = ∑ k ∈ Finset.range (n + q + 1),
            T n k * ((stepPolyB L q k a.1).eval x * W.v a x) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
  have hint :
      ∫ x in W.Δ,
          x * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x ∂W.w =
        ∑ k ∈ Finset.range (n + q + 1),
          T n k *
            ∫ x in W.Δ,
              stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq k x ∂W.w := by
    have hfun :
        (fun x : ℝ ↦
            x * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x) =
          fun x : ℝ ↦ ∑ k ∈ Finset.range (n + q + 1),
            T n k * (stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq k x) := by
      ext x; have hx := hlin x
      calc
        x * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x
          = stepLineTypeIForm hAT hp hq m x * (x * stepLineTypeIIForm hAT hp hq n x) := by ring
        _ = stepLineTypeIForm hAT hp hq m x *
              ∑ k ∈ Finset.range (n + q + 1), T n k * stepLineTypeIIForm hAT hp hq k x := by rw [hx]
        _ = ∑ k ∈ Finset.range (n + q + 1),
              T n k * (stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq k x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hInt_term : ∀ k : ℕ, IntegrableOn
        (fun x : ℝ ↦ T n k * (stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq k x))
        W.Δ W.w := fun k ↦
      ((W.integrableOn_typeILinearForm_mul_typeIILinearForm (stepLineTypeIPoly hAT hp hq m)
        (stepLineTypeIIPoly hAT hp hq k)).congr_fun_ae (ae_of_all _ fun _ ↦ rfl)).const_mul
          (T n k)
    rw [hfun]
    have hsum_int := integral_finsetSum (μ := W.w.restrict W.Δ) (Finset.range (n + q + 1))
      fun k _ ↦ hInt_term k
    rw [hsum_int]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hint]
  simp_rw [stepLine_biorthogonality hAT hp hq]
  have hm_lt : m < n + q + 1 ∨ n + q + 1 ≤ m := lt_or_ge m (n + q + 1)
  rcases hm_lt with hm_in | hm_out
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro k _ hkm; simp [hkm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hm_in) hmem
  · have hPQ : IsPQBanded p q T :=
      recurrenceMatrix_isPQBanded hq hp W.Δ (fun j i ↦ W.measureMatrix j i) hL hU hGB
    change T n m = _
    rw [hPQ n m (Or.inr (by omega))]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [show k ≠ m by omega]).symm

private theorem exists_gaussBorel_of_admissibleATMeasure {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ L U : Matrix ℕ ℕ ℝ,
      IsSemiLowerUnitriangular L ∧ IsSemiNonsingUpper U ∧
        momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp =
          semiMul (semiLowerInv L) (semiUpperInv U) := by
  obtain ⟨L, U, hL, hU, hGB, _⟩ :=
    (gaussBorel_exists_unique_iff_leadingSubmatrix_isUnit_det
      (momentMatrix W.Δ (fun j i ↦ W.measureMatrix j i) hq hp)).mp
      (admissibleATMeasure_leadingSubmatrix_momentMatrix_isUnit_det hAT hp hq)
  exact ⟨L, U, hL, hU, hGB⟩

/-- `(p, q)`-bandedness of `stepLineRecurrenceMatrix` (`T_{n, m} = 0` for `m + p < n` or
`n + q < m`). -/
theorem stepLineRecurrenceMatrix_isPQBanded {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) :
    IsPQBanded p q (stepLineRecurrenceMatrix hAT hp hq) := by
  obtain ⟨L, U, hL, hU, hGB⟩ := exists_gaussBorel_of_admissibleATMeasure hAT hp hq
  rw [← recurrenceMatrix_eq_stepLineRecurrenceMatrix hAT hp hq hL hU hGB]
  exact recurrenceMatrix_isPQBanded hq hp W.Δ (fun j i ↦ W.measureMatrix j i) hL hU hGB

/-- Unit `q`-th superdiagonal normalization `T_{n, n + q} = 1` of `stepLineRecurrenceMatrix`. -/
theorem stepLineRecurrenceMatrix_superdiag_eq_one {p q : ℕ} {W : RankOneWeightSystem p q}
    {S : Set ℝ} (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    stepLineRecurrenceMatrix hAT hp hq n (n + q) = 1 := by
  obtain ⟨L, U, hL, hU, hGB⟩ := exists_gaussBorel_of_admissibleATMeasure hAT hp hq
  rw [← recurrenceMatrix_eq_stepLineRecurrenceMatrix hAT hp hq hL hU hGB]
  exact recurrenceMatrix_superdiag_eq_one hL q n

/-- Step-line `(p + q + 1)`-term Type-II recurrence
`x B^{(n)}(x) = ∑_{m=n-p}^{n+q} T_{n, m} B^{(m)}(x)` (truncated at `0` on the left when
`n < p`). -/
theorem stepLine_recurrence_typeII {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (n : ℕ) (x : ℝ) :
    x * stepLineTypeIIForm hAT hp hq n x =
      ∑ m ∈ Finset.Icc (n - p) (n + q),
        stepLineRecurrenceMatrix hAT hp hq n m * stepLineTypeIIForm hAT hp hq m x := by
  obtain ⟨L, U, hL, hU, hGB⟩ := exists_gaussBorel_of_admissibleATMeasure hAT hp hq
  rw [← recurrenceMatrix_eq_stepLineRecurrenceMatrix hAT hp hq hL hU hGB]
  have hPQ := recurrenceMatrix_isPQBanded hq hp W.Δ (fun j i ↦ W.measureMatrix j i) hL hU hGB
  have heig := congrFun (congrFun (recurrenceMatrix_mul_stepPolyBEval hq hL x) n)
  have hB_id : ∀ k : ℕ, stepLineTypeIIForm hAT hp hq k x =
      typeIILinearForm W.v (fun a : Fin q ↦ stepPolyB L q k a.1) x := fun k ↦ by
    rw [stepLineTypeIIForm, stepPolyB_eq_stepLineTypeIIPoly hAT hp hq hL hGB k]
  simp_rw [hB_id, typeIILinearForm_def, Finset.mul_sum]
  have hrow : ∀ a : Fin q,
      x * (stepPolyB L q n a.1).eval x =
        ∑ m ∈ Finset.Icc (n - p) (n + q),
          recurrenceMatrix L q n m * (stepPolyB L q m a.1).eval x := fun a ↦ by
    have ha := heig a.1
    rw [Matrix.smul_apply, smul_eq_mul, stepPolyBEval_apply,
      semiMul_apply_eq_sum_finset_left n a.1 (s := Finset.Icc (n - p) (n + q)) (fun m hm ↦
        Finset.mem_Icc.mpr <| by
          by_contra h
          have hcond : m + p < n ∨ n + q < m := by omega
          exact hm (hPQ n m hcond))] at ha
    simp_rw [← stepPolyBEval_def, ← stepPolyB_eval hL.1] at ha
    exact ha.symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha := congrArg (· * W.v a x) (hrow a)
  rw [Finset.sum_mul] at ha
  calc
    x * ((stepPolyB L q n a.1).eval x * W.v a x)
      = (x * (stepPolyB L q n a.1).eval x) * W.v a x := by ring
    _ = ∑ m ∈ Finset.Icc (n - p) (n + q),
          recurrenceMatrix L q n m * (stepPolyB L q m a.1).eval x * W.v a x := ha
    _ = ∑ m ∈ Finset.Icc (n - p) (n + q),
          recurrenceMatrix L q n m * ((stepPolyB L q m a.1).eval x * W.v a x) :=
        Finset.sum_congr rfl fun m _ ↦ by ring

/-- Dual step-line `(p + q + 1)`-term Type-I recurrence
`x A^{(m)}(x) = ∑_{n=m-q}^{m+p} A^{(n)}(x) T_{n, m}`. -/
theorem stepLine_recurrence_typeI {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (m : ℕ) (x : ℝ) :
    x * stepLineTypeIForm hAT hp hq m x =
      ∑ n ∈ Finset.Icc (m - q) (m + p),
        stepLineTypeIForm hAT hp hq n x * stepLineRecurrenceMatrix hAT hp hq n m := by
  obtain ⟨L, U, hL, hU, hGB⟩ := exists_gaussBorel_of_admissibleATMeasure hAT hp hq
  rw [← recurrenceMatrix_eq_stepLineRecurrenceMatrix hAT hp hq hL hU hGB]
  have hPQ := recurrenceMatrix_isPQBanded hq hp W.Δ (fun j i ↦ W.measureMatrix j i) hL hU hGB
  have heig := congrFun (stepPolyAEval_mul_recurrenceMatrix hq hp W.Δ
    (fun j i ↦ W.measureMatrix j i) hL hU hGB x)
  have hA_id : ∀ k : ℕ, stepLineTypeIForm hAT hp hq k x =
      typeILinearForm W.u (fun b : Fin p ↦ stepPolyA U p b.1 k) x := fun k ↦ by
    rw [stepLineTypeIForm, stepPolyA_eq_stepLineTypeIPoly hAT hp hq hL hU hGB k]
  simp_rw [hA_id, typeILinearForm_def, Finset.mul_sum]
  have hcol : ∀ b : Fin p,
      x * (stepPolyA U p b.1 m).eval x =
        ∑ n ∈ Finset.Icc (m - q) (m + p),
          (stepPolyA U p b.1 n).eval x * recurrenceMatrix L q n m := fun b ↦ by
    have hb := congrFun (heig b.1) m
    rw [Matrix.smul_apply, smul_eq_mul, stepPolyAEval_apply,
      semiMul_apply_eq_sum_finset_right b.1 m (s := Finset.Icc (m - q) (m + p)) (fun n hn ↦
        Finset.mem_Icc.mpr <| by
          by_contra h
          have hcond : m + p < n ∨ n + q < m := by omega
          exact hn (hPQ n m hcond))] at hb
    simp_rw [← stepPolyAEval_def, ← stepPolyA_eval hU.1] at hb
    exact hb.symm
  calc
    ∑ b : Fin p, x * ((stepPolyA U p b.1 m).eval x * W.u b x)
      = ∑ b : Fin p, (x * (stepPolyA U p b.1 m).eval x) * W.u b x :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ b : Fin p, (∑ n ∈ Finset.Icc (m - q) (m + p),
          (stepPolyA U p b.1 n).eval x * recurrenceMatrix L q n m) * W.u b x :=
          Finset.sum_congr rfl fun b _ ↦ by rw [hcol b]
    _ = ∑ b : Fin p, ∑ n ∈ Finset.Icc (m - q) (m + p),
          (stepPolyA U p b.1 n).eval x * W.u b x * recurrenceMatrix L q n m :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ = ∑ n ∈ Finset.Icc (m - q) (m + p),
          (∑ b : Fin p, (stepPolyA U p b.1 n).eval x * W.u b x) * recurrenceMatrix L q n m := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm

/-- Matrix-power integral representation `(T^r)_{n, m} = ∫_Δ x^r A^{(m)}(x) B^{(n)}(x) dw(x)` for
all `r : ℕ`, proved by induction using the `(p, q)`-banded recurrence. -/
theorem stepLineRecurrenceMatrix_pow_apply_eq_integral {p q : ℕ} {W : RankOneWeightSystem p q}
    {S : Set ℝ} (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q) (r : ℕ) :
    ∀ n m : ℕ,
      (semiAscProd (fun _ ↦ stepLineRecurrenceMatrix hAT hp hq) 0 r) n m =
        ∫ x in W.Δ, x ^ r * stepLineTypeIForm hAT hp hq m x *
          stepLineTypeIIForm hAT hp hq n x ∂W.w := by
  let T := stepLineRecurrenceMatrix hAT hp hq
  have hPQ : IsPQBanded p q T := stepLineRecurrenceMatrix_isPQBanded hAT hp hq
  induction r with
  | zero =>
    intro n m
    simp only [semiAscProd_zero, Matrix.one_apply, pow_zero, one_mul,
      stepLine_biorthogonality hAT hp hq]
  | succ r ih =>
    intro n m
    rw [semiAscProd_succ,
      semiMul_apply_eq_sum_finset_right n m (s := Finset.Icc (m - q) (m + p)) (fun k hk ↦
        Finset.mem_Icc.mpr <| by
          by_contra h
          exact hk (hPQ k m (by omega)))]
    simp_rw [ih]
    have hfun : (fun x : ℝ ↦ x ^ (r + 1) * stepLineTypeIForm hAT hp hq m x *
          stepLineTypeIIForm hAT hp hq n x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.Icc (m - q) (m + p),
          (x ^ r * stepLineTypeIForm hAT hp hq k x * stepLineTypeIIForm hAT hp hq n x) * T k m := by
      ext x
      have hx := stepLine_recurrence_typeI hAT hp hq m x
      calc
        x ^ (r + 1) * stepLineTypeIForm hAT hp hq m x * stepLineTypeIIForm hAT hp hq n x
          = x ^ r * (x * stepLineTypeIForm hAT hp hq m x) * stepLineTypeIIForm hAT hp hq n x := by
            rw [pow_succ]; ring
        _ = x ^ r * (∑ k ∈ Finset.Icc (m - q) (m + p),
              stepLineTypeIForm hAT hp hq k x * T k m) * stepLineTypeIIForm hAT hp hq n x := by
            rw [hx]
        _ = ∑ k ∈ Finset.Icc (m - q) (m + p),
              (x ^ r * stepLineTypeIForm hAT hp hq k x * stepLineTypeIIForm hAT hp hq n x) *
                T k m := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hInt : ∀ k : ℕ, IntegrableOn
        (fun x : ℝ ↦ (x ^ r * stepLineTypeIForm hAT hp hq k x *
          stepLineTypeIIForm hAT hp hq n x) * T k m) W.Δ W.w := fun k ↦
      ((W.integrableOn_eval_mul_linearForms (Polynomial.X ^ r)
        (stepLineTypeIPoly hAT hp hq k) (stepLineTypeIIPoly hAT hp hq n)).congr_fun_ae
        (ae_of_all _ fun x ↦ by
          simp [stepLineTypeIForm, stepLineTypeIIForm])).mul_const (T k m)
    rw [hfun, integral_finsetSum _ fun k _ ↦ hInt k]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_mul_const (T k m) _).symm

end StepLineOperatorAndGaussBorel

/-! ### 3. Affine Cyclic Parameter Extensions and Shifts -/

section AffineCyclicShift

/-- Affine cyclic parameter extension `γ_{s r + a} = γ_a + s` (`0 ≤ a < r`, `s : ℕ`) of an
`r`-tuple `γ : Fin r → ℝ` (`0 < r`). -/
def cyclicParamExt {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (m : ℕ) : ℝ :=
  γ ⟨m % r, Nat.mod_lt m hr⟩ + ((m / r : ℕ) : ℝ)

theorem cyclicParamExt_def {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (m : ℕ) :
    cyclicParamExt hr γ m = γ ⟨m % r, Nat.mod_lt m hr⟩ + ((m / r : ℕ) : ℝ) := rfl

@[simp, grind =] theorem cyclicParamExt_coe {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (a : Fin r) :
    cyclicParamExt hr γ a.1 = γ a := by
  simp [cyclicParamExt, Nat.mod_eq_of_lt a.2, Nat.div_eq_of_lt a.2]

theorem cyclicParamExt_mul_add {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (s : ℕ) (a : Fin r) :
    cyclicParamExt hr γ (s * r + a.1) = γ a + (s : ℝ) := by
  have hmod : (s * r + a.1) % r = a.1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.2]
  have hdiv : (s * r + a.1) / r = s := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt a.2, add_zero]
  simp [cyclicParamExt, hmod, hdiv]

@[simp, grind =] theorem cyclicParamExt_add_self {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (m : ℕ) :
    cyclicParamExt hr γ (m + r) = cyclicParamExt hr γ m + 1 := by
  simp [cyclicParamExt, Nat.add_mod_right, Nat.add_div_right m hr, Nat.cast_add, add_assoc]

theorem cyclicParamExt_add_mul {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (m s : ℕ) :
    cyclicParamExt hr γ (m + s * r) = cyclicParamExt hr γ m + (s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, ← add_assoc, cyclicParamExt_add_self, ih, Nat.cast_add, Nat.cast_one,
      add_assoc]

/-- Single-step affine cyclic shift `𝒞_r γ = (γ_1, …, γ_{r-1}, γ_0 + 1)` on `Fin r → ℝ`
(`0 < r`). -/
def affineCyclicShift {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) : Fin r → ℝ :=
  fun a ↦ cyclicParamExt hr γ (a.1 + 1)

theorem affineCyclicShift_def {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) :
    affineCyclicShift hr γ = fun a ↦ cyclicParamExt hr γ (a.1 + 1) := rfl

theorem affineCyclicShift_apply {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (a : Fin r) :
    affineCyclicShift hr γ a =
      if h : a.1 + 1 < r then γ ⟨a.1 + 1, h⟩ else γ ⟨0, hr⟩ + 1 := by
  dsimp only [affineCyclicShift]
  split_ifs with h
  · exact cyclicParamExt_coe hr γ ⟨a.1 + 1, h⟩
  · have heq : a.1 + 1 = 1 * r + (⟨0, hr⟩ : Fin r).1 := by dsimp only; omega
    rw [heq, cyclicParamExt_mul_add, Nat.cast_one]

theorem affineCyclicShift_iterate_apply {r : ℕ} (hr : 0 < r) (γ : Fin r → ℝ) (k : ℕ)
    (a : Fin r) :
    (affineCyclicShift hr)^[k] γ a = cyclicParamExt hr γ (a.1 + k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [affineCyclicShift]
    by_cases h : a.1 + 1 < r
    · rw [cyclicParamExt_coe hr _ ⟨a.1 + 1, h⟩, ih ⟨a.1 + 1, h⟩]
      congr 1; dsimp only; omega
    · have heq : a.1 + 1 = 1 * r + (⟨0, hr⟩ : Fin r).1 := by dsimp only; omega
      rw [heq, cyclicParamExt_mul_add, ih ⟨0, hr⟩, Fin.val_mk, zero_add, Nat.cast_one,
        show a.1 + (k + 1) = k + 1 * r by omega, cyclicParamExt_add_mul, Nat.cast_one]

end AffineCyclicShift

end Papers.arxiv_2609_07678

