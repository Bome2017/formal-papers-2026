module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wyatt Benno, Alberto Centelles, Antoine
   Douchet, Khalil Gibran, "Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero
   Knowledge", arXiv:2602.17452, https://arxiv.org/abs/2602.17452. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Interactive.Sumcheck
public import Papers.arxiv_2602_17452.BlindFold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R1CS Encoding of the Multi-Stage Sumcheck Verifier and PCS Binding

This module formalizes Sections 3.2 and 3.3 (`main.tex:439-589`) of `arXiv:2602.17452`:

* univariate round polynomial representation `g_j(X) = ∑ c_ℓ X^ℓ` and the sumcheck identity
  `2 c₀ + c₁ + ⋯ + c_{d_s} = σ_j` bridged to `Cslib.Interactive.Sumcheck.accepts`
  (`main.tex:471-475`),
* Horner's rule recurrences (Eqs. (11)–(13), `main.tex:486-490`) and their exact equivalence with
  the `d_s` multiplicative R1CS gates (Eqs. (14)–(16), `main.tex:494-508`) and polynomial
  evaluation `σ_{j+1} = g_j(r_j)` (Eq. (10), `main.tex:480-482`),
* explicit construction of the multi-stage sumcheck verifier R1CS matrices `(A, B, C)` with the
  PCS joint-opening linear binding constraint `y_joint = ∑ β_i y_{ω_i}` (`main.tex:553-562`),
* exact circuit size and asymptotic bound `O(∑ n_s d_s) = O(N · d_max)` (Eq. (17),
  `main.tex:511-519`),
* end-to-end integration with `BlindFold` (completeness, 3-special soundness extraction, and
  perfect HVZK).

## Main definitions

* `Papers.arxiv_2602_17452.roundPolyOfCoeffs`: univariate polynomial from a coefficient vector.
* `Papers.arxiv_2602_17452.HornerRecurrence`, `HornerR1CSGates`, `hornerIntermediate`: Horner
  evaluation recurrences, multiplicative R1CS gates, and canonical intermediate values.
* `Papers.arxiv_2602_17452.SumcheckCircuitSpec`, `sumcheckVerifierR1CS`: explicit R1CS matrix
  encoding of a multi-stage sumcheck verifier plus PCS binding constraint.
* `Papers.arxiv_2602_17452.blindFoldSpecOfSumcheck`: wiring the sumcheck verifier R1CS into
  BlindFold (`main.tex:543-588`).

## Main results

* `accepts_roundPolyOfCoeffs_iff`: `2 c₀ + c₁ + ⋯ + c_d = σ` iff `Sumcheck.accepts d σ g`.
* `hornerR1CSGates_iff_hornerRecurrence` and `exists_hornerRecurrence_iff_eval`: exact
  equivalence of the R1CS Horner gates, Horner recurrences, and `σ_{j+1} = g_j(r_j)`.
* `sumcheckVerifierR1CS_sat_iff`: exact soundness and completeness of the multi-stage R1CS
  encoding with PCS joint-opening binding.
* `sumcheckVerifierR1CS_numConstraints` and `sumcheckConstraints_le`: exact constraint count
  `(∑ s, n_s * (d_s + 1)) + 1` and `≤ 2 * N * d_max` bound.
* `blindFold_sumcheck_complete` and `blindFold_sumcheck_three_special_soundness`: end-to-end
  BlindFold completeness and extraction for multi-stage sumcheck transcripts.
* `nonvacuity_sumcheckVerifierR1CS`: concrete 2-stage witness over `ZMod 11`.
-/

public section

namespace Papers.arxiv_2602_17452

open Matrix

/-! ### Round Polynomials and the Sumcheck Identity -/

/-- Univariate polynomial `g(X) = ∑_{ℓ=0}^{d} c_ℓ X^ℓ` defined by a coefficient vector
`c : Fin (d + 1) → R` (`main.tex:477`). -/
noncomputable def roundPolyOfCoeffs {R : Type*} [Semiring R] {d : ℕ}
    (c : Fin (d + 1) → R) : Polynomial R :=
  ∑ l : Fin (d + 1), Polynomial.C (c l) * Polynomial.X ^ (l : ℕ)

/-- Evaluating `roundPolyOfCoeffs c` at `r` equals `∑_{ℓ=0}^{d} c_ℓ r^ℓ`. -/
theorem eval_roundPolyOfCoeffs {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) :
    (roundPolyOfCoeffs c).eval r = ∑ l : Fin (d + 1), c l * r ^ (l : ℕ) := by
  rw [← Polynomial.coe_evalRingHom, roundPolyOfCoeffs, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- The polynomial `roundPolyOfCoeffs c` has degree at most `d`. -/
theorem natDegree_roundPolyOfCoeffs_le {R : Type*} [Semiring R] {d : ℕ}
    (c : Fin (d + 1) → R) :
    (roundPolyOfCoeffs c).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  calc (Polynomial.C (c l) * Polynomial.X ^ (l : ℕ)).natDegree
      ≤ (Polynomial.C (c l)).natDegree + (Polynomial.X ^ (l : ℕ)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (l : ℕ) := by
        simp only [Polynomial.natDegree_C, add_le_add_iff_left]
        exact Polynomial.natDegree_X_pow_le _
    _ ≤ d := by omega

/-- Evaluating `roundPolyOfCoeffs c` at `0` recovers `c 0`. -/
theorem eval_zero_roundPolyOfCoeffs {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) :
    (roundPolyOfCoeffs c).eval 0 = c 0 := by
  rw [eval_roundPolyOfCoeffs, Fin.sum_univ_succ]
  simp

/-- Evaluating `roundPolyOfCoeffs c` at `1` equals `∑ l, c l`. -/
theorem eval_one_roundPolyOfCoeffs {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) :
    (roundPolyOfCoeffs c).eval 1 = ∑ l : Fin (d + 1), c l := by
  rw [eval_roundPolyOfCoeffs]
  simp

/-- **Sumcheck identity** (`main.tex:471-475`): `g(0) + g(1) = 2 c₀ + c₁ + ⋯ + c_d`. -/
theorem eval_zero_add_eval_one_roundPolyOfCoeffs {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) :
    (roundPolyOfCoeffs c).eval 0 + (roundPolyOfCoeffs c).eval 1 =
      2 * c 0 + ∑ l : Fin d, c l.succ := by
  rw [eval_zero_roundPolyOfCoeffs, eval_one_roundPolyOfCoeffs, Fin.sum_univ_succ, two_mul,
    add_assoc]

/-- Universe-polymorphic sumcheck round check: `deg(g) ≤ d` and `g(0) + g(1) = σ`. -/
def SumcheckRoundAccepts {R : Type*} [Semiring R] (d : ℕ) (σ : R) (g : Polynomial R) : Prop :=
  g.natDegree ≤ d ∧ g.eval 0 + g.eval 1 = σ

/-- Equivalence of `SumcheckRoundAccepts` with the coefficient identity
`2 c₀ + ∑ l, c (l + 1) = σ` (`main.tex:473`). -/
theorem sumcheckRoundAccepts_roundPolyOfCoeffs_iff {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (σ : R) :
    SumcheckRoundAccepts d σ (roundPolyOfCoeffs c) ↔
      2 * c 0 + ∑ l : Fin d, c l.succ = σ := by
  simp only [SumcheckRoundAccepts, eval_zero_add_eval_one_roundPolyOfCoeffs]
  exact and_iff_right (natDegree_roundPolyOfCoeffs_le c)

/-- **Bridge to `Cslib.Interactive.Sumcheck.accepts`**: on `Type`-level fields,
`SumcheckRoundAccepts` coincides with `Cslib.Interactive.Sumcheck.accepts`, and holds for
`roundPolyOfCoeffs c` iff `2 c₀ + ∑ l, c (l + 1) = σ` (`main.tex:473`). -/
theorem accepts_roundPolyOfCoeffs_iff {F : Type} [Field F] {d : ℕ}
    (c : Fin (d + 1) → F) (σ : F) :
    Cslib.Interactive.Sumcheck.accepts d σ (roundPolyOfCoeffs c) ↔
      2 * c 0 + ∑ l : Fin d, c l.succ = σ := by
  exact sumcheckRoundAccepts_roundPolyOfCoeffs_iff c σ

/-! ### Horner's Rule and Multiplicative R1CS Gates -/

/-- Auxiliary backward Horner evaluation: `hornerAux c r m hm` evaluates the tail polynomial
starting at coefficient index `d - m` at point `r`. -/
def hornerAux {R : Type*} [Semiring R] {d : ℕ} (c : Fin (d + 1) → R) (r : R) :
    (m : ℕ) → m ≤ d → R
  | 0, _ => c ⟨d, Nat.lt_succ_self d⟩
  | m + 1, hm => c ⟨d - (m + 1), by omega⟩ + r * hornerAux c r m (by omega)

/-- Closed-form polynomial tail formula for `hornerAux`. -/
private theorem hornerAux_eq_sum {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) :
    ∀ (m : ℕ) (hm : m ≤ d),
      hornerAux c r m hm =
        ∑ j : Fin (m + 1), c ⟨d - m + j.val, by omega⟩ * r ^ j.val
  | 0, _ => by
      simp [hornerAux]
  | m + 1, hm => by
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [hornerAux, hornerAux_eq_sum c r m (by omega), Finset.mul_sum]
      simp only [Fin.val_zero, add_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (⟨d - (m + 1) + (j.val + 1), by omega⟩ : Fin (d + 1)) =
          ⟨d - m + j.val, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, pow_succ']
      ring

/-- Full Horner evaluation (`m = d`) equals `(roundPolyOfCoeffs c).eval r` (Eq. (10),
`main.tex:480-482`). -/
theorem hornerAux_full_eq_eval {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) :
    hornerAux c r d le_rfl = (roundPolyOfCoeffs c).eval r := by
  rw [hornerAux_eq_sum, eval_roundPolyOfCoeffs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (⟨d - d + j.val, by omega⟩ : Fin (d + 1)) = j := by
    ext; simp
  rw [hidx]

/-- Canonical Horner intermediate variable `tᵢ` for `i : Fin (d - 1)` (`main.tex:485-489`). -/
def hornerIntermediate {R : Type*} [Semiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) (i : Fin (d - 1)) : R :=
  hornerAux c r (d - 1 - i.val) (by omega)

/-- The `k`-th Horner chain value `h_k` (`k ∈ {0, …, d}`): `h₀ = σ_{j+1}`, `h_k = t_{k-1}` for
`1 ≤ k < d`, and `h_d = c_d` (`main.tex:486-490`). -/
def hornerNode {R : Type*} {d : ℕ} (c : Fin (d + 1) → R) (t : Fin (d - 1) → R)
    (sigmaNext : R) (k : Fin (d + 1)) : R :=
  if h0 : k.val = 0 then sigmaNext
  else if h : k.val < d then t ⟨k.val - 1, by omega⟩
  else c ⟨d, Nat.lt_succ_self d⟩

/-- The Horner evaluation recurrences (Eqs. (11)–(13), `main.tex:486-490`):
for every step `k : Fin d`, `h_k = c_k + r * h_{k+1}`. -/
def HornerRecurrence {R : Type*} [Semiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) (t : Fin (d - 1) → R) (sigmaNext : R) : Prop :=
  ∀ k : Fin d,
    hornerNode c t sigmaNext k.castSucc = c k.castSucc + r * hornerNode c t sigmaNext k.succ

/-- The `d` multiplicative R1CS gates encoding Horner evaluation (Eqs. (14)–(16),
`main.tex:494-505`): `h_{k+1} * r = h_k - c_k` for `k : Fin d`. -/
def HornerR1CSGates {R : Type*} [Ring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) (t : Fin (d - 1) → R) (sigmaNext : R) : Prop :=
  ∀ k : Fin d,
    hornerNode c t sigmaNext k.succ * r = hornerNode c t sigmaNext k.castSucc - c k.castSucc

/-- Explicit three-case unpacking of `HornerRecurrence` matching Eqs. (11)–(13)
(`main.tex:487-489`) verbatim for `d ≥ 2`. -/
theorem hornerRecurrence_iff_explicit {R : Type*} [Semiring R] {d : ℕ} (hd : 2 ≤ d)
    (c : Fin (d + 1) → R) (r : R) (t : Fin (d - 1) → R) (sigmaNext : R) :
    HornerRecurrence c r t sigmaNext ↔
      t ⟨d - 2, by omega⟩ = c ⟨d - 1, by omega⟩ + r * c ⟨d, Nat.lt_succ_self d⟩ ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ d - 2),
        t ⟨i - 1, by omega⟩ = c ⟨i, by omega⟩ + r * t ⟨i, by omega⟩) ∧
      sigmaNext = c 0 + r * t ⟨0, by omega⟩ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hlast := h ⟨d - 1, by omega⟩
      have h1 : d - 1 ≠ 0 := by omega
      have h2 : d - 1 < d := by omega
      have h3 : ¬ (d - 1 + 1 = 0) := by omega
      have h4 : ¬ (d - 1 + 1 < d) := by omega
      have hidx : d - 1 - 1 = d - 2 := by omega
      simpa [hornerNode, h1, h2, h3, h4, hidx] using hlast
    · intro i hi1 hi2
      have hmid := h ⟨i, by omega⟩
      have h1 : i ≠ 0 := by omega
      have h2 : i < d := by omega
      have h3 : i + 1 ≠ 0 := by omega
      have h4 : i + 1 < d := by omega
      have h5 : i + 1 - 1 = i := by omega
      simpa [hornerNode, h1, h2, h3, h4, h5] using hmid
    · have hzero := h ⟨0, by omega⟩
      have h1 : (1 : ℕ) < d := by omega
      simpa [hornerNode, h1] using hzero
  · rintro ⟨hlast, hmid, hout⟩ ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (1 : ℕ) < d := by omega
      simpa [hornerNode, h1] using hout
    · by_cases hkl : k = d - 1
      · subst hkl
        have h1 : d - 1 ≠ 0 := by omega
        have h2 : d - 1 < d := by omega
        have h3 : ¬ (d - 1 + 1 = 0) := by omega
        have h4 : ¬ (d - 1 + 1 < d) := by omega
        have hidx : d - 1 - 1 = d - 2 := by omega
        simpa [hornerNode, h1, h2, h3, h4, hidx] using hlast
      · have h1 : 1 ≤ k := by omega
        have h2 : k ≤ d - 2 := by omega
        have h3 : k + 1 ≠ 0 := by omega
        have h4 : k + 1 < d := by omega
        have h5 : k + 1 - 1 = k := by omega
        simpa [hornerNode, hk0, hk, h3, h4, h5] using hmid k h1 h2

/-- **Equivalence of Horner R1CS gates and Horner recurrences** (`main.tex:507-508`):
Eqs. (14)–(16) hold iff Eqs. (11)–(13) hold. -/
theorem hornerR1CSGates_iff_hornerRecurrence {R : Type*} [CommRing R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) (t : Fin (d - 1) → R) (sigmaNext : R) :
    HornerR1CSGates c r t sigmaNext ↔ HornerRecurrence c r t sigmaNext := by
  constructor <;> intro h k <;> have hk := h k
  · linear_combination -hk
  · linear_combination -hk

/-- Canonical Horner intermediates and `sigmaNext = g(r)` satisfy `HornerRecurrence`. -/
theorem hornerRecurrence_canonical {R : Type*} [CommSemiring R] {d : ℕ}
    (c : Fin (d + 1) → R) (r : R) :
    HornerRecurrence c r (hornerIntermediate c r) ((roundPolyOfCoeffs c).eval r) := by
  intro ⟨k, hk⟩
  have hval : ∀ j : Fin (d + 1),
      hornerNode c (hornerIntermediate c r) ((roundPolyOfCoeffs c).eval r) j =
        hornerAux c r (d - j.val) (by omega) := by
    intro ⟨j, hj⟩
    by_cases hj0 : j = 0
    · subst hj0
      simp only [hornerNode, ↓reduceDIte, Nat.sub_zero]
      exact (hornerAux_full_eq_eval c r).symm
    · by_cases hjd : j < d
      · simp only [hornerNode, hj0, hjd, ↓reduceDIte, hornerIntermediate]
        have hidx : d - 1 - (j - 1) = d - j := by omega
        congr 1
      · have hjeq : j = d := by omega
        subst hjeq
        simp [hornerNode, hj0, hornerAux]
  rw [hval, hval]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have haux_step : ∀ (m : ℕ) (hm : m + 1 ≤ d),
      hornerAux c r (m + 1) hm = c ⟨d - (m + 1), by omega⟩ + r * hornerAux c r m (by omega) :=
    fun _ _ ↦ rfl
  have hdk : d - k = (d - (k + 1)) + 1 := by omega
  have hcongr : hornerAux c r (d - k) (by omega) =
      hornerAux c r ((d - (k + 1)) + 1) (by omega) := by
    congr 1
  rw [hcongr, haux_step]
  have hsub : (⟨d - (d - (k + 1) + 1), by omega⟩ : Fin (d + 1)) = ⟨k, by omega⟩ := by
    ext; dsimp; omega
  rw [hsub]
  rfl

/-- Uniqueness of Horner nodes: for `1 ≤ d`, any `(t, sigmaNext)` satisfying `HornerRecurrence`
has `hornerNode k = hornerAux c r (d - k)` for every `k ≤ d`. -/
private theorem hornerNode_eq_hornerAux {R : Type*} [CommSemiring R] {d : ℕ} (hd : 1 ≤ d)
    {c : Fin (d + 1) → R} {r : R} {t : Fin (d - 1) → R} {sigmaNext : R}
    (h : HornerRecurrence c r t sigmaNext) :
    ∀ (m : ℕ) (hm : m ≤ d),
      hornerNode c t sigmaNext ⟨d - m, by omega⟩ = hornerAux c r m hm
  | 0, _ => by
      have hd0 : d ≠ 0 := by omega
      simp [hornerNode, hd0, hornerAux]
  | m + 1, hm => by
      have ih := hornerNode_eq_hornerAux hd h m (by omega)
      have hrec := h ⟨d - (m + 1), by omega⟩
      have hsucc : (⟨d - (m + 1), by omega⟩ : Fin d).succ = ⟨d - m, by omega⟩ := by
        ext; dsimp; omega
      rw [hsucc, ih] at hrec
      simpa [hornerAux] using hrec

/-- Any solution `(t, sigmaNext)` of `HornerRecurrence` (for `1 ≤ d`) satisfies
`sigmaNext = g(r)` and uniquely determines `t = hornerIntermediate c r`. -/
theorem hornerRecurrence_eq_eval_and_intermediates {R : Type*} [CommSemiring R] {d : ℕ}
    (hd : 1 ≤ d) {c : Fin (d + 1) → R} {r : R} {t : Fin (d - 1) → R} {sigmaNext : R}
    (h : HornerRecurrence c r t sigmaNext) :
    sigmaNext = (roundPolyOfCoeffs c).eval r ∧ t = hornerIntermediate c r := by
  constructor
  · have h0 := hornerNode_eq_hornerAux hd h d le_rfl
    simp only [hornerNode, Nat.sub_self, ↓reduceDIte] at h0
    rw [h0, hornerAux_full_eq_eval]
  · funext i
    have hi := hornerNode_eq_hornerAux hd h (d - 1 - i.val) (by omega)
    have h1 : d - (d - 1 - i.val) = i.val + 1 := by omega
    have h2 : i.val + 1 ≠ 0 := by omega
    have h3 : i.val + 1 < d := by omega
    have h4 : i.val + 1 - 1 = i.val := by omega
    simp only [hornerNode, h1, h2, h3, ↓reduceDIte, h4, Fin.eta] at hi
    exact hi

/-- **Exact equivalence of Horner R1CS gates and polynomial evaluation** (Eqs. (10)–(16),
`main.tex:480-508`): for `1 ≤ d`, there exist Horner intermediates `t` satisfying the `d` R1CS
gates iff `sigmaNext = (roundPolyOfCoeffs c).eval r`. -/
theorem exists_hornerR1CSGates_iff_eval {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → R) (r sigmaNext : R) :
    (∃ t : Fin (d - 1) → R, HornerR1CSGates c r t sigmaNext) ↔
      sigmaNext = (roundPolyOfCoeffs c).eval r := by
  constructor
  · rintro ⟨t, ht⟩
    exact (hornerRecurrence_eq_eval_and_intermediates hd
      ((hornerR1CSGates_iff_hornerRecurrence c r t sigmaNext).mp ht)).1
  · intro h
    subst h
    refine ⟨hornerIntermediate c r, ?_⟩
    exact (hornerR1CSGates_iff_hornerRecurrence _ _ _ _).mpr (hornerRecurrence_canonical c r)

/-! ### Multi-Stage Sumcheck Verifier R1CS with PCS Binding -/

/-- Specification of a multi-stage sumcheck verifier circuit with `numStages` stages (stage `s`
having `rounds s` rounds of degree `degree s ≥ 1`) and `numOpenings` batched PCS polynomial
openings (`main.tex:442-562`). -/
@[ext]
structure SumcheckCircuitSpec where
  /-- Number of sumcheck stages `S`. -/
  numStages : ℕ
  /-- Number of sumcheck rounds `n_s` in stage `s`. -/
  rounds : Fin numStages → ℕ
  /-- Univariate polynomial degree `d_s` in stage `s`. -/
  degree : Fin numStages → ℕ
  /-- Every stage uses polynomials of degree at least `1`. -/
  degree_pos : ∀ s, 1 ≤ degree s
  /-- Number of accumulated polynomial openings `y_{ω_k}` in the PCS binding constraint. -/
  numOpenings : ℕ

/-- Total number of sumcheck rounds `N = ∑ s, n_s` (`main.tex:442`). -/
@[expose]
def SumcheckCircuitSpec.totalRounds (spec : SumcheckCircuitSpec) : ℕ :=
  ∑ s : Fin spec.numStages, spec.rounds s

/-- Maximum round polynomial degree `d_max = sup_s d_s` (`main.tex:518`). -/
def SumcheckCircuitSpec.maxDegree (spec : SumcheckCircuitSpec) : ℕ :=
  Finset.univ.sup spec.degree

/-- Public input slot indices `x` of the sumcheck verifier R1CS (`main.tex:447, 452-457`). -/
inductive PubSlot (spec : SumcheckCircuitSpec) where
  /-- Verifier challenge `r_{s,j}` for stage `s`, round `j`. -/
  | challenge (s : Fin spec.numStages) (j : Fin (spec.rounds s))
  /-- Initial claimed sum `σ₀^{(s)}` for stage `s`. -/
  | initClaim (s : Fin spec.numStages)
  deriving DecidableEq

/-- Private witness slot indices `W` of the sumcheck verifier R1CS (`main.tex:448, 457-465`). -/
inductive WitSlot (spec : SumcheckCircuitSpec) where
  /-- Round polynomial coefficient `c_ℓ^{(s,j)}`. -/
  | coeff (s : Fin spec.numStages) (j : Fin (spec.rounds s)) (l : Fin (spec.degree s + 1))
  /-- Horner intermediate variable `t_i^{(s,j)}`. -/
  | horner (s : Fin spec.numStages) (j : Fin (spec.rounds s)) (i : Fin (spec.degree s - 1))
  /-- Next claimed sum `σ_{j+1}^{(s)}`. -/
  | nextClaim (s : Fin spec.numStages) (j : Fin (spec.rounds s))
  /-- Polynomial opening evaluation `y_{ω_k}` (`main.tex:463, 556`). -/
  | opening (k : Fin spec.numOpenings)
  /-- Batched joint opening `y_joint = ∑ β_k y_{ω_k}` (`main.tex:556`). -/
  | jointOpening
  /-- PCS evaluation commitment blinding factor `b` (`main.tex:559`). -/
  | pcsBlind
  deriving DecidableEq

/-- Constraint row indices of the sumcheck verifier R1CS (`main.tex:512, 554-562`). -/
inductive RowSlot (spec : SumcheckCircuitSpec) where
  /-- Sumcheck identity constraint `2 c₀ + c₁ + ⋯ + c_{d_s} = σ_j` for stage `s`, round `j`. -/
  | sumcheckId (s : Fin spec.numStages) (j : Fin (spec.rounds s))
  /-- `k`-th Horner multiplicative R1CS gate for stage `s`, round `j`. -/
  | hornerGate (s : Fin spec.numStages) (j : Fin (spec.rounds s)) (k : Fin (spec.degree s))
  /-- PCS joint-opening linear binding constraint `y_joint = ∑ β_k y_{ω_k}` (`main.tex:556`). -/
  | pcsBinding
  deriving DecidableEq

/-- Equivalence classifying `PubSlot spec` as a finite sum/sigma type. -/
def pubSlotEquiv (spec : SumcheckCircuitSpec) :
    PubSlot spec ≃ (Σ s : Fin spec.numStages, Fin (spec.rounds s)) ⊕ Fin spec.numStages where
  toFun
    | .challenge s j => Sum.inl ⟨s, j⟩
    | .initClaim s => Sum.inr s
  invFun
    | Sum.inl ⟨s, j⟩ => .challenge s j
    | Sum.inr s => .initClaim s
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨s, j⟩ | s <;> rfl

/-- Equivalence classifying `WitSlot spec` as a finite sum/sigma type. -/
def witSlotEquiv (spec : SumcheckCircuitSpec) :
    WitSlot spec ≃
      ((Σ s : Fin spec.numStages, Fin (spec.rounds s) × Fin (spec.degree s + 1)) ⊕
        (Σ s : Fin spec.numStages, Fin (spec.rounds s) × Fin (spec.degree s - 1))) ⊕
      ((Σ s : Fin spec.numStages, Fin (spec.rounds s)) ⊕
        (Fin spec.numOpenings ⊕ (Unit ⊕ Unit))) where
  toFun
    | .coeff s j l => Sum.inl (Sum.inl ⟨s, j, l⟩)
    | .horner s j i => Sum.inl (Sum.inr ⟨s, j, i⟩)
    | .nextClaim s j => Sum.inr (Sum.inl ⟨s, j⟩)
    | .opening k => Sum.inr (Sum.inr (Sum.inl k))
    | .jointOpening => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .pcsBlind => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl (Sum.inl ⟨s, j, l⟩) => .coeff s j l
    | Sum.inl (Sum.inr ⟨s, j, i⟩) => .horner s j i
    | Sum.inr (Sum.inl ⟨s, j⟩) => .nextClaim s j
    | Sum.inr (Sum.inr (Sum.inl k)) => .opening k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .jointOpening
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .pcsBlind
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with (⟨s, j, l⟩ | ⟨s, j, i⟩) | (⟨s, j⟩ | (k | (u | u)))
    all_goals try cases u
    all_goals rfl

/-- Equivalence classifying `RowSlot spec` as a finite sum/sigma type. -/
def rowSlotEquiv (spec : SumcheckCircuitSpec) :
    RowSlot spec ≃
      ((Σ s : Fin spec.numStages, Fin (spec.rounds s)) ⊕
        (Σ s : Fin spec.numStages, Fin (spec.rounds s) × Fin (spec.degree s))) ⊕ Unit where
  toFun
    | .sumcheckId s j => Sum.inl (Sum.inl ⟨s, j⟩)
    | .hornerGate s j k => Sum.inl (Sum.inr ⟨s, j, k⟩)
    | .pcsBinding => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl ⟨s, j⟩) => .sumcheckId s j
    | Sum.inl (Sum.inr ⟨s, j, k⟩) => .hornerGate s j k
    | Sum.inr () => .pcsBinding
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with (⟨s, j⟩ | ⟨s, j, k⟩) | u
    all_goals try cases u
    all_goals rfl

/-- `Fintype` instance on `PubSlot spec`. -/
instance instFintypePubSlot (spec : SumcheckCircuitSpec) : Fintype (PubSlot spec) :=
  Fintype.ofEquiv _ (pubSlotEquiv spec).symm

/-- `Fintype` instance on `WitSlot spec`. -/
instance instFintypeWitSlot (spec : SumcheckCircuitSpec) : Fintype (WitSlot spec) :=
  Fintype.ofEquiv _ (witSlotEquiv spec).symm

/-- `Fintype` instance on `RowSlot spec`. -/
instance instFintypeRowSlot (spec : SumcheckCircuitSpec) : Fintype (RowSlot spec) :=
  Fintype.ofEquiv _ (rowSlotEquiv spec).symm

/-- Number of public input slots `|x|`. -/
abbrev SumcheckCircuitSpec.numPub (spec : SumcheckCircuitSpec) : ℕ :=
  Fintype.card (PubSlot spec)

/-- Number of private witness slots `|W|`. -/
abbrev SumcheckCircuitSpec.numWit (spec : SumcheckCircuitSpec) : ℕ :=
  Fintype.card (WitSlot spec)

/-- Total number of R1CS constraints `m`. -/
abbrev SumcheckCircuitSpec.numConstraints (spec : SumcheckCircuitSpec) : ℕ :=
  Fintype.card (RowSlot spec)

/-- Number of sumcheck-only R1CS constraints (excluding the single PCS binding constraint):
each round in stage `s` contributes `d_s + 1` constraints (`main.tex:512`). -/
def SumcheckCircuitSpec.sumcheckConstraints (spec : SumcheckCircuitSpec) : ℕ :=
  ∑ s : Fin spec.numStages, spec.rounds s * (spec.degree s + 1)

/-- **Exact constraint count** (`main.tex:512, 554`): the sumcheck verifier R1CS with PCS binding
has exactly `(∑ s, n_s * (d_s + 1)) + 1` constraints. -/
theorem sumcheckVerifierR1CS_numConstraints (spec : SumcheckCircuitSpec) :
    spec.numConstraints = spec.sumcheckConstraints + 1 := by
  simp only [SumcheckCircuitSpec.numConstraints, SumcheckCircuitSpec.sumcheckConstraints,
    Fintype.card_congr (rowSlotEquiv spec), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- **Circuit size bound** (Eq. (17), `main.tex:513-518`):
`∑ s, n_s * (d_s + 1) ≤ N * (d_max + 1)` and, when `d_max ≥ 1`, `≤ 2 * N * d_max`. -/
theorem sumcheckConstraints_le (spec : SumcheckCircuitSpec) :
    spec.sumcheckConstraints ≤ spec.totalRounds * (spec.maxDegree + 1) := by
  simp only [SumcheckCircuitSpec.sumcheckConstraints, SumcheckCircuitSpec.totalRounds,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hle : spec.degree s ≤ spec.maxDegree :=
    Finset.le_sup (f := spec.degree) (Finset.mem_univ s)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)

/-- Linear factor form of Eq. (17) (`main.tex:513-517`):
`sumcheckConstraints ≤ 2 * totalRounds * maxDegree` (showing `O(∑ n_s d_s) = O(N · d_max)`). -/
theorem sumcheckConstraints_le_two_mul (spec : SumcheckCircuitSpec) :
    spec.sumcheckConstraints ≤ 2 * (spec.totalRounds * spec.maxDegree) := by
  by_cases hS : 0 < spec.numStages
  · have h1 : 1 ≤ spec.maxDegree := by
      let s0 : Fin spec.numStages := ⟨0, hS⟩
      have hs : spec.degree s0 ≤ spec.maxDegree :=
        Finset.le_sup (f := spec.degree) (Finset.mem_univ s0)
      exact le_trans (spec.degree_pos s0) hs
    calc spec.sumcheckConstraints
        ≤ spec.totalRounds * (spec.maxDegree + 1) := sumcheckConstraints_le spec
      _ ≤ spec.totalRounds * (spec.maxDegree + spec.maxDegree) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
      _ = 2 * (spec.totalRounds * spec.maxDegree) := by ring
  · have h0 : spec.numStages = 0 := by omega
    have hsum : spec.sumcheckConstraints = 0 := by
      simp only [SumcheckCircuitSpec.sumcheckConstraints]
      exact Finset.sum_eq_zero fun s _ ↦ (by have := s.isLt; omega : False).elim
    rw [hsum]
    exact Nat.zero_le _

/-! ### Explicit Matrix Construction of `sumcheckVerifierR1CS` -/

/-- Variable slot type `(Fin 1 ⊕ PubSlot spec) ⊕ WitSlot spec` matching `Z = [u, x, W]`
(`main.tex:444-450`). -/
abbrev FullVarSlot (spec : SumcheckCircuitSpec) : Type :=
  (Fin 1 ⊕ PubSlot spec) ⊕ WitSlot spec

/-- Equivalence between `FullVarSlot spec` and `Fin (1 + spec.numPub + spec.numWit)`. -/
noncomputable def fullVarEquiv (spec : SumcheckCircuitSpec) :
    FullVarSlot spec ≃ Fin (1 + spec.numPub + spec.numWit) :=
  ((Equiv.refl (Fin 1)).sumCongr (Fintype.equivFin (PubSlot spec)) |>.trans finSumFinEquiv).sumCongr
    (Fintype.equivFin (WitSlot spec)) |>.trans finSumFinEquiv

/-- Evaluating `assembleZ u x W` on `fullVarEquiv spec` recovers `u`, `x`, or `W`. -/
private theorem assembleZ_fullVarEquiv {R : Type*} (spec : SumcheckCircuitSpec)
    (u : R) (x : Fin spec.numPub → R) (W : Fin spec.numWit → R) :
    (∀ k : Fin 1, assembleZ u x W (fullVarEquiv spec (Sum.inl (Sum.inl k))) = u) ∧
    (∀ p : PubSlot spec,
      assembleZ u x W (fullVarEquiv spec (Sum.inl (Sum.inr p))) =
        x (Fintype.equivFin (PubSlot spec) p)) ∧
    (∀ w : WitSlot spec,
      assembleZ u x W (fullVarEquiv spec (Sum.inr w)) =
        W (Fintype.equivFin (WitSlot spec) w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h1 : fullVarEquiv spec (Sum.inl (Sum.inl k)) =
        Fin.castAdd spec.numWit (Fin.castAdd spec.numPub k) := by
      simp [fullVarEquiv]
    rw [h1, assembleZ_scalar]
  · intro p
    have h1 : fullVarEquiv spec (Sum.inl (Sum.inr p)) =
        Fin.castAdd spec.numWit (Fin.natAdd 1 (Fintype.equivFin (PubSlot spec) p)) := by
      simp [fullVarEquiv]
    rw [h1, assembleZ_pub]
  · intro w
    have h1 : fullVarEquiv spec (Sum.inr w) =
        Fin.natAdd (1 + spec.numPub) (Fintype.equivFin (WitSlot spec) w) := by
      simp [fullVarEquiv]
    rw [h1, assembleZ_wit]

/-- The claimed sum slot entering round `j` of stage `s`: `initClaim s` when `j = 0`, and
`nextClaim s (j - 1)` otherwise (`main.tex:475`). -/
def prevClaimSlot (spec : SumcheckCircuitSpec) (s : Fin spec.numStages)
    (j : Fin (spec.rounds s)) : FullVarSlot spec :=
  if h : j.val = 0 then Sum.inl (Sum.inr (.initClaim s))
  else Sum.inr (.nextClaim s ⟨j.val - 1, by omega⟩)

/-- The variable slot for the `k`-th Horner chain node `h_k` (`k : Fin (d_s + 1)`) in stage `s`,
round `j`: `nextClaim` at `k = 0`, `horner (k - 1)` for `1 ≤ k < d_s`, and `coeff d_s` at
`k = d_s` (`main.tex:486-505`). -/
def hornerNodeSlot (spec : SumcheckCircuitSpec) (s : Fin spec.numStages)
    (j : Fin (spec.rounds s)) (k : Fin (spec.degree s + 1)) : FullVarSlot spec :=
  if h0 : k.val = 0 then Sum.inr (.nextClaim s j)
  else if h : k.val < spec.degree s then Sum.inr (.horner s j ⟨k.val - 1, by omega⟩)
  else Sum.inr (.coeff s j ⟨spec.degree s, Nat.lt_succ_self _⟩)

/-- Entry of matrix `A` on structured `(RowSlot, FullVarSlot)` indices. -/
def sumcheckRawA {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (β : Fin spec.numOpenings → R) : RowSlot spec → FullVarSlot spec → R
  | .sumcheckId s j, .inr (.coeff s' j' l) =>
      if h : s' = s then
        if (h ▸ j') = j then if l.val = 0 then 2 else 1 else 0
      else 0
  | .hornerGate s j k, v =>
      if v = hornerNodeSlot spec s j k.succ then 1 else 0
  | .pcsBinding, .inr (.opening k) => β k
  | _, _ => 0

/-- Entry of matrix `B` on structured `(RowSlot, FullVarSlot)` indices. -/
def sumcheckRawB {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec) :
    RowSlot spec → FullVarSlot spec → R
  | .sumcheckId _ _, .inl (.inl _) => 1
  | .hornerGate s j _, v =>
      if v = Sum.inl (Sum.inr (.challenge s j)) then 1 else 0
  | .pcsBinding, .inl (.inl _) => 1
  | _, _ => 0

/-- Entry of matrix `C` on structured `(RowSlot, FullVarSlot)` indices. -/
def sumcheckRawC {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec) :
    RowSlot spec → FullVarSlot spec → R
  | .sumcheckId s j, v =>
      if v = prevClaimSlot spec s j then 1 else 0
  | .hornerGate s j k, v =>
      (if v = hornerNodeSlot spec s j k.castSucc then 1 else 0) -
        (if v = Sum.inr (.coeff s j k.castSucc) then 1 else 0)
  | .pcsBinding, .inr .jointOpening => 1
  | _, _ => 0

/-- **Explicit R1CS matrix system** for the multi-stage sumcheck verifier with PCS joint-opening
binding (`main.tex:439-562`). -/
noncomputable def sumcheckVerifierR1CS {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (β : Fin spec.numOpenings → R) :
    R1CSSystem R spec.numConstraints (1 + spec.numPub + spec.numWit) where
  A := Matrix.of fun i col ↦
    sumcheckRawA spec β ((Fintype.equivFin (RowSlot spec)).symm i) ((fullVarEquiv spec).symm col)
  B := Matrix.of fun i col ↦
    sumcheckRawB spec ((Fintype.equivFin (RowSlot spec)).symm i) ((fullVarEquiv spec).symm col)
  C := Matrix.of fun i col ↦
    sumcheckRawC spec ((Fintype.equivFin (RowSlot spec)).symm i) ((fullVarEquiv spec).symm col)

/-- Helper computing `(M *ᵥ Z) (equivRow row)` by reindexing over `FullVarSlot`. -/
private theorem mulVec_reindexed {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (raw : RowSlot spec → FullVarSlot spec → R)
    (Z : Fin (1 + spec.numPub + spec.numWit) → R) (row : RowSlot spec) :
    (Matrix.of (fun i col ↦
      raw ((Fintype.equivFin (RowSlot spec)).symm i) ((fullVarEquiv spec).symm col)) *ᵥ Z)
        (Fintype.equivFin (RowSlot spec) row) =
      ∑ v : FullVarSlot spec, raw row v * Z (fullVarEquiv spec v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
  exact (Fintype.sum_equiv (fullVarEquiv spec)
    (fun v ↦ raw row v * Z (fullVarEquiv spec v))
    (fun col ↦ raw row ((fullVarEquiv spec).symm col) * Z col)
    fun v ↦ by simp).symm

/-- Read a round's challenge `r_{s,j}` from public input vector `x`. -/
noncomputable def readChallenge {R : Type*} (spec : SumcheckCircuitSpec)
    (x : Fin spec.numPub → R) (s : Fin spec.numStages) (j : Fin (spec.rounds s)) : R :=
  x (Fintype.equivFin (PubSlot spec) (.challenge s j))

/-- Read stage `s`'s initial claim `σ₀^{(s)}` from public input vector `x`. -/
noncomputable def readInitClaim {R : Type*} (spec : SumcheckCircuitSpec)
    (x : Fin spec.numPub → R) (s : Fin spec.numStages) : R :=
  x (Fintype.equivFin (PubSlot spec) (.initClaim s))

/-- Read round `(s, j)`'s coefficient vector `c^{(s,j)}` from private witness `W`. -/
noncomputable def readCoeffs {R : Type*} (spec : SumcheckCircuitSpec)
    (W : Fin spec.numWit → R) (s : Fin spec.numStages) (j : Fin (spec.rounds s)) :
    Fin (spec.degree s + 1) → R :=
  fun l ↦ W (Fintype.equivFin (WitSlot spec) (.coeff s j l))

/-- Read round `(s, j)`'s Horner intermediate vector `t^{(s,j)}` from private witness `W`. -/
noncomputable def readHorner {R : Type*} (spec : SumcheckCircuitSpec)
    (W : Fin spec.numWit → R) (s : Fin spec.numStages) (j : Fin (spec.rounds s)) :
    Fin (spec.degree s - 1) → R :=
  fun i ↦ W (Fintype.equivFin (WitSlot spec) (.horner s j i))

/-- Read round `(s, j)`'s next claimed sum `σ_{j+1}^{(s)}` from private witness `W`. -/
noncomputable def readNextClaim {R : Type*} (spec : SumcheckCircuitSpec)
    (W : Fin spec.numWit → R) (s : Fin spec.numStages) (j : Fin (spec.rounds s)) : R :=
  W (Fintype.equivFin (WitSlot spec) (.nextClaim s j))

/-- Read the incoming claimed sum `σ_j^{(s)}` for round `j` of stage `s`. -/
noncomputable def readPrevClaim {R : Type*} (spec : SumcheckCircuitSpec)
    (x : Fin spec.numPub → R) (W : Fin spec.numWit → R)
    (s : Fin spec.numStages) (j : Fin (spec.rounds s)) : R :=
  if h : j.val = 0 then readInitClaim spec x s
  else readNextClaim spec W s ⟨j.val - 1, by omega⟩

/-- Read the `k`-th PCS polynomial opening value `y_{ω_k}` from private witness `W`. -/
noncomputable def readOpening {R : Type*} (spec : SumcheckCircuitSpec)
    (W : Fin spec.numWit → R) (k : Fin spec.numOpenings) : R :=
  W (Fintype.equivFin (WitSlot spec) (.opening k))

/-- Read the batched joint opening value `y_joint` from private witness `W`. -/
noncomputable def readJointOpening {R : Type*} (spec : SumcheckCircuitSpec)
    (W : Fin spec.numWit → R) : R :=
  W (Fintype.equivFin (WitSlot spec) .jointOpening)

/-- Read the PCS blinding factor `b` from private witness `W`. -/
noncomputable def readPcsBlind {R : Type*} (spec : SumcheckCircuitSpec)
    (W : Fin spec.numWit → R) : R :=
  W (Fintype.equivFin (WitSlot spec) .pcsBlind)

/-- Semantic evaluation of `Z` at `hornerNodeSlot` matches `hornerNode`. -/
private theorem eval_hornerNodeSlot {R : Type*} (spec : SumcheckCircuitSpec)
    (u : R) (x : Fin spec.numPub → R) (W : Fin spec.numWit → R)
    (s : Fin spec.numStages) (j : Fin (spec.rounds s)) (k : Fin (spec.degree s + 1)) :
    assembleZ u x W (fullVarEquiv spec (hornerNodeSlot spec s j k)) =
      hornerNode (readCoeffs spec W s j) (readHorner spec W s j)
        (readNextClaim spec W s j) k := by
  have hZ := (assembleZ_fullVarEquiv spec u x W).2.2
  simp only [hornerNodeSlot, hornerNode]
  split_ifs <;> simp [hZ, readNextClaim, readHorner, readCoeffs]

/-- Semantic evaluation of `Z` at `prevClaimSlot` matches `readPrevClaim`. -/
private theorem eval_prevClaimSlot {R : Type*} (spec : SumcheckCircuitSpec)
    (u : R) (x : Fin spec.numPub → R) (W : Fin spec.numWit → R)
    (s : Fin spec.numStages) (j : Fin (spec.rounds s)) :
    assembleZ u x W (fullVarEquiv spec (prevClaimSlot spec s j)) =
      readPrevClaim spec x W s j := by
  have hP := (assembleZ_fullVarEquiv spec u x W).2.1
  have hW := (assembleZ_fullVarEquiv spec u x W).2.2
  simp only [prevClaimSlot, readPrevClaim]
  split_ifs <;> simp [hP, hW, readInitClaim, readNextClaim]

/-- Computing the `A`-inner product on a `sumcheckId` row. -/
private theorem sumcheckRawA_sumcheckId_dot {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (β : Fin spec.numOpenings → R) (u : R) (x : Fin spec.numPub → R) (W : Fin spec.numWit → R)
    (s : Fin spec.numStages) (j : Fin (spec.rounds s)) :
    ∑ v : FullVarSlot spec,
        sumcheckRawA spec β (.sumcheckId s j) v * assembleZ u x W (fullVarEquiv spec v) =
      2 * readCoeffs spec W s j 0 + ∑ l : Fin (spec.degree s), readCoeffs spec W s j l.succ := by
  rw [Fintype.sum_sum_type]
  have hleft : ∑ a : Fin 1 ⊕ PubSlot spec,
      sumcheckRawA spec β (.sumcheckId s j) (Sum.inl a) *
        assembleZ u x W (fullVarEquiv spec (Sum.inl a)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp [sumcheckRawA]
  rw [hleft, zero_add]
  have hW := (assembleZ_fullVarEquiv spec u x W).2.2
  rw [Fintype.sum_equiv (witSlotEquiv spec) _
    (fun a ↦ sumcheckRawA spec β (.sumcheckId s j) (Sum.inr ((witSlotEquiv spec).symm a)) *
      assembleZ u x W (fullVarEquiv spec (Sum.inr ((witSlotEquiv spec).symm a))))
    (fun w ↦ by simp)]
  simp only [Fintype.sum_sum_type, witSlotEquiv, Equiv.coe_fn_symm_mk]
  have h0_horner : ∑ a : Σ s' : Fin spec.numStages, Fin (spec.rounds s') × Fin (spec.degree s' - 1),
      sumcheckRawA spec β (.sumcheckId s j) (Sum.inr (.horner a.1 a.2.1 a.2.2)) *
        assembleZ u x W (fullVarEquiv spec (Sum.inr (.horner a.1 a.2.1 a.2.2))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [sumcheckRawA]
  have h0_next : ∑ a : Σ s' : Fin spec.numStages, Fin (spec.rounds s'),
      sumcheckRawA spec β (.sumcheckId s j) (Sum.inr (.nextClaim a.1 a.2)) *
        assembleZ u x W (fullVarEquiv spec (Sum.inr (.nextClaim a.1 a.2))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [sumcheckRawA]
  have h0_open : ∑ k : Fin spec.numOpenings,
      sumcheckRawA spec β (.sumcheckId s j) (Sum.inr (.opening k)) *
        assembleZ u x W (fullVarEquiv spec (Sum.inr (.opening k))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [sumcheckRawA]
  have h0_unit : ∀ (w : WitSlot spec), sumcheckRawA spec β (.sumcheckId s j) (Sum.inr w) = 0 →
      sumcheckRawA spec β (.sumcheckId s j) (Sum.inr w) *
        assembleZ u x W (fullVarEquiv spec (Sum.inr w)) = 0 := by
    intro w hw; simp [hw]
  rw [h0_horner, h0_next, h0_open, add_zero, zero_add]
  simp only [Fintype.sum_unique, sumcheckRawA, zero_mul, add_zero, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hs'])
    (fun h ↦ absurd (Finset.mem_univ s) h)]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [hj'])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  rw [Fin.sum_univ_succ]
  simp [hW, readCoeffs]

/-- Computing the `A`-inner product on the `pcsBinding` row. -/
private theorem sumcheckRawA_pcsBinding_dot {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (β : Fin spec.numOpenings → R) (u : R) (x : Fin spec.numPub → R) (W : Fin spec.numWit → R) :
    ∑ v : FullVarSlot spec,
        sumcheckRawA spec β .pcsBinding v * assembleZ u x W (fullVarEquiv spec v) =
      ∑ k : Fin spec.numOpenings, β k * readOpening spec W k := by
  rw [Fintype.sum_sum_type]
  have hleft : ∑ a : Fin 1 ⊕ PubSlot spec,
      sumcheckRawA spec β .pcsBinding (Sum.inl a) *
        assembleZ u x W (fullVarEquiv spec (Sum.inl a)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp [sumcheckRawA]
  rw [hleft, zero_add]
  have hW := (assembleZ_fullVarEquiv spec u x W).2.2
  rw [Fintype.sum_equiv (witSlotEquiv spec) _
    (fun a ↦ sumcheckRawA spec β .pcsBinding (Sum.inr ((witSlotEquiv spec).symm a)) *
      assembleZ u x W (fullVarEquiv spec (Sum.inr ((witSlotEquiv spec).symm a))))
    (fun w ↦ by simp)]
  simp only [Fintype.sum_sum_type, witSlotEquiv, Equiv.coe_fn_symm_mk, sumcheckRawA,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hW, readOpening]

/-- **Main R1CS Equivalence Theorem** (`main.tex:439-562`):
A vector `Z = assembleZ 1 x W` satisfies `IsStandardR1CS (sumcheckVerifierR1CS spec β) Z`
**if and only if**:
1. every stage `s` and round `j` passes the sumcheck verifier check
   `SumcheckRoundAccepts (spec.degree s) σ_{s,j} (roundPolyOfCoeffs c_{s,j})` (which equals
   `Cslib.Interactive.Sumcheck.accepts` on `Type`-level rings),
2. every stage `s` and round `j` satisfies the Horner evaluation recurrence (hence
   `σ_{s,j+1} = (roundPolyOfCoeffs c_{s,j}).eval r_{s,j}` with canonical intermediates), and
3. the PCS joint-opening binding constraint `y_joint = ∑ k, β k * y_{ω_k}` holds. -/
theorem sumcheckVerifierR1CS_sat_iff {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (β : Fin spec.numOpenings → R) (x : Fin spec.numPub → R) (W : Fin spec.numWit → R) :
    IsStandardR1CS (sumcheckVerifierR1CS spec β) (assembleZ 1 x W) ↔
      (∀ (s : Fin spec.numStages) (j : Fin (spec.rounds s)),
        SumcheckRoundAccepts (spec.degree s)
          (readPrevClaim spec x W s j) (roundPolyOfCoeffs (readCoeffs spec W s j)) ∧
        HornerRecurrence (readCoeffs spec W s j) (readChallenge spec x s j)
          (readHorner spec W s j) (readNextClaim spec W s j)) ∧
      readJointOpening spec W = ∑ k : Fin spec.numOpenings, β k * readOpening spec W k := by
  rw [isStandardR1CS_iff]
  have hZ := assembleZ_fullVarEquiv spec (1 : R) x W
  have hrow_iff :
      (∀ i : Fin spec.numConstraints,
        ((sumcheckVerifierR1CS spec β).A *ᵥ assembleZ 1 x W) i *
          ((sumcheckVerifierR1CS spec β).B *ᵥ assembleZ 1 x W) i =
          ((sumcheckVerifierR1CS spec β).C *ᵥ assembleZ 1 x W) i) ↔
      ∀ row : RowSlot spec,
        (∑ v, sumcheckRawA spec β row v * assembleZ 1 x W (fullVarEquiv spec v)) *
          (∑ v, sumcheckRawB spec row v * assembleZ 1 x W (fullVarEquiv spec v)) =
          ∑ v, sumcheckRawC spec row v * assembleZ 1 x W (fullVarEquiv spec v) := by
    constructor
    · intro h row
      have h' := h (Fintype.equivFin (RowSlot spec) row)
      have hA := mulVec_reindexed spec (sumcheckRawA spec β) (assembleZ 1 x W) row
      have hB := mulVec_reindexed spec (sumcheckRawB spec) (assembleZ 1 x W) row
      have hC := mulVec_reindexed spec (sumcheckRawC spec) (assembleZ 1 x W) row
      dsimp only [sumcheckVerifierR1CS] at h'
      rw [← hA, ← hB, ← hC]
      exact h'
    · intro h i
      let row := (Fintype.equivFin (RowSlot spec)).symm i
      have h' := h row
      have hA := mulVec_reindexed spec (sumcheckRawA spec β) (assembleZ 1 x W) row
      have hB := mulVec_reindexed spec (sumcheckRawB spec) (assembleZ 1 x W) row
      have hC := mulVec_reindexed spec (sumcheckRawC spec) (assembleZ 1 x W) row
      have hi : Fintype.equivFin (RowSlot spec) row = i := Equiv.apply_symm_apply _ i
      rw [hi] at hA hB hC
      dsimp only [sumcheckVerifierR1CS]
      rw [hA, hB, hC]
      exact h'
  rw [hrow_iff]
  -- Evaluate the three row families cleanly.
  have hB_one : ∀ row : RowSlot spec,
      (∀ s j k, row ≠ .hornerGate s j k) →
      ∑ v : FullVarSlot spec,
          sumcheckRawB spec row v * assembleZ 1 x W (fullVarEquiv spec v) = 1 := by
    intro row hrow
    cases row with
    | sumcheckId s j =>
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [sumcheckRawB, hZ.1]
    | hornerGate s j k => exact absurd rfl (hrow s j k)
    | pcsBinding =>
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [sumcheckRawB, hZ.1]
  constructor
  · intro hall
    refine ⟨fun s j ↦ ⟨?_, ?_⟩, ?_⟩
    · have hid := hall (.sumcheckId s j)
      rw [sumcheckRawA_sumcheckId_dot, hB_one _ (by intro _ _ _; simp), mul_one] at hid
      have hC : ∑ v : FullVarSlot spec,
          sumcheckRawC spec (.sumcheckId s j) v * assembleZ 1 x W (fullVarEquiv spec v) =
          readPrevClaim spec x W s j := by
        simp only [sumcheckRawC, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, eval_prevClaimSlot]
      rw [hC] at hid
      exact (sumcheckRoundAccepts_roundPolyOfCoeffs_iff _ _).mpr hid
    · refine (hornerR1CSGates_iff_hornerRecurrence _ _ _ _).mp fun k ↦ ?_
      have hgate := hall (.hornerGate s j k)
      have hA : ∑ v : FullVarSlot spec,
          sumcheckRawA spec β (.hornerGate s j k) v * assembleZ 1 x W (fullVarEquiv spec v) =
          hornerNode (readCoeffs spec W s j) (readHorner spec W s j)
            (readNextClaim spec W s j) k.succ := by
        simp only [sumcheckRawA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, eval_hornerNodeSlot]
      have hB : ∑ v : FullVarSlot spec,
          sumcheckRawB spec (.hornerGate s j k) v * assembleZ 1 x W (fullVarEquiv spec v) =
          readChallenge spec x s j := by
        simp only [sumcheckRawB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hZ.2.1, readChallenge]
      have hC : ∑ v : FullVarSlot spec,
          sumcheckRawC spec (.hornerGate s j k) v * assembleZ 1 x W (fullVarEquiv spec v) =
          hornerNode (readCoeffs spec W s j) (readHorner spec W s j)
            (readNextClaim spec W s j) k.castSucc - readCoeffs spec W s j k.castSucc := by
        simp only [sumcheckRawC, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eval_hornerNodeSlot, hZ.2.2, readCoeffs]
      rw [hA, hB, hC] at hgate
      exact hgate
    · have hpcs := hall .pcsBinding
      rw [sumcheckRawA_pcsBinding_dot, hB_one _ (by intro _ _ _; simp), mul_one] at hpcs
      have hC : ∑ v : FullVarSlot spec,
          sumcheckRawC spec .pcsBinding v * assembleZ 1 x W (fullVarEquiv spec v) =
          readJointOpening spec W := by
        rw [Finset.sum_eq_single (Sum.inr .jointOpening)
          (fun v _ hv ↦ by
            rcases v with a | w
            · simp [sumcheckRawC]
            · cases w <;> simp_all [sumcheckRawC])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [sumcheckRawC, hZ.2.2, readJointOpening]
      rw [hC] at hpcs
      exact hpcs.symm
  · rintro ⟨hrounds, hpcs⟩ row
    cases row with
    | sumcheckId s j =>
      rw [sumcheckRawA_sumcheckId_dot, hB_one _ (by intro _ _ _; simp), mul_one]
      have hC : ∑ v : FullVarSlot spec,
          sumcheckRawC spec (.sumcheckId s j) v * assembleZ 1 x W (fullVarEquiv spec v) =
          readPrevClaim spec x W s j := by
        simp only [sumcheckRawC, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, eval_prevClaimSlot]
      rw [hC]
      exact (sumcheckRoundAccepts_roundPolyOfCoeffs_iff _ _).mp (hrounds s j).1
    | hornerGate s j k =>
      have hA : ∑ v : FullVarSlot spec,
          sumcheckRawA spec β (.hornerGate s j k) v * assembleZ 1 x W (fullVarEquiv spec v) =
          hornerNode (readCoeffs spec W s j) (readHorner spec W s j)
            (readNextClaim spec W s j) k.succ := by
        simp only [sumcheckRawA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, eval_hornerNodeSlot]
      have hB : ∑ v : FullVarSlot spec,
          sumcheckRawB spec (.hornerGate s j k) v * assembleZ 1 x W (fullVarEquiv spec v) =
          readChallenge spec x s j := by
        simp only [sumcheckRawB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hZ.2.1, readChallenge]
      have hC : ∑ v : FullVarSlot spec,
          sumcheckRawC spec (.hornerGate s j k) v * assembleZ 1 x W (fullVarEquiv spec v) =
          hornerNode (readCoeffs spec W s j) (readHorner spec W s j)
            (readNextClaim spec W s j) k.castSucc - readCoeffs spec W s j k.castSucc := by
        simp only [sumcheckRawC, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eval_hornerNodeSlot, hZ.2.2, readCoeffs]
      rw [hA, hB, hC]
      exact ((hornerR1CSGates_iff_hornerRecurrence _ _ _ _).mpr (hrounds s j).2) k
    | pcsBinding =>
      rw [sumcheckRawA_pcsBinding_dot, hB_one _ (by intro _ _ _; simp), mul_one]
      have hC : ∑ v : FullVarSlot spec,
          sumcheckRawC spec .pcsBinding v * assembleZ 1 x W (fullVarEquiv spec v) =
          readJointOpening spec W := by
        rw [Finset.sum_eq_single (Sum.inr .jointOpening)
          (fun v _ hv ↦ by
            rcases v with a | w
            · simp [sumcheckRawC]
            · cases w <;> simp_all [sumcheckRawC])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [sumcheckRawC, hZ.2.2, readJointOpening]
      rw [hC]
      exact hpcs.symm

/-- Corollary: satisfaction of `sumcheckVerifierR1CS` implies that every round's next claim equals
the polynomial evaluation `σ_{j+1}^{(s)} = g_{s,j}(r_{s,j})`. -/
theorem sumcheckVerifierR1CS_eval_eq {R : Type*} [CommRing R] (spec : SumcheckCircuitSpec)
    (β : Fin spec.numOpenings → R) {x : Fin spec.numPub → R} {W : Fin spec.numWit → R}
    (hsat : IsStandardR1CS (sumcheckVerifierR1CS spec β) (assembleZ 1 x W))
    (s : Fin spec.numStages) (j : Fin (spec.rounds s)) :
    SumcheckRoundAccepts (spec.degree s)
      (readPrevClaim spec x W s j) (roundPolyOfCoeffs (readCoeffs spec W s j)) ∧
    readNextClaim spec W s j =
      (roundPolyOfCoeffs (readCoeffs spec W s j)).eval (readChallenge spec x s j) := by
  have h := ((sumcheckVerifierR1CS_sat_iff spec β x W).mp hsat).1 s j
  exact ⟨h.1, (hornerRecurrence_eq_eval_and_intermediates (spec.degree_pos s) h.2).1⟩

/-! ### Integration with BlindFold (`main.tex:521-588`) -/

/-- Round-index type `(s, j)` indexing all `N = totalRounds` sumcheck rounds across stages. -/
abbrev StageRound (spec : SumcheckCircuitSpec) : Type :=
  Σ s : Fin spec.numStages, Fin (spec.rounds s)

/-- Equivalence between `StageRound spec` and `Fin spec.totalRounds`. -/
noncomputable def stageRoundEquiv (spec : SumcheckCircuitSpec) :
    StageRound spec ≃ Fin spec.totalRounds :=
  (Fintype.equivFin (StageRound spec)).trans (finCongr (by
    simp [SumcheckCircuitSpec.totalRounds, Fintype.card_sigma, Fintype.card_fin]))

/-- Wire a multi-stage sumcheck verifier R1CS + PCS binding into a `BlindFoldSpec`
(`main.tex:543-588`). -/
@[expose]
noncomputable def blindFoldSpecOfSumcheck {R G : Type*} [CommRing R]
    (spec : SumcheckCircuitSpec) (β : Fin spec.numOpenings → R)
    (keyE : VectorPedersenKey R G spec.numConstraints)
    (keyW : VectorPedersenKey R G spec.numWit)
    (keyRound : ∀ i : Fin spec.totalRounds,
      VectorPedersenKey R G (spec.degree ((stageRoundEquiv spec).symm i).1 + 1))
    (evalGen evalBlind : G) : BlindFoldSpec R G where
  m := spec.numConstraints
  nX := spec.numPub
  nW := spec.numWit
  numRounds := spec.totalRounds
  roundLen := fun i ↦ spec.degree ((stageRoundEquiv spec).symm i).1 + 1
  numEval := 1
  sys := sumcheckVerifierR1CS spec β
  coeffIdx := fun i l ↦
    let sr := (stageRoundEquiv spec).symm i
    Fintype.equivFin (WitSlot spec) (.coeff sr.1 sr.2 l)
  evalValIdx := fun _ ↦ Fintype.equivFin (WitSlot spec) .jointOpening
  evalBlindIdx := fun _ ↦ Fintype.equivFin (WitSlot spec) .pcsBlind
  keyE := keyE
  keyW := keyW
  keyRound := keyRound
  evalGen := evalGen
  evalBlind := evalBlind

/-- **End-to-end BlindFold + Sumcheck Completeness** (`main.tex:569-588`):
any valid multi-stage sumcheck transcript and PCS joint opening produces a non-relaxed
`BlindFoldInstance`/`BlindFoldWitness` pair that is accepted by the BlindFold verifier. -/
theorem blindFold_sumcheck_complete {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (spec : SumcheckCircuitSpec) (β : Fin spec.numOpenings → R)
    (keyE : VectorPedersenKey R G spec.numConstraints)
    (keyW : VectorPedersenKey R G spec.numWit)
    (keyRound : ∀ i : Fin spec.totalRounds,
      VectorPedersenKey R G (spec.degree ((stageRoundEquiv spec).symm i).1 + 1))
    (evalGen evalBlind : G)
    (x : Fin spec.numPub → R) (W : Fin spec.numWit → R)
    (rW : R) (roundBlinds : Fin spec.totalRounds → R)
    (hrounds : ∀ (s : Fin spec.numStages) (j : Fin (spec.rounds s)),
      SumcheckRoundAccepts (spec.degree s)
        (readPrevClaim spec x W s j) (roundPolyOfCoeffs (readCoeffs spec W s j)) ∧
      HornerRecurrence (readCoeffs spec W s j) (readChallenge spec x s j)
        (readHorner spec W s j) (readNextClaim spec W s j))
    (hpcs : readJointOpening spec W = ∑ k : Fin spec.numOpenings, β k * readOpening spec W k)
    (rand : BlindFoldRandomness (blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen
      evalBlind))
    (r : R) :
    let bf := blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen evalBlind
    let W₁ : BlindFoldWitness bf :=
      { E := 0
        rE := 0
        W := W
        rW := rW
        roundCoeffs := bf.extractCoeffs W
        roundBlinds := roundBlinds }
    let U₁ : BlindFoldInstance bf :=
      { Ebar := 0
        u := 1
        Wbar := keyW.commit W rW
        x := x
        Rbar := fun i ↦ (keyRound i).commit (bf.extractCoeffs W i) (roundBlinds i)
        Vbar := fun _ ↦ bf.evalCommit (readJointOpening spec W) (readPcsBlind spec W) }
    BlindFoldVerifierAccepts bf (blindFoldProver bf U₁ W₁ rand r) r := by
  intro bf W₁ U₁
  have hsat : IsStandardR1CS (sumcheckVerifierR1CS spec β) (assembleZ 1 x W) :=
    (sumcheckVerifierR1CS_sat_iff spec β x W).mpr ⟨hrounds, hpcs⟩
  have hvalid : IsValidNonRelaxedPair bf U₁ W₁ := by
    rw [isValidNonRelaxedPair_iff, isValidRelaxedPair_iff]
    refine ⟨rfl, rfl, rfl, ?_, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    · change 0 = keyE.commit 0 0
      exact keyE.commit_zero.symm
    · exact (isStandardR1CS_iff_isRelaxedR1CS _ _).mp hsat
  exact blindFold_complete bf hvalid rand r

/-- **End-to-end BlindFold + Sumcheck 3-Special Soundness** (`main.tex:580-588`):
three accepting BlindFold proofs for `blindFoldSpecOfSumcheck` on pairwise distinct challenges
yield either a witness vector `W₁` whose round polynomials satisfy every stage's sumcheck checks,
Horner evaluations, PCS joint-opening binding, and PCS commitment `V̄`, or an explicit vector
Pedersen binding collision. -/
theorem blindFold_sumcheck_three_special_soundness {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] (spec : SumcheckCircuitSpec) (β : Fin spec.numOpenings → F)
    (keyE : VectorPedersenKey F G spec.numConstraints)
    (keyW : VectorPedersenKey F G spec.numWit)
    (keyRound : ∀ i : Fin spec.totalRounds,
      VectorPedersenKey F G (spec.degree ((stageRoundEquiv spec).symm i).1 + 1))
    (evalGen evalBlind : G)
    {U₁ U₂ : BlindFoldInstance (blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen
      evalBlind)}
    {Tbar : G}
    {W'₁ W'₂ W'₃ : BlindFoldWitness (blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen
      evalBlind)}
    {r₁ r₂ r₃ : F} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (ha₁ : BlindFoldVerifierAccepts _ ⟨U₁, U₂, Tbar, W'₁⟩ r₁)
    (ha₂ : BlindFoldVerifierAccepts _ ⟨U₁, U₂, Tbar, W'₂⟩ r₂)
    (ha₃ : BlindFoldVerifierAccepts _ ⟨U₁, U₂, Tbar, W'₃⟩ r₃) :
    (∃ W₁ : BlindFoldWitness (blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen evalBlind),
      (∀ (s : Fin spec.numStages) (j : Fin (spec.rounds s)),
        SumcheckRoundAccepts (spec.degree s)
          (readPrevClaim spec U₁.x W₁.W s j) (roundPolyOfCoeffs (readCoeffs spec W₁.W s j)) ∧
        readNextClaim spec W₁.W s j =
          (roundPolyOfCoeffs (readCoeffs spec W₁.W s j)).eval
            (readChallenge spec U₁.x s j)) ∧
      readJointOpening spec W₁.W =
        ∑ k : Fin spec.numOpenings, β k * readOpening spec W₁.W k ∧
      U₁.Vbar (0 : Fin 1) =
        (blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen evalBlind).evalCommit
          (readJointOpening spec W₁.W) (readPcsBlind spec W₁.W)) ∨
    (∃ v₁ r₁' v₂ r₂', keyW.IsCollision v₁ r₁' v₂ r₂') ∨
    (∃ v₁ r₁' v₂ r₂', keyE.IsCollision v₁ r₁' v₂ r₂') := by
  let bf := blindFoldSpecOfSumcheck spec β keyE keyW keyRound evalGen evalBlind
  rcases blindFold_three_special_soundness bf h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ with
    ⟨W₁, hvalid⟩ | hcollW | hcollE
  · left
    have hstd : IsStandardR1CS (sumcheckVerifierR1CS spec β) (assembleZ 1 U₁.x W₁.W) :=
      hvalid.standard.2
    have hpcs := ((sumcheckVerifierR1CS_sat_iff spec β U₁.x W₁.W).mp hstd).2
    have hV0 : U₁.Vbar (0 : Fin 1) =
        bf.evalCommit (readJointOpening spec W₁.W) (readPcsBlind spec W₁.W) :=
      ((isValidRelaxedPair_iff bf U₁ W₁).mp
        ((isValidNonRelaxedPair_iff bf U₁ W₁).mp hvalid).2.2.2).2.2.2.2.1 (0 : Fin 1)
    exact ⟨W₁, fun s j ↦ sumcheckVerifierR1CS_eval_eq spec β hstd s j, hpcs, hV0⟩
  · exact Or.inr (Or.inl hcollW)
  · exact Or.inr (Or.inr hcollE)

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate 2-stage intended-domain witness over `ZMod 11`: Stage 0 has 2 rounds of
degree 2, Stage 1 has 1 round of degree 3, and there are 2 PCS polynomial openings (`m = 11`
constraints total, `10 = 2 * 3 + 1 * 4` sumcheck constraints plus `1` PCS binding constraint). -/
theorem nonvacuity_sumcheckVerifierR1CS :
    ∃ (spec : SumcheckCircuitSpec) (β : Fin spec.numOpenings → ZMod 11)
      (x : Fin spec.numPub → ZMod 11) (W : Fin spec.numWit → ZMod 11),
      spec.numStages = 2 ∧
      spec.totalRounds = 3 ∧
      spec.numConstraints = 11 ∧
      IsStandardR1CS (sumcheckVerifierR1CS spec β) (assembleZ 1 x W) := by
  let spec : SumcheckCircuitSpec :=
    { numStages := 2
      rounds := fun s ↦ if s.val = 0 then 2 else 1
      degree := fun s ↦ if s.val = 0 then 2 else 3
      degree_pos := fun s ↦ by fin_cases s <;> decide
      numOpenings := 2 }
  let β : Fin 2 → ZMod 11 := ![3, 5]
  let c00 : Fin 3 → ZMod 11 := ![1, 2, 1]
  let c01 : Fin 3 → ZMod 11 := ![3, 1, 2]
  let c10 : Fin 4 → ZMod 11 := ![1, 1, 2, 1]
  let pubVal : PubSlot spec → ZMod 11
    | .challenge ⟨0, _⟩ ⟨0, _⟩ => 2
    | .challenge ⟨0, _⟩ ⟨1, _⟩ => 4
    | .challenge ⟨1, _⟩ ⟨0, _⟩ => 3
    | .initClaim ⟨0, _⟩ => 5
    | .initClaim ⟨1, _⟩ => 6
  let witVal : WitSlot spec → ZMod 11
    | .coeff ⟨0, _⟩ ⟨0, _⟩ l => c00 l
    | .coeff ⟨0, _⟩ ⟨1, _⟩ l => c01 l
    | .coeff ⟨1, _⟩ ⟨0, _⟩ l => c10 l
    | .horner ⟨0, _⟩ ⟨0, _⟩ i => hornerIntermediate c00 2 i
    | .horner ⟨0, _⟩ ⟨1, _⟩ i => hornerIntermediate c01 4 i
    | .horner ⟨1, _⟩ ⟨0, _⟩ i => hornerIntermediate c10 3 i
    | .nextClaim ⟨0, _⟩ ⟨0, _⟩ => (roundPolyOfCoeffs c00).eval 2
    | .nextClaim ⟨0, _⟩ ⟨1, _⟩ => (roundPolyOfCoeffs c01).eval 4
    | .nextClaim ⟨1, _⟩ ⟨0, _⟩ => (roundPolyOfCoeffs c10).eval 3
    | .opening ⟨0, _⟩ => 2
    | .opening ⟨1, _⟩ => 4
    | .jointOpening => 4
    | .pcsBlind => 7
  let x : Fin spec.numPub → ZMod 11 := fun i ↦ pubVal ((Fintype.equivFin (PubSlot spec)).symm i)
  let W : Fin spec.numWit → ZMod 11 := fun i ↦ witVal ((Fintype.equivFin (WitSlot spec)).symm i)
  have hx : ∀ p : PubSlot spec, x (Fintype.equivFin (PubSlot spec) p) = pubVal p := fun p ↦ by
    simp [x]
  have hW : ∀ w : WitSlot spec, W (Fintype.equivFin (WitSlot spec) w) = witVal w := fun w ↦ by
    simp [W]
  refine ⟨spec, β, x, W, rfl, by decide, ?_, ?_⟩
  · rw [sumcheckVerifierR1CS_numConstraints]
    decide
  · rw [sumcheckVerifierR1CS_sat_iff]
    constructor
    · intro s j
      fin_cases s
      · fin_cases j
        · dsimp only
          have hc : readCoeffs spec W ⟨0, by decide⟩ ⟨0, by decide⟩ = c00 := by
            funext l; exact hW (.coeff ⟨0, by decide⟩ ⟨0, by decide⟩ l)
          have hr : readChallenge spec x ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 :=
            hx (.challenge ⟨0, by decide⟩ ⟨0, by decide⟩)
          have ht : readHorner spec W ⟨0, by decide⟩ ⟨0, by decide⟩ = hornerIntermediate c00 2 := by
            funext i; exact hW (.horner ⟨0, by decide⟩ ⟨0, by decide⟩ i)
          have hn : readNextClaim spec W ⟨0, by decide⟩ ⟨0, by decide⟩ =
              (roundPolyOfCoeffs c00).eval 2 :=
            hW (.nextClaim ⟨0, by decide⟩ ⟨0, by decide⟩)
          have hp : readPrevClaim spec x W ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 := by
            change readInitClaim spec x ⟨0, by decide⟩ = 5
            exact hx (.initClaim ⟨0, by decide⟩)
          rw [hc, hr, ht, hn, hp]
          exact ⟨(sumcheckRoundAccepts_roundPolyOfCoeffs_iff c00 5).mpr (by decide),
            hornerRecurrence_canonical c00 2⟩
        · dsimp only
          have hc : readCoeffs spec W ⟨0, by decide⟩ ⟨1, by decide⟩ = c01 := by
            funext l; exact hW (.coeff ⟨0, by decide⟩ ⟨1, by decide⟩ l)
          have hr : readChallenge spec x ⟨0, by decide⟩ ⟨1, by decide⟩ = 4 :=
            hx (.challenge ⟨0, by decide⟩ ⟨1, by decide⟩)
          have ht : readHorner spec W ⟨0, by decide⟩ ⟨1, by decide⟩ = hornerIntermediate c01 4 := by
            funext i; exact hW (.horner ⟨0, by decide⟩ ⟨1, by decide⟩ i)
          have hn : readNextClaim spec W ⟨0, by decide⟩ ⟨1, by decide⟩ =
              (roundPolyOfCoeffs c01).eval 4 :=
            hW (.nextClaim ⟨0, by decide⟩ ⟨1, by decide⟩)
          have hp : readPrevClaim spec x W ⟨0, by decide⟩ ⟨1, by decide⟩ =
              (roundPolyOfCoeffs c00).eval 2 := by
            change readNextClaim spec W ⟨0, by decide⟩ ⟨0, by decide⟩ = _
            exact hW (.nextClaim ⟨0, by decide⟩ ⟨0, by decide⟩)
          rw [hc, hr, ht, hn, hp]
          refine ⟨(sumcheckRoundAccepts_roundPolyOfCoeffs_iff c01 _).mpr ?_,
            hornerRecurrence_canonical c01 4⟩
          rw [eval_roundPolyOfCoeffs]
          decide
      · fin_cases j
        dsimp only
        have hc : readCoeffs spec W ⟨1, by decide⟩ ⟨0, by decide⟩ = c10 := by
          funext l; exact hW (.coeff ⟨1, by decide⟩ ⟨0, by decide⟩ l)
        have hr : readChallenge spec x ⟨1, by decide⟩ ⟨0, by decide⟩ = 3 :=
          hx (.challenge ⟨1, by decide⟩ ⟨0, by decide⟩)
        have ht : readHorner spec W ⟨1, by decide⟩ ⟨0, by decide⟩ = hornerIntermediate c10 3 := by
          funext i; exact hW (.horner ⟨1, by decide⟩ ⟨0, by decide⟩ i)
        have hn : readNextClaim spec W ⟨1, by decide⟩ ⟨0, by decide⟩ =
            (roundPolyOfCoeffs c10).eval 3 :=
          hW (.nextClaim ⟨1, by decide⟩ ⟨0, by decide⟩)
        have hp : readPrevClaim spec x W ⟨1, by decide⟩ ⟨0, by decide⟩ = 6 := by
          change readInitClaim spec x ⟨1, by decide⟩ = 6
          exact hx (.initClaim ⟨1, by decide⟩)
        rw [hc, hr, ht, hn, hp]
        exact ⟨(sumcheckRoundAccepts_roundPolyOfCoeffs_iff c10 6).mpr (by decide),
          hornerRecurrence_canonical c10 3⟩
    · have hj : readJointOpening spec W = 4 := hW .jointOpening
      have ho : ∀ k : Fin 2, readOpening spec W k = witVal (.opening k) := fun k ↦ hW (.opening k)
      rw [hj]
      simp only [ho]
      decide

end Papers.arxiv_2602_17452
