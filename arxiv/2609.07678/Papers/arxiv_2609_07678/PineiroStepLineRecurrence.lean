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

public import Papers.arxiv_2609_07678.PineiroBidiagonal
public import Papers.arxiv_2609_07678.PineiroRecurrence

/-!
# Explicit Step-Line Mixed Piñeiro Recurrence Coefficients and Witness

Formalization under standard Lean axioms of the step-line specialization at the end of
Subsection 5.1 (Corollary 5.21, `\label{coro:PiñeiroRecurrenceSL}`, lines 2168–2355) of Amílcar
Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, and Manuel Mañas, *Piñeiro mixed orthogonal
polynomials and bidiagonal factorization* (`arXiv:2609.07678`):

1. **Contour-to-monic step-line pivot constants**: `PineiroParams.stepPivotConst`
   (`\widehat\kappa_N`), explicit Pochhammer-factorial formula
   (`\label{eq:raw-step-pivot-explicit}`), nonvanishing, and exact proportionality between
   `P.rawTypeIIPoly` and `P.stepTypeIIPoly`.
2. **Explicit step-line recurrence coefficients**: `PineiroParams.stepRecurrenceFwdCoeff` (`b^j_n`),
   `PineiroParams.stepRecurrenceDiagCoeff` (`b^0_n`), and `PineiroParams.stepRecurrenceBwdCoeff`
   (`b^{-i}_n`, set to `0` when `i > n`) using `cyclicParamExt` and signed `intPochhammer`.
3. **Unconditional identification with `stepLineRecurrenceMatrix` and recurrences for all `n : ℕ`**:
   exact agreement with `stepLineRecurrenceMatrix P.admissibleATMeasure hp hq` on every forward,
   diagonal, and backward band (both boundary rows `0 ≤ n < p` and interior rows `p ≤ n`), the
   unit top superdiagonal `b^q_n = 1`, and the full Type-II and dual Type-I step-line recurrences
   (`PineiroParams.stepTypeIIPoly_recurrence`, `PineiroParams.stepTypeIPoly_recurrence`).
4. **Non-degenerate intended-domain witness**: `witnessPineiroParams : PineiroParams 2 2`
   (`α = ![1 / 5, 4 / 7]`, `β = ![1 / 3, 3 / 8]`) witnessing joint satisfaction of AT
   perfectness, bidiagonal factorization, pivot nonvanishing, `b^2_n = 1`, and step-line
   recurrence.

## Main declarations

* `PineiroParams.stepPivotConst`, `PineiroParams.stepPivotConst_eq_inv_stepTypeIINormConst`,
  `PineiroParams.stepPivotConst_ne_zero`, `PineiroParams.stepPivotConst_eq_explicit`,
  `PineiroParams.stepTypeIIPoly_eq_inv_stepPivotConst_smul`.
* `PineiroParams.stepRecurrenceFwdCoeff`, `PineiroParams.stepRecurrenceDiagCoeff`,
  `PineiroParams.stepRecurrenceBwdCoeff`.
* `PineiroParams.stepLineRecurrenceMatrix_fwd_eq_stepRecurrenceFwdCoeff`,
  `PineiroParams.stepLineRecurrenceMatrix_diag_eq_stepRecurrenceDiagCoeff`,
  `PineiroParams.stepLineRecurrenceMatrix_bwd_eq_stepRecurrenceBwdCoeff`,
  `PineiroParams.stepRecurrenceFwdCoeff_top_eq_one`, `PineiroParams.stepTypeIIPoly_recurrence`,
  `PineiroParams.stepTypeIPoly_recurrence`.
* `witnessPineiroParams`, `witnessPineiroParams_joint_spec`.

## Source correspondence

* Equations `\label{eq:raw-step-pivot}`, `\label{eq:raw-step-pivot-explicit}`, and
  `\label{eq:raw-to-monic-step}` (lines 2168–2215): Section 1 declarations.
* Corollary 5.21 (`\label{coro:PiñeiroRecurrenceSL}`, lines 2219–2355) and `\label{MixedRISL}`:
  Sections 2–4 declarations.

-/

public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators Matrix Nat Real

/-! ### 1. Step-Line Pivot Constants `\widehat\kappa_N` -/

section StepPivotConst

namespace PineiroParams

/-- Contour-to-monic step-line pivot constant `\widehat\kappa_N`, equal to the leading coefficient
of component `N mod q` of the contour-normalized polynomial `P.rawTypeIIPoly` on the step line. -/
noncomputable def stepPivotConst {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (N : ℕ) : ℝ :=
  (P.rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1))
    ⟨N % q, Nat.mod_lt N hq⟩).leadingCoeff

/-- Unfolding definition of `stepPivotConst`. -/
theorem stepPivotConst_def {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (N : ℕ) :
    P.stepPivotConst hq N =
      (P.rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1))
        ⟨N % q, Nat.mod_lt N hq⟩).leadingCoeff := by
  rfl

/-- Exact reciprocal identity `P.stepPivotConst hq N = (P.stepTypeIINormConst hq N)⁻¹`. -/
theorem stepPivotConst_eq_inv_stepTypeIINormConst {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (N : ℕ) :
    P.stepPivotConst hq N = (P.stepTypeIINormConst hq N)⁻¹ := by
  rw [stepPivotConst_def, P.stepTypeIINormConst_eq_leadingCoeff_inv hq N, inv_inv]

/-- Nonvanishing of `P.stepPivotConst hq N` for every admissible parameter tuple `P`. -/
theorem stepPivotConst_ne_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (N : ℕ) :
    P.stepPivotConst hq N ≠ 0 := by
  rw [P.stepPivotConst_eq_inv_stepTypeIINormConst hq N]
  exact inv_ne_zero (P.stepTypeIINormConst_ne_zero hq N)

/-- Equivalence of `stepPivotConst` with the `⌊N / q⌋`-th coefficient
`\widehat B_N^{(s_N)}[d_N]`. -/
theorem stepPivotConst_eq_coeff {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (N : ℕ) :
    P.stepPivotConst hq N =
      (P.rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1))
        ⟨N % q, Nat.mod_lt N hq⟩).coeff (N / q) := by
  have hj₀ : 0 < stepLineVec q (N + 1) ⟨N % q, Nat.mod_lt N hq⟩ := by
    rw [stepLineVec_diag_succ hq N]; exact Nat.succ_pos _
  rw [stepPivotConst_def, Polynomial.leadingCoeff,
    P.natDegree_rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1)) hj₀,
    stepLineVec_diag_succ hq N, Nat.add_sub_cancel]

/-- Monic scaling `P.stepTypeIIPoly hq N = (P.stepPivotConst hq N)⁻¹ • P.rawTypeIIPoly ...`. -/
theorem stepTypeIIPoly_eq_inv_stepPivotConst_smul {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (N : ℕ) :
    P.stepTypeIIPoly hq N =
      (P.stepPivotConst hq N)⁻¹ • P.rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1)) := by
  rw [stepTypeIIPoly_def, P.stepPivotConst_eq_inv_stepTypeIINormConst hq N, inv_inv]

/-- Inverse scaling `P.rawTypeIIPoly ... = P.stepPivotConst hq N • P.stepTypeIIPoly hq N`. -/
theorem rawTypeIIPoly_stepLine_eq_stepPivotConst_smul {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (N : ℕ) :
    P.rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1)) =
      P.stepPivotConst hq N • P.stepTypeIIPoly hq N := by
  rw [P.stepTypeIIPoly_eq_inv_stepPivotConst_smul hq N, smul_smul,
    mul_inv_cancel₀ (P.stepPivotConst_ne_zero hq N), one_smul]

/-- Explicit Pochhammer-factorial formula for `P.stepPivotConst hq N`. -/
theorem stepPivotConst_eq_explicit {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (N : ℕ) :
    P.stepPivotConst hq N =
      (∏ a : Fin p, (ascPochhammer ℝ (stepLineVec p N a)).eval
          (P.α a + P.β ⟨N % q, Nat.mod_lt N hq⟩ + ((N / q : ℕ) : ℝ) + 1)) /
        ((∏ h ∈ Finset.univ.erase ⟨N % q, Nat.mod_lt N hq⟩,
            (ascPochhammer ℝ (stepLineVec q (N + 1) h)).eval
              (P.β h - P.β ⟨N % q, Nat.mod_lt N hq⟩ - ((N / q : ℕ) : ℝ))) *
          ((N / q).factorial : ℝ) * (-1 : ℝ) ^ (N / q)) := by
  have hj₀ : 0 < stepLineVec q (N + 1) ⟨N % q, Nat.mod_lt N hq⟩ := by
    rw [stepLineVec_diag_succ hq N]; exact Nat.succ_pos _
  rw [stepPivotConst_def,
    P.leadingCoeff_rawTypeIIPoly (stepLineVec p N) (stepLineVec q (N + 1)) hj₀,
    stepLineVec_diag_succ hq N]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  congr 1
  · exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring
  · congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring

end PineiroParams

end StepPivotConst

/-! ### 2. Step-Line Permutation, Cyclic Shift, and Pochhammer Helpers -/

section StepLineHelpers

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (d : ℕ) :
    0 < (ascPochhammer ℝ d).eval a := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma stepLineVec_add_chainStepVec_stepPermFS_coe_eq_ceil {d : ℕ} (hd : 0 < d)
    (n k : ℕ) (i : Fin d) :
    ((stepLineVec d n + chainStepVec (stepPermFS hd n) k) i : ℤ) =
      ((n / d : ℕ) : ℤ) + ⌈((((n % d : ℕ) : ℤ) + (k : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ)⌉ := by
  rw [stepLineVec_add_chainStepVec_stepPermFS hd n k, stepLineVec_coe_eq_ceil hd (n + k) i]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv_mod : (n : ℝ) = ((n / d : ℕ) : ℝ) * (d : ℝ) + ((n % d : ℕ) : ℝ) := by
    have h := (Nat.div_add_mod n d).symm
    rw [mul_comm] at h
    exact_mod_cast h
  have hcast : ((((n + k : ℕ) : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ) =
      ((((n % d : ℕ) : ℤ) + (k : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ) + (((n / d : ℕ) : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    rw [hdiv_mod]
    field_simp [hd_pos.ne']
    ring
  rw [hcast, Int.ceil_add_intCast, add_comm]

private lemma stepLineVec_add_ceil_nonneg {d : ℕ} (hd : 0 < d) (n k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    0 ≤ ⌈((((n % d : ℕ) : ℤ) + (k : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ)⌉ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hgt : (-1 : ℝ) <
      ((((n % d : ℕ) : ℤ) + (k : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
    rw [lt_div_iff₀ hd_pos]
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hi' : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
    have hnn : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    linarith
  have hlt : (-1 : ℤ) <
      ⌈((((n % d : ℕ) : ℤ) + (k : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ)⌉ :=
    Int.lt_ceil.mpr (by simpa using hgt)
  omega

private lemma stepLineVec_add_eq_div_add_ceil {d : ℕ} (hd : 0 < d) (n k : ℕ) (hk : 1 ≤ k)
    (i : Fin d) :
    (stepLineVec d n + chainStepVec (stepPermFS hd n) k) i =
      n / d + Int.toNat ⌈((((n % d : ℕ) : ℤ) + (k : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) / (d : ℝ)⌉ := by
  have hceil := stepLineVec_add_chainStepVec_stepPermFS_coe_eq_ceil hd n k i
  have hnn := stepLineVec_add_ceil_nonneg hd n k hk i
  omega

private lemma stepLineVec_sub_chainStepVec_stepPermFT_coe_eq_ceil {q : ℕ} (hq : 0 < q)
    {n l : ℕ} (hl : l ≤ n + 1) (j : Fin q) :
    ((stepLineVec q (n + 1) - chainStepVec (stepPermFT hq n) l) j : ℤ) =
      ((n / q : ℕ) : ℤ) +
        ⌈((((n % q : ℕ) : ℤ) + 1 - (l : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ := by
  rw [stepLineVec_sub_chainStepVec_stepPermFT hq hl, stepLineVec_coe_eq_ceil hq (n + 1 - l) j]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv_mod : (n : ℝ) = ((n / q : ℕ) : ℝ) * (q : ℝ) + ((n % q : ℕ) : ℝ) := by
    have h := (Nat.div_add_mod n q).symm
    rw [mul_comm] at h
    exact_mod_cast h
  have hsub_cast : ((n + 1 - l : ℕ) : ℝ) = (n : ℝ) + 1 - (l : ℝ) := by
    have h1 : ((n + 1 - l : ℕ) : ℤ) = (n : ℤ) + 1 - (l : ℤ) := by omega
    have h2 : (((n + 1 - l : ℕ) : ℤ) : ℝ) = (((n : ℤ) + 1 - (l : ℤ) : ℤ) : ℝ) :=
      congrArg Int.cast h1
    simpa [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one] using h2
  have hcast : ((((n + 1 - l : ℕ) : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ) =
      ((((n % q : ℕ) : ℤ) + 1 - (l : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ) +
        (((n / q : ℕ) : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [hsub_cast, hdiv_mod]
    field_simp [hq_pos.ne']
    ring
  rw [hcast, Int.ceil_add_intCast, add_comm]

private lemma chainStepVec_stepPermS_le {d : ℕ} (hd : 0 < d) {n l : ℕ} (hl : l ≤ n) :
    chainStepVec (stepPermS hd n) l ≤ stepLineVec d n := by
  have hsub := stepLineVec_sub_chainStepVec_stepPermS hd hl
  have hle_sum : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      stepLineVec d n a ≤ stepLineVec d (n - l) a + chainStepVec (stepPermS hd n) l a := by
    intro a _
    have hsub_a : stepLineVec d n a - chainStepVec (stepPermS hd n) l a = stepLineVec d (n - l) a :=
      congrFun hsub a
    omega
  have hsum_eq : ∑ a : Fin d, stepLineVec d n a =
      ∑ a : Fin d, (stepLineVec d (n - l) a + chainStepVec (stepPermS hd n) l a) := by
    rw [Finset.sum_add_distrib]
    change multiIndexModulus (stepLineVec d n) =
      multiIndexModulus (stepLineVec d (n - l)) +
        multiIndexModulus (chainStepVec (stepPermS hd n) l)
    rw [multiIndexModulus_stepLineVec hd n, multiIndexModulus_stepLineVec hd (n - l),
      multiIndexModulus_chainStepVec hd]
    omega
  have hpt := (Finset.sum_eq_sum_iff_of_le hle_sum).mp hsum_eq
  intro a
  have ha : stepLineVec d n a = stepLineVec d (n - l) a + chainStepVec (stepPermS hd n) l a :=
    hpt a (Finset.mem_univ a)
  rw [ha]
  exact Nat.le_add_left _ _

private lemma stepPermFS_stepLineVec_eq_cyclicParamExt {d : ℕ} (hd : 0 < d) (n : ℕ)
    (k : Fin d) (γ : Fin d → ℝ) :
    γ (stepPermFS hd n k) + (stepLineVec d n (stepPermFS hd n k) : ℝ) =
      cyclicParamExt hd γ (n + k.1) := by
  let a : Fin d := stepPermFS hd n k
  have ha_val : a.1 = (n + k.1) % d := rfl
  rw [stepLineVec_apply hd, cyclicParamExt_def]
  have hmod_eq : (⟨(n + k.1) % d, Nat.mod_lt (n + k.1) hd⟩ : Fin d) = a := rfl
  rw [hmod_eq]
  have hnk_mod : (n + k.1) % d = (n % d + k.1) % d := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt k.2]
  have hrem_lt : n % d < d := Nat.mod_lt n hd
  have hk_lt : k.1 < d := k.2
  have hn_eq : n = (n / d) * d + n % d := by
    rw [mul_comm]; exact (Nat.div_add_mod n d).symm
  rcases lt_or_ge (n % d + k.1) d with hlt | hge
  · have ha_lt : ¬ a.1 < n % d := by
      rw [ha_val, hnk_mod, Nat.mod_eq_of_lt hlt]; omega
    have hdiv_eq : (n + k.1) / d = n / d := by
      rw [show n + k.1 = (n / d) * d + (n % d + k.1) by omega,
        mul_comm (n / d) d, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_lt, Nat.add_zero, hdiv_eq]
  · have hlt2 : n % d + k.1 - d < d := by omega
    have hsplit : n % d + k.1 = 1 * d + (n % d + k.1 - d) := by omega
    have hmod_sub : (n % d + k.1) % d = n % d + k.1 - d := by
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt2]
    have ha_lt : a.1 < n % d := by
      rw [ha_val, hnk_mod, hmod_sub]; omega
    have hsplit_nk : n + k.1 = (n / d + 1) * d + (n % d + k.1 - d) := by
      calc n + k.1 = (n / d) * d + (n % d + k.1) := by omega
        _ = (n / d) * d + (d + (n % d + k.1 - d)) := by omega
        _ = (n / d + 1) * d + (n % d + k.1 - d) := by ring
    have hdiv_eq : (n + k.1) / d = n / d + 1 := by
      rw [hsplit_nk, mul_comm (n / d + 1) d, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt2, add_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_lt h, hdiv_eq]

private lemma stepPermFS_stepLineVec_eq_cyclicParamExt_mod {d : ℕ} (hd : 0 < d) (n : ℕ)
    (k : Fin d) (γ : Fin d → ℝ) :
    γ (stepPermFS hd n k) + (stepLineVec d n (stepPermFS hd n k) : ℝ) =
      cyclicParamExt hd γ (n % d + k.1) + ((n / d : ℕ) : ℝ) := by
  rw [stepPermFS_stepLineVec_eq_cyclicParamExt hd n k γ]
  have hn_eq : n + k.1 = (n % d + k.1) + (n / d) * d := by
    have h := (Nat.div_add_mod n d).symm
    rw [mul_comm] at h
    omega
  rw [hn_eq, cyclicParamExt_add_mul]

private lemma stepPermT_stepLineVec_eq_cyclicParamExt_mod {q : ℕ} (hq : 0 < q) (n : ℕ)
    (k : Fin q) (γ : Fin q → ℝ) :
    γ (stepPermT hq n k) + (stepLineVec q (n + 1) (stepPermT hq n k) : ℝ) =
      cyclicParamExt hq γ (n % q + 1 + k.1) + ((n / q : ℕ) : ℝ) := by
  rw [stepPermT_def, stepPermFS_stepLineVec_eq_cyclicParamExt hq (n + 1) k γ]
  have hn_eq : (n + 1) + k.1 = (n % q + 1 + k.1) + (n / q) * q := by
    have h := (Nat.div_add_mod n q).symm
    rw [mul_comm] at h
    omega
  rw [hn_eq, cyclicParamExt_add_mul]

private lemma stepPermS_stepLineVec_eq_cyclicParamExt_mod {d : ℕ} (hd : 0 < d) (n : ℕ)
    (k : Fin d) (γ : Fin d → ℝ) :
    γ (stepPermS hd n k) + (stepLineVec d n (stepPermS hd n k) : ℝ) =
      cyclicParamExt hd γ (d + n % d - 1 - k.1) + ((n / d : ℕ) : ℝ) := by
  let a : Fin d := stepPermS hd n k
  have ha_val : a.1 = (n % d + d - 1 - k.1) % d := rfl
  have hrem_lt : n % d < d := Nat.mod_lt n hd
  have hk_lt : k.1 < d := k.2
  have hswap_nat : d + n % d - 1 - k.1 = n % d + d - 1 - k.1 := by omega
  rw [hswap_nat, stepLineVec_apply hd, cyclicParamExt_def]
  have hmod_eq : (⟨(n % d + d - 1 - k.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = a := rfl
  rw [hmod_eq]
  rcases lt_or_ge k.1 (n % d) with hlt | hge
  · have hlt_sub : n % d - 1 - k.1 < d := by omega
    have hsplit : n % d + d - 1 - k.1 = 1 * d + (n % d - 1 - k.1) := by omega
    have hdiv_eq : (n % d + d - 1 - k.1) / d = 1 := by
      rw [hsplit, mul_comm 1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt_sub, add_zero]
    have hmod_sub : (n % d + d - 1 - k.1) % d = n % d - 1 - k.1 := by
      rw [hsplit, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt_sub]
    have ha_lt : a.1 < n % d := by rw [ha_val, hmod_sub]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_lt h, hdiv_eq]
    push_cast; ring
  · have hlt_sub : n % d + d - 1 - k.1 < d := by omega
    have hdiv_eq : (n % d + d - 1 - k.1) / d = 0 := Nat.div_eq_of_lt hlt_sub
    have ha_lt : ¬ a.1 < n % d := by
      rw [ha_val, Nat.mod_eq_of_lt hlt_sub]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_lt, hdiv_eq]
    push_cast; ring

private lemma cyclicParamExt_ge {d : ℕ} (hd : 0 < d) (γ : Fin d → ℝ) (m : ℕ) :
    γ ⟨m % d, Nat.mod_lt m hd⟩ ≤ cyclicParamExt hd γ m := by
  rw [cyclicParamExt_def]
  linarith [Nat.cast_nonneg (α := ℝ) (m / d)]

private lemma intPochhammer_add_natCast_of_pos {u : ℝ} (hu : 0 < u) (r : ℕ) {d : ℤ}
    (hrd : 0 ≤ (r : ℤ) + d) :
    intPochhammer (u + (r : ℝ)) d =
      (ascPochhammer ℝ ((r : ℤ) + d).toNat).eval u / (ascPochhammer ℝ r).eval u := by
  have hr_ne : (ascPochhammer ℝ r).eval u ≠ 0 := (ascPochhammer_eval_pos_of_pos hu r).ne'
  rcases le_or_gt 0 d with hd_nn | hd_neg
  · let a : ℕ := d.toNat
    have ha_eq : (a : ℤ) = d := Int.toNat_of_nonneg hd_nn
    have htoNat : ((r : ℤ) + d).toNat = r + a := by omega
    rw [htoNat, Hypergeometric.ascPochhammer_eval_add,
      mul_div_cancel_left₀ _ hr_ne, ← ha_eq, intPochhammer_natCast]
  · let a : ℕ := (-d).toNat
    have ha_eq : (a : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    let k : ℕ := ((r : ℤ) + d).toNat
    have hk_eq : (k : ℤ) = (r : ℤ) + d := Int.toNat_of_nonneg hrd
    have hr_split : r = k + a := by omega
    have hsub : u + (r : ℝ) - (a : ℝ) = u + (k : ℝ) := by
      have : (r : ℝ) = (k : ℝ) + (a : ℝ) := by exact_mod_cast hr_split
      linarith
    have hd_eq : d = -(a : ℤ) := by omega
    have htoNat_k : ((r : ℤ) + d).toNat = k := rfl
    rw [htoNat_k, hd_eq, intPochhammer_neg_natCast, hsub, hr_split,
      Hypergeometric.ascPochhammer_eval_add, div_mul_eq_div_div,
      div_self (ascPochhammer_eval_pos_of_pos hu k).ne', one_div]

private lemma prod_stepLineVec_ascPochhammer_shift {p : ℕ} (hp : 0 < p) (α : Fin p → ℝ)
    (n : ℕ) (c : ℝ) :
    (∏ i : Fin p, (ascPochhammer ℝ (stepLineVec p n i)).eval (α i + c)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n % p), (α i + c)) *
        ∏ i : Fin p, (ascPochhammer ℝ (n / p)).eval (cyclicParamExt hp α (i.1 + n % p) + c) := by
  let σ : Equiv.Perm (Fin p) := stepPermFS hp n
  have hreidx :
      (∏ i : Fin p, (ascPochhammer ℝ (n / p)).eval (cyclicParamExt hp α (i.1 + n % p) + c)) =
        ∏ a : Fin p, (ascPochhammer ℝ (n / p)).eval
          (α a + (if a.1 < n % p then (1 : ℝ) else 0) + c) := by
    symm
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hadd : n % p + i.1 = i.1 + n % p := Nat.add_comm _ _
    have h1 := stepPermFS_stepLineVec_eq_cyclicParamExt_mod hp n i α
    rw [hadd, stepLineVec_apply hp] at h1
    have hc : cyclicParamExt hp α (i.1 + n % p) =
        α (σ i) + (if (σ i).1 < n % p then (1 : ℝ) else 0) := by
      have hcast : ((n / p + if (σ i).1 < n % p then 1 else 0 : ℕ) : ℝ) =
          ((n / p : ℕ) : ℝ) + if (σ i).1 < n % p then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      linarith
    rw [hc]
  have hsplit_lhs :
      (∏ a : Fin p, (ascPochhammer ℝ (stepLineVec p n a)).eval (α a + c)) =
        ∏ a : Fin p,
          ((if a.1 < n % p then α a + c else 1) *
            (ascPochhammer ℝ (n / p)).eval (α a + (if a.1 < n % p then (1 : ℝ) else 0) + c)) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [stepLineVec_apply hp]
    by_cases ha : a.1 < n % p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_left_iff.mpr fun h ↦ absurd ha h, Hypergeometric.ascPochhammer_eval_succ_left]
      congr 2; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha, Nat.add_zero, add_zero, one_mul]
  rw [hsplit_lhs, Finset.prod_mul_distrib, hreidx]
  congr 1
  rw [← Finset.prod_filter (fun a : Fin p ↦ a.1 < n % p) (fun a ↦ α a + c)]

private lemma prod_stepLineVec_succ_ascPochhammer_shift {q : ℕ} (hq : 0 < q) (β : Fin q → ℝ)
    (n : ℕ) (w : ℝ) :
    (∏ j : Fin q, (ascPochhammer ℝ (stepLineVec q (n + 1) j)).eval (w + β j + 1)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 ≤ n % q), (w + β j + 1)) *
        ∏ j : Fin q, (ascPochhammer ℝ (n / q)).eval
          (w + cyclicParamExt hq β (n % q + 1 + j.1) + 1) := by
  have hstep_succ : ∀ j : Fin q,
      stepLineVec q (n + 1) j = n / q + if j.1 ≤ n % q then 1 else 0 := fun j ↦ by
    rw [stepLineVec_apply hq]
    have hrem : n % q < q := Nat.mod_lt n hq
    have hj : j.1 < q := j.2
    have hn_eq : n = (n / q) * q + n % q := by
      rw [mul_comm]; exact (Nat.div_add_mod n q).symm
    rcases lt_or_ge (n % q + 1) q with hlt | hge
    · have hdiv : (n + 1) / q = n / q := by
        rw [show n + 1 = (n / q) * q + (n % q + 1) by omega,
          mul_comm (n / q) q, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : (n + 1) % q = n % q + 1 := by
        rw [show n + 1 = (n / q) * q + (n % q + 1) by omega,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod]
      have hiff : j.1 < n % q + 1 ↔ j.1 ≤ n % q := Nat.lt_succ_iff
      simp only [hiff]
    · have hwrap : n % q + 1 = q := by omega
      have hdiv : (n + 1) / q = n / q + 1 := by
        rw [show n + 1 = (n / q + 1) * q by linarith, Nat.mul_div_left _ hq]
      have hmod : (n + 1) % q = 0 := by
        rw [show n + 1 = (n / q + 1) * q by linarith, Nat.mul_mod_left]
      have hle : j.1 ≤ n % q := by omega
      rw [hdiv, hmod, ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  let σ : Equiv.Perm (Fin q) := stepPermT hq n
  have hreidx :
      (∏ j : Fin q,
          (ascPochhammer ℝ (n / q)).eval (w + cyclicParamExt hq β (n % q + 1 + j.1) + 1)) =
        ∏ b : Fin q, (ascPochhammer ℝ (n / q)).eval
          (w + β b + (if b.1 ≤ n % q then (1 : ℝ) else 0) + 1) := by
    symm
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 := stepPermT_stepLineVec_eq_cyclicParamExt_mod hq n j β
    rw [hstep_succ] at h1
    have hc : cyclicParamExt hq β (n % q + 1 + j.1) =
        β (σ j) + (if (σ j).1 ≤ n % q then (1 : ℝ) else 0) := by
      have hcast : ((n / q + if (σ j).1 ≤ n % q then 1 else 0 : ℕ) : ℝ) =
          ((n / q : ℕ) : ℝ) + if (σ j).1 ≤ n % q then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      linarith
    rw [hc]; congr 1; ring
  have hsplit_lhs :
      (∏ b : Fin q, (ascPochhammer ℝ (stepLineVec q (n + 1) b)).eval (w + β b + 1)) =
        ∏ b : Fin q,
          ((if b.1 ≤ n % q then w + β b + 1 else 1) *
            (ascPochhammer ℝ (n / q)).eval
              (w + β b + (if b.1 ≤ n % q then (1 : ℝ) else 0) + 1)) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hstep_succ b]
    by_cases hb : b.1 ≤ n % q
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
        ite_eq_left_iff.mpr fun h ↦ absurd hb h, Hypergeometric.ascPochhammer_eval_succ_left]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb, Nat.add_zero, add_zero, one_mul]
  rw [hsplit_lhs, Finset.prod_mul_distrib, hreidx]
  congr 1
  rw [← Finset.prod_filter (fun b : Fin q ↦ b.1 ≤ n % q) (fun b ↦ w + β b + 1)]

end StepLineHelpers

/-! ### 3. Explicit Step-Line Mixed Piñeiro Recurrence Coefficients -/

section StepLineRecurrenceCoeffs

namespace PineiroParams

/-- Explicit forward recurrence coefficient `b^j_n` (`j : Fin q`, 0-indexed for `1 ≤ j ≤ q`)
for the monic step-line Type-II Piñeiro polynomials. -/
noncomputable def stepRecurrenceFwdCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (j : Fin q) : ℝ :=
  let fr : ℕ := n / p
  let fl : ℕ := n % p
  let r : ℕ := n / q
  let l : ℕ := n % q
  (P.stepPivotConst hq (n + j.1 + 1) / P.stepPivotConst hq n) *
    (∏ i : Fin p,
      ((ascPochhammer ℝ
          (Int.toNat ⌈(((fl : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
          (P.α i + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + 1 + (fr : ℝ))) /
        ((ascPochhammer ℝ
          (Int.toNat ⌈(((fl : ℤ) + (j.1 : ℤ) + 1 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
          (P.α i + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + 1 + (fr : ℝ)))) *
    ∑ k ∈ Finset.univ.filter (j ≤ ·),
      ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < fl),
          (P.α i + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ))) *
        ∏ i : Fin p,
          ((ascPochhammer ℝ fr).eval
            (cyclicParamExt hp P.α (i.1 + fl) + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ))) /
            ((ascPochhammer ℝ (fr + Int.toNat
              ⌈(((fl : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
              (P.α i + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ) + 1))) *
        ((∏ i : Fin q, (P.β i - cyclicParamExt hq P.β (l + 1 + k.1) - (r : ℝ))) /
          ∏ i ∈ (Finset.univ.filter (j ≤ ·)).erase k,
            (cyclicParamExt hq P.β (l + 1 + i.1) - cyclicParamExt hq P.β (l + 1 + k.1)))

/-- Unfolding definition of `stepRecurrenceFwdCoeff`. -/
theorem stepRecurrenceFwdCoeff_def {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (j : Fin q) :
    P.stepRecurrenceFwdCoeff hp hq n j =
      (P.stepPivotConst hq (n + j.1 + 1) / P.stepPivotConst hq n) *
        (∏ i : Fin p,
          ((ascPochhammer ℝ (Int.toNat
              ⌈((((n % p : ℕ) : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
              (P.α i + cyclicParamExt hq P.β (n % q + 1 + j.1) + ((n / q : ℕ) : ℝ) + 1 +
                ((n / p : ℕ) : ℝ))) /
            ((ascPochhammer ℝ (Int.toNat
              ⌈((((n % p : ℕ) : ℤ) + (j.1 : ℤ) + 1 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
              (P.α i + cyclicParamExt hq P.β (n % q + 1 + j.1) + ((n / q : ℕ) : ℝ) + 1 +
                ((n / p : ℕ) : ℝ)))) *
        ∑ k ∈ Finset.univ.filter (j ≤ ·),
          ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n % p),
              (P.α i + cyclicParamExt hq P.β (n % q + 1 + k.1) + ((n / q : ℕ) : ℝ))) *
            ∏ i : Fin p,
              ((ascPochhammer ℝ (n / p)).eval
                (cyclicParamExt hp P.α (i.1 + n % p) + cyclicParamExt hq P.β (n % q + 1 + k.1) +
                  ((n / q : ℕ) : ℝ))) /
                ((ascPochhammer ℝ (n / p + Int.toNat
                  ⌈((((n % p : ℕ) : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
                  (P.α i + cyclicParamExt hq P.β (n % q + 1 + k.1) + ((n / q : ℕ) : ℝ) + 1))) *
            ((∏ i : Fin q, (P.β i - cyclicParamExt hq P.β (n % q + 1 + k.1) - ((n / q : ℕ) : ℝ))) /
              ∏ i ∈ (Finset.univ.filter (j ≤ ·)).erase k,
                (cyclicParamExt hq P.β (n % q + 1 + i.1) -
                  cyclicParamExt hq P.β (n % q + 1 + k.1))) := by
  rfl

/-- Explicit central/diagonal recurrence coefficient `b^0_n` for the monic step-line Type-II
Piñeiro polynomials. -/
noncomputable def stepRecurrenceDiagCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) : ℝ :=
  let fr : ℕ := n / p
  let fl : ℕ := n % p
  let r : ℕ := n / q
  let l : ℕ := n % q
  let gl : Fin p := ⟨fl, Nat.mod_lt n hp⟩
  let hl : Fin q := ⟨l, Nat.mod_lt n hq⟩
  (∏ j : Fin q, (P.α gl + P.β j + (fr : ℝ) + 1) /
      (P.α gl + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + (fr : ℝ) + 1)) *
    (∏ i : Fin p, (P.α i - P.α gl - (fr : ℝ) - 1) /
      (cyclicParamExt hp P.α (fl + i.1) - P.α gl - 1)) +
    ∑ k : Fin p,
      ((P.α gl + P.β hl + (fr : ℝ) + (r : ℝ) + 1) /
        ((cyclicParamExt hp P.α (fl + k.1) + P.β hl + (fr : ℝ) + (r : ℝ)) *
          (P.α gl - cyclicParamExt hp P.α (fl + k.1) + 1))) *
      (∏ j : Fin q, (cyclicParamExt hp P.α (fl + k.1) + P.β j + (fr : ℝ)) /
        (cyclicParamExt hp P.α (fl + k.1) + cyclicParamExt hq P.β (l + 1 + j.1) +
          (fr : ℝ) + (r : ℝ))) *
      ((∏ i : Fin p, (P.α i - cyclicParamExt hp P.α (fl + k.1) - (fr : ℝ))) /
        ∏ i ∈ Finset.univ.erase k,
          (cyclicParamExt hp P.α (fl + i.1) - cyclicParamExt hp P.α (fl + k.1)))

/-- Unfolding definition of `stepRecurrenceDiagCoeff`. -/
theorem stepRecurrenceDiagCoeff_def {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    P.stepRecurrenceDiagCoeff hp hq n =
      (∏ j : Fin q, (P.α ⟨n % p, Nat.mod_lt n hp⟩ + P.β j + ((n / p : ℕ) : ℝ) + 1) /
          (P.α ⟨n % p, Nat.mod_lt n hp⟩ + cyclicParamExt hq P.β (n % q + 1 + j.1) +
            ((n / q : ℕ) : ℝ) + ((n / p : ℕ) : ℝ) + 1)) *
        (∏ i : Fin p, (P.α i - P.α ⟨n % p, Nat.mod_lt n hp⟩ - ((n / p : ℕ) : ℝ) - 1) /
          (cyclicParamExt hp P.α (n % p + i.1) - P.α ⟨n % p, Nat.mod_lt n hp⟩ - 1)) +
        ∑ k : Fin p,
          ((P.α ⟨n % p, Nat.mod_lt n hp⟩ + P.β ⟨n % q, Nat.mod_lt n hq⟩ +
              ((n / p : ℕ) : ℝ) + ((n / q : ℕ) : ℝ) + 1) /
            ((cyclicParamExt hp P.α (n % p + k.1) + P.β ⟨n % q, Nat.mod_lt n hq⟩ +
                ((n / p : ℕ) : ℝ) + ((n / q : ℕ) : ℝ)) *
              (P.α ⟨n % p, Nat.mod_lt n hp⟩ - cyclicParamExt hp P.α (n % p + k.1) + 1))) *
          (∏ j : Fin q, (cyclicParamExt hp P.α (n % p + k.1) + P.β j + ((n / p : ℕ) : ℝ)) /
            (cyclicParamExt hp P.α (n % p + k.1) + cyclicParamExt hq P.β (n % q + 1 + j.1) +
              ((n / p : ℕ) : ℝ) + ((n / q : ℕ) : ℝ))) *
          ((∏ i : Fin p, (P.α i - cyclicParamExt hp P.α (n % p + k.1) - ((n / p : ℕ) : ℝ))) /
            ∏ i ∈ Finset.univ.erase k,
              (cyclicParamExt hp P.α (n % p + i.1) - cyclicParamExt hp P.α (n % p + k.1))) := by
  rfl

/-- Explicit backward recurrence coefficient `b^{-i}_n` (`i : Fin p`, 0-indexed for `1 ≤ i ≤ p`),
defined to be `0` whenever `n < i.1 + 1`. -/
noncomputable def stepRecurrenceBwdCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (i : Fin p) : ℝ :=
  if i.1 + 1 ≤ n then
    let fr : ℕ := n / p
    let fl : ℕ := n % p
    let r : ℕ := n / q
    let l : ℕ := n % q
    (P.stepPivotConst hq (n - (i.1 + 1)) / P.stepPivotConst hq n) *
      (∏ j : Fin q,
        intPochhammer (cyclicParamExt hp P.α (p + fl - 1 - i.1) + P.β j + (fr : ℝ) + (r : ℝ))
            ⌈(((l : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ /
          intPochhammer (cyclicParamExt hp P.α (p + fl - 1 - i.1) + P.β j + (fr : ℝ) + (r : ℝ))
            ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) *
      ∑ k ∈ Finset.univ.filter (i ≤ ·),
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 ≤ l),
            (cyclicParamExt hp P.α (p + fl - 1 - k.1) + P.β j + (fr : ℝ) + 1)⁻¹) *
          (((∏ j : Fin q,
              intPochhammer (cyclicParamExt hp P.α (p + fl - 1 - k.1) + P.β j + (fr : ℝ))
                  ((r : ℤ) + ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) /
                (ascPochhammer ℝ r).eval
                  (cyclicParamExt hp P.α (p + fl - 1 - k.1) +
                    cyclicParamExt hq P.β (l + 1 + j.1) + (fr : ℝ) + 1)) *
              ∏ j : Fin p,
                (P.α j - cyclicParamExt hp P.α (p + fl - 1 - k.1) - (fr : ℝ))) /
            ∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
              (cyclicParamExt hp P.α (p + fl - 1 - j.1) -
                cyclicParamExt hp P.α (p + fl - 1 - k.1)))
  else 0

/-- Vanishing `P.stepRecurrenceBwdCoeff hp hq n i = 0` whenever `n < i.1 + 1`. -/
theorem stepRecurrenceBwdCoeff_of_lt {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {i : Fin p} (hi : n < i.1 + 1) :
    P.stepRecurrenceBwdCoeff hp hq n i = 0 := by
  simp [stepRecurrenceBwdCoeff, Nat.not_le_of_lt hi]

/-- Explicit unfolding of `stepRecurrenceBwdCoeff` when `i.1 + 1 ≤ n`. -/
theorem stepRecurrenceBwdCoeff_of_le {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {i : Fin p} (hi : i.1 + 1 ≤ n) :
    P.stepRecurrenceBwdCoeff hp hq n i =
      (P.stepPivotConst hq (n - (i.1 + 1)) / P.stepPivotConst hq n) *
        (∏ j : Fin q,
          intPochhammer
              (cyclicParamExt hp P.α (p + n % p - 1 - i.1) + P.β j +
                ((n / p : ℕ) : ℝ) + ((n / q : ℕ) : ℝ))
              ⌈((((n % q : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ /
            intPochhammer
              (cyclicParamExt hp P.α (p + n % p - 1 - i.1) + P.β j +
                ((n / p : ℕ) : ℝ) + ((n / q : ℕ) : ℝ))
              ⌈((((n % q : ℕ) : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) *
        ∑ k ∈ Finset.univ.filter (i ≤ ·),
          (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 ≤ n % q),
              (cyclicParamExt hp P.α (p + n % p - 1 - k.1) + P.β j +
                ((n / p : ℕ) : ℝ) + 1)⁻¹) *
            (((∏ j : Fin q,
                intPochhammer
                    (cyclicParamExt hp P.α (p + n % p - 1 - k.1) + P.β j + ((n / p : ℕ) : ℝ))
                    (((n / q : ℕ) : ℤ) +
                      ⌈((((n % q : ℕ) : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) /
                  (ascPochhammer ℝ (n / q)).eval
                    (cyclicParamExt hp P.α (p + n % p - 1 - k.1) +
                      cyclicParamExt hq P.β (n % q + 1 + j.1) + ((n / p : ℕ) : ℝ) + 1)) *
                ∏ j : Fin p,
                  (P.α j - cyclicParamExt hp P.α (p + n % p - 1 - k.1) - ((n / p : ℕ) : ℝ))) /
              ∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
                (cyclicParamExt hp P.α (p + n % p - 1 - j.1) -
                  cyclicParamExt hp P.α (p + n % p - 1 - k.1))) := by
  rw [stepRecurrenceBwdCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

end PineiroParams

end StepLineRecurrenceCoeffs

/-! ### 4. Equivalence with General Recurrence Coefficients and `stepLineRecurrenceMatrix` -/

section StepLineRecurrenceIdentifications

namespace PineiroParams

/-- Agreement of `stepRecurrenceFwdCoeff` with the pivot-rescaled general forward formula
for all `n : ℕ` and `j : Fin q`. -/
theorem stepRecurrenceFwdCoeff_eq_scaled_raw {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (j : Fin q) :
    P.stepRecurrenceFwdCoeff hp hq n j =
      (P.stepPivotConst hq (n + j.1 + 1) / P.stepPivotConst hq n) *
        P.rawRecurrenceFwdCoeff (stepPermFS hp n) (stepPermT hq n)
          (stepLineVec p n) (stepLineVec q (n + 1)) j := by
  let fr : ℕ := n / p
  let fl : ℕ := n % p
  let r : ℕ := n / q
  let l : ℕ := n % q
  let n_vec := stepLineVec p n
  let m_vec := stepLineVec q (n + 1)
  let π_fs := stepPermFS hp n
  let π_t := stepPermT hq n
  have hβ_id : ∀ k : Fin q,
      P.β (π_t k) + (m_vec (π_t k) : ℝ) = cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ) :=
    fun k ↦ stepPermT_stepLineVec_eq_cyclicParamExt_mod hq n k P.β
  have hn_succ : ∀ i : Fin p,
      (n_vec + chainStepVec π_fs (j.1 + 2)) i =
        fr + Int.toNat ⌈(((fl : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉ := fun i ↦ by
    have h := stepLineVec_add_eq_div_add_ceil hp n (j.1 + 2) (by omega) i
    have heq : (((n % p : ℕ) : ℤ) + ((j.1 + 2 : ℕ) : ℤ) - (i.1 : ℤ)) =
        ((fl : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ)) := by
      dsimp only [fl]; simp only [Nat.cast_add, Nat.cast_ofNat]; ring
    rw [heq] at h
    exact h
  have hn_cur : ∀ i : Fin p,
      (n_vec + chainStepVec π_fs (j.1 + 1)) i =
        fr + Int.toNat ⌈(((fl : ℤ) + (j.1 : ℤ) + 1 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉ := fun i ↦ by
    have h := stepLineVec_add_eq_div_add_ceil hp n (j.1 + 1) (by omega) i
    have heq : (((n % p : ℕ) : ℤ) + ((j.1 + 1 : ℕ) : ℤ) - (i.1 : ℤ)) =
        ((fl : ℤ) + (j.1 : ℤ) + 1 - (i.1 : ℤ)) := by
      dsimp only [fl]; simp only [Nat.cast_add, Nat.cast_one]; ring
    rw [heq] at h
    exact h
  have hpre :
      (∏ i : Fin p,
          ((ascPochhammer ℝ ((n_vec + chainStepVec π_fs (j.1 + 2)) i)).eval
              (P.α i + P.β (π_t j) + (m_vec (π_t j) : ℝ) + 1)) /
            ((ascPochhammer ℝ ((n_vec + chainStepVec π_fs (j.1 + 1)) i)).eval
              (P.α i + P.β (π_t j) + (m_vec (π_t j) : ℝ) + 1))) =
        ∏ i : Fin p,
          ((ascPochhammer ℝ (Int.toNat
              ⌈(((fl : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
              (P.α i + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + 1 + (fr : ℝ))) /
            ((ascPochhammer ℝ (Int.toNat
              ⌈(((fl : ℤ) + (j.1 : ℤ) + 1 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
              (P.α i + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + 1 + (fr : ℝ))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have harg : P.α i + P.β (π_t j) + (m_vec (π_t j) : ℝ) + 1 =
        P.α i + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + 1 := by
      linarith [hβ_id j]
    let u : ℝ := P.α i + cyclicParamExt hq P.β (l + 1 + j.1) + (r : ℝ) + 1
    have hu_pos : 0 < u := by
      have hge := cyclicParamExt_ge hq P.β (l + 1 + j.1)
      linarith [P.neg_one_lt_add i ⟨(l + 1 + j.1) % q, Nat.mod_lt _ hq⟩,
        Nat.cast_nonneg (α := ℝ) r]
    have hfr_ne : (ascPochhammer ℝ fr).eval u ≠ 0 := (ascPochhammer_eval_pos_of_pos hu_pos fr).ne'
    rw [harg, hn_succ i, hn_cur i, Hypergeometric.ascPochhammer_eval_add,
      Hypergeometric.ascPochhammer_eval_add, mul_div_mul_left _ _ hfr_ne]
  have hsum :
      (∑ k ∈ Finset.univ.filter (j ≤ ·),
        (∏ i : Fin p,
          ((ascPochhammer ℝ (n_vec i)).eval (P.α i + P.β (π_t k) + (m_vec (π_t k) : ℝ))) /
            ((ascPochhammer ℝ ((n_vec + chainStepVec π_fs (j.1 + 2)) i)).eval
              (P.α i + P.β (π_t k) + (m_vec (π_t k) : ℝ) + 1))) *
          ((∏ i : Fin q, (P.β (π_t i) - P.β (π_t k) - (m_vec (π_t k) : ℝ))) /
            (∏ i ∈ (Finset.univ.filter (j ≤ ·)).erase k,
              (P.β (π_t i) - P.β (π_t k) - (m_vec (π_t k) : ℝ) + (m_vec (π_t i) : ℝ))))) =
        ∑ k ∈ Finset.univ.filter (j ≤ ·),
          ((∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < fl),
              (P.α i + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ))) *
            ∏ i : Fin p,
              ((ascPochhammer ℝ fr).eval
                (cyclicParamExt hp P.α (i.1 + fl) + cyclicParamExt hq P.β (l + 1 + k.1) +
                  (r : ℝ))) /
                ((ascPochhammer ℝ (fr + Int.toNat
                  ⌈(((fl : ℤ) + (j.1 : ℤ) + 2 - (i.1 : ℤ) : ℤ) : ℝ) / (p : ℝ)⌉)).eval
                  (P.α i + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ) + 1))) *
            ((∏ i : Fin q, (P.β i - cyclicParamExt hq P.β (l + 1 + k.1) - (r : ℝ))) /
              ∏ i ∈ (Finset.univ.filter (j ≤ ·)).erase k,
                (cyclicParamExt hq P.β (l + 1 + i.1) - cyclicParamExt hq P.β (l + 1 + k.1))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    · rw [Finset.prod_div_distrib, Finset.prod_div_distrib, ← mul_div_assoc]
      congr 1
      · have hnum := prod_stepLineVec_ascPochhammer_shift hp P.α n
          (cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ))
        have hnum' :
            (∏ i : Fin p, (ascPochhammer ℝ (n_vec i)).eval
                (P.α i + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ))) =
              (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < fl),
                  (P.α i + cyclicParamExt hq P.β (l + 1 + k.1) + (r : ℝ))) *
                ∏ i : Fin p, (ascPochhammer ℝ fr).eval
                  (cyclicParamExt hp P.α (i.1 + fl) + cyclicParamExt hq P.β (l + 1 + k.1) +
                    (r : ℝ)) := by
          simpa only [add_assoc] using hnum
        refine Eq.trans ?_ hnum'
        exact Finset.prod_congr rfl fun i _ ↦ by congr 1; linarith [hβ_id k]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hn_succ i]; congr 1; linarith [hβ_id k]
    · congr 1
      · rw [← Equiv.prod_comp π_t (fun i ↦ P.β i - cyclicParamExt hq P.β (l + 1 + k.1) - (r : ℝ))]
        refine Finset.prod_congr rfl fun i _ ↦ by linarith [hβ_id k]
      · refine Finset.prod_congr rfl fun i _ ↦ by linarith [hβ_id i, hβ_id k]
  rw [stepRecurrenceFwdCoeff_def, rawRecurrenceFwdCoeff_def, mul_assoc]
  congr 1
  exact (congrArg₂ (· * ·) hpre hsum).symm

/-- Agreement of `stepRecurrenceDiagCoeff` with the general diagonal formula for all `n : ℕ`. -/
theorem stepRecurrenceDiagCoeff_eq_raw {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    P.stepRecurrenceDiagCoeff hp hq n =
      P.rawRecurrenceDiagCoeff hp hq (stepPermFS hp n) (stepPermFT hq n)
        (stepLineVec p n) (stepLineVec q (n + 1)) := by
  have hg0 : stepPermFS hp n ⟨0, hp⟩ = ⟨n % p, Nat.mod_lt n hp⟩ := by
    apply Fin.ext; rw [val_stepPermFS, Nat.add_zero]
  have hh0 : stepPermFT hq n ⟨0, hq⟩ = ⟨n % q, Nat.mod_lt n hq⟩ := by
    apply Fin.ext; rw [stepPermFT_def, val_stepPermS, Nat.sub_zero]
    have hq1 : n % q < q := Nat.mod_lt n hq
    have hn_eq : n = (n / q) * q + n % q := by rw [mul_comm]; exact (Nat.div_add_mod n q).symm
    rcases lt_or_ge (n % q + 1) q with hlt | hge
    · have hmod1 : (n + 1) % q = n % q + 1 := by
        rw [show n + 1 = (n / q) * q + (n % q + 1) by omega, Nat.add_mod, Nat.mul_mod_left,
          zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod1, show n % q + 1 + q - 1 = 1 * q + n % q by omega,
        Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hq1]
    · have hwrap : n % q + 1 = q := by omega
      have hmod1 : (n + 1) % q = 0 := by
        rw [show n + 1 = (n / q + 1) * q by linarith, Nat.mul_mod_left]
      rw [hmod1, zero_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only; omega
  have hn_g0 : (stepLineVec p n ⟨n % p, Nat.mod_lt n hp⟩ : ℝ) = ((n / p : ℕ) : ℝ) := by
    rw [stepLineVec_diag hp n]
  have hm_h0 : (stepLineVec q (n + 1) ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) = ((n / q : ℕ) : ℝ) + 1 := by
    rw [stepLineVec_diag_succ hq n]; push_cast; ring
  have hα_id : ∀ k : Fin p,
      P.α (stepPermFS hp n k) + (stepLineVec p n (stepPermFS hp n k) : ℝ) =
        cyclicParamExt hp P.α (n % p + k.1) + ((n / p : ℕ) : ℝ) :=
    fun k ↦ stepPermFS_stepLineVec_eq_cyclicParamExt_mod hp n k P.α
  have hβ_id : ∀ j : Fin q,
      P.β (stepPermT hq n j) + (stepLineVec q (n + 1) (stepPermT hq n j) : ℝ) =
        cyclicParamExt hq P.β (n % q + 1 + j.1) + ((n / q : ℕ) : ℝ) :=
    fun j ↦ stepPermT_stepLineVec_eq_cyclicParamExt_mod hq n j P.β
  rw [stepRecurrenceDiagCoeff_def, rawRecurrenceDiagCoeff_def, hg0, hh0, hn_g0, hm_h0]
  congr 1
  · congr 1
    · rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      congr 1
      rw [← Equiv.prod_comp (stepPermT hq n) (fun j ↦ P.α ⟨n % p, Nat.mod_lt n hp⟩ + P.β j +
        ((n / p : ℕ) : ℝ) + (stepLineVec q (n + 1) j : ℝ) + 1)]
      refine Finset.prod_congr rfl fun j _ ↦ by linarith [hβ_id j]
    · rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      congr 1
      rw [← Equiv.prod_comp (stepPermFS hp n) (fun i ↦ P.α i - P.α ⟨n % p, Nat.mod_lt n hp⟩ -
        ((n / p : ℕ) : ℝ) + (stepLineVec p n i : ℝ) - 1)]
      refine Finset.prod_congr rfl fun i _ ↦ by linarith [hα_id i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    · congr 1
      · congr 1
        · ring
        · congr 1 <;> linarith [hα_id k]
      · rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ by linarith [hα_id k]
        · rw [← Equiv.prod_comp (stepPermT hq n) (fun j ↦ P.α (stepPermFS hp n k) + P.β j +
              (stepLineVec p n (stepPermFS hp n k) : ℝ) + (stepLineVec q (n + 1) j : ℝ))]
          refine Finset.prod_congr rfl fun j _ ↦ by linarith [hα_id k, hβ_id j]
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ by linarith [hα_id k]
      · refine Finset.prod_congr rfl fun i _ ↦ by linarith [hα_id i, hα_id k]

/-- Agreement of `stepRecurrenceBwdCoeff` with the pivot-rescaled general backward formula
whenever `i.1 + 1 ≤ n`. -/
theorem stepRecurrenceBwdCoeff_eq_scaled_raw {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {i : Fin p} (hi : i.1 + 1 ≤ n) :
    P.stepRecurrenceBwdCoeff hp hq n i =
      (P.stepPivotConst hq (n - (i.1 + 1)) / P.stepPivotConst hq n) *
        P.rawRecurrenceBwdCoeff (stepPermS hp n) (stepPermFT hq n)
          (stepLineVec p n) (stepLineVec q (n + 1)) i := by
  let fr : ℕ := n / p
  let fl : ℕ := n % p
  let r : ℕ := n / q
  let l : ℕ := n % q
  let n_vec := stepLineVec p n
  let m_vec := stepLineVec q (n + 1)
  let π_s := stepPermS hp n
  let π_ft := stepPermFT hq n
  have hα_id : ∀ k : Fin p,
      P.α (π_s k) + (n_vec (π_s k) : ℝ) =
        cyclicParamExt hp P.α (p + fl - 1 - k.1) + (fr : ℝ) :=
    fun k ↦ stepPermS_stepLineVec_eq_cyclicParamExt_mod hp n k P.α
  have hm_sub1 : ∀ j : Fin q,
      ((m_vec - chainStepVec π_ft (i.1 + 1)) j : ℤ) =
        (r : ℤ) + ⌈(((l : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ := fun j ↦ by
    have h := stepLineVec_sub_chainStepVec_stepPermFT_coe_eq_ceil hq (by omega : i.1 + 1 ≤ n + 1) j
    have heq : (((n % q : ℕ) : ℤ) + 1 - ((i.1 + 1 : ℕ) : ℤ) - (j.1 : ℤ)) =
        ((l : ℤ) - (i.1 : ℤ) - (j.1 : ℤ)) := by
      dsimp only [l]; simp only [Nat.cast_add, Nat.cast_one]; ring
    rw [heq] at h
    exact h
  have hm_sub2 : ∀ j : Fin q,
      ((m_vec - chainStepVec π_ft (i.1 + 2)) j : ℤ) =
        (r : ℤ) + ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ := fun j ↦ by
    have h := stepLineVec_sub_chainStepVec_stepPermFT_coe_eq_ceil hq (by omega : i.1 + 2 ≤ n + 1) j
    have heq : (((n % q : ℕ) : ℤ) + 1 - ((i.1 + 2 : ℕ) : ℤ) - (j.1 : ℤ)) =
        ((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ)) := by
      dsimp only [l]; simp only [Nat.cast_add, Nat.cast_ofNat]; ring
    rw [heq] at h
    exact h
  have hni_pos : 1 ≤ n_vec (π_s i) := by
    have h1 := chainStepVec_stepPermS_le hp hi (π_s i)
    have hstep : chainStepVec π_s (i.1 + 1) (π_s i) = 1 := by
      rw [chainStepVec_apply_of_pos hp, Equiv.symm_apply_apply]
      rcases eq_or_lt_of_le (show i.1 + 1 ≤ p from i.2) with hwrap | hlt
      · rw [hwrap, Nat.div_self hp, Nat.mod_self, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
      · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add,
          ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self i.1) h]
    exact hstep ▸ h1
  have hpre :
      (∏ j : Fin q,
          intPochhammer (cyclicParamExt hp P.α (p + fl - 1 - i.1) + P.β j + (fr : ℝ) + (r : ℝ))
              ⌈(((l : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ /
            intPochhammer (cyclicParamExt hp P.α (p + fl - 1 - i.1) + P.β j + (fr : ℝ) + (r : ℝ))
              ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) =
        ∏ j : Fin q,
          ((ascPochhammer ℝ ((m_vec - chainStepVec π_ft (i.1 + 1)) j)).eval
              (P.α (π_s i) + P.β j + (n_vec (π_s i) : ℝ))) /
            ((ascPochhammer ℝ ((m_vec - chainStepVec π_ft (i.1 + 2)) j)).eval
              (P.α (π_s i) + P.β j + (n_vec (π_s i) : ℝ))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    let u : ℝ := P.α (π_s i) + P.β j + (n_vec (π_s i) : ℝ)
    have hu_eq : cyclicParamExt hp P.α (p + fl - 1 - i.1) + P.β j + (fr : ℝ) = u := by
      linarith [hα_id i]
    have hu_pos : 0 < u := by
      have hn_ge : (1 : ℝ) ≤ (n_vec (π_s i) : ℝ) := by exact_mod_cast hni_pos
      linarith [P.neg_one_lt_add (π_s i) j]
    have hm1_nn : 0 ≤ (r : ℤ) + ⌈(((l : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ := by
      rw [← hm_sub1 j]; exact Int.natCast_nonneg _
    have hm2_nn : 0 ≤ (r : ℤ) + ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉ := by
      rw [← hm_sub2 j]; exact Int.natCast_nonneg _
    have hm1_toNat : ((r : ℤ) +
        ⌈(((l : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉).toNat =
        (m_vec - chainStepVec π_ft (i.1 + 1)) j := by
      rw [← hm_sub1 j, Int.toNat_natCast]
    have hm2_toNat : ((r : ℤ) +
        ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉).toNat =
        (m_vec - chainStepVec π_ft (i.1 + 2)) j := by
      rw [← hm_sub2 j, Int.toNat_natCast]
    have hr_ne : (ascPochhammer ℝ r).eval u ≠ 0 := (ascPochhammer_eval_pos_of_pos hu_pos r).ne'
    rw [hu_eq, intPochhammer_add_natCast_of_pos hu_pos r hm1_nn,
      intPochhammer_add_natCast_of_pos hu_pos r hm2_nn, hm1_toNat, hm2_toNat,
      div_div_div_cancel_right₀ hr_ne]
  have hsum :
      (∑ k ∈ Finset.univ.filter (i ≤ ·),
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 ≤ l),
            (cyclicParamExt hp P.α (p + fl - 1 - k.1) + P.β j + (fr : ℝ) + 1)⁻¹) *
          (((∏ j : Fin q,
              intPochhammer (cyclicParamExt hp P.α (p + fl - 1 - k.1) + P.β j + (fr : ℝ))
                  ((r : ℤ) + ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) /
                (ascPochhammer ℝ r).eval
                  (cyclicParamExt hp P.α (p + fl - 1 - k.1) +
                    cyclicParamExt hq P.β (l + 1 + j.1) + (fr : ℝ) + 1)) *
              ∏ j : Fin p,
                (P.α j - cyclicParamExt hp P.α (p + fl - 1 - k.1) - (fr : ℝ))) /
            ∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
              (cyclicParamExt hp P.α (p + fl - 1 - j.1) -
                cyclicParamExt hp P.α (p + fl - 1 - k.1)))) =
        ∑ k ∈ Finset.univ.filter (i ≤ ·),
          (∏ j : Fin q,
            ((ascPochhammer ℝ ((m_vec - chainStepVec π_ft (i.1 + 2)) j)).eval
                (P.α (π_s k) + P.β j + (n_vec (π_s k) : ℝ))) /
              ((ascPochhammer ℝ (m_vec j)).eval
                (P.α (π_s k) + P.β j + (n_vec (π_s k) : ℝ) + 1))) *
            ((∏ j : Fin p, (P.α (π_s j) - P.α (π_s k) - (n_vec (π_s k) : ℝ))) /
              (∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
                (P.α (π_s j) - P.α (π_s k) - (n_vec (π_s k) : ℝ) + (n_vec (π_s j) : ℝ)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let w : ℝ := P.α (π_s k) + (n_vec (π_s k) : ℝ)
    have hw_eq : cyclicParamExt hp P.α (p + fl - 1 - k.1) + (fr : ℝ) = w := (hα_id k).symm
    have hq_prod :
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 ≤ l), (w + P.β j + 1)⁻¹) *
          (∏ j : Fin q,
            intPochhammer (w + P.β j)
                ((r : ℤ) + ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉) /
              (ascPochhammer ℝ r).eval (w + cyclicParamExt hq P.β (l + 1 + j.1) + 1)) =
          ∏ j : Fin q,
            ((ascPochhammer ℝ ((m_vec - chainStepVec π_ft (i.1 + 2)) j)).eval (w + P.β j)) /
              ((ascPochhammer ℝ (m_vec j)).eval (w + P.β j + 1)) := by
      have hnum : (∏ j : Fin q, intPochhammer (w + P.β j)
              ((r : ℤ) + ⌈(((l : ℤ) - 1 - (i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / (q : ℝ)⌉)) =
          ∏ j : Fin q, (ascPochhammer ℝ ((m_vec - chainStepVec π_ft (i.1 + 2)) j)).eval
            (w + P.β j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← hm_sub2 j, intPochhammer_natCast]
      have hden := prod_stepLineVec_succ_ascPochhammer_shift hq P.β n w
      rw [Finset.prod_div_distrib, hnum, Finset.prod_div_distrib, Finset.prod_inv_distrib,
        inv_mul_eq_div, div_div, mul_comm (∏ j : Fin q, _)]
      congr 1
      exact hden.symm
    have hα_num :
        (∏ j : Fin p, (P.α j - w)) = ∏ j : Fin p, (P.α (π_s j) - w) :=
      (Equiv.prod_comp π_s (fun j ↦ P.α j - w)).symm
    have hα_den :
        (∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
            (cyclicParamExt hp P.α (p + fl - 1 - j.1) -
              cyclicParamExt hp P.α (p + fl - 1 - k.1))) =
          ∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
            (P.α (π_s j) - P.α (π_s k) - (n_vec (π_s k) : ℝ) + (n_vec (π_s j) : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by linarith [hα_id j, hα_id k]
    simp_rw [show ∀ j : Fin q,
        cyclicParamExt hp P.α (p + fl - 1 - k.1) + P.β j + (fr : ℝ) + 1 = w + P.β j + 1 by
      intro j; linarith [hw_eq]]
    simp_rw [show ∀ j : Fin q,
        cyclicParamExt hp P.α (p + fl - 1 - k.1) + P.β j + (fr : ℝ) = w + P.β j by
      intro j; linarith [hw_eq]]
    simp_rw [show ∀ j : Fin q,
        cyclicParamExt hp P.α (p + fl - 1 - k.1) + cyclicParamExt hq P.β (l + 1 + j.1) +
          (fr : ℝ) + 1 = w + cyclicParamExt hq P.β (l + 1 + j.1) + 1 by
      intro j; linarith [hw_eq]]
    simp_rw [show ∀ j : Fin p,
        P.α j - cyclicParamExt hp P.α (p + fl - 1 - k.1) - (fr : ℝ) = P.α j - w by
      intro j; linarith [hw_eq]]
    rw [mul_div_assoc', ← mul_assoc, hq_prod, hα_num, hα_den, mul_div_assoc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1 <;> congr 1 <;> dsimp only [w] <;> ring
    · congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [w]; ring
  rw [stepRecurrenceBwdCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
    rawRecurrenceBwdCoeff_def, mul_assoc]
  congr 1
  rw [hpre, hsum]

private lemma stepLineRecurrenceMatrix_eq_pivot_ratio_mul_raw_quot {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n N' : ℕ) :
    stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n N' =
      (P.stepPivotConst hq N' / P.stepPivotConst hq n) *
        ((∫ x in P.weightSystem.Δ,
            x * typeILinearForm P.weightSystem.u
                (P.rawTypeIPoly (stepLineVec p (N' + 1)) (stepLineVec q N')) x *
              typeIILinearForm P.weightSystem.v
                (P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))) x
              ∂P.weightSystem.w) /
          (∫ x in P.weightSystem.Δ,
            typeILinearForm P.weightSystem.u
                (P.rawTypeIPoly (stepLineVec p (N' + 1)) (stepLineVec q N')) x *
              typeIILinearForm P.weightSystem.v
                (P.rawTypeIIPoly (stepLineVec p N') (stepLineVec q (N' + 1))) x
              ∂P.weightSystem.w)) := by
  have hA_eq :
      P.rawTypeIPoly (stepLineVec p (N' + 1)) (stepLineVec q N') =
        (P.stepTypeINormConst hq N')⁻¹ • P.stepTypeIPoly hq N' := by
    rw [stepTypeIPoly_def, smul_smul,
      inv_mul_cancel₀ (P.stepTypeINormConst_ne_zero hq N'), one_smul]
  have hBn_eq := P.rawTypeIIPoly_stepLine_eq_stepPivotConst_smul hq n
  have hBN_eq := P.rawTypeIIPoly_stepLine_eq_stepPivotConst_smul hq N'
  have hA_step : typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq N') =
      stepLineTypeIForm P.admissibleATMeasure hp hq N' := by
    funext x; rw [stepLineTypeIForm_def, P.stepTypeIPoly_eq_stepLineTypeIPoly hp hq N']
  have hBn_step : typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) =
      stepLineTypeIIForm P.admissibleATMeasure hp hq n := by
    funext x; rw [stepLineTypeIIForm_def, P.stepTypeIIPoly_eq_stepLineTypeIIPoly hp hq n]
  have hBN_step : typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq N') =
      stepLineTypeIIForm P.admissibleATMeasure hp hq N' := by
    funext x; rw [stepLineTypeIIForm_def, P.stepTypeIIPoly_eq_stepLineTypeIIPoly hp hq N']
  have hnum_eq :
      (∫ x in P.weightSystem.Δ,
          x * typeILinearForm P.weightSystem.u
              (P.rawTypeIPoly (stepLineVec p (N' + 1)) (stepLineVec q N')) x *
            typeIILinearForm P.weightSystem.v
              (P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))) x
            ∂P.weightSystem.w) =
        ((P.stepTypeINormConst hq N')⁻¹ * P.stepPivotConst hq n) *
          stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n N' := by
    rw [hA_eq, hBn_eq]
    have hfun :
        (fun x : ℝ ↦
            x * typeILinearForm P.weightSystem.u
                ((P.stepTypeINormConst hq N')⁻¹ • P.stepTypeIPoly hq N') x *
              typeIILinearForm P.weightSystem.v
                (P.stepPivotConst hq n • P.stepTypeIIPoly hq n) x) =
          fun x : ℝ ↦ ((P.stepTypeINormConst hq N')⁻¹ * P.stepPivotConst hq n) *
            (x * stepLineTypeIForm P.admissibleATMeasure hp hq N' x *
              stepLineTypeIIForm P.admissibleATMeasure hp hq n x) := by
      ext x; rw [typeILinearForm_smul, typeIILinearForm_smul, hA_step, hBn_step]; ring
    rw [hfun, integral_const_mul, stepLineRecurrenceMatrix_apply]
  have hden_eq :
      (∫ x in P.weightSystem.Δ,
          typeILinearForm P.weightSystem.u
              (P.rawTypeIPoly (stepLineVec p (N' + 1)) (stepLineVec q N')) x *
            typeIILinearForm P.weightSystem.v
              (P.rawTypeIIPoly (stepLineVec p N') (stepLineVec q (N' + 1))) x
            ∂P.weightSystem.w) =
        (P.stepTypeINormConst hq N')⁻¹ * P.stepPivotConst hq N' := by
    rw [hA_eq, hBN_eq]
    have hfun :
        (fun x : ℝ ↦
            typeILinearForm P.weightSystem.u
                ((P.stepTypeINormConst hq N')⁻¹ • P.stepTypeIPoly hq N') x *
              typeIILinearForm P.weightSystem.v
                (P.stepPivotConst hq N' • P.stepTypeIIPoly hq N') x) =
          fun x : ℝ ↦ ((P.stepTypeINormConst hq N')⁻¹ * P.stepPivotConst hq N') *
            (stepLineTypeIForm P.admissibleATMeasure hp hq N' x *
              stepLineTypeIIForm P.admissibleATMeasure hp hq N' x) := by
      ext x; rw [typeILinearForm_smul, typeIILinearForm_smul, hA_step, hBN_step]; ring
    rw [hfun, integral_const_mul, stepLine_biorthogonality P.admissibleATMeasure hp hq N' N',
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  rw [hnum_eq, hden_eq]
  have hcA_ne : P.stepTypeINormConst hq N' ≠ 0 := P.stepTypeINormConst_ne_zero hq N'
  have hkn_ne : P.stepPivotConst hq n ≠ 0 := P.stepPivotConst_ne_zero hq n
  have hkN_ne : P.stepPivotConst hq N' ≠ 0 := P.stepPivotConst_ne_zero hq N'
  field_simp [hcA_ne, hkn_ne, hkN_ne]

/-- Forward recurrence entry identity
`T_{n, n + j + 1} = P.stepRecurrenceFwdCoeff hp hq n j` for all `n : ℕ` and `j : Fin q`. -/
theorem stepLineRecurrenceMatrix_fwd_eq_stepRecurrenceFwdCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (j : Fin q) :
    stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n (n + j.1 + 1) =
      P.stepRecurrenceFwdCoeff hp hq n j := by
  let N' := n + j.1 + 1
  have hnm :
      multiIndexModulus (stepLineVec q (n + 1)) = multiIndexModulus (stepLineVec p n) + 1 := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  have hraw := P.rawRecurrenceFwdCoeff_eq_integral_div hp hq (stepPermFS hp n) (stepPermT hq n)
    hnm j
  have hn_adj : stepLineVec p n + chainStepVec (stepPermFS hp n) (j.1 + 2) =
      stepLineVec p (N' + 1) := by
    rw [stepLineVec_add_chainStepVec_stepPermFS hp n (j.1 + 2)]; congr 1
  have hm_adj : stepLineVec q (n + 1) + chainStepVec (stepPermT hq n) j.1 = stepLineVec q N' := by
    rw [stepLineVec_add_chainStepVec_stepPermT hq n j.1]; congr 1; omega
  have hn_fwd : stepLineVec p n + chainStepVec (stepPermFS hp n) (j.1 + 1) = stepLineVec p N' := by
    rw [stepLineVec_add_chainStepVec_stepPermFS hp n (j.1 + 1)]; congr 1
  have hm_fwd : stepLineVec q (n + 1) + chainStepVec (stepPermT hq n) (j.1 + 1) =
      stepLineVec q (N' + 1) := by
    rw [stepLineVec_add_chainStepVec_stepPermT hq n (j.1 + 1)]; congr 1; omega
  rw [hn_adj, hm_adj, hn_fwd, hm_fwd] at hraw
  rw [P.stepRecurrenceFwdCoeff_eq_scaled_raw hp hq n j, ← hraw]
  exact P.stepLineRecurrenceMatrix_eq_pivot_ratio_mul_raw_quot hp hq n N'

/-- Unit top superdiagonal `P.stepRecurrenceFwdCoeff hp hq n ⟨q - 1, _⟩ = 1` (`b^q_n = 1`) for all
`n : ℕ`. -/
theorem stepRecurrenceFwdCoeff_top_eq_one {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    P.stepRecurrenceFwdCoeff hp hq n ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ = 1 := by
  rw [← P.stepLineRecurrenceMatrix_fwd_eq_stepRecurrenceFwdCoeff hp hq n
    ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩]
  have hadd : n + (⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ : Fin q).1 + 1 = n + q := by
    dsimp only; omega
  rw [hadd]
  exact stepLineRecurrenceMatrix_superdiag_eq_one P.admissibleATMeasure hp hq n

/-- Diagonal recurrence entry identity
`T_{n, n} = P.stepRecurrenceDiagCoeff hp hq n` for all `n : ℕ`. -/
theorem stepLineRecurrenceMatrix_diag_eq_stepRecurrenceDiagCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n n =
      P.stepRecurrenceDiagCoeff hp hq n := by
  have hnm :
      multiIndexModulus (stepLineVec q (n + 1)) = multiIndexModulus (stepLineVec p n) + 1 := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  have hm1 : chainStepVec (stepPermFT hq n) 1 ≤ stepLineVec q (n + 1) :=
    chainStepVec_stepPermS_le hq (by omega)
  have hraw := P.rawRecurrenceDiagCoeff_eq_integral_div hp hq (stepPermFS hp n) (stepPermFT hq n)
    hnm hm1
  have hn_diag : stepLineVec p n + chainStepVec (stepPermFS hp n) 1 = stepLineVec p (n + 1) :=
    stepLineVec_add_chainStepVec_stepPermFS hp n 1
  have hm_diag : stepLineVec q (n + 1) - chainStepVec (stepPermFT hq n) 1 = stepLineVec q n :=
    stepLineVec_sub_chainStepVec_stepPermFT hq (by omega)
  rw [hn_diag, hm_diag] at hraw
  rw [stepRecurrenceDiagCoeff_eq_raw, ← hraw]
  have hq_id := P.stepLineRecurrenceMatrix_eq_pivot_ratio_mul_raw_quot hp hq n n
  rwa [div_self (P.stepPivotConst_ne_zero hq n), one_mul] at hq_id

/-- Backward recurrence entry identity
`T_{n, n - (i + 1)} = P.stepRecurrenceBwdCoeff hp hq n i` whenever `i.1 + 1 ≤ n`. -/
theorem stepLineRecurrenceMatrix_bwd_eq_stepRecurrenceBwdCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {i : Fin p} (hi : i.1 + 1 ≤ n) :
    stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n (n - (i.1 + 1)) =
      P.stepRecurrenceBwdCoeff hp hq n i := by
  let N' := n - (i.1 + 1)
  have hnm :
      multiIndexModulus (stepLineVec q (n + 1)) = multiIndexModulus (stepLineVec p n) + 1 := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  have hs_le : chainStepVec (stepPermS hp n) (i.1 + 1) ≤ stepLineVec p n :=
    chainStepVec_stepPermS_le hp hi
  have hft_le : chainStepVec (stepPermFT hq n) (i.1 + 2) ≤ stepLineVec q (n + 1) :=
    chainStepVec_stepPermS_le hq (by omega)
  have hraw := P.rawRecurrenceBwdCoeff_eq_integral_div hp hq (stepPermS hp n) (stepPermFT hq n)
    hnm i hs_le hft_le
  have hn_adj : stepLineVec p n - chainStepVec (stepPermS hp n) i.1 = stepLineVec p (N' + 1) := by
    rw [stepLineVec_sub_chainStepVec_stepPermS hp (by omega)]; congr 1; omega
  have hm_adj : stepLineVec q (n + 1) - chainStepVec (stepPermFT hq n) (i.1 + 2) =
      stepLineVec q N' := by
    rw [stepLineVec_sub_chainStepVec_stepPermFT hq (by omega)]; congr 1; omega
  have hn_bwd : stepLineVec p n - chainStepVec (stepPermS hp n) (i.1 + 1) = stepLineVec p N' :=
    stepLineVec_sub_chainStepVec_stepPermS hp hi
  have hm_bwd : stepLineVec q (n + 1) - chainStepVec (stepPermFT hq n) (i.1 + 1) =
      stepLineVec q (N' + 1) := by
    rw [stepLineVec_sub_chainStepVec_stepPermFT hq (by omega)]; congr 1; omega
  rw [hn_adj, hm_adj, hn_bwd, hm_bwd] at hraw
  rw [P.stepRecurrenceBwdCoeff_eq_scaled_raw hp hq hi, ← hraw]
  exact P.stepLineRecurrenceMatrix_eq_pivot_ratio_mul_raw_quot hp hq n N'

private lemma sum_Icc_split_stepLine {α : Type*} [AddCommMonoid α] (p q n : ℕ) (f : ℕ → α) :
    (∑ m ∈ Finset.Icc (n - p) (n + q), f m) =
      (∑ j : Fin q, f (n + j.1 + 1)) + f n +
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n), f (n - (i.1 + 1)) := by
  have hsplit : Finset.Icc (n - p) (n + q) =
      (Finset.univ.image (fun j : Fin q ↦ n + j.1 + 1)) ∪
        ({n} ∪ ((Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n)).image
          (fun i : Fin p ↦ n - (i.1 + 1)))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_filter]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · right; right
        refine ⟨⟨n - m - 1, by omega⟩, by dsimp only; omega, ?_⟩
        dsimp only; omega
      · right; left; rfl
      · left
        exact ⟨⟨m - n - 1, by omega⟩, by dsimp only; omega⟩
    · rintro (⟨j, rfl⟩ | rfl | ⟨i, hi, rfl⟩) <;> omega
  have hd_fwd_inj : Function.Injective (fun j : Fin q ↦ n + j.1 + 1) := by
    intro j₁ j₂ h
    dsimp only at h
    exact Fin.ext (by omega)
  have hd_bwd_inj : ∀ i₁ ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n),
      ∀ i₂ ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n),
      n - (i₁.1 + 1) = n - (i₂.1 + 1) → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by omega)
  have hdisj1 : Disjoint (Finset.univ.image (fun j : Fin q ↦ n + j.1 + 1))
      ({n} ∪ (Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n)).image
        (fun i : Fin p ↦ n - (i.1 + 1))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm1
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hm2
    rcases hm2 with h | ⟨i, _, hi⟩ <;> omega
  have hdisj2 : Disjoint ({n} : Finset ℕ)
      ((Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n)).image
        (fun i : Fin p ↦ n - (i.1 + 1))) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨i, hi, heq⟩
    have := (Finset.mem_filter.mp hi).2
    omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ hd_fwd_inj h), Finset.sum_image hd_bwd_inj, add_assoc]

private lemma sum_Icc_split_typeI {α : Type*} [AddCommMonoid α] (p q m : ℕ) (f : ℕ → α) :
    (∑ n ∈ Finset.Icc (m - q) (m + p), f n) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 + 1 ≤ m), f (m - (j.1 + 1))) + f m +
        ∑ i : Fin p, f (m + i.1 + 1) := by
  have h := sum_Icc_split_stepLine q p m f
  rw [h]; abel

/-- Explicit `(p + q + 1)`-term step-line Type-II mixed Piñeiro recurrence relation valid for ALL
`n : ℕ` (both boundary rows `0 ≤ n < p` where `stepRecurrenceBwdCoeff hp hq n i = 0` for
`n < i + 1` and interior rows `p ≤ n`), asserting both the linear-form and polynomial-vector
identities. -/
theorem stepTypeIIPoly_recurrence {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (∀ x : ℝ, x * typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x =
      ∑ j : Fin q, P.stepRecurrenceFwdCoeff hp hq n j *
          typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n + j.1 + 1)) x +
        P.stepRecurrenceDiagCoeff hp hq n *
          typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x +
        ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq n i *
          typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x) ∧
    ((fun r : Fin q ↦ Polynomial.X * P.stepTypeIIPoly hq n r) =
      ∑ j : Fin q, P.stepRecurrenceFwdCoeff hp hq n j • P.stepTypeIIPoly hq (n + j.1 + 1) +
        P.stepRecurrenceDiagCoeff hp hq n • P.stepTypeIIPoly hq n +
        ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq n i • P.stepTypeIIPoly hq (n - (i.1 + 1))) := by
  have hform : ∀ x : ℝ, x * typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x =
      ∑ j : Fin q, P.stepRecurrenceFwdCoeff hp hq n j *
          typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n + j.1 + 1)) x +
        P.stepRecurrenceDiagCoeff hp hq n *
          typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x +
        ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq n i *
          typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x := by
    intro x
    have hrec := stepLine_recurrence_typeII P.admissibleATMeasure hp hq n x
    have hB_eq : ∀ k : ℕ, stepLineTypeIIForm P.admissibleATMeasure hp hq k x =
        typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq k) x := fun k ↦ by
      rw [stepLineTypeIIForm_def, P.stepTypeIIPoly_eq_stepLineTypeIIPoly hp hq k]
    rw [hB_eq n, sum_Icc_split_stepLine] at hrec
    simp_rw [hB_eq, P.stepLineRecurrenceMatrix_fwd_eq_stepRecurrenceFwdCoeff hp hq n,
      P.stepLineRecurrenceMatrix_diag_eq_stepRecurrenceDiagCoeff hp hq n] at hrec
    have hbwd_sum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n),
            stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n (n - (i.1 + 1)) *
              typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x) =
          ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq n i *
            typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p ↦ i.1 + 1 ≤ n)]
      have h1 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n),
              stepLineRecurrenceMatrix P.admissibleATMeasure hp hq n (n - (i.1 + 1)) *
                typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ n),
              P.stepRecurrenceBwdCoeff hp hq n i *
                typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [P.stepLineRecurrenceMatrix_bwd_eq_stepRecurrenceBwdCoeff hp hq
            (Finset.mem_filter.mp hi).2]
      have h2 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬ (i.1 + 1 ≤ n)),
              P.stepRecurrenceBwdCoeff hp hq n i *
                typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [P.stepRecurrenceBwdCoeff_of_lt hp hq
            (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2), zero_mul]
      rw [h1, h2, add_zero]
    rw [hbwd_sum] at hrec
    linarith
  refine ⟨hform, ?_⟩
  let rhs : Fin q → ℝ[X] :=
    ∑ j : Fin q, P.stepRecurrenceFwdCoeff hp hq n j • P.stepTypeIIPoly hq (n + j.1 + 1) +
      P.stepRecurrenceDiagCoeff hp hq n • P.stepTypeIIPoly hq n +
      ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq n i • P.stepTypeIIPoly hq (n - (i.1 + 1))
  let diff : Fin q → ℝ[X] := (fun r : Fin q ↦ Polynomial.X * P.stepTypeIIPoly hq n r) - rhs
  let degBound : Fin q → ℕ := fun r ↦ max ((Polynomial.X * P.stepTypeIIPoly hq n r).natDegree + 1)
    ((rhs r).natDegree + 1)
  have hdeg : HasMixedDegreeBound degBound diff := by
    rw [hasMixedDegreeBound_iff_degree_lt]
    intro r
    have hd1 : (Polynomial.X * P.stepTypeIIPoly hq n r).degree < (degBound r : WithBot ℕ) := by
      by_cases h0 : Polynomial.X * P.stepTypeIIPoly hq n r = 0
      · simp [h0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by dsimp [degBound]; omega)
    have hd2 : (rhs r).degree < (degBound r : WithBot ℕ) := by
      by_cases h0 : rhs r = 0
      · simp [h0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by dsimp [degBound]; omega)
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd1 hd2)
  have hzero : diff = 0 := by
    by_contra hne
    obtain ⟨x, _, hx⟩ := exists_typeILinearForm_ne_zero_on
      P.admissibleATMeasure.at_v P.admissibleATMeasure.infinite_S hdeg hne
    apply hx
    have hdiff_eval : typeILinearForm P.weightSystem.v diff x =
        typeIILinearForm P.weightSystem.v (fun r ↦ Polynomial.X * P.stepTypeIIPoly hq n r) x -
          typeIILinearForm P.weightSystem.v rhs x := by
      simp only [diff, typeILinearForm_def, typeIILinearForm_def, Pi.sub_apply, Polynomial.eval_sub,
        sub_mul, Finset.sum_sub_distrib]
    have hlhs : typeIILinearForm P.weightSystem.v
          (fun r ↦ Polynomial.X * P.stepTypeIIPoly hq n r) x =
        x * typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x := by
      simp only [typeIILinearForm_def, Polynomial.eval_mul, Polynomial.eval_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : typeIILinearForm P.weightSystem.v rhs x =
        ∑ j : Fin q, P.stepRecurrenceFwdCoeff hp hq n j *
            typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n + j.1 + 1)) x +
          P.stepRecurrenceDiagCoeff hp hq n *
            typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x +
          ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq n i *
            typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq (n - (i.1 + 1))) x := by
      simp only [rhs, typeIILinearForm_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
        add_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff_eval, hlhs, hrhs, hform x, sub_self]
  exact sub_eq_zero.mp hzero

/-- Dual `(p + q + 1)`-term step-line Type-I mixed Piñeiro recurrence relation valid for ALL
`m : ℕ`, expressing `x * A_m(x)` with dual coefficients `a_m^{-j} = b^j_{m-j}`, `a_m^0 = b^0_m`,
and `a_m^i = b^{-i}_{m+i}`. -/
theorem stepTypeIPoly_recurrence {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (m : ℕ) (x : ℝ) :
    x * typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq m) x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 + 1 ≤ m),
          P.stepRecurrenceFwdCoeff hp hq (m - (j.1 + 1)) j *
            typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq (m - (j.1 + 1))) x +
        P.stepRecurrenceDiagCoeff hp hq m *
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq m) x +
        ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq (m + i.1 + 1) i *
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq (m + i.1 + 1)) x := by
  have hrec := stepLine_recurrence_typeI P.admissibleATMeasure hp hq m x
  have hA_eq : ∀ k : ℕ, stepLineTypeIForm P.admissibleATMeasure hp hq k x =
      typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq k) x := fun k ↦ by
    rw [stepLineTypeIForm_def, P.stepTypeIPoly_eq_stepLineTypeIPoly hp hq k]
  rw [hA_eq m, sum_Icc_split_typeI] at hrec
  simp_rw [hA_eq] at hrec
  have hfwd :
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 + 1 ≤ m),
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq (m - (j.1 + 1))) x *
            stepLineRecurrenceMatrix P.admissibleATMeasure hp hq (m - (j.1 + 1)) m) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 + 1 ≤ m),
          P.stepRecurrenceFwdCoeff hp hq (m - (j.1 + 1)) j *
            typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq (m - (j.1 + 1))) x := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j.1 + 1 ≤ m := (Finset.mem_filter.mp hj).2
    have hmat : stepLineRecurrenceMatrix P.admissibleATMeasure hp hq (m - (j.1 + 1)) m =
        P.stepRecurrenceFwdCoeff hp hq (m - (j.1 + 1)) j := by
      have hm_eq : m - (j.1 + 1) + j.1 + 1 = m := by omega
      have h := P.stepLineRecurrenceMatrix_fwd_eq_stepRecurrenceFwdCoeff hp hq (m - (j.1 + 1)) j
      rwa [hm_eq] at h
    rw [hmat, mul_comm]
  have hbwd :
      (∑ i : Fin p,
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq (m + i.1 + 1)) x *
            stepLineRecurrenceMatrix P.admissibleATMeasure hp hq (m + i.1 + 1) m) =
        ∑ i : Fin p, P.stepRecurrenceBwdCoeff hp hq (m + i.1 + 1) i *
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq (m + i.1 + 1)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : stepLineRecurrenceMatrix P.admissibleATMeasure hp hq (m + i.1 + 1) m =
        P.stepRecurrenceBwdCoeff hp hq (m + i.1 + 1) i := by
      have hm_eq : (m + i.1 + 1) - (i.1 + 1) = m := by omega
      have hi_le : i.1 + 1 ≤ m + i.1 + 1 := by omega
      have h := P.stepLineRecurrenceMatrix_bwd_eq_stepRecurrenceBwdCoeff hp hq hi_le
      rwa [hm_eq] at h
    rw [hmat, mul_comm]
  rw [hfwd, hbwd, P.stepLineRecurrenceMatrix_diag_eq_stepRecurrenceDiagCoeff hp hq m,
    mul_comm (typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq m) x)] at hrec
  exact hrec

end PineiroParams

end StepLineRecurrenceIdentifications

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

section Witness

private lemma abs_lt_one_sub_not_int {a b : ℝ} (hne : a ≠ b) (habs : |a - b| < 1) :
    ∀ z : ℤ, a - b ≠ (z : ℝ) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact hne (sub_eq_zero.mp (by simpa using hz))
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    rw [← hz] at h1
    linarith

/-- Concrete non-degenerate `(2, 2)` admissible mixed Piñeiro parameter tuple with
`α = ![1 / 5, 4 / 7]` and `β = ![1 / 3, 3 / 8]`. -/
noncomputable def witnessPineiroParams : PineiroParams 2 2 where
  α := ![1 / 5, 4 / 7]
  β := ![1 / 3, 3 / 8]
  neg_one_lt_α i := by fin_cases i <;> norm_num
  neg_one_lt_β j := by fin_cases j <;> norm_num
  neg_one_lt_add i j := by fin_cases i <;> fin_cases j <;> norm_num
  α_sub_not_int i h hne := by
    fin_cases i <;> fin_cases h
    · exact absurd rfl hne
    · exact abs_lt_one_sub_not_int (by norm_num) (by norm_num)
    · exact abs_lt_one_sub_not_int (by norm_num) (by norm_num)
    · exact absurd rfl hne
  β_sub_not_int j s hne := by
    fin_cases j <;> fin_cases s
    · exact absurd rfl hne
    · exact abs_lt_one_sub_not_int (by norm_num) (by norm_num)
    · exact abs_lt_one_sub_not_int (by norm_num) (by norm_num)
    · exact absurd rfl hne

/-- Joint non-vacuous satisfaction on `witnessPineiroParams : PineiroParams 2 2`: AT perfectness,
unconditional bidiagonal factorization of `stepLineRecurrenceMatrix`, nonvanishing pivot constants,
unit top superdiagonal `b^2_n = 1`, and step-line recurrence on both boundary (`n = 0`) and
interior (`n = 3`) rows. -/
theorem witnessPineiroParams_joint_spec :
    AdmissibleATMeasure witnessPineiroParams.weightSystem (Set.Ioo 0 1) ∧
    (stepLineRecurrenceMatrix witnessPineiroParams.admissibleATMeasure zero_lt_two zero_lt_two =
      semiMul (semiAscProd (witnessPineiroParams.pineiroLeftBidiag zero_lt_two zero_lt_two) 0 2)
        (semiDescProd (witnessPineiroParams.pineiroRightBidiag zero_lt_two zero_lt_two) 0 2)) ∧
    (∀ n : ℕ, witnessPineiroParams.stepPivotConst zero_lt_two n ≠ 0) ∧
    (∀ n : ℕ,
      witnessPineiroParams.stepRecurrenceFwdCoeff zero_lt_two zero_lt_two n ⟨1, by decide⟩ = 1) ∧
    (∀ n : ℕ,
      (fun r : Fin 2 ↦ Polynomial.X * witnessPineiroParams.stepTypeIIPoly zero_lt_two n r) =
        ∑ j : Fin 2,
          witnessPineiroParams.stepRecurrenceFwdCoeff zero_lt_two zero_lt_two n j •
            witnessPineiroParams.stepTypeIIPoly zero_lt_two (n + j.1 + 1) +
        witnessPineiroParams.stepRecurrenceDiagCoeff zero_lt_two zero_lt_two n •
          witnessPineiroParams.stepTypeIIPoly zero_lt_two n +
        ∑ i : Fin 2,
          witnessPineiroParams.stepRecurrenceBwdCoeff zero_lt_two zero_lt_two n i •
            witnessPineiroParams.stepTypeIIPoly zero_lt_two (n - (i.1 + 1))) ∧
    (∀ i : Fin 2,
      witnessPineiroParams.stepRecurrenceBwdCoeff zero_lt_two zero_lt_two 0 i = 0) :=
  ⟨witnessPineiroParams.admissibleATMeasure,
   witnessPineiroParams.stepLineRecurrenceMatrix_bidiagonal zero_lt_two zero_lt_two,
   fun n ↦ witnessPineiroParams.stepPivotConst_ne_zero zero_lt_two n,
   fun n ↦ witnessPineiroParams.stepRecurrenceFwdCoeff_top_eq_one zero_lt_two zero_lt_two n,
   fun n ↦ (witnessPineiroParams.stepTypeIIPoly_recurrence zero_lt_two zero_lt_two n).2,
   fun _ ↦ witnessPineiroParams.stepRecurrenceBwdCoeff_of_lt zero_lt_two zero_lt_two
     (Nat.succ_pos _)⟩

end Witness

end Papers.arxiv_2609_07678
