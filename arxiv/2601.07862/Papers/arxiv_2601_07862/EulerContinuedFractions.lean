module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Real.Pi.Leibniz
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Error-Sum Identities for Generalized Euler Continued Fractions

Formalization of Section 4 (`\label{s4}`, lines 927–1274) of Kevin Calderon and Nikita Kalinin,
*Weighted error-sum identities for periodic continued fractions and their generalizations*
(`FQtemplate25g.tex`, `arXiv:2601.07862v2`, updated `2026-08-03`;
Subsection 4.3, lines 1275–1386, is formalized in
`Papers.arxiv_2601_07862.EulerLogTwoIdentity`).

## Main declarations

- **Generalized continued fractions and continuants**:
  `Papers.arxiv_2601_07862.eulerGCF`, `Papers.arxiv_2601_07862.gcfNum`,
  `Papers.arxiv_2601_07862.gcfDen`, `Papers.arxiv_2601_07862.gcfErr`,
  `Papers.arxiv_2601_07862.partNumProd`, `Papers.arxiv_2601_07862.gcfNum_succ`,
  `Papers.arxiv_2601_07862.gcfDen_succ`, `Papers.arxiv_2601_07862.gcfErr_succ`,
  `Papers.arxiv_2601_07862.gcfDen_pos`, `Papers.arxiv_2601_07862.partNumProd_pos`,
  `Papers.arxiv_2601_07862.gcf_determinant`.
- **Weighted quadratic error-sum identity and arbitrary-field API**:
  `Papers.arxiv_2601_07862.hasSum_eulerGCF_err_sq`, proved via exact algebraic telescoping
  together with convergent bracketing and determinant bounds (deriving the boundary condition
  `ε_M ε_{M+1} / B_{M+1} → 0` from convergent convergence), together with the `b_n = 1`
  specialization (`Papers.arxiv_2601_07862.partNumProd_eq_one_of_b_eq_one`,
  `Papers.arxiv_2601_07862.hasSum_eulerGCF_err_sq_of_b_eq_one`) and arbitrary-field API:
  `Papers.arxiv_2601_07862.eulerGCFField`, `Papers.arxiv_2601_07862.eulerGCFField_def`,
  `Papers.arxiv_2601_07862.eulerGCFField_h`,
  `Papers.arxiv_2601_07862.eulerGCFField_s_get?`,
  `Papers.arxiv_2601_07862.eulerGCFField_convs_eq_div`,
  `Papers.arxiv_2601_07862.gcfNumField`, `Papers.arxiv_2601_07862.gcfNumField_neg_two`,
  `Papers.arxiv_2601_07862.gcfNumField_neg_one`,
  `Papers.arxiv_2601_07862.gcfNumField_natCast`, `Papers.arxiv_2601_07862.gcfNumField_zero`,
  `Papers.arxiv_2601_07862.gcfNumField_succ`, `Papers.arxiv_2601_07862.gcfDenField`,
  `Papers.arxiv_2601_07862.gcfDenField_neg_two`,
  `Papers.arxiv_2601_07862.gcfDenField_neg_one`,
  `Papers.arxiv_2601_07862.gcfDenField_natCast`, `Papers.arxiv_2601_07862.gcfDenField_zero`,
  `Papers.arxiv_2601_07862.gcfDenField_succ`, `Papers.arxiv_2601_07862.gcfErrField`,
  `Papers.arxiv_2601_07862.gcfErrField_def`, `Papers.arxiv_2601_07862.gcfErrField_neg_two`,
  `Papers.arxiv_2601_07862.gcfErrField_neg_one`, `Papers.arxiv_2601_07862.gcfErrField_zero`,
  `Papers.arxiv_2601_07862.gcfErrField_succ`, `Papers.arxiv_2601_07862.partNumProdField`,
  `Papers.arxiv_2601_07862.partNumProdField_def`,
  `Papers.arxiv_2601_07862.partNumProdField_zero`,
  `Papers.arxiv_2601_07862.partNumProdField_succ`,
  `Papers.arxiv_2601_07862.gcf_err_partial_sum_field`,
  `Papers.arxiv_2601_07862.tendsto_eulerGCF_field_err_sq`.
- **Euler's continued fraction for `log 2`**:
  `Papers.arxiv_2601_07862.lnTwoCoeffA`, `Papers.arxiv_2601_07862.lnTwoCoeffB`,
  `Papers.arxiv_2601_07862.lnTwoPartNumProd_eq`,
  `Papers.arxiv_2601_07862.lnTwo_gcfDen_eq_factorial`,
  `Papers.arxiv_2601_07862.lnTwo_gcfConv_eq_altHarmonic`,
  `Papers.arxiv_2601_07862.tendsto_altHarmonic_log_two`.
- **Leibniz and digamma identities for `π`**:
  `Papers.arxiv_2601_07862.piCoeffA`, `Papers.arxiv_2601_07862.piCoeffB`,
  `Papers.arxiv_2601_07862.piPartNumProd_eq`,
  `Papers.arxiv_2601_07862.pi_gcfDen_eq_doubleFactorial`,
  `Papers.arxiv_2601_07862.pi_gcfConv_eq_leibniz`,
  `Papers.arxiv_2601_07862.tendsto_pi_gcfConv`, `Papers.arxiv_2601_07862.leibnizTail`,
  `Papers.arxiv_2601_07862.tendsto_leibnizTail`,
  `Papers.arxiv_2601_07862.hasSum_pi_sub_pi_sq_div_four_leibniz`,
  `Papers.arxiv_2601_07862.hasSum_one_div_sub_one_div_eq_digamma_sub_complex`,
  `Papers.arxiv_2601_07862.hasSum_one_div_sub_one_div_eq_digamma_sub`,
  `Papers.arxiv_2601_07862.leibnizTail_eq_digamma_sub`,
  `Papers.arxiv_2601_07862.hasSum_pi_sub_pi_sq_div_four_digamma`.
- **Alternating harmonic and digamma identities for `log 2`**:
  `Papers.arxiv_2601_07862.altHarmonicTail`,
  `Papers.arxiv_2601_07862.tendsto_altHarmonicTail`,
  `Papers.arxiv_2601_07862.hasSum_log_two_altHarmonic`,
  `Papers.arxiv_2601_07862.altHarmonicTail_eq_digamma_sub`,
  `Papers.arxiv_2601_07862.hasSum_log_two_digamma`.

## Source correspondence

Corresponds to `FQtemplate25g.tex` (`arXiv:2601.07862v2`,
updated `2026-08-03`), Section 4 (`\label{s4}`, lines 927–1274; Subsection 4.3, lines 1275–1386,
is formalized in `Papers.arxiv_2601_07862.EulerLogTwoIdentity`):
- `\label{th6}` (`lines 951–1041`): `Papers.arxiv_2601_07862.hasSum_eulerGCF_err_sq`;
- Remark (`lines 1044–1050`): `Papers.arxiv_2601_07862.partNumProd_eq_one_of_b_eq_one`,
  `Papers.arxiv_2601_07862.hasSum_eulerGCF_err_sq_of_b_eq_one`,
  `Papers.arxiv_2601_07862.gcf_err_partial_sum_field`,
  `Papers.arxiv_2601_07862.tendsto_eulerGCF_field_err_sq` (and the `*Field` API theorems);
- Subsection 4.1 (`lines 1059–1166`): `Papers.arxiv_2601_07862.piPartNumProd_eq`,
  `Papers.arxiv_2601_07862.pi_gcfDen_eq_doubleFactorial`,
  `Papers.arxiv_2601_07862.pi_gcfConv_eq_leibniz`,
  `Papers.arxiv_2601_07862.tendsto_pi_gcfConv`,
  `Papers.arxiv_2601_07862.hasSum_pi_sub_pi_sq_div_four_leibniz`;
- Remark `\label{rk6}` (`lines 1168–1198`):
  `Papers.arxiv_2601_07862.hasSum_one_div_sub_one_div_eq_digamma_sub_complex`,
  `Papers.arxiv_2601_07862.hasSum_one_div_sub_one_div_eq_digamma_sub`,
  `Papers.arxiv_2601_07862.leibnizTail_eq_digamma_sub`,
  `Papers.arxiv_2601_07862.hasSum_pi_sub_pi_sq_div_four_digamma`;
- Subsection 4.2 (`lines 1204–1274`): `Papers.arxiv_2601_07862.lnTwoPartNumProd_eq`,
  `Papers.arxiv_2601_07862.lnTwo_gcfDen_eq_factorial`,
  `Papers.arxiv_2601_07862.lnTwo_gcfConv_eq_altHarmonic`,
  `Papers.arxiv_2601_07862.tendsto_altHarmonic_log_two`,
  `Papers.arxiv_2601_07862.hasSum_log_two_altHarmonic`,
  `Papers.arxiv_2601_07862.altHarmonicTail_eq_digamma_sub`,
  `Papers.arxiv_2601_07862.hasSum_log_two_digamma`.
-/

public section

namespace Papers.arxiv_2601_07862

open Filter Finset Nat
open scoped Topology

/-! ### Generalized Euler Continued Fractions and Continuants -/

/-- The generalized continued fraction
`a 0 + b 1 / (a 1 + b 2 / (a 2 + ...))` over `ℝ`. -/
def eulerGCF (a b : ℕ → ℤ) : GenContFract ℝ :=
  ⟨(a 0 : ℝ), Stream'.Seq.ofStream fun n ↦ ⟨(b (n + 1) : ℝ), (a (n + 1) : ℝ)⟩⟩

/-- Definitional unfolding for `eulerGCF`. -/
theorem eulerGCF_def (a b : ℕ → ℤ) :
    eulerGCF a b =
      ⟨(a 0 : ℝ), Stream'.Seq.ofStream fun n ↦ ⟨(b (n + 1) : ℝ), (a (n + 1) : ℝ)⟩⟩ :=
  by rfl

@[simp]
theorem eulerGCF_h (a b : ℕ → ℤ) : (eulerGCF a b).h = (a 0 : ℝ) := by rfl

@[simp]
theorem eulerGCF_s_get? (a b : ℕ → ℤ) (n : ℕ) :
    (eulerGCF a b).s.get? n = some ⟨(b (n + 1) : ℝ), (a (n + 1) : ℝ)⟩ :=
  by rfl

@[simp]
theorem eulerGCF_partNums_get? (a b : ℕ → ℤ) (n : ℕ) :
    (eulerGCF a b).partNums.get? n = some (b (n + 1) : ℝ) := by
  simp [GenContFract.partNums, Stream'.Seq.map_get?]

@[simp]
theorem eulerGCF_partDens_get? (a b : ℕ → ℤ) (n : ℕ) :
    (eulerGCF a b).partDens.get? n = some (a (n + 1) : ℝ) := by
  simp [GenContFract.partDens, Stream'.Seq.map_get?]

@[simp]
theorem not_terminatedAt_eulerGCF (a b : ℕ → ℤ) (n : ℕ) :
    ¬ (eulerGCF a b).TerminatedAt n := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Convergent numerators `h_n` of `eulerGCF a b`, extended by `h_{-2} = 0` and `h_{-1} = 1`. -/
noncomputable def gcfNum (a b : ℕ → ℤ) : ℤ → ℝ
  | Int.ofNat n => (eulerGCF a b).nums n
  | Int.negSucc 0 => 1
  | Int.negSucc _ => 0

/-- Convergent denominators `k_n` of `eulerGCF a b`, extended by `k_{-2} = 1` and `k_{-1} = 0`. -/
noncomputable def gcfDen (a b : ℕ → ℤ) : ℤ → ℝ
  | Int.ofNat n => (eulerGCF a b).dens n
  | Int.negSucc 0 => 0
  | Int.negSucc 1 => 1
  | Int.negSucc _ => 0

/-- Approximation error `ε_n = h_n - ξ k_n` for `eulerGCF a b`. -/
noncomputable def gcfErr (a b : ℕ → ℤ) (ξ : ℝ) (n : ℤ) : ℝ :=
  gcfNum a b n - ξ * gcfDen a b n

/-- Partial numerator products `B_n = ∏ j = 1..n, b_j`, with `B_0 = 1`. -/
def partNumProd (b : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (b (j + 1) : ℝ)

@[simp]
theorem gcfNum_neg_two (a b : ℕ → ℤ) : gcfNum a b (-2) = 0 := by rfl

@[simp]
theorem gcfNum_neg_one (a b : ℕ → ℤ) : gcfNum a b (-1) = 1 := by rfl

@[simp]
theorem gcfNum_natCast (a b : ℕ → ℤ) (n : ℕ) :
    gcfNum a b n = (eulerGCF a b).nums n := by rfl

@[simp]
theorem gcfNum_zero (a b : ℕ → ℤ) : gcfNum a b 0 = (a 0 : ℝ) := by
  change (eulerGCF a b).nums 0 = (a 0 : ℝ)
  simp

@[simp]
theorem gcfDen_neg_two (a b : ℕ → ℤ) : gcfDen a b (-2) = 1 := by rfl

@[simp]
theorem gcfDen_neg_one (a b : ℕ → ℤ) : gcfDen a b (-1) = 0 := by rfl

@[simp]
theorem gcfDen_natCast (a b : ℕ → ℤ) (n : ℕ) :
    gcfDen a b n = (eulerGCF a b).dens n := by rfl

@[simp]
theorem gcfDen_zero (a b : ℕ → ℤ) : gcfDen a b 0 = 1 := by
  change (eulerGCF a b).dens 0 = 1
  simp

/-- Definitional unfolding for `gcfErr`. -/
theorem gcfErr_def (a b : ℕ → ℤ) (ξ : ℝ) (n : ℤ) :
    gcfErr a b ξ n = gcfNum a b n - ξ * gcfDen a b n :=
  by rfl

@[simp]
theorem gcfErr_neg_two (a b : ℕ → ℤ) (ξ : ℝ) : gcfErr a b ξ (-2) = -ξ := by
  simp [gcfErr_def]

@[simp]
theorem gcfErr_neg_one (a b : ℕ → ℤ) (ξ : ℝ) : gcfErr a b ξ (-1) = 1 := by
  simp [gcfErr_def]

@[simp]
theorem gcfErr_zero (a b : ℕ → ℤ) (ξ : ℝ) : gcfErr a b ξ 0 = (a 0 : ℝ) - ξ := by
  simp [gcfErr_def]

/-- Definitional unfolding for `partNumProd`. -/
theorem partNumProd_def (b : ℕ → ℤ) (n : ℕ) :
    partNumProd b n = ∏ j ∈ Finset.range n, (b (j + 1) : ℝ) :=
  by rfl

@[simp]
theorem partNumProd_zero (b : ℕ → ℤ) : partNumProd b 0 = 1 := by
  simp [partNumProd_def]

/-- Multiplicative recurrence `B_{n+1} = B_n * b_{n+1}` for `partNumProd`. -/
theorem partNumProd_succ (b : ℕ → ℤ) (n : ℕ) :
    partNumProd b (n + 1) = partNumProd b n * (b (n + 1) : ℝ) := by
  simp [partNumProd_def, Finset.prod_range_succ]

/-- One-step recurrence for `gcfNum` at every index `n : ℕ`. -/
theorem gcfNum_succ (a b : ℕ → ℤ) (n : ℕ) :
    gcfNum a b (n + 1 : ℕ) =
      (a (n + 1) : ℝ) * gcfNum a b n + (b (n + 1) : ℝ) * gcfNum a b ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    change (eulerGCF a b).nums 1 =
      (a 1 : ℝ) * gcfNum a b 0 + (b 1 : ℝ) * gcfNum a b (-1)
    rw [GenContFract.first_num_eq (eulerGCF_s_get? a b 0)]
    simp
  | succ m =>
    have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hcast]
    change (eulerGCF a b).nums (m + 2) =
      (a (m + 2) : ℝ) * (eulerGCF a b).nums (m + 1) + (b (m + 2) : ℝ) * (eulerGCF a b).nums m
    exact GenContFract.nums_recurrence (eulerGCF_s_get? a b (m + 1)) rfl rfl

/-- One-step recurrence for `gcfDen` at every index `n : ℕ`. -/
theorem gcfDen_succ (a b : ℕ → ℤ) (n : ℕ) :
    gcfDen a b (n + 1 : ℕ) =
      (a (n + 1) : ℝ) * gcfDen a b n + (b (n + 1) : ℝ) * gcfDen a b ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    change (eulerGCF a b).dens 1 =
      (a 1 : ℝ) * gcfDen a b 0 + (b 1 : ℝ) * gcfDen a b (-1)
    rw [GenContFract.first_den_eq (eulerGCF_s_get? a b 0)]
    simp
  | succ m =>
    have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hcast]
    change (eulerGCF a b).dens (m + 2) =
      (a (m + 2) : ℝ) * (eulerGCF a b).dens (m + 1) + (b (m + 2) : ℝ) * (eulerGCF a b).dens m
    exact GenContFract.dens_recurrence (eulerGCF_s_get? a b (m + 1)) rfl rfl

/-- One-step recurrence for `gcfErr` at every index `n : ℕ`. -/
theorem gcfErr_succ (a b : ℕ → ℤ) (ξ : ℝ) (n : ℕ) :
    gcfErr a b ξ (n + 1 : ℕ) =
      (a (n + 1) : ℝ) * gcfErr a b ξ n + (b (n + 1) : ℝ) * gcfErr a b ξ ((n : ℤ) - 1) := by
  simp only [gcfErr_def, gcfNum_succ, gcfDen_succ]
  ring

/-- Lower bound `1 ≤ gcfDen a b n` for `n : ℕ` when `a k, b k ≥ 1` for `k ≥ 1`. -/
theorem one_le_gcfDen {a b : ℕ → ℤ} (ha : ∀ k ≥ 1, 1 ≤ a k) (hb : ∀ k ≥ 1, 1 ≤ b k)
    (n : ℕ) : 1 ≤ gcfDen a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have ha1 : (1 : ℝ) ≤ (a (m + 1) : ℝ) := by exact_mod_cast ha (m + 1) (by omega)
      have hb1 : (1 : ℝ) ≤ (b (m + 1) : ℝ) := by exact_mod_cast hb (m + 1) (by omega)
      rw [gcfDen_succ]
      have hm : 1 ≤ gcfDen a b m := ih m (Nat.lt_succ_self m)
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_sub, gcfDen_neg_one, mul_zero, add_zero, gcfDen_zero]
        nlinarith
      | succ k =>
        have hk : 1 ≤ gcfDen a b k := ih k (by omega)
        have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
        rw [hcast]
        nlinarith

/-- Positivity of `gcfDen a b n` for `n : ℕ` when `a k, b k ≥ 1` for `k ≥ 1`. -/
theorem gcfDen_pos {a b : ℕ → ℤ} (ha : ∀ k ≥ 1, 1 ≤ a k) (hb : ∀ k ≥ 1, 1 ≤ b k)
    (n : ℕ) : 0 < gcfDen a b n :=
  lt_of_lt_of_le zero_lt_one (one_le_gcfDen ha hb n)

/-- Lower bound `1 ≤ partNumProd b n` when `b k ≥ 1` for `k ≥ 1`. -/
theorem one_le_partNumProd {b : ℕ → ℤ} (hb : ∀ k ≥ 1, 1 ≤ b k) (n : ℕ) :
    1 ≤ partNumProd b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb1 : (1 : ℝ) ≤ (b (n + 1) : ℝ) := by exact_mod_cast hb (n + 1) (by omega)
    rw [partNumProd_succ]
    nlinarith

/-- Positivity of `partNumProd b n` when `b k ≥ 1` for `k ≥ 1`. -/
theorem partNumProd_pos {b : ℕ → ℤ} (hb : ∀ k ≥ 1, 1 ≤ b k) (n : ℕ) :
    0 < partNumProd b n :=
  lt_of_lt_of_le zero_lt_one (one_le_partNumProd hb n)

/-- Determinant identity `h_n k_{n+1} - k_n h_{n+1} = (-1)^(n+1) B_{n+1}` for `eulerGCF`. -/
theorem gcf_determinant (a b : ℕ → ℤ) (n : ℕ) :
    gcfNum a b n * gcfDen a b (n + 1 : ℕ) - gcfDen a b n * gcfNum a b (n + 1 : ℕ) =
      (-1 : ℝ) ^ (n + 1) * partNumProd b (n + 1) := by
  simp only [gcfNum_natCast, gcfDen_natCast]
  rw [GenContFract.determinant, partNumProd_def]
  have hprod : ∏ i ∈ Finset.range (n + 1), -((eulerGCF a b).partNums.get? i).getD 0 =
      ∏ i ∈ Finset.range (n + 1), (-1 : ℝ) * (b (i + 1) : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [eulerGCF_partNums_get?, Option.getD_some]
    ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-! ### Theorem `\label{th6}`: Weighted Quadratic Error-Sum Identity -/

private lemma gcf_err_telescope_step {a b : ℕ → ℤ} (hb : ∀ k ≥ 1, 1 ≤ b k) (ξ : ℝ)
    (m : ℕ) :
    (a (m + 1) : ℝ) / partNumProd b (m + 1) * (gcfErr a b ξ m) ^ 2 =
      gcfErr a b ξ m * gcfErr a b ξ (m + 1 : ℕ) / partNumProd b (m + 1) -
        gcfErr a b ξ ((m : ℤ) - 1) * gcfErr a b ξ m / partNumProd b m := by
  have hb_ne : (b (m + 1) : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (b (m + 1) : ℝ) := by exact_mod_cast hb (m + 1) (by omega)
    linarith
  have hBm_ne : partNumProd b m ≠ 0 := (partNumProd_pos hb m).ne'
  have hrec := gcfErr_succ a b ξ m
  rw [partNumProd_succ]
  field_simp
  linear_combination -(gcfErr a b ξ m) * hrec

private lemma gcf_err_partial_sum {a b : ℕ → ℤ} (hb : ∀ k ≥ 1, 1 ≤ b k) (ξ : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        (a k : ℝ) / partNumProd b k * (gcfErr a b ξ ((k : ℤ) - 1)) ^ 2 =
      ξ + gcfErr a b ξ ((N : ℤ) - 1) * gcfErr a b ξ N / partNumProd b N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := gcf_err_telescope_step (a := a) hb ξ N
    have hcast : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by omega
    rw [hcast, hstep]
    ring

private lemma eulerGCF_convs_eq_div (a b : ℕ → ℤ) (n : ℕ) :
    (eulerGCF a b).convs n = gcfNum a b n / gcfDen a b n :=
  rfl

private lemma eulerGCF_convs_add_two_sub {a b : ℕ → ℤ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) (n : ℕ) :
    (eulerGCF a b).convs (n + 2) - (eulerGCF a b).convs n =
      (a (n + 2) : ℝ) * (-1 : ℝ) ^ n * partNumProd b (n + 1) /
        (gcfDen a b n * gcfDen a b (n + 2 : ℕ)) := by
  have hkn_ne : gcfDen a b n ≠ 0 := (gcfDen_pos ha hb n).ne'
  have hk2_ne : gcfDen a b (n + 2 : ℕ) ≠ 0 := (gcfDen_pos ha hb (n + 2)).ne'
  have hnum_rec := gcfNum_succ a b (n + 1)
  have hden_rec := gcfDen_succ a b (n + 1)
  have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [hcast] at hnum_rec hden_rec
  have hdet := gcf_determinant a b n
  rw [eulerGCF_convs_eq_div, eulerGCF_convs_eq_div]
  field_simp
  linear_combination (gcfDen a b n) * hnum_rec - (gcfNum a b n) * hden_rec -
    (a (n + 2) : ℝ) * hdet

private lemma eulerGCF_convs_even_strictMono {a b : ℕ → ℤ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) :
    StrictMono fun m : ℕ ↦ (eulerGCF a b).convs (2 * m) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [← sub_pos, show 2 * (m + 1) = 2 * m + 2 by ring, eulerGCF_convs_add_two_sub ha hb (2 * m)]
  have ha_pos : (0 : ℝ) < (a (2 * m + 2) : ℝ) := by exact_mod_cast ha (2 * m + 2) (by omega)
  have hB_pos : 0 < partNumProd b (2 * m + 1) := partNumProd_pos hb (2 * m + 1)
  have hk0_pos : 0 < gcfDen a b (2 * m : ℕ) := gcfDen_pos ha hb (2 * m)
  have hk2_pos : 0 < gcfDen a b (2 * m + 2 : ℕ) := gcfDen_pos ha hb (2 * m + 2)
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [hpow]
  positivity

private lemma eulerGCF_convs_odd_strictAnti {a b : ℕ → ℤ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) :
    StrictAnti fun m : ℕ ↦ (eulerGCF a b).convs (2 * m + 1) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  rw [← sub_neg, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
    eulerGCF_convs_add_two_sub ha hb (2 * m + 1)]
  have ha_pos : (0 : ℝ) < (a (2 * m + 1 + 2) : ℝ) := by
    exact_mod_cast ha (2 * m + 1 + 2) (by omega)
  have hB_pos : 0 < partNumProd b (2 * m + 1 + 1) := partNumProd_pos hb (2 * m + 1 + 1)
  have hk0_pos : 0 < gcfDen a b (2 * m + 1 : ℕ) := gcfDen_pos ha hb (2 * m + 1)
  have hk2_pos : 0 < gcfDen a b (2 * m + 1 + 2 : ℕ) := gcfDen_pos ha hb (2 * m + 1 + 2)
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, div_neg_iff]
  right
  exact ⟨by nlinarith, by positivity⟩

private lemma eulerGCF_convs_even_lt {a b : ℕ → ℤ} {ξ : ℝ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) (hconv : Tendsto (eulerGCF a b).convs atTop (𝓝 ξ)) (m : ℕ) :
    (eulerGCF a b).convs (2 * m) < ξ := by
  have hsub : Tendsto (fun k : ℕ ↦ (eulerGCF a b).convs (2 * k)) atTop (𝓝 ξ) :=
    hconv.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hsm := eulerGCF_convs_even_strictMono ha hb
  exact lt_of_lt_of_le (hsm (Nat.lt_succ_self m)) (hsm.monotone.ge_of_tendsto hsub (m + 1))

private lemma eulerGCF_convs_odd_gt {a b : ℕ → ℤ} {ξ : ℝ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) (hconv : Tendsto (eulerGCF a b).convs atTop (𝓝 ξ)) (m : ℕ) :
    ξ < (eulerGCF a b).convs (2 * m + 1) := by
  have hsub : Tendsto (fun k : ℕ ↦ (eulerGCF a b).convs (2 * k + 1)) atTop (𝓝 ξ) :=
    hconv.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hsa := eulerGCF_convs_odd_strictAnti ha hb
  exact lt_of_le_of_lt (hsa.antitone.le_of_tendsto hsub (m + 1)) (hsa (Nat.lt_succ_self m))

private lemma gcfErr_mul_succ_nonpos {a b : ℕ → ℤ} {ξ : ℝ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) (hconv : Tendsto (eulerGCF a b).convs atTop (𝓝 ξ)) (N : ℕ) :
    gcfErr a b ξ N * gcfErr a b ξ (N + 1 : ℕ) ≤ 0 := by
  have hErr_eq (n : ℕ) : gcfErr a b ξ n = gcfDen a b n * ((eulerGCF a b).convs n - ξ) := by
    have hk_ne : gcfDen a b n ≠ 0 := (gcfDen_pos ha hb n).ne'
    rw [gcfErr_def, eulerGCF_convs_eq_div]
    field_simp
  have hkN := gcfDen_pos ha hb N
  have hkN1 := gcfDen_pos ha hb (N + 1)
  rw [hErr_eq N, hErr_eq (N + 1)]
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hNm : N = 2 * m := by omega
    have hlt := eulerGCF_convs_even_lt ha hb hconv m
    have hgt := eulerGCF_convs_odd_gt ha hb hconv m
    rw [hNm]
    have he1 : gcfDen a b (2 * m : ℕ) * ((eulerGCF a b).convs (2 * m) - ξ) < 0 :=
      mul_neg_of_pos_of_neg (hNm ▸ hkN) (sub_neg.mpr hlt)
    have he2 : 0 < gcfDen a b (2 * m + 1 : ℕ) * ((eulerGCF a b).convs (2 * m + 1) - ξ) :=
      mul_pos (hNm ▸ hkN1) (sub_pos.mpr hgt)
    exact (mul_neg_of_neg_of_pos he1 he2).le
  · have hNm : N = 2 * m + 1 := hm
    have hgt := eulerGCF_convs_odd_gt ha hb hconv m
    have hlt := eulerGCF_convs_even_lt ha hb hconv (m + 1)
    rw [hNm, show (2 * m + 1 + 1 : ℕ) = 2 * (m + 1) by ring]
    have he1 : 0 < gcfDen a b (2 * m + 1 : ℕ) * ((eulerGCF a b).convs (2 * m + 1) - ξ) :=
      mul_pos (hNm ▸ hkN) (sub_pos.mpr hgt)
    have he2 : gcfDen a b (2 * (m + 1) : ℕ) * ((eulerGCF a b).convs (2 * (m + 1)) - ξ) < 0 :=
      mul_neg_of_pos_of_neg (by convert hkN1 using 2; omega) (sub_neg.mpr hlt)
    exact (mul_neg_of_pos_of_neg he1 he2).le

private lemma abs_gcfDen_succ_mul_gcfErr_le {a b : ℕ → ℤ} {ξ : ℝ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) (hconv : Tendsto (eulerGCF a b).convs atTop (𝓝 ξ)) (N : ℕ) :
    |gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N| ≤ partNumProd b (N + 1) := by
  have hkN := gcfDen_pos ha hb N
  have hkN1 := gcfDen_pos ha hb (N + 1)
  have hB := partNumProd_pos hb (N + 1)
  have hopp := gcfErr_mul_succ_nonpos ha hb hconv N
  have hdet : gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N - gcfDen a b N * gcfErr a b ξ (N + 1 : ℕ) =
      (-1 : ℝ) ^ (N + 1) * partNumProd b (N + 1) := by
    have hd := gcf_determinant a b N
    simp only [gcfErr_def]
    linear_combination hd
  have hpow_abs : |(-1 : ℝ) ^ (N + 1) * partNumProd b (N + 1)| = partNumProd b (N + 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hB]
  rcases mul_nonpos_iff.mp hopp with ⟨hN0, hN1⟩ | ⟨hN0, hN1⟩
  · have hu : 0 ≤ gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N := mul_nonneg hkN1.le hN0
    have hv : gcfDen a b N * gcfErr a b ξ (N + 1 : ℕ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hkN.le hN1
    calc |gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N|
        = gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N := abs_of_nonneg hu
      _ ≤ gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N - gcfDen a b N * gcfErr a b ξ (N + 1 : ℕ) := by
          linarith
      _ = (-1 : ℝ) ^ (N + 1) * partNumProd b (N + 1) := hdet
      _ ≤ |(-1 : ℝ) ^ (N + 1) * partNumProd b (N + 1)| := le_abs_self _
      _ = partNumProd b (N + 1) := hpow_abs
  · have hu : gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hkN1.le hN0
    have hv : 0 ≤ gcfDen a b N * gcfErr a b ξ (N + 1 : ℕ) := mul_nonneg hkN.le hN1
    calc |gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N|
        = -(gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N) := abs_of_nonpos hu
      _ ≤ -(gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N - gcfDen a b N * gcfErr a b ξ (N + 1 : ℕ)) := by
          linarith
      _ = -((-1 : ℝ) ^ (N + 1) * partNumProd b (N + 1)) := by rw [hdet]
      _ ≤ |(-1 : ℝ) ^ (N + 1) * partNumProd b (N + 1)| := neg_le_abs _
      _ = partNumProd b (N + 1) := hpow_abs

/-- **Weighted quadratic error-sum identity**: for every generalized continued
fraction with positive integer partial numerators and denominators converging to `ξ`,
`∑_{n=-1}^∞ (a_{n+1} / B_{n+1}) (h_n - ξ k_n)^2 = ξ`. -/
theorem hasSum_eulerGCF_err_sq {a b : ℕ → ℤ} {ξ : ℝ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, 1 ≤ b k) (hconv : Tendsto (eulerGCF a b).convs atTop (𝓝 ξ)) :
    HasSum (fun n : ℕ ↦ (a n : ℝ) / partNumProd b n * (gcfErr a b ξ ((n : ℤ) - 1)) ^ 2) ξ := by
  let f : ℕ → ℝ := fun n ↦ (a n : ℝ) / partNumProd b n * (gcfErr a b ξ ((n : ℤ) - 1)) ^ 2
  change HasSum f ξ
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hrem : Tendsto
        (fun N : ℕ ↦ gcfErr a b ξ N * gcfErr a b ξ (N + 1 : ℕ) / partNumProd b (N + 1))
        atTop (𝓝 0) := by
      have hconv_err : Tendsto (fun N : ℕ ↦ |(eulerGCF a b).convs (N + 1) - ξ|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (eulerGCF a b).convs (N + 1)) atTop (𝓝 ξ) :=
          hconv.comp (tendsto_add_atTop_nat 1)
        simpa [sub_self] using (h1.sub_const ξ).abs
      have habs_le (N : ℕ) :
          |gcfErr a b ξ N * gcfErr a b ξ (N + 1 : ℕ) / partNumProd b (N + 1)| ≤
            |(eulerGCF a b).convs (N + 1) - ξ| := by
        have hle := abs_gcfDen_succ_mul_gcfErr_le ha hb hconv N
        have hB := partNumProd_pos hb (N + 1)
        have hkN1 := gcfDen_pos ha hb (N + 1)
        have hid : gcfErr a b ξ N * gcfErr a b ξ (N + 1 : ℕ) / partNumProd b (N + 1) =
            (gcfDen a b (N + 1 : ℕ) * gcfErr a b ξ N / partNumProd b (N + 1)) *
              ((eulerGCF a b).convs (N + 1) - ξ) := by
          rw [eulerGCF_convs_eq_div, gcfErr_def (n := (N + 1 : ℕ))]
          field_simp
        rw [hid, abs_mul, abs_div, abs_of_pos hB]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hB).mpr hle)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [neg_zero] using hconv_err.neg) hconv_err ?_ ?_
      · filter_upwards with N
        exact neg_le_of_abs_le (habs_le N)
      · filter_upwards with N
        exact le_of_abs_le (habs_le N)
    have hsum_eq : (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f (i + 1)) =
        fun N : ℕ ↦ (ξ + gcfErr a b ξ ((N : ℤ) - 1) * gcfErr a b ξ N / partNumProd b N) - f 0 := by
      ext N
      have hp := gcf_err_partial_sum (a := a) hb ξ N
      rw [← hp, Finset.sum_range_succ']
      ring
    rw [hsum_eq]
    have hrem0 : Tendsto
        (fun N : ℕ ↦ gcfErr a b ξ ((N : ℤ) - 1) * gcfErr a b ξ N / partNumProd b N)
        atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have hcast (N : ℕ) : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by omega
      simpa [hcast] using hrem
    simpa using (tendsto_const_nhds.add hrem0).sub_const (f 0)
  · intro m
    have ha_pos : (0 : ℝ) ≤ (a (m + 1) : ℝ) := by
      exact_mod_cast le_trans zero_le_one (ha (m + 1) (by omega))
    have hB_pos : 0 ≤ partNumProd b (m + 1) := (partNumProd_pos hb (m + 1)).le
    dsimp [f]
    positivity

/-! ### Remark (`lines 1044–1050`): `b_n = 1` Reduction and Arbitrary-Field Telescoping -/

/-- When all partial numerators equal `1`, every product `partNumProd b n` equals `1`. -/
theorem partNumProd_eq_one_of_b_eq_one {b : ℕ → ℤ} (hb : ∀ k ≥ 1, b k = 1) (n : ℕ) :
    partNumProd b n = 1 := by
  rw [partNumProd_def]
  exact Finset.prod_eq_one fun j _ ↦ by simp [hb (j + 1) (by omega)]

/-- Specialization of `hasSum_eulerGCF_err_sq` to `b_k = 1`, recovering the simple-type
quadratic identity `∑_{n=-1}^∞ a_{n+1} (h_n - ξ k_n)^2 = ξ`. -/
theorem hasSum_eulerGCF_err_sq_of_b_eq_one {a b : ℕ → ℤ} {ξ : ℝ} (ha : ∀ k ≥ 1, 1 ≤ a k)
    (hb : ∀ k ≥ 1, b k = 1) (hconv : Tendsto (eulerGCF a b).convs atTop (𝓝 ξ)) :
    HasSum (fun n : ℕ ↦ (a n : ℝ) * (gcfErr a b ξ ((n : ℤ) - 1)) ^ 2) ξ := by
  have hb1 : ∀ k ≥ 1, 1 ≤ b k := fun k hk ↦ by rw [hb k hk]
  refine (hasSum_eulerGCF_err_sq ha hb1 hconv).congr_fun fun n ↦ ?_
  rw [partNumProd_eq_one_of_b_eq_one hb n, div_one]

/-- Generalized continued fraction `a 0 + b 1 / (a 1 + b 2 / (a 2 + ...))` over a carrier `K`.
-/
def eulerGCFField {K : Type*} (a b : ℕ → K) : GenContFract K :=
  ⟨a 0, Stream'.Seq.ofStream fun n ↦ ⟨b (n + 1), a (n + 1)⟩⟩

/-- Definitional unfolding for `eulerGCFField`. -/
theorem eulerGCFField_def {K : Type*} (a b : ℕ → K) :
    eulerGCFField a b = ⟨a 0, Stream'.Seq.ofStream fun n ↦ ⟨b (n + 1), a (n + 1)⟩⟩ :=
  by rfl

@[simp]
theorem eulerGCFField_h {K : Type*} (a b : ℕ → K) : (eulerGCFField a b).h = a 0 := by rfl

@[simp]
theorem eulerGCFField_s_get? {K : Type*} (a b : ℕ → K) (n : ℕ) :
    (eulerGCFField a b).s.get? n = some ⟨b (n + 1), a (n + 1)⟩ :=
  by rfl

/-- Convergent numerators `h_n` of `eulerGCFField a b` over `K`, with `h_{-2} = 0, h_{-1} = 1`. -/
noncomputable def gcfNumField {K : Type*} [DivisionRing K] (a b : ℕ → K) : ℤ → K
  | Int.ofNat n => (eulerGCFField a b).nums n
  | Int.negSucc 0 => 1
  | Int.negSucc _ => 0

@[simp]
theorem gcfNumField_neg_two {K : Type*} [DivisionRing K] (a b : ℕ → K) :
    gcfNumField a b (-2) = 0 :=
  by rfl

@[simp]
theorem gcfNumField_neg_one {K : Type*} [DivisionRing K] (a b : ℕ → K) :
    gcfNumField a b (-1) = 1 :=
  by rfl

/-- Definitional evaluation of `gcfNumField` at nonnegative indices `n : ℕ`. -/
@[simp]
theorem gcfNumField_natCast {K : Type*} [DivisionRing K] (a b : ℕ → K) (n : ℕ) :
    gcfNumField a b n = (eulerGCFField a b).nums n :=
  by rfl

@[simp]
theorem gcfNumField_zero {K : Type*} [DivisionRing K] (a b : ℕ → K) :
    gcfNumField a b 0 = a 0 := by
  change (eulerGCFField a b).nums 0 = a 0
  simp

/-- Convergent denominators `k_n` of `eulerGCFField a b` over `K`, with `k_{-2} = 1, k_{-1} = 0`.
-/
noncomputable def gcfDenField {K : Type*} [DivisionRing K] (a b : ℕ → K) : ℤ → K
  | Int.ofNat n => (eulerGCFField a b).dens n
  | Int.negSucc 0 => 0
  | Int.negSucc 1 => 1
  | Int.negSucc _ => 0

@[simp]
theorem gcfDenField_neg_two {K : Type*} [DivisionRing K] (a b : ℕ → K) :
    gcfDenField a b (-2) = 1 :=
  by rfl

@[simp]
theorem gcfDenField_neg_one {K : Type*} [DivisionRing K] (a b : ℕ → K) :
    gcfDenField a b (-1) = 0 :=
  by rfl

/-- Definitional evaluation of `gcfDenField` at nonnegative indices `n : ℕ`. -/
@[simp]
theorem gcfDenField_natCast {K : Type*} [DivisionRing K] (a b : ℕ → K) (n : ℕ) :
    gcfDenField a b n = (eulerGCFField a b).dens n :=
  by rfl

@[simp]
theorem gcfDenField_zero {K : Type*} [DivisionRing K] (a b : ℕ → K) :
    gcfDenField a b 0 = 1 := by
  change (eulerGCFField a b).dens 0 = 1
  simp

/-- Approximation error `ε_n = h_n - ξ k_n` of `eulerGCFField a b` over `K`. -/
noncomputable def gcfErrField {K : Type*} [DivisionRing K] (a b : ℕ → K) (ξ : K) (n : ℤ) : K :=
  gcfNumField a b n - ξ * gcfDenField a b n

/-- Definitional unfolding for `gcfErrField`. -/
theorem gcfErrField_def {K : Type*} [DivisionRing K] (a b : ℕ → K) (ξ : K) (n : ℤ) :
    gcfErrField a b ξ n = gcfNumField a b n - ξ * gcfDenField a b n :=
  by rfl

@[simp]
theorem gcfErrField_neg_two {K : Type*} [DivisionRing K] (a b : ℕ → K) (ξ : K) :
    gcfErrField a b ξ (-2) = -ξ := by
  simp [gcfErrField_def]

@[simp]
theorem gcfErrField_neg_one {K : Type*} [DivisionRing K] (a b : ℕ → K) (ξ : K) :
    gcfErrField a b ξ (-1) = 1 := by
  simp [gcfErrField_def]

@[simp]
theorem gcfErrField_zero {K : Type*} [DivisionRing K] (a b : ℕ → K) (ξ : K) :
    gcfErrField a b ξ 0 = a 0 - ξ := by
  simp [gcfErrField_def]

/-- Partial numerator products `B_n = ∏ j = 1..n, b_j` over `K`, with `B_0 = 1`. -/
def partNumProdField {K : Type*} [CommRing K] (b : ℕ → K) (n : ℕ) : K :=
  ∏ j ∈ Finset.range n, b (j + 1)

/-- Definitional unfolding for `partNumProdField`. -/
theorem partNumProdField_def {K : Type*} [CommRing K] (b : ℕ → K) (n : ℕ) :
    partNumProdField b n = ∏ j ∈ Finset.range n, b (j + 1) :=
  by rfl

@[simp]
theorem partNumProdField_zero {K : Type*} [CommRing K] (b : ℕ → K) :
    partNumProdField b 0 = 1 := by
  simp [partNumProdField_def]

/-- Multiplicative recurrence `B_{n+1} = B_n * b_{n+1}` for `partNumProdField`. -/
theorem partNumProdField_succ {K : Type*} [CommRing K] (b : ℕ → K) (n : ℕ) :
    partNumProdField b (n + 1) = partNumProdField b n * b (n + 1) := by
  simp [partNumProdField_def, Finset.prod_range_succ]

/-- One-step recurrence for `gcfNumField` at every index `n : ℕ`. -/
theorem gcfNumField_succ {K : Type*} [DivisionRing K] (a b : ℕ → K) (n : ℕ) :
    gcfNumField a b (n + 1 : ℕ) =
      a (n + 1) * gcfNumField a b n + b (n + 1) * gcfNumField a b ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    change (eulerGCFField a b).nums 1 =
      a 1 * gcfNumField a b 0 + b 1 * gcfNumField a b (-1)
    rw [GenContFract.first_num_eq (eulerGCFField_s_get? a b 0)]
    simp
  | succ m =>
    have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hcast]
    change (eulerGCFField a b).nums (m + 2) =
      a (m + 2) * (eulerGCFField a b).nums (m + 1) + b (m + 2) * (eulerGCFField a b).nums m
    exact GenContFract.nums_recurrence (eulerGCFField_s_get? a b (m + 1)) rfl rfl

/-- One-step recurrence for `gcfDenField` at every index `n : ℕ`. -/
theorem gcfDenField_succ {K : Type*} [DivisionRing K] (a b : ℕ → K) (n : ℕ) :
    gcfDenField a b (n + 1 : ℕ) =
      a (n + 1) * gcfDenField a b n + b (n + 1) * gcfDenField a b ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    change (eulerGCFField a b).dens 1 =
      a 1 * gcfDenField a b 0 + b 1 * gcfDenField a b (-1)
    rw [GenContFract.first_den_eq (eulerGCFField_s_get? a b 0)]
    simp
  | succ m =>
    have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hcast]
    change (eulerGCFField a b).dens (m + 2) =
      a (m + 2) * (eulerGCFField a b).dens (m + 1) + b (m + 2) * (eulerGCFField a b).dens m
    exact GenContFract.dens_recurrence (eulerGCFField_s_get? a b (m + 1)) rfl rfl

/-- One-step recurrence for `gcfErrField` at every index `n : ℕ`. -/
theorem gcfErrField_succ {K : Type*} [Field K] (a b : ℕ → K) (ξ : K) (n : ℕ) :
    gcfErrField a b ξ (n + 1 : ℕ) =
      a (n + 1) * gcfErrField a b ξ n + b (n + 1) * gcfErrField a b ξ ((n : ℤ) - 1) := by
  simp only [gcfErrField_def, gcfNumField_succ, gcfDenField_succ]
  ring

/-- Convergent `n` of `eulerGCFField a b` equals `gcfNumField a b n / gcfDenField a b n`. -/
theorem eulerGCFField_convs_eq_div {K : Type*} [DivisionRing K] (a b : ℕ → K) (n : ℕ) :
    (eulerGCFField a b).convs n = gcfNumField a b n / gcfDenField a b n :=
  by rfl

private lemma partNumProdField_ne_zero {K : Type*} [Field K] {b : ℕ → K}
    (hb : ∀ k ≥ 1, b k ≠ 0) (n : ℕ) : partNumProdField b n ≠ 0 := by
  rw [partNumProdField, Finset.prod_ne_zero_iff]
  intro j _
  exact hb (j + 1) (by omega)

/-- Algebraic partial-sum telescoping identity over any field `K` (`Remark`, lines 1044–1050):
`∑_{k=-1}^{N-1} (a_{k+1} / B_{k+1}) ε_k^2 = ξ + ε_{N-1} ε_N / B_N`. -/
theorem gcf_err_partial_sum_field {K : Type*} [Field K] {a b : ℕ → K} (hb : ∀ k ≥ 1, b k ≠ 0)
    (ξ : K) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        a k / partNumProdField b k * (gcfErrField a b ξ ((k : ℤ) - 1)) ^ 2 =
      ξ + gcfErrField a b ξ ((N : ℤ) - 1) * gcfErrField a b ξ N / partNumProdField b N := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, zero_sub, gcfErrField_zero,
      gcfErrField_neg_one, partNumProdField_zero, div_one, one_pow, mul_one]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hcast : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by omega
    have hstep : a (N + 1) / partNumProdField b (N + 1) * (gcfErrField a b ξ N) ^ 2 =
        gcfErrField a b ξ N * gcfErrField a b ξ (N + 1 : ℕ) / partNumProdField b (N + 1) -
          gcfErrField a b ξ ((N : ℤ) - 1) * gcfErrField a b ξ N / partNumProdField b N := by
      have hb_ne : b (N + 1) ≠ 0 := hb (N + 1) (by omega)
      have hBN_ne : partNumProdField b N ≠ 0 := partNumProdField_ne_zero hb N
      have hrec := gcfErrField_succ a b ξ N
      rw [partNumProdField_succ]
      field_simp
      linear_combination -(gcfErrField a b ξ N) * hrec
    rw [hcast, hstep]
    ring

/-- General-field convergence form of Theorem `\label{th6}` (`Remark`, lines 1044–1050): over any
topological field `K` (`ContinuousAdd K`), whenever `b_k ≠ 0` (`k ≥ 1`) and the telescoping
boundary term `ε_{N-1} ε_N / B_N → 0`, the partial sums `∑_{k=-1}^{N-2} (a_{k+1}/B_{k+1}) ε_k^2`
converge to `ξ`. -/
theorem tendsto_eulerGCF_field_err_sq {K : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    {a b : ℕ → K} {ξ : K} (hb : ∀ k ≥ 1, b k ≠ 0)
    (hrem : Tendsto (fun N : ℕ ↦
      gcfErrField a b ξ ((N : ℤ) - 1) * gcfErrField a b ξ N / partNumProdField b N)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      a k / partNumProdField b k * (gcfErrField a b ξ ((k : ℤ) - 1)) ^ 2) atTop (𝓝 ξ) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun N : ℕ ↦
      ξ + gcfErrField a b ξ ((N : ℤ) - 1) * gcfErrField a b ξ N / partNumProdField b N)
      atTop (𝓝 (ξ + 0)) := tendsto_const_nhds.add hrem
  rw [add_zero] at hlim
  exact hlim.congr fun N ↦ (gcf_err_partial_sum_field hb ξ N).symm

/-! ### Euler's Continued Fraction for `log 2` -/

/-- Partial denominators `a_0 = 0`, `a_{n+1} = 1` for Euler's continued fraction for `log 2`. -/
def lnTwoCoeffA : ℕ → ℤ
  | 0 => 0
  | _ + 1 => 1

/-- Partial numerators `b_1 = 1`, `b_n = (n - 1)^2` for `n ≥ 2` for `log 2`. -/
def lnTwoCoeffB : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ((n + 1 : ℤ)) ^ 2

@[simp]
theorem lnTwoCoeffA_zero : lnTwoCoeffA 0 = 0 := by rfl

@[simp]
theorem lnTwoCoeffA_succ (n : ℕ) : lnTwoCoeffA (n + 1) = 1 := by rfl

@[simp]
theorem lnTwoCoeffB_zero : lnTwoCoeffB 0 = 0 := by rfl

@[simp]
theorem lnTwoCoeffB_one : lnTwoCoeffB 1 = 1 := by rfl

@[simp]
theorem lnTwoCoeffB_add_two (n : ℕ) : lnTwoCoeffB (n + 2) = ((n + 1 : ℤ)) ^ 2 := by rfl

private lemma one_le_lnTwoCoeffA (k : ℕ) (hk : 1 ≤ k) : 1 ≤ lnTwoCoeffA k := by
  cases k with
  | zero => omega
  | succ m => simp

private lemma one_le_lnTwoCoeffB (k : ℕ) (hk : 1 ≤ k) : 1 ≤ lnTwoCoeffB k := by
  rcases k with _ | _ | m
  · omega
  · simp
  · simp only [lnTwoCoeffB_add_two]
    nlinarith

/-- Product of partial numerators for `log 2`: `B_n = ((n - 1)!)^2` for `n ≥ 1`. -/
theorem lnTwoPartNumProd_eq {n : ℕ} (hn : 1 ≤ n) :
    partNumProd lnTwoCoeffB n = (((n - 1)! : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [partNumProd_succ]
  | succ m ih =>
    rw [partNumProd_succ, ih, lnTwoCoeffB_add_two, Nat.factorial_succ]
    push_cast
    ring

/-- Convergent denominators for `log 2` satisfy `k_n = n!`. -/
theorem lnTwo_gcfDen_eq_factorial (n : ℕ) :
    gcfDen lnTwoCoeffA lnTwoCoeffB n = (n ! : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [gcfDen_succ]
      simp
    · rw [gcfDen_succ]
      have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hcast, ih (m + 1) (by omega), ih m (by omega), lnTwoCoeffA_succ, lnTwoCoeffB_add_two,
        Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast
      ring

/-- Convergents of Euler's continued fraction for `log 2` equal partial sums of the
alternating harmonic series `∑_{j=0}^{n-1} (-1)^j / (j + 1)`. -/
theorem lnTwo_gcfConv_eq_altHarmonic (n : ℕ) :
    (eulerGCF lnTwoCoeffA lnTwoCoeffB).convs n =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    cases n with
    | zero =>
      rw [eulerGCF_convs_eq_div, eulerGCF_convs_eq_div, gcfNum_succ, lnTwo_gcfDen_eq_factorial 1]
      simp
    | succ m =>
      have hdiff : (eulerGCF lnTwoCoeffA lnTwoCoeffB).convs (m + 2) -
          (eulerGCF lnTwoCoeffA lnTwoCoeffB).convs (m + 1) =
          (-1 : ℝ) ^ (m + 1) * partNumProd lnTwoCoeffB (m + 2) /
            (gcfDen lnTwoCoeffA lnTwoCoeffB (m + 1 : ℕ) *
              gcfDen lnTwoCoeffA lnTwoCoeffB (m + 2 : ℕ)) := by
        have hk1_ne : gcfDen lnTwoCoeffA lnTwoCoeffB (m + 1 : ℕ) ≠ 0 :=
          (gcfDen_pos one_le_lnTwoCoeffA one_le_lnTwoCoeffB (m + 1)).ne'
        have hk2_ne : gcfDen lnTwoCoeffA lnTwoCoeffB (m + 2 : ℕ) ≠ 0 :=
          (gcfDen_pos one_le_lnTwoCoeffA one_le_lnTwoCoeffB (m + 2)).ne'
        have hdet := gcf_determinant lnTwoCoeffA lnTwoCoeffB (m + 1)
        rw [eulerGCF_convs_eq_div, eulerGCF_convs_eq_div]
        field_simp
        linear_combination -hdet
      have hterm : (-1 : ℝ) ^ (m + 1) * partNumProd lnTwoCoeffB (m + 2) /
          (gcfDen lnTwoCoeffA lnTwoCoeffB (m + 1 : ℕ) *
            gcfDen lnTwoCoeffA lnTwoCoeffB (m + 2 : ℕ)) =
          (-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) + 1) := by
        rw [lnTwoPartNumProd_eq (by omega), lnTwo_gcfDen_eq_factorial (m + 1),
          lnTwo_gcfDen_eq_factorial (m + 2), show m + 2 - 1 = m + 1 by omega,
          Nat.factorial_succ (m + 1)]
        have hfac_ne : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp
      rw [show m + 1 + 1 = m + 2 by ring]
      linarith

/-- The alternating harmonic series converges to `Real.log 2`. -/
theorem tendsto_altHarmonic_log_two :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1))
      atTop (𝓝 (Real.log 2)) := by
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1))
      atTop (𝓝 l) := by
    have hanti : Antitone (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) :=
      antitone_iff_forall_lt.mpr fun _ _ _ ↦ by gcongr
    have hzero : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hanti.tendsto_alternating_series_of_tendsto_zero hzero
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have m : 𝓝[<] (1 : ℝ) ≤ 𝓝 1 := tendsto_nhdsWithin_of_tendsto_nhds fun _ a ↦ a
  have habel_mul : Tendsto (fun x : ℝ ↦ x * ∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * x ^ j)
      (𝓝[<] 1) (𝓝 l) := by
    simpa using (continuous_id.continuousAt.tendsto.mono_left m).mul habel
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 1 :=
      (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left m
  have heq : (fun x : ℝ ↦ Real.log (1 + x)) =ᶠ[𝓝[<] 1]
      (fun x : ℝ ↦ x * ∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * x ^ j) := by
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1, zero_lt_one, fun y hy1 hy2 ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hy1
    rw [Set.mem_Iio] at hy2
    have hny : |-y| < 1 := by rw [abs_neg, abs_lt]; constructor <;> linarith
    have hs := (Real.hasSum_pow_div_natCast hny).tsum_eq
    have hzero : ((-y) ^ 0 / (0 : ℕ) : ℝ) = 0 := by simp
    have hshift := (Real.hasSum_pow_div_natCast hny).summable.tsum_eq_zero_add
    rw [hzero, zero_add] at hshift
    have hlog_eq : Real.log (1 + y) = -∑' n : ℕ, (-y) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [show (1 + y : ℝ) = 1 - -y by ring]
      linarith [hs, hshift]
    rw [hlog_eq, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun j ↦ ?_
    push_cast
    rw [pow_succ, neg_pow]
    ring
  have hl_eq : l = Real.log 2 := tendsto_nhds_unique (habel_mul.congr' heq.symm) hlog
  rwa [hl_eq] at hl

/-! ### Subsection 4.1: Euler Continued Fraction for `π` and Digamma Identity -/

/-- Partial denominators `a_0 = 0`, `a_1 = 1`, `a_{n+2} = 2` for Euler's continued fraction
for `π`. -/
def piCoeffA : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- Partial numerators `b_1 = 4`, `b_{n+2} = (2n + 1)^2` for Euler's continued fraction for `π`. -/
def piCoeffB : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | n + 2 => ((2 * (n : ℤ) + 1) ^ 2)

@[simp]
theorem piCoeffA_zero : piCoeffA 0 = 0 := by rfl

@[simp]
theorem piCoeffA_one : piCoeffA 1 = 1 := by rfl

@[simp]
theorem piCoeffA_add_two (n : ℕ) : piCoeffA (n + 2) = 2 := by rfl

@[simp]
theorem piCoeffB_zero : piCoeffB 0 = 0 := by rfl

@[simp]
theorem piCoeffB_one : piCoeffB 1 = 4 := by rfl

@[simp]
theorem piCoeffB_add_two (n : ℕ) : piCoeffB (n + 2) = ((2 * (n : ℤ) + 1) ^ 2) := by rfl

private lemma one_le_piCoeffA (k : ℕ) (hk : 1 ≤ k) : 1 ≤ piCoeffA k := by
  rcases k with _ | _ | m
  · omega
  · simp
  · simp

private lemma one_le_piCoeffB (k : ℕ) (hk : 1 ≤ k) : 1 ≤ piCoeffB k := by
  rcases k with _ | _ | m
  · omega
  · simp
  · simp only [piCoeffB_add_two]
    nlinarith

/-- Product of partial numerators for `π`: `B_{n+1} = 4 * ((2n - 1)‼)^2` for `n ≥ 1`. -/
theorem piPartNumProd_eq {n : ℕ} (hn : 1 ≤ n) :
    partNumProd piCoeffB (n + 1) = 4 * ((2 * n - 1)‼ : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp [partNumProd_succ]
  | succ m ih =>
    have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hsub2 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
    rw [partNumProd_succ, ih, hsub1, hsub2, Nat.doubleFactorial_add_two, piCoeffB_add_two]
    push_cast
    ring

/-- Convergent denominators for `π` satisfy `k_n = (2n - 1)‼` for `n ≥ 1`. -/
theorem pi_gcfDen_eq_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    gcfDen piCoeffA piCoeffB n = ((2 * n - 1)‼ : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [gcfDen_succ]
      simp
    · rw [gcfDen_succ, gcfDen_succ]
      simp
      norm_num
    · have hrec := gcfDen_succ piCoeffA piCoeffB (k + 2)
      have hcast : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hcast] at hrec
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hsub0 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hsub1 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
      have hsub2 : 2 * (k + 1 + 1 + 1) - 1 = 2 * k + 5 := by omega
      rw [show k + 2 + 1 = k + 1 + 1 + 1 by ring, hrec, ih1, ih0, piCoeffA_add_two,
        piCoeffB_add_two, hsub0, hsub1, hsub2]
      have hd1 : (2 * k + 3)‼ = (2 * k + 3) * (2 * k + 1)‼ := Nat.doubleFactorial_add_two _
      have hd2 : (2 * k + 5)‼ = (2 * k + 5) * (2 * k + 3)‼ := Nat.doubleFactorial_add_two _
      rw [hd2, hd1]
      push_cast
      ring

/-- For `n ≥ 1`, the convergents of Euler's continued fraction for `π` equal `4` times the
partial sums of the Leibniz series. -/
theorem pi_gcfConv_eq_leibniz {n : ℕ} (hn : 1 ≤ n) :
    gcfNum piCoeffA piCoeffB n / gcfDen piCoeffA piCoeffB n =
      4 * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (2 * j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    rw [zero_add, gcfNum_succ, pi_gcfDen_eq_doubleFactorial (by omega)]
    simp
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by ring, Finset.sum_range_succ, mul_add, ← ih]
    have hdiff : gcfNum piCoeffA piCoeffB (m + 2 : ℕ) / gcfDen piCoeffA piCoeffB (m + 2 : ℕ) -
        gcfNum piCoeffA piCoeffB (m + 1 : ℕ) / gcfDen piCoeffA piCoeffB (m + 1 : ℕ) =
        (-1 : ℝ) ^ (m + 1) * partNumProd piCoeffB (m + 2) /
          (gcfDen piCoeffA piCoeffB (m + 1 : ℕ) * gcfDen piCoeffA piCoeffB (m + 2 : ℕ)) := by
      have hk1_ne : gcfDen piCoeffA piCoeffB (m + 1 : ℕ) ≠ 0 :=
        (gcfDen_pos one_le_piCoeffA one_le_piCoeffB (m + 1)).ne'
      have hk2_ne : gcfDen piCoeffA piCoeffB (m + 2 : ℕ) ≠ 0 :=
        (gcfDen_pos one_le_piCoeffA one_le_piCoeffB (m + 2)).ne'
      have hdet := gcf_determinant piCoeffA piCoeffB (m + 1)
      field_simp
      linear_combination -hdet
    have hterm : (-1 : ℝ) ^ (m + 1) * partNumProd piCoeffB (m + 2) /
        (gcfDen piCoeffA piCoeffB (m + 1 : ℕ) * gcfDen piCoeffA piCoeffB (m + 2 : ℕ)) =
        4 * ((-1 : ℝ) ^ (m + 1) / (2 * (((m + 1 : ℕ) : ℝ)) + 1)) := by
      rw [piPartNumProd_eq (by omega), pi_gcfDen_eq_doubleFactorial (by omega),
        pi_gcfDen_eq_doubleFactorial (by omega)]
      have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hsub2 : 2 * (m + 2) - 1 = (2 * m + 1) + 2 := by omega
      rw [hsub1, hsub2, Nat.doubleFactorial_add_two]
      have hdf_ne : ((2 * m + 1)‼ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      push_cast
      field_simp
      ring
    linarith

/-- The convergents of `eulerGCF piCoeffA piCoeffB` converge to `Real.pi`. -/
theorem tendsto_pi_gcfConv :
    Tendsto (eulerGCF piCoeffA piCoeffB).convs atTop (𝓝 Real.pi) := by
  have hpi : Tendsto (fun n : ℕ ↦ 4 * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (2 * j + 1))
      atTop (𝓝 Real.pi) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using
      Real.tendsto_sum_pi_div_four.const_mul 4
  refine hpi.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [eulerGCF_convs_eq_div, pi_gcfConv_eq_leibniz hn]

/-- Tail `π / 4 - ∑_{j=0}^{n-1} (-1)^j / (2j + 1)` of the Leibniz series. -/
noncomputable def leibnizTail (n : ℕ) : ℝ :=
  Real.pi / 4 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (2 * j + 1)

/-- Definitional unfolding for `leibnizTail`. -/
theorem leibnizTail_def (n : ℕ) :
    leibnizTail n = Real.pi / 4 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (2 * j + 1) :=
  by rfl

/-- Partial tails of the Leibniz series converge to `leibnizTail n`. -/
theorem tendsto_leibnizTail (n : ℕ) :
    Tendsto (fun M ↦ ∑ j ∈ Finset.Ico n M, (-1 : ℝ) ^ j / (2 * j + 1))
      atTop (𝓝 (leibnizTail n)) := by
  have hlim : Tendsto (fun M ↦ (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / (2 * j + 1)) -
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (2 * j + 1)) atTop (𝓝 (leibnizTail n)) :=
    Real.tendsto_sum_pi_div_four.sub_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n] with M hM
  rw [Finset.sum_Ico_eq_sub _ hM]

/-- Error-sum identity for `π`:
`∑_{n=1}^∞ 8 (∑_{j=n}^∞ (-1)^j / (2j + 1))^2 = π - π^2 / 4`. -/
theorem hasSum_pi_sub_pi_sq_div_four_leibniz :
    HasSum (fun n : ℕ ↦ 8 * (leibnizTail (n + 1)) ^ 2) (Real.pi - Real.pi ^ 2 / 4) := by
  have hmain := hasSum_eulerGCF_err_sq one_le_piCoeffA one_le_piCoeffB tendsto_pi_gcfConv
  rw [← hasSum_nat_add_iff' 2] at hmain
  have hinit : Real.pi - ∑ i ∈ Finset.range 2, (piCoeffA i : ℝ) / partNumProd piCoeffB i *
      (gcfErr piCoeffA piCoeffB Real.pi ((i : ℤ) - 1)) ^ 2 = Real.pi - Real.pi ^ 2 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, partNumProd_succ]
    simp only [Nat.cast_zero, zero_sub, piCoeffA_zero, Int.cast_zero, partNumProd_zero,
      div_one, gcfErr_neg_one, one_pow, mul_one, zero_add, Nat.cast_one, sub_self,
      piCoeffA_one, Int.cast_one, piCoeffB_one, Int.cast_ofNat, one_mul, gcfErr_zero,
      zero_sub]
    ring
  rw [hinit] at hmain
  refine hmain.congr_fun fun n ↦ ?_
  have hcast : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by omega
  have hkn := pi_gcfDen_eq_doubleFactorial (n := n + 1) (by omega)
  have hBn := piPartNumProd_eq (n := n + 1) (by omega)
  have hconv := pi_gcfConv_eq_leibniz (n := n + 1) (by omega)
  have herr : gcfErr piCoeffA piCoeffB Real.pi (n + 1 : ℕ) =
      -4 * ((2 * (n + 1) - 1)‼ : ℝ) * leibnizTail (n + 1) := by
    rw [gcfErr_def, hkn]
    have hnum : gcfNum piCoeffA piCoeffB (n + 1 : ℕ) =
        ((2 * (n + 1) - 1)‼ : ℝ) *
          (4 * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j / (2 * j + 1)) := by
      rw [← hconv, ← hkn]
      have hk_ne : gcfDen piCoeffA piCoeffB (n + 1 : ℕ) ≠ 0 :=
        (gcfDen_pos one_le_piCoeffA one_le_piCoeffB (n + 1)).ne'
      field_simp
    rw [hnum, leibnizTail_def]
    ring
  have hdf_ne : ((2 * (n + 1) - 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [hcast, piCoeffA_add_two, hBn, herr]
  push_cast
  field_simp
  ring

/-- Paired reciprocal series evaluation in terms of complex digamma differences away from poles:
`∑_{k=0}^∞ (1 / (a + k) - 1 / (b + k)) = ψ(b) - ψ(a)` for `a, b ∉ {0, -1, -2, …}`. -/
theorem hasSum_one_div_sub_one_div_eq_digamma_sub_complex {a b : ℂ}
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) :
    HasSum (fun k : ℕ ↦ 1 / (a + k) - 1 / (b + k)) (Complex.digamma b - Complex.digamma a) := by
  have hb_has : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (b + k))
      (Complex.digamma b + Real.eulerMascheroniConstant) := by
    have hs := (Complex.summable_gaussSeries b).hasSum
    have heq : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (b + n)) =
        Complex.digamma b + Real.eulerMascheroniConstant := by
      linear_combination -(Complex.digamma_eq_gaussSeries hb)
    rwa [heq] at hs
  have ha_has : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (a + k))
      (Complex.digamma a + Real.eulerMascheroniConstant) := by
    have hs := (Complex.summable_gaussSeries a).hasSum
    have heq : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (a + n)) =
        Complex.digamma a + Real.eulerMascheroniConstant := by
      linear_combination -(Complex.digamma_eq_gaussSeries ha)
    rwa [heq] at hs
  have hsub : HasSum (fun k : ℕ ↦ 1 / (a + k) - 1 / (b + k))
      ((Complex.digamma b + Real.eulerMascheroniConstant) -
        (Complex.digamma a + Real.eulerMascheroniConstant)) :=
    (hb_has.sub ha_has).congr_fun fun k ↦ by ring
  rwa [show (Complex.digamma b + (Real.eulerMascheroniConstant : ℂ)) -
      (Complex.digamma a + (Real.eulerMascheroniConstant : ℂ)) =
      Complex.digamma b - Complex.digamma a by ring] at hsub

/-- Paired reciprocal series evaluation in terms of real digamma differences away from poles:
`∑_{k=0}^∞ (1 / (x + k) - 1 / (y + k)) = ψ(y) - ψ(x)` for `x, y ∉ {0, -1, -2, …}`. -/
theorem hasSum_one_div_sub_one_div_eq_digamma_sub {x y : ℝ}
    (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (hy : ∀ m : ℕ, y ≠ -(m : ℝ)) :
    HasSum (fun k : ℕ ↦ 1 / (x + k) - 1 / (y + k)) (Real.digamma y - Real.digamma x) := by
  have hnx : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    hx m (by exact_mod_cast congrArg Complex.re hm)
  have hny : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    hy m (by exact_mod_cast congrArg Complex.re hm)
  have hre := Complex.reCLM.hasSum (hasSum_one_div_sub_one_div_eq_digamma_sub_complex hnx hny)
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.digamma_ofReal] at hre
  refine hre.congr_fun fun k ↦ ?_
  have hsub_c : (1 / ((x : ℂ) + k) - 1 / ((y : ℂ) + k)).re =
      (((1 / (x + k) - 1 / (y + k) : ℝ) : ℂ)).re := by
    congr 1; push_cast; ring
  rw [← Complex.sub_re, hsub_c, Complex.ofReal_re]

private lemma ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) :=
  fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma tendsto_add_two_mul_atTop (n : ℕ) :
    Tendsto (fun K : ℕ ↦ n + 2 * K) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩

/-- Digamma formula for the Leibniz tail:
`leibnizTail n = (-1)^n / 4 * (ψ((2n + 3) / 4) - ψ((2n + 1) / 4))`. -/
theorem leibnizTail_eq_digamma_sub (n : ℕ) :
    leibnizTail n =
      (-1 : ℝ) ^ n / 4 *
        (Real.digamma ((2 * (n : ℝ) + 3) / 4) - Real.digamma ((2 * (n : ℝ) + 1) / 4)) := by
  have hx := ne_neg_nat_of_pos (show (0 : ℝ) < (2 * (n : ℝ) + 1) / 4 by positivity)
  have hy := ne_neg_nat_of_pos (show (0 : ℝ) < (2 * (n : ℝ) + 3) / 4 by positivity)
  have hdig := (hasSum_one_div_sub_one_div_eq_digamma_sub hx hy).mul_left ((-1 : ℝ) ^ n / 4)
  have hpair (K : ℕ) :
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ n / 4 *
          (1 / ((2 * (n : ℝ) + 1) / 4 + k) - 1 / ((2 * (n : ℝ) + 3) / 4 + k)) =
        ∑ j ∈ Finset.Ico n (n + 2 * K), (-1 : ℝ) ^ j / (2 * j + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show n + 2 * (K + 1) = (n + 2 * K + 1) + 1 by ring,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      have hterm : (-1 : ℝ) ^ n / 4 *
          (1 / ((2 * (n : ℝ) + 1) / 4 + K) - 1 / ((2 * (n : ℝ) + 3) / 4 + K)) =
          (-1 : ℝ) ^ (n + 2 * K) / (2 * (n + 2 * K : ℕ) + 1) +
            (-1 : ℝ) ^ (n + 2 * K + 1) / (2 * (n + 2 * K + 1 : ℕ) + 1) := by
        have hp1 : (-1 : ℝ) ^ (n + 2 * K) = (-1 : ℝ) ^ n := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hp2 : (-1 : ℝ) ^ (n + 2 * K + 1) = -(-1 : ℝ) ^ n := by
          rw [pow_succ, hp1, mul_neg_one]
        rw [hp1, hp2]
        push_cast
        have hd1 : (0 : ℝ) < 2 * ((n : ℝ) + 2 * (K : ℝ)) + 1 := by positivity
        have hd2 : (0 : ℝ) < 2 * ((n : ℝ) + 2 * (K : ℝ) + 1) + 1 := by positivity
        have hd3 : (0 : ℝ) < (2 * (n : ℝ) + 1) / 4 + (K : ℝ) := by positivity
        have hd4 : (0 : ℝ) < (2 * (n : ℝ) + 3) / 4 + (K : ℝ) := by positivity
        field_simp
        ring
      linarith
  have ht1 := hdig.tendsto_sum_nat
  have ht2 : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.Ico n (n + 2 * K), (-1 : ℝ) ^ j / (2 * j + 1))
      atTop (𝓝 (leibnizTail n)) :=
    (tendsto_leibnizTail n).comp (tendsto_add_two_mul_atTop n)
  have ht1' : Tendsto
      (fun K : ℕ ↦ ∑ j ∈ Finset.Ico n (n + 2 * K), (-1 : ℝ) ^ j / (2 * j + 1)) atTop
      (𝓝 ((-1 : ℝ) ^ n / 4 *
        (Real.digamma ((2 * (n : ℝ) + 3) / 4) - Real.digamma ((2 * (n : ℝ) + 1) / 4)))) := by
    simpa only [← hpair] using ht1
  exact tendsto_nhds_unique ht2 ht1'

/-- Digamma error-sum identity for `π` (Remark `\label{rk6}`):
`∑_{n=1}^∞ (1 / 2) * (ψ((2n + 3) / 4) - ψ((2n + 1) / 4))^2 = π - π^2 / 4`. -/
theorem hasSum_pi_sub_pi_sq_div_four_digamma :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) *
        (Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 3) / 4) -
          Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 1) / 4)) ^ 2)
      (Real.pi - Real.pi ^ 2 / 4) := by
  refine hasSum_pi_sub_pi_sq_div_four_leibniz.congr_fun fun n ↦ ?_
  rw [leibnizTail_eq_digamma_sub (n + 1)]
  have hsq : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  symm
  calc 8 * ((-1 : ℝ) ^ (n + 1) / 4 *
      (Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 3) / 4) -
        Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 1) / 4))) ^ 2
      = (8 / 16 : ℝ) * ((-1 : ℝ) ^ (n + 1)) ^ 2 *
          (Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 3) / 4) -
            Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 1) / 4)) ^ 2 := by ring
    _ = (1 / 2 : ℝ) *
          (Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 3) / 4) -
            Real.digamma ((2 * ((n + 1 : ℕ) : ℝ) + 1) / 4)) ^ 2 := by
        rw [hsq]; norm_num

/-! ### Subsection 4.2: Alternating Harmonic and Digamma Identities for `log 2` -/

/-- Tail `log 2 - ∑_{j=0}^{n-1} (-1)^j / (j + 1)` of the alternating harmonic series. -/
noncomputable def altHarmonicTail (n : ℕ) : ℝ :=
  Real.log 2 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1)

/-- Definitional unfolding for `altHarmonicTail`. -/
theorem altHarmonicTail_def (n : ℕ) :
    altHarmonicTail n = Real.log 2 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1) :=
  by rfl

/-- Partial tails of the alternating harmonic series converge to `altHarmonicTail n`. -/
theorem tendsto_altHarmonicTail (n : ℕ) :
    Tendsto (fun M ↦ ∑ j ∈ Finset.Ico n M, (-1 : ℝ) ^ j / (j + 1))
      atTop (𝓝 (altHarmonicTail n)) := by
  have hlim : Tendsto (fun M ↦ (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / (j + 1)) -
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1)) atTop (𝓝 (altHarmonicTail n)) :=
    tendsto_altHarmonic_log_two.sub_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n] with M hM
  rw [Finset.sum_Ico_eq_sub _ hM]

/-- Error-sum identity for `log 2`:
`∑_{n=0}^∞ (∑_{j=n+1}^∞ (-1)^{j+1} / j)^2 = log 2`. -/
theorem hasSum_log_two_altHarmonic :
    HasSum (fun n : ℕ ↦ (altHarmonicTail n) ^ 2) (Real.log 2) := by
  have htend : Tendsto (eulerGCF lnTwoCoeffA lnTwoCoeffB).convs atTop (𝓝 (Real.log 2)) :=
    tendsto_altHarmonic_log_two.congr fun n ↦ (lnTwo_gcfConv_eq_altHarmonic n).symm
  have hmain := hasSum_eulerGCF_err_sq one_le_lnTwoCoeffA one_le_lnTwoCoeffB htend
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hmain
  have hf0 : (lnTwoCoeffA 0 : ℝ) / partNumProd lnTwoCoeffB 0 *
      (gcfErr lnTwoCoeffA lnTwoCoeffB (Real.log 2) ((0 : ℕ) - 1)) ^ 2 = 0 := by
    simp
  rw [hf0, sub_zero] at hmain
  refine hmain.congr_fun fun n ↦ ?_
  have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  have hkn := lnTwo_gcfDen_eq_factorial n
  have hBn := lnTwoPartNumProd_eq (n := n + 1) (by omega)
  have hconv := lnTwo_gcfConv_eq_altHarmonic n
  have herr : gcfErr lnTwoCoeffA lnTwoCoeffB (Real.log 2) n =
      -(n ! : ℝ) * altHarmonicTail n := by
    rw [gcfErr_def, hkn]
    have hnum : gcfNum lnTwoCoeffA lnTwoCoeffB n =
        (n ! : ℝ) * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (j + 1) := by
      rw [← hconv, eulerGCF_convs_eq_div, hkn]
      have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    rw [hnum, altHarmonicTail_def]
    ring
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hcast, lnTwoCoeffA_succ, hBn, herr, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- Digamma formula for the alternating harmonic tail:
`altHarmonicTail n = (-1)^n / 2 * (ψ(n / 2 + 1) - ψ(n / 2 + 1 / 2))`. -/
theorem altHarmonicTail_eq_digamma_sub (n : ℕ) :
    altHarmonicTail n =
      (-1 : ℝ) ^ n / 2 * (Real.digamma ((n : ℝ) / 2 + 1) - Real.digamma ((n : ℝ) / 2 + 1 / 2)) := by
  have hx := ne_neg_nat_of_pos (show (0 : ℝ) < (n : ℝ) / 2 + 1 / 2 by positivity)
  have hy := ne_neg_nat_of_pos (show (0 : ℝ) < (n : ℝ) / 2 + 1 by positivity)
  have hdig := (hasSum_one_div_sub_one_div_eq_digamma_sub hx hy).mul_left ((-1 : ℝ) ^ n / 2)
  have hpair (K : ℕ) :
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ n / 2 *
          (1 / ((n : ℝ) / 2 + 1 / 2 + k) - 1 / ((n : ℝ) / 2 + 1 + k)) =
        ∑ j ∈ Finset.Ico n (n + 2 * K), (-1 : ℝ) ^ j / (j + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show n + 2 * (K + 1) = (n + 2 * K + 1) + 1 by ring,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      have hterm : (-1 : ℝ) ^ n / 2 *
          (1 / ((n : ℝ) / 2 + 1 / 2 + K) - 1 / ((n : ℝ) / 2 + 1 + K)) =
          (-1 : ℝ) ^ (n + 2 * K) / ((n + 2 * K : ℕ) + 1) +
            (-1 : ℝ) ^ (n + 2 * K + 1) / ((n + 2 * K + 1 : ℕ) + 1) := by
        have hp1 : (-1 : ℝ) ^ (n + 2 * K) = (-1 : ℝ) ^ n := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hp2 : (-1 : ℝ) ^ (n + 2 * K + 1) = -(-1 : ℝ) ^ n := by
          rw [pow_succ, hp1, mul_neg_one]
        rw [hp1, hp2]
        push_cast
        have hd1 : (0 : ℝ) < (n : ℝ) + 2 * (K : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 * (K : ℝ) + 1 + 1 := by positivity
        have hd3 : (0 : ℝ) < (n : ℝ) / 2 + 1 / 2 + (K : ℝ) := by positivity
        have hd4 : (0 : ℝ) < (n : ℝ) / 2 + 1 + (K : ℝ) := by positivity
        field_simp
        ring
      linarith
  have ht1 := hdig.tendsto_sum_nat
  have ht2 : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.Ico n (n + 2 * K), (-1 : ℝ) ^ j / (j + 1))
      atTop (𝓝 (altHarmonicTail n)) :=
    (tendsto_altHarmonicTail n).comp (tendsto_add_two_mul_atTop n)
  have ht1' : Tendsto
      (fun K : ℕ ↦ ∑ j ∈ Finset.Ico n (n + 2 * K), (-1 : ℝ) ^ j / (j + 1)) atTop
      (𝓝 ((-1 : ℝ) ^ n / 2 *
        (Real.digamma ((n : ℝ) / 2 + 1) - Real.digamma ((n : ℝ) / 2 + 1 / 2)))) := by
    simpa only [← hpair] using ht1
  exact tendsto_nhds_unique ht2 ht1'

/-- Digamma error-sum identity for `log 2`:
`∑_{n=0}^∞ (1 / 4) * (ψ(n / 2 + 1) - ψ(n / 2 + 1 / 2))^2 = log 2`. -/
theorem hasSum_log_two_digamma :
    HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) *
        (Real.digamma ((n : ℝ) / 2 + 1) - Real.digamma ((n : ℝ) / 2 + 1 / 2)) ^ 2)
      (Real.log 2) := by
  refine hasSum_log_two_altHarmonic.congr_fun fun n ↦ ?_
  rw [altHarmonicTail_eq_digamma_sub n]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  symm
  calc ((-1 : ℝ) ^ n / 2 *
      (Real.digamma ((n : ℝ) / 2 + 1) - Real.digamma ((n : ℝ) / 2 + 1 / 2))) ^ 2
      = (1 / 4 : ℝ) * ((-1 : ℝ) ^ n) ^ 2 *
          (Real.digamma ((n : ℝ) / 2 + 1) - Real.digamma ((n : ℝ) / 2 + 1 / 2)) ^ 2 := by ring
    _ = (1 / 4 : ℝ) *
          (Real.digamma ((n : ℝ) / 2 + 1) - Real.digamma ((n : ℝ) / 2 + 1 / 2)) ^ 2 := by
        rw [hsq]; norm_num

end Papers.arxiv_2601_07862
