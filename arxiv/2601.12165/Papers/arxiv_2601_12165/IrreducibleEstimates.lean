module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.KeyEstimate
public import Papers.arxiv_2601_12165.PartitionsRenewal
public import Papers.arxiv_2601_12165.RootStates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irreducible Coefficient Estimates on the Cylinder

Formalization of the coefficient bound (`eq:wbest`), the decay rate `C_q(γ)` (`def:Cgamma`), and
the exponential norm bound for irreducible cylinder contributions (`eq:normirrep` and its
sharpened `q ≥ 2` slack form) from Section 1.3 (`FQHS_as_MPS_Arxiv.tex`, lines 458--465) and
Section 3.4 (`FQHS_as_MPS_Arxiv.tex`, lines 1472--1558) of Severin Schraven and Simone Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v1`).

## Main declarations

- `irredSegLen`, `cylCoeffConst`, `cylDecayRate`: irreducible segment length `D_{b,N}`,
  coefficient growth constant `c_q = -2 log(1 - exp(-(4q + 1)))`, and decay rate `C_q(γ)`.
- `abs_wCoeff_le`: recursive permutation bound on `‖w_b(λ)‖` (`eq:wbest`).
- `irredCoeffSqSum`, `irredCoeffSqSum_length_one`: sum of squared moduli of irreducible
  coefficients and its length-one evaluation `α₁(b) = 1`.
- `sum_irred_norm_sq_coeff_le`, `sum_irred_norm_sq_coeff_le_of_pos`,
  `sum_irred_norm_sq_coeff_slack_le`, `sum_irred_norm_sq_coeff_slack_le_of_pos`: sharp exponential
  upper bounds on `irredCoeffSqSum`.

## Source correspondence

- `def:Cgamma` (`FQHS_as_MPS_Arxiv.tex`, lines 462--465): `cylDecayRate`, `cylDecayRate_pos_imp`,
  `exists_cylDecayRate_pos`.
- `eq:wbest` (`FQHS_as_MPS_Arxiv.tex`, lines 1473--1477): `abs_wCoeff_le`.
- `eq:normirrep` (`FQHS_as_MPS_Arxiv.tex`, lines 1532--1557): `irredCoeffSqSum`,
  `irredCoeffSqSum_length_one`, `sum_irred_norm_sq_coeff_le`, `sum_irred_norm_sq_coeff_le_of_pos`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open scoped InnerProductSpace Papers.arxiv_2601_12165

/-! ### 1. Irreducible Segment Length and Decay Constants -/

/-- Irreducible segment length `D_{b,N} = q(N - 1) + (b_{N-1} - b₀)`. -/
def irredSegLen (q : ℕ) {N : ℕ} (b : OrdPartition N) : ℕ :=
  q * (N - 1) + (b.lastVal - b.headVal)

/-- Definitional unfolding lemma for `irredSegLen`. -/
theorem irredSegLen_def (q : ℕ) {N : ℕ} (b : OrdPartition N) :
    irredSegLen q b = q * (N - 1) + (b.lastVal - b.headVal) := by rfl

/-- On length-`1` root partitions, the irreducible segment length vanishes. -/
@[simp] theorem irredSegLen_length_one (q : ℕ) (b : OrdPartition 1) : irredSegLen q b = 0 := by
  rw [irredSegLen_def, Nat.sub_self, mul_zero, zero_add]
  rw [b.lastVal_of_pos one_pos, b.headVal_of_pos one_pos]
  simp

/-- Lower bound `q(N - 1) ≤ D_{b,N}` on the irreducible segment length. -/
theorem q_mul_pred_le_irredSegLen (q : ℕ) {N : ℕ} (b : OrdPartition N) :
    q * (N - 1) ≤ irredSegLen q b := by
  rw [irredSegLen_def]
  exact Nat.le_add_right _ _

/-- Coefficient growth constant `c_q = -2 log(1 - exp(-(4q + 1)))`. -/
def cylCoeffConst (q : ℕ) : ℝ :=
  -2 * Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1)))

/-- Definitional unfolding lemma for `cylCoeffConst`. -/
theorem cylCoeffConst_def (q : ℕ) :
    cylCoeffConst q = -2 * Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1))) := by rfl

/-- Strict positivity of `cylCoeffConst q` for all `q : ℕ`. -/
theorem cylCoeffConst_pos (q : ℕ) : 0 < cylCoeffConst q := by
  rw [cylCoeffConst_def]
  have hlt1 : Real.exp (-(4 * (q : ℝ) + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hpos : 0 < 1 - Real.exp (-(4 * (q : ℝ) + 1)) := sub_pos.mpr hlt1
  have hlt_one : 1 - Real.exp (-(4 * (q : ℝ) + 1)) < 1 :=
    sub_lt_self 1 (Real.exp_pos _)
  have hlog_neg : Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1))) < 0 :=
    Real.log_neg hpos hlt_one
  linarith

/-- `cylCoeffConst` is antitone on `ℕ`: larger `q` gives smaller `c_q`. -/
theorem cylCoeffConst_antitone_on {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    cylCoeffConst q₂ ≤ cylCoeffConst q₁ := by
  rw [cylCoeffConst_def, cylCoeffConst_def]
  have hqR : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
  have hexp : Real.exp (-(4 * (q₂ : ℝ) + 1)) ≤ Real.exp (-(4 * (q₁ : ℝ) + 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpos₁ : 0 < 1 - Real.exp (-(4 * (q₁ : ℝ) + 1)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hsub : 1 - Real.exp (-(4 * (q₁ : ℝ) + 1)) ≤ 1 - Real.exp (-(4 * (q₂ : ℝ) + 1)) := by
    linarith
  have hlog : Real.log (1 - Real.exp (-(4 * (q₁ : ℝ) + 1))) ≤
      Real.log (1 - Real.exp (-(4 * (q₂ : ℝ) + 1))) :=
    Real.log_le_log hpos₁ hsub
  linarith

private lemma neg_log_one_sub_exp_neg_le {t : ℝ} (ht : 0 < t) :
    -Real.log (1 - Real.exp (-t)) ≤ 1 / (Real.exp t - 1) := by
  have hx_pos : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hlog : -Real.log (1 - Real.exp (-t)) ≤ (1 - Real.exp (-t))⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
  have het : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne1 : 1 - Real.exp (-t) ≠ 0 := hx_pos.ne'
  have hne2 : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  have heq : (1 - Real.exp (-t))⁻¹ - 1 = 1 / (Real.exp t - 1) := by
    rw [inv_eq_one_div, div_sub_one hne1, div_eq_div_iff hne1 hne2]
    rw [sub_sub_cancel, mul_sub, mul_one, one_mul, mul_comm (Real.exp (-t)), het]
  exact heq ▸ hlog

/-- Numerical upper bound `c₁ < 0.02`. -/
theorem cylCoeffConst_one_lt : cylCoeffConst 1 < 0.02 := by
  rw [cylCoeffConst_def]
  have harg : 4 * ((1 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [harg]
  have hle : -2 * Real.log (1 - Real.exp (-5)) ≤ 2 * (1 / (Real.exp 5 - 1)) := by
    have h := neg_log_one_sub_exp_neg_le (by norm_num : (0 : ℝ) < 5)
    linarith
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp5 : (148 : ℝ) < Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have hp : (2.718 : ℝ) ^ (5 : ℕ) < Real.exp 1 ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    linarith [show (148 : ℝ) < (2.718 : ℝ) ^ (5 : ℕ) by norm_num]
  have hinv : 1 / (Real.exp 5 - 1) < 1 / (147 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

/-- Numerical upper bound `c₂ < 0.0006`. -/
theorem cylCoeffConst_two_lt : cylCoeffConst 2 < 0.0006 := by
  rw [cylCoeffConst_def]
  have harg : 4 * ((2 : ℕ) : ℝ) + 1 = 9 := by norm_num
  rw [harg]
  have hle : -2 * Real.log (1 - Real.exp (-9)) ≤ 2 * (1 / (Real.exp 9 - 1)) := by
    have h := neg_log_one_sub_exp_neg_le (by norm_num : (0 : ℝ) < 9)
    linarith
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp9 : (8000 : ℝ) < Real.exp 9 := by
    have h9 : Real.exp 9 = Real.exp 1 ^ (9 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [h9]
    have hp : (2.718 : ℝ) ^ (9 : ℕ) < Real.exp 1 ^ (9 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    linarith [show (8000 : ℝ) < (2.718 : ℝ) ^ (9 : ℕ) by norm_num]
  have hinv : 1 / (Real.exp 9 - 1) < 1 / (7999 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

/-- Cylinder decay rate
`C_q(γ) = (γ² - 2(4q + 1)) - 2 q⁻¹ log(1 - exp(-(4q + 1))) - π √(2 / 3)`. -/
def cylDecayRate (q : ℕ) (γ : ℝ) : ℝ :=
  (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) -
    2 / (q : ℝ) * Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1))) -
    Real.pi * Real.sqrt (2 / 3)

/-- Definitional unfolding lemma for `cylDecayRate`. -/
theorem cylDecayRate_def (q : ℕ) (γ : ℝ) :
    cylDecayRate q γ =
      (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) -
        2 / (q : ℝ) * Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1))) -
        Real.pi * Real.sqrt (2 / 3) := by rfl

/-- Expression of `cylDecayRate` in terms of `cylCoeffConst q`. -/
theorem cylDecayRate_eq_add_cylCoeffConst (q : ℕ) (γ : ℝ) :
    cylDecayRate q γ =
      (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) + cylCoeffConst q / (q : ℝ) -
        Real.pi * Real.sqrt (2 / 3) := by
  rw [cylDecayRate_def, cylCoeffConst_def]
  ring

/-- Positivity of `cylDecayRate q γ` for `1 ≤ q` implies `2(4q + 1) < γ²`. -/
theorem cylDecayRate_pos_imp {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} (hC : 0 < cylDecayRate q γ) :
    2 * (4 * (q : ℝ) + 1) < γ ^ 2 := by
  rw [cylDecayRate_eq_add_cylCoeffConst] at hC
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc_le : cylCoeffConst q / (q : ℝ) < 0.02 := by
    have h1 : cylCoeffConst q / (q : ℝ) ≤ cylCoeffConst q / 1 :=
      div_le_div_of_nonneg_left (cylCoeffConst_pos q).le zero_lt_one hqR
    rw [div_one] at h1
    exact h1.trans_lt ((cylCoeffConst_antitone_on hq).trans_lt cylCoeffConst_one_lt)
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsqrt : (0.816 : ℝ) < Real.sqrt (2 / 3) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hprod : (2.4 : ℝ) < Real.pi * Real.sqrt (2 / 3) := by nlinarith
  linarith

/-- For every `q ≥ 1`, `C_q(γ) > 0` holds for all sufficiently large `γ > 0`. -/
theorem exists_cylDecayRate_pos {q : ℕ} (hq : 1 ≤ q) :
    ∃ γ₀ > 0, ∀ γ ≥ γ₀, 0 < cylDecayRate q γ := by
  refine ⟨Real.sqrt (2 * (4 * (q : ℝ) + 1) + Real.pi * Real.sqrt (2 / 3) + 1),
    Real.sqrt_pos.mpr (by positivity), fun γ hγ ↦ ?_⟩
  rw [cylDecayRate_eq_add_cylCoeffConst]
  have hsq : 2 * (4 * (q : ℝ) + 1) + Real.pi * Real.sqrt (2 / 3) + 1 ≤ γ ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (2 * (4 * (q : ℝ) + 1) + Real.pi * Real.sqrt (2 / 3) + 1) :=
      Real.sqrt_nonneg _
    have hp := pow_le_pow_left₀ hnn hγ 2
    rwa [Real.sq_sqrt (by positivity)] at hp
  have hq_pos : 0 < cylCoeffConst q / (q : ℝ) :=
    div_pos (cylCoeffConst_pos q) (by exact_mod_cast hq)
  linarith

/-! ### 2. Coefficient Bound `abs_wCoeff_le` -/

/-- Upper bound on the shifted MPS coefficient `w_b(λ)` for `1 ≤ N` (generalizing `eq:wbest`,
valid for arbitrary `b lam : OrdPartition N` without requiring `λ ⪯ λ^{(q)}_N(b)`). -/
theorem abs_wCoeff_le (q : ℕ) {N : ℕ} (hN : 1 ≤ N) (b lam : OrdPartition N) :
    ‖wCoeff q b lam‖ ≤
      Real.exp ((4 * (q : ℝ) + 1) * gammaWeight q b lam) /
        (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (N - 1) := by
  rw [wCoeff_def, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (b.occFact : ℝ)) *
        ‖∑ τ : Equiv.Perm (Fin N),
          ⟪fockVac, toFock (wProdWith q N (fun j ↦ (lam j : ℤ))
            (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ‖
    _ ≤ (1 / (b.occFact : ℝ)) *
          ∑ τ : Equiv.Perm (Fin N),
            ‖⟪fockVac, toFock (wProd q (fun j ↦ (lam j : ℤ) - (b (τ j) : ℤ)) coreVac)⟫_ℂ‖ := by
      gcongr
      simpa only [wProdWith_def] using norm_sum_le _ _
    _ ≤ Real.exp ((4 * (q : ℝ) + 1) * gammaWeight q b lam) /
          (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (N - 1) :=
      inv_occFact_sum_perm_inner_wProd_le q hN b lam

/-! ### 3. Irreducible Coefficient-Square Sum and Exponential Bounds -/

/-- Finite instance for irreducible ordered partitions dominated by `λ^{(q)}_N(b)`. -/
instance instFintypeDomLEIrred (q N : ℕ) (b : OrdPartition N) :
    Fintype { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } := by
  classical
  exact Fintype.ofEquiv
    { x : { lam : OrdPartition N // lam ⪯ rootPart q N b } // isIrreducible q b x.1 }
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Sum of squared moduli of irreducible cylinder coefficients,
`∑_{λ ⪯ λ^{(q)}_N(b), λ irred} exp(-γ² Δ_b(λ)) ‖w_b(λ)‖² / M(λ)!`. -/
def irredCoeffSqSum (q : ℕ) (γ : ℝ) {N : ℕ} (b : OrdPartition N) : ℝ :=
  ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
    Real.exp (-(γ ^ 2) * (deltaWeight q b lam.1 : ℝ)) * ‖wCoeff q b lam.1‖ ^ 2 /
      (lam.1.occFact : ℝ)

/-- Definitional unfolding lemma for `irredCoeffSqSum`. -/
theorem irredCoeffSqSum_def (q : ℕ) (γ : ℝ) {N : ℕ} (b : OrdPartition N) :
    irredCoeffSqSum q γ b =
      ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
        Real.exp (-(γ ^ 2) * (deltaWeight q b lam.1 : ℝ)) * ‖wCoeff q b lam.1‖ ^ 2 /
          (lam.1.occFact : ℝ) := by rfl

/-- Nonnegativity of `irredCoeffSqSum`. -/
theorem irredCoeffSqSum_nonneg (q : ℕ) (γ : ℝ) {N : ℕ} (b : OrdPartition N) :
    0 ≤ irredCoeffSqSum q γ b := by
  rw [irredCoeffSqSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- On length-`1` root partitions with `q ≥ 1`, `irredCoeffSqSum` equals `1`. -/
theorem irredCoeffSqSum_length_one {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) (b : OrdPartition 1) :
    irredCoeffSqSum q γ b = 1 := by
  let r : { lam : OrdPartition 1 // lam ⪯ rootPart q 1 b ∧ isIrreducible q b lam } :=
    ⟨rootPart q 1 b, domLE_refl _, fun s ⟨hs1, hsN, _⟩ ↦ by omega⟩
  have huniq : ∀ x : { lam : OrdPartition 1 // lam ⪯ rootPart q 1 b ∧ isIrreducible q b lam },
      x = r := fun ⟨lam, hdom, _⟩ ↦ by
    refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
    rw [Fin.eq_zero i]
    change lam 0 = rootPart q 1 b 0
    simpa [OrdPartition.weight_def] using hdom.1
  have huniv : (Finset.univ :
      Finset { lam : OrdPartition 1 // lam ⪯ rootPart q 1 b ∧ isIrreducible q b lam }) = {r} := by
    ext x; simp [huniq x]
  rw [irredCoeffSqSum_def, huniv, Finset.sum_singleton]
  simp [r, wCoeff_rootPart,
    (rootPart q 1 b).occFact_eq_one_of_strictMono (rootPart_strictMono hq b)]

private lemma irred_summand_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    (hγ : 2 * (4 * (q : ℝ) + 1) ≤ γ ^ 2) {b lam : OrdPartition N}
    (hdom : lam ⪯ rootPart q N b) (hirr : isIrreducible q b lam) :
    Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 / (lam.occFact : ℝ) ≤
      Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * (irredSegLen q b : ℝ) +
        ((N : ℝ) - 1) * cylCoeffConst q) := by
  have hx_pos : 0 < 1 - Real.exp (-(4 * (q : ℝ) + 1)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hw_sq : ‖wCoeff q b lam‖ ^ 2 ≤
      Real.exp (2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam) /
        (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1)) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (abs_wCoeff_le q hN b lam) 2
    rw [div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (N - 1) 2] at hpow
    simpa [← mul_assoc] using hpow
  have hden_eq :
      1 / (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1)) =
        Real.exp (((N : ℝ) - 1) * cylCoeffConst q) := by
    have hexp_log : (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1)) =
        Real.exp (((2 * (N - 1) : ℕ) : ℝ) * Real.log (1 - Real.exp (-(4 * (q : ℝ) + 1)))) := by
      conv_lhs => rw [← Real.exp_log hx_pos, ← Real.exp_nat_mul]
    rw [hexp_log, one_div, ← Real.exp_neg, cylCoeffConst_def, Nat.cast_mul, Nat.cast_sub hN]
    congr 1; push_cast; ring
  have hocc : (1 : ℝ) ≤ (lam.occFact : ℝ) := by exact_mod_cast lam.occFact_pos
  have hterm_le :
      Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 /
          (lam.occFact : ℝ) ≤
        Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ) +
          2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam + ((N : ℝ) - 1) * cylCoeffConst q) := by
    calc Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 /
          (lam.occFact : ℝ)
      _ ≤ Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 :=
          div_le_self (by positivity) hocc
      _ ≤ Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) *
            (Real.exp (2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam) /
              (1 - Real.exp (-(4 * (q : ℝ) + 1))) ^ (2 * (N - 1))) :=
          mul_le_mul_of_nonneg_left hw_sq (Real.exp_pos _).le
      _ = Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) *
            Real.exp (2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam) *
            Real.exp (((N : ℝ) - 1) * cylCoeffConst q) := by
          rw [div_eq_mul_one_div, hden_eq, ← mul_assoc]
      _ = Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ) +
            2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam + ((N : ℝ) - 1) * cylCoeffConst q) := by
          rw [← Real.exp_add, ← Real.exp_add]
  refine hterm_le.trans (Real.exp_le_exp.mpr ?_)
  have hD_int : (irredSegLen q b : ℤ) ≤ deltaWeight q b lam := by
    have hd := deltaWeight_irred_ge hq hN hdom hirr
    rw [irredSegLen_def, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN,
      Nat.cast_sub b.headVal_le_lastVal]
    exact hd
  have hD_real : (irredSegLen q b : ℝ) ≤ (deltaWeight q b lam : ℝ) := by exact_mod_cast hD_int
  have hΓ_le : 2 * (4 * (q : ℝ) + 1) * gammaWeight q b lam ≤
      2 * (4 * (q : ℝ) + 1) * (deltaWeight q b lam : ℝ) :=
    mul_le_mul_of_nonneg_left (gammaWeight_le_deltaWeight hq hdom) (by positivity)
  have hΔ_le : (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * (irredSegLen q b : ℝ) ≤
      (γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * (deltaWeight q b lam : ℝ) :=
    mul_le_mul_of_nonneg_left hD_real (sub_nonneg.mpr hγ)
  linarith

private lemma isEmpty_domLE_irred_one_two (b : OrdPartition 2) (hb : b.lastVal = b.headVal) :
    IsEmpty { lam : OrdPartition 2 // lam ⪯ rootPart 1 2 b ∧ isIrreducible 1 b lam } := by
  refine ⟨fun ⟨lam, hdom, hirr⟩ ↦ ?_⟩
  have hb01 : b 1 = b 0 := by
    have hl := b.lastVal_of_pos (by decide : 0 < 2)
    have hh := b.headVal_of_pos (by decide : 0 < 2)
    rw [hl, hh] at hb
    exact hb
  have hhead : b 0 ≤ lam 0 := by
    have h0 := domLE_headVal_le hdom
    rw [(rootPart 1 2 b).headVal_of_pos (by decide), lam.headVal_of_pos (by decide)] at h0
    simpa [rootPart_apply] using h0
  have hmono : lam 0 ≤ lam 1 := lam.monotone (by decide : (0 : Fin 2) ≤ 1)
  have hwt : lam 0 + lam 1 = b 0 + (1 + b 1) := by
    simpa [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply] using hdom.1
  have hlam0 : lam 0 = rootPart 1 2 b 0 := by
    simp only [rootPart_apply, one_mul, Fin.val_zero, zero_add]
    omega
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by
    ext j; fin_cases j <;> simp
  have hpre : ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), lam j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), rootPart 1 2 b j := by
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, hlam0]
  exact hirr 1 ((hasRenewalAt_iff_prefixSum_eq hdom le_rfl (by decide : 1 < 2)).mpr hpre)

private lemma card_domLE_irred_le_exp {q N : ℕ} (b : OrdPartition N) :
    (Fintype.card { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt
        (2 * ((q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal) : ℕ) : ℝ) / 3)) := by
  have hinj : Function.Injective
      (fun x : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ↦
        (⟨x.1, x.2.1⟩ : { lam : OrdPartition N // lam ⪯ rootPart q N b })) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun y : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦
      y.1) h)
  have hcard :
      Fintype.card { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ≤
        Fintype.card (Nat.Partition (q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal))) :=
    (Fintype.card_le_of_injective _ hinj).trans (card_domLE_rootPart_le q N b)
  exact (Nat.cast_le.mpr hcard).trans (Nat.Partition.card_partition_le_exp _)

private lemma four_mul_M_le_three_sq_D {q N B : ℕ} (hq : 1 ≤ q) (hN : 2 ≤ N)
    (hnot : ¬ (q = 1 ∧ N = 2 ∧ B = 0)) :
    4 * (q * N * (N - 1) / 2 + (N - 1) * B) ≤ 3 * (q * (N - 1) + B) ^ 2 := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hK : 1 ≤ K := by omega
  simp only [Nat.add_sub_cancel]
  have hdiv : 4 * (q * (K + 1) * K / 2 + K * B) ≤ 2 * (q * (K + 1) * K) + 4 * K * B := by
    have h2 := Nat.mul_div_le (q * (K + 1) * K) 2
    rw [mul_assoc 4 K B]
    omega
  refine hdiv.trans ?_
  by_cases hq1 : q = 1
  · subst hq1
    by_cases hK1 : K = 1
    · subst hK1
      have hB : 1 ≤ B := by
        by_contra! h0
        exact hnot ⟨rfl, rfl, by omega⟩
      nlinarith
    · have hK2 : 2 ≤ K := by omega
      nlinarith
  · have hq2 : 2 ≤ q := by omega
    have haux : 2 * (K + 1) ≤ 3 * q * K := by nlinarith
    have hmul : 2 * (q * (K + 1) * K) ≤ 3 * q ^ 2 * K ^ 2 := by
      calc 2 * (q * (K + 1) * K) = q * K * (2 * (K + 1)) := by ring
        _ ≤ q * K * (3 * q * K) := Nat.mul_le_mul_left _ haux
        _ = 3 * q ^ 2 * K ^ 2 := by ring
    nlinarith

/-- Sharp exponential norm-square bound for irreducible cylinder contributions
(`eq:normirrep`). -/
theorem sum_irred_norm_sq_coeff_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    (hγ : 2 * (4 * (q : ℝ) + 1) ≤ γ ^ 2) (b : OrdPartition N) :
    irredCoeffSqSum q γ b ≤ Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [irredCoeffSqSum_length_one hq γ b, irredSegLen_length_one]
    simp
  by_cases hspec : q = 1 ∧ N = 2 ∧ b.lastVal = b.headVal
  · rcases hspec with ⟨rfl, rfl, hb⟩
    have hem := isEmpty_domLE_irred_one_two b hb
    rw [irredCoeffSqSum_def, Fintype.sum_empty]
    exact (Real.exp_pos _).le
  have hnot : ¬ (q = 1 ∧ N = 2 ∧ b.lastVal - b.headVal = 0) := by
    intro ⟨hq1, hN2', hB0⟩
    have hle := b.headVal_le_lastVal
    exact hspec ⟨hq1, hN2', by omega⟩
  let D : ℝ := (irredSegLen q b : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hsum_term : irredCoeffSqSum q γ b ≤
      (Fintype.card
        { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) *
        Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q) := by
    rw [irredCoeffSqSum_def]
    calc ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
          Real.exp (-(γ ^ 2) * (deltaWeight q b lam.1 : ℝ)) * ‖wCoeff q b lam.1‖ ^ 2 /
            (lam.1.occFact : ℝ)
      _ ≤ ∑ _lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
            Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q) :=
          Finset.sum_le_sum fun lam _ ↦ irred_summand_le hq hN hγ lam.2.1 lam.2.2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  let M : ℕ := q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal)
  have hM_le_nat : 4 * M ≤ 3 * irredSegLen q b ^ 2 := by
    rw [irredSegLen_def]
    exact four_mul_M_le_three_sq_D hq hN2 hnot
  have hM_le_real : 2 * (M : ℝ) / 3 ≤ (D / Real.sqrt 2) ^ 2 := by
    have hcast : 4 * (M : ℝ) ≤ 3 * D ^ 2 := by dsimp [D]; exact_mod_cast hM_le_nat
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsqrt_le : Real.sqrt (2 * (M : ℝ) / 3) ≤ D / Real.sqrt 2 :=
    (Real.sqrt_le_sqrt hM_le_real).trans_eq
      (Real.sqrt_sq (div_nonneg hD_nn (Real.sqrt_nonneg _)))
  have hcard_exp :
      (Fintype.card
        { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) ≤
        Real.exp (Real.pi * (D / Real.sqrt 2)) :=
    (card_domLE_irred_le_exp b).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le Real.pi_pos.le))
  have hcomb : irredCoeffSqSum q γ b ≤
      Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q +
        Real.pi * (D / Real.sqrt 2)) := by
    refine hsum_term.trans ?_
    calc (Fintype.card _ : ℝ) * Real.exp _
      _ ≤ Real.exp (Real.pi * (D / Real.sqrt 2)) *
            Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q) :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  rw [cylDecayRate_eq_add_cylCoeffConst]
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hN1_le_D : (N : ℝ) - 1 ≤ D := by
    have h1 : N - 1 ≤ irredSegLen q b :=
      (Nat.le_mul_of_pos_left (N - 1) hq).trans (q_mul_pred_le_irredSegLen q b)
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ D := by dsimp [D]; exact_mod_cast h1
    rwa [Nat.cast_sub hN, Nat.cast_one] at h2
  have hDq_le_D : D / (q : ℝ) ≤ D := div_le_self hD_nn hqR
  have hc_le : cylCoeffConst q ≤ 0.02 :=
    (cylCoeffConst_antitone_on hq).trans cylCoeffConst_one_lt.le
  have hc_term : ((N : ℝ) - 1 + D / (q : ℝ)) * cylCoeffConst q ≤ 0.04 * D := by
    have hsumD : (N : ℝ) - 1 + D / (q : ℝ) ≤ 2 * D := by linarith
    have hc_nn : 0 ≤ cylCoeffConst q := (cylCoeffConst_pos q).le
    calc ((N : ℝ) - 1 + D / (q : ℝ)) * cylCoeffConst q
      _ ≤ (2 * D) * 0.02 := mul_le_mul hsumD hc_le hc_nn (by positivity)
      _ = 0.04 * D := by ring
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hs23 : (0.816 : ℝ) < Real.sqrt (2 / 3) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2 : (1.414 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hinv_s2 : 1 / Real.sqrt 2 < 0.708 :=
    (one_div_lt_one_div_of_lt (by norm_num) hs2).trans (by norm_num)
  have hgap : (0.04 : ℝ) ≤ Real.pi * (Real.sqrt (2 / 3) - 1 / Real.sqrt 2) := by nlinarith
  have hgapD : (0.04 : ℝ) * D ≤ Real.pi * (Real.sqrt (2 / 3) - 1 / Real.sqrt 2) * D :=
    mul_le_mul_of_nonneg_right hgap hD_nn
  have hdiff_id :
      -(γ ^ 2 - 2 * (4 * (q : ℝ) + 1) + cylCoeffConst q / (q : ℝ) - Real.pi * Real.sqrt (2 / 3)) *
          (irredSegLen q b : ℝ) -
        (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + ((N : ℝ) - 1) * cylCoeffConst q +
          Real.pi * (D / Real.sqrt 2)) =
        Real.pi * (Real.sqrt (2 / 3) - 1 / Real.sqrt 2) * D -
          ((N : ℝ) - 1 + D / (q : ℝ)) * cylCoeffConst q := by
    dsimp [D]; ring
  linarith

/-- Sharp exponential norm-square bound under `0 < C_q(γ)`. -/
theorem sum_irred_norm_sq_coeff_le_of_pos {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    irredCoeffSqSum q γ b ≤ Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ)) :=
  sum_irred_norm_sq_coeff_le hq hN (cylDecayRate_pos_imp hq hγ).le b

/-- Sharpened exponential bound with extra `-(3/2)(N - 1)` decay slack for `q ≥ 2`. -/
theorem sum_irred_norm_sq_coeff_slack_le {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    (hγ : 2 * (4 * (q : ℝ) + 1) ≤ γ ^ 2) (b : OrdPartition N) :
    irredCoeffSqSum q γ b ≤
      Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ) - (3 / 2 : ℝ) * ((N : ℝ) - 1)) := by
  have hq1 : 1 ≤ q := by omega
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [irredCoeffSqSum_length_one hq1 γ b, irredSegLen_length_one]
    simp
  let K : ℝ := (N : ℝ) - 1
  let B : ℝ := ((b.lastVal - b.headVal : ℕ) : ℝ)
  let D : ℝ := (irredSegLen q b : ℝ)
  have hK_nn : 0 ≤ K := sub_nonneg.mpr (by exact_mod_cast hN)
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  have hD_eq : D = (q : ℝ) * K + B := by
    simp only [D, irredSegLen_def, K, B, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN,
      Nat.cast_one]
  have hsum_term : irredCoeffSqSum q γ b ≤
      (Fintype.card
        { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) *
        Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + K * cylCoeffConst q) := by
    rw [irredCoeffSqSum_def]
    calc ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
          Real.exp (-(γ ^ 2) * (deltaWeight q b lam.1 : ℝ)) * ‖wCoeff q b lam.1‖ ^ 2 /
            (lam.1.occFact : ℝ)
      _ ≤ ∑ _lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
            Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + K * cylCoeffConst q) :=
          Finset.sum_le_sum fun lam _ ↦ irred_summand_le hq1 hN hγ lam.2.1 lam.2.2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  let M : ℕ := q * N * (N - 1) / 2 + (N - 1) * (b.lastVal - b.headVal)
  let R : ℝ := ((q : ℝ) - 2 + Real.sqrt 2) * K + B / 2
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hR_nn : 0 ≤ R := by positivity
  have hM_le_nat : M ≤ q * (N - 1) ^ 2 + (N - 1) * (b.lastVal - b.headVal) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    simp only [M, Nat.add_sub_cancel]
    have hmp : m + 1 ≤ 2 * m := by omega
    have htri : q * (m + 1) * m ≤ 2 * (q * m ^ 2) := by
      calc q * (m + 1) * m
        _ ≤ q * (2 * m) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left q hmp)
        _ = 2 * (q * m ^ 2) := by ring
    exact Nat.add_le_add_right (Nat.div_le_of_le_mul htri) _
  have hM_le_Rsq : (M : ℝ) ≤ R ^ 2 := by
    have hM_real : (M : ℝ) ≤ (q : ℝ) * K ^ 2 + K * B := by
      have hcast : (M : ℝ) ≤ ((q * (N - 1) ^ 2 + (N - 1) * (b.lastVal - b.headVal) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hM_le_nat
      push_cast [Nat.cast_sub hN] at hcast
      exact hcast
    have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hu : 0 ≤ (q : ℝ) - 2 := sub_nonneg.mpr hq2R
    have h2s2 : 0 ≤ 2 * Real.sqrt 2 - 1 := by linarith
    have hs2m1 : 0 ≤ Real.sqrt 2 - 1 := by linarith
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff : R ^ 2 - ((q : ℝ) * K ^ 2 + K * B) =
        (((q : ℝ) - 2) ^ 2 + (2 * Real.sqrt 2 - 1) * ((q : ℝ) - 2)) * K ^ 2 +
          (((q : ℝ) - 2) + (Real.sqrt 2 - 1)) * K * B + B ^ 2 / 4 := by
      dsimp [R]; ring_nf; rw [hsq2]; ring
    have hdiff_nn : 0 ≤ R ^ 2 - ((q : ℝ) * K ^ 2 + K * B) := by
      rw [hdiff]; positivity
    linarith
  have hsqrt_M_le : Real.sqrt (2 * (M : ℝ) / 3) ≤ Real.sqrt (2 / 3) * R := by
    rw [show 2 * (M : ℝ) / 3 = (2 / 3) * (M : ℝ) by ring, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hM_le_Rsq).trans_eq (Real.sqrt_sq hR_nn)) (Real.sqrt_nonneg _)
  have hcard_exp :
      (Fintype.card
        { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } : ℝ) ≤
        Real.exp (Real.pi * Real.sqrt (2 / 3) * R) := by
    refine (card_domLE_irred_le_exp b).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_left hsqrt_M_le Real.pi_pos.le).trans_eq (mul_assoc _ _ _).symm
  have hcomb : irredCoeffSqSum q γ b ≤
      Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + K * cylCoeffConst q +
        Real.pi * Real.sqrt (2 / 3) * R) := by
    refine hsum_term.trans ?_
    calc (Fintype.card _ : ℝ) * Real.exp _
      _ ≤ Real.exp (Real.pi * Real.sqrt (2 / 3) * R) *
            Real.exp (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + K * cylCoeffConst q) :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  have hDR : D - R = (2 - Real.sqrt 2) * K + B / 2 := by
    rw [hD_eq]; dsimp [R]; ring
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hs23 : (0.816 : ℝ) < Real.sqrt (2 / 3) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 1.4143 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc_le : cylCoeffConst q < 0.0006 :=
    (cylCoeffConst_antitone_on hq).trans_lt cylCoeffConst_two_lt
  have hpi_s23 : (2.563 : ℝ) < Real.pi * Real.sqrt (2 / 3) := by nlinarith
  have hcoeff_K : 0 ≤ Real.pi * Real.sqrt (2 / 3) * (2 - Real.sqrt 2) -
      2 * cylCoeffConst q - 3 / 2 := by nlinarith
  have hcq_le : cylCoeffConst q / (q : ℝ) ≤ cylCoeffConst q :=
    div_le_self (cylCoeffConst_pos q).le (by linarith)
  have hcoeff_B : 0 ≤ Real.pi * Real.sqrt (2 / 3) / 2 - cylCoeffConst q / (q : ℝ) := by
    nlinarith
  have hK_term : 0 ≤ (Real.pi * Real.sqrt (2 / 3) * (2 - Real.sqrt 2) -
      2 * cylCoeffConst q - 3 / 2) * K := mul_nonneg hcoeff_K hK_nn
  have hB_term : 0 ≤ (Real.pi * Real.sqrt (2 / 3) / 2 - cylCoeffConst q / (q : ℝ)) * B :=
    mul_nonneg hcoeff_B hB_nn
  have hD_div : D / (q : ℝ) = K + B / (q : ℝ) := by
    rw [hD_eq, add_div, mul_div_cancel_left₀ _ (by positivity)]
  have hexp_diff :
      (-cylDecayRate q γ * (irredSegLen q b : ℝ) - (3 / 2 : ℝ) * ((N : ℝ) - 1)) -
        (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + K * cylCoeffConst q +
          Real.pi * Real.sqrt (2 / 3) * R) =
        (Real.pi * Real.sqrt (2 / 3) * (2 - Real.sqrt 2) - 2 * cylCoeffConst q - 3 / 2) * K +
          (Real.pi * Real.sqrt (2 / 3) / 2 - cylCoeffConst q / (q : ℝ)) * B := by
    rw [cylDecayRate_eq_add_cylCoeffConst]
    have hgoalD : (irredSegLen q b : ℝ) = D := rfl
    have hgoalK : (N : ℝ) - 1 = K := rfl
    rw [hgoalD, hgoalK]
    calc -(γ ^ 2 - 2 * (4 * (q : ℝ) + 1) + cylCoeffConst q / (q : ℝ) -
            Real.pi * Real.sqrt (2 / 3)) * D - (3 / 2 : ℝ) * K -
          (-(γ ^ 2 - 2 * (4 * (q : ℝ) + 1)) * D + K * cylCoeffConst q +
            Real.pi * Real.sqrt (2 / 3) * R)
      _ = Real.pi * Real.sqrt (2 / 3) * (D - R) - (K + D / (q : ℝ)) * cylCoeffConst q -
            (3 / 2 : ℝ) * K := by ring
      _ = Real.pi * Real.sqrt (2 / 3) * ((2 - Real.sqrt 2) * K + B / 2) -
            (K + (K + B / (q : ℝ))) * cylCoeffConst q - (3 / 2 : ℝ) * K := by
          rw [hDR, hD_div]
      _ = _ := by ring
  linarith

/-- Sharpened exponential bound with extra `-(3/2)(N - 1)` decay slack under `0 < C_q(γ)`. -/
theorem sum_irred_norm_sq_coeff_slack_le_of_pos {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    irredCoeffSqSum q γ b ≤
      Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ) - (3 / 2 : ℝ) * ((N : ℝ) - 1)) :=
  sum_irred_norm_sq_coeff_slack_le hq hN (cylDecayRate_pos_imp (by omega) hγ).le b

end Papers.arxiv_2601_12165

end
