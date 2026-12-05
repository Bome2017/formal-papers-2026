module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. E. Farrell, "Wallis-type products
   with polynomial exponents and the Dirichlet beta function at negative integers",
   arXiv:2608.29741, https://arxiv.org/abs/2608.29741. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleGamma.Adamchik
public import PaperLib.Analysis.SpecialFunctions.BarnesGRatio
public import PaperLib.NumberTheory.LSeries.BetaNegativeValues
public import Papers.arxiv_2608_29741.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2608_29741.EulerianToolkit
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate

/-!
# Duke Side, Base Case, and Quarter-Integer Coefficient Closure

This module formalizes the Duke--Imamoğlu evaluation and coefficient closure for Part II of
Farrell's paper:

* `dukeSide`: the Duke--Imamoğlu linear combination $\mathcal{D}_n$ of quarter-integer
  multiple gammas weighted by the Duke polynomials $P_{n+1,\ell}(1/4)$ and $P_{n+1,\ell}(3/4)$.
* `dukePoly_two_one`, `dukePoly_two_two`, `duke_imamoglu_LFunction_formula`: explicit $k = 2$
  evaluations and the general $L'(1 - k, \chi) + (\log N) L(1 - k, \chi)$ identity.
* `dukeSide_eq_beta_deriv_add`, `deriv_betaLFunction_neg_one_eq_catalan`: identification of
  $\mathcal{D}_n$ with $\beta'(-n) + (\log 4)\,\beta(-n)$ and specialization at $n = 1$ recovering
  $\beta'(-1) = 2K/\pi$.
* `expansionCoeff_base_case`: explicit $n = 1$ verification via the quarter-integer functional
  equation table for $A_{2, r}(\ell, b)$.
* `eulerian_duke_binomial_one`, `eulerian_duke_binomial_three`,
  `expansionCoeff_eq_dukePoly_one`, `expansionCoeff_eq_dukePoly_three`,
  `finiteTemplate_eq_dukeSide`: the inductive proof of the Eulerian--Duke binomial identities and
  closure of the finite gamma template $\mathcal{S}_n = \mathcal{D}_n$.
-/

public section

namespace Papers.arxiv_2608_29741

open scoped BigOperators

/-! ### The Duke side and Duke polynomial evaluations -/

/-- The Duke--Imamoğlu quarter-integer linear combination $\mathcal{D}_n$ at level $n$. -/
noncomputable def dukeSide (n : ℕ) : ℝ :=
  (4 : ℝ) ^ n * ∑ l ∈ Finset.Icc 1 (n + 1),
    (Real.dukePoly (n + 1) l (1 / 4) * Real.log (Real.multGamma l (1 / 4)) -
      Real.dukePoly (n + 1) l (3 / 4) * Real.log (Real.multGamma l (3 / 4)))

/-- Definitional formula for `dukeSide`. -/
theorem dukeSide_def :
    dukeSide = fun n : ℕ ↦
      (4 : ℝ) ^ n * ∑ l ∈ Finset.Icc 1 (n + 1),
        (Real.dukePoly (n + 1) l (1 / 4) * Real.log (Real.multGamma l (1 / 4)) -
          Real.dukePoly (n + 1) l (3 / 4) * Real.log (Real.multGamma l (3 / 4))) := by rfl

/-- Pointwise evaluation of `dukeSide`. -/
@[simp]
theorem dukeSide_apply (n : ℕ) :
    dukeSide n =
      (4 : ℝ) ^ n * ∑ l ∈ Finset.Icc 1 (n + 1),
        (Real.dukePoly (n + 1) l (1 / 4) * Real.log (Real.multGamma l (1 / 4)) -
          Real.dukePoly (n + 1) l (3 / 4) * Real.log (Real.multGamma l (3 / 4))) := by rfl

/-- Explicit sum representation of `Real.dukePoly k l x` for `1 ≤ k` and `1 ≤ l`. -/
theorem dukePoly_def_eval {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x : ℝ) :
    Real.dukePoly k l x =
      ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + k) * ((j : ℝ) - x) ^ (k - 1) := by
  rw [Real.dukePoly_def, ite_eq_right_iff.mpr (by omega)]

/-- Explicit sum representation of `Complex.dukePoly k l z` for `1 ≤ k` and `1 ≤ l`. -/
theorem complex_dukePoly_def_eval {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (z : ℂ) :
    Complex.dukePoly k l z =
      ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℂ) * (-1 : ℂ) ^ (j + k) * ((j : ℂ) - z) ^ (k - 1) := by
  rw [Complex.dukePoly_def, ite_eq_right_iff.mpr (by omega)]

/-- Explicit evaluation $P_{2, 1}(x) = x - 1$ on `ℝ`. -/
theorem dukePoly_two_one (x : ℝ) : Real.dukePoly 2 1 x = x - 1 :=
  Real.dukePoly_two_one x

/-- Explicit evaluation $P_{2, 2}(x) = 1$ on `ℝ`. -/
theorem dukePoly_two_two (x : ℝ) : Real.dukePoly 2 2 x = 1 :=
  Real.dukePoly_two_two x

/-- Explicit evaluation $P_{2, 1}(z) = z - 1$ on `ℂ`. -/
theorem complex_dukePoly_two_one (z : ℂ) : Complex.dukePoly 2 1 z = z - 1 :=
  Complex.dukePoly_two_one z

/-- Explicit evaluation $P_{2, 2}(z) = 1$ on `ℂ`. -/
theorem complex_dukePoly_two_two (z : ℂ) : Complex.dukePoly 2 2 z = 1 :=
  Complex.dukePoly_two_two z

/-! ### Duke--Imamoğlu $L$-function formula and Dirichlet beta identification -/

/-- General Duke--Imamoğlu $L$-function formula for a nontrivial Dirichlet character
`χ` modulo `N` and `1 ≤ k`:
$L'(1 - k, \chi) + (\log N) L(1 - k, \chi) = N^{k-1} \sum_{\ell=1}^k \sum_{r=1}^N
\chi(r) P_{k,\ell}(r/N) \log\Gamma_\ell(r/N)$. -/
theorem duke_imamoglu_LFunction_formula {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    deriv (DirichletCharacter.LFunction χ) (1 - (k : ℂ)) +
        Complex.log (N : ℂ) * DirichletCharacter.LFunction χ (1 - (k : ℂ)) =
      (N : ℂ) ^ (k - 1) * ∑ l ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 N,
        χ r * Complex.dukePoly k l ((r : ℂ) / N) *
          (Real.log (Real.multGamma l ((r : ℝ) / N)) : ℂ) :=
  DirichletCharacter.LFunction_deriv_one_sub_nat_eq_dukePoly hχ hk

private lemma chi4_ne_one_local :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) ≠ 1 := by
  intro h
  have h1 := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ (-1)) h
  have hm1 : (-1 : ZMod 4) = 3 := by decide
  rw [hm1] at h1
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = (1 : DirichletCharacter ℂ 4) 3 at h1
  rw [show ZMod.χ₄ 3 = -1 by decide, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h1
  norm_num at h1

private lemma chi4_val_zero :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 0 = 0 := by
  change ((ZMod.χ₄ 0 : ℤ) : ℂ) = 0; rw [show ZMod.χ₄ 0 = 0 by decide]; simp

private lemma chi4_val_one :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 1 = 1 := by
  change ((ZMod.χ₄ 1 : ℤ) : ℂ) = 1; rw [show ZMod.χ₄ 1 = 1 by decide]; simp

private lemma chi4_val_two :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 2 = 0 := by
  change ((ZMod.χ₄ 2 : ℤ) : ℂ) = 0; rw [show ZMod.χ₄ 2 = 0 by decide]; simp

private lemma chi4_val_three :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 3 = -1 := by
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = -1; rw [show ZMod.χ₄ 3 = -1 by decide]; simp

/-- Complex identification of the Duke side with $\beta'(-n) + (\log 4)\,\beta(-n)$ for all
`n : ℕ`. -/
theorem dukeSide_eq_beta_deriv_add_complex (n : ℕ) :
    (dukeSide n : ℂ) =
      deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n) +
        Complex.log 4 *
          DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hL := duke_imamoglu_LFunction_formula (N := 4) (χ := χ)
    chi4_ne_one_local (k := n + 1) (Nat.succ_pos n)
  have hs : 1 - ((n + 1 : ℕ) : ℂ) = (-n : ℂ) := by push_cast; ring
  rw [hs, Nat.add_sub_cancel] at hL
  simp only [Nat.cast_ofNat] at hL
  have hsum :
      ∑ l ∈ Finset.Icc 1 (n + 1), ∑ r ∈ Finset.Icc 1 4,
          χ ((r : ℕ) : ZMod 4) * Complex.dukePoly (n + 1) l ((r : ℂ) / 4) *
            (Real.log (Real.multGamma l ((r : ℝ) / 4)) : ℂ) =
        ∑ l ∈ Finset.Icc 1 (n + 1),
          ((Real.dukePoly (n + 1) l (1 / 4) * Real.log (Real.multGamma l (1 / 4)) -
            Real.dukePoly (n + 1) l (3 / 4) * Real.log (Real.multGamma l (3 / 4)) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hIcc4 : (Finset.Icc (1 : ℕ) 4) = {1, 2, 3, 4} := by decide
    rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [h4]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [chi4_val_zero, chi4_val_one, chi4_val_two, chi4_val_three]
    rw [show (1 : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (3 : ℂ) / 4 = ((3 / 4 : ℝ) : ℂ) by norm_num,
      ← Real.ofReal_dukePoly, ← Real.ofReal_dukePoly]
    push_cast; ring
  rw [hsum] at hL
  rw [dukeSide_apply]
  push_cast at hL ⊢
  exact hL.symm

/-- Real-valued identification of the Duke side with $\beta'(-n) + (\log 4)\,\beta(-n)$ for all
`n : ℕ`. -/
theorem dukeSide_eq_beta_deriv_add (n : ℕ) :
    (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re +
        Real.log 4 *
          (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n)).re =
      dukeSide n := by
  have hc := congrArg Complex.re (dukeSide_eq_beta_deriv_add_complex n)
  rw [Complex.ofReal_re, Complex.add_re,
    show Complex.log 4 = ((Real.log 4 : ℝ) : ℂ) by
      simp [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)],
    Complex.re_ofReal_mul] at hc
  exact hc.symm

/-- Explicit evaluation of $\mathcal{D}_1$ in terms of Catalan's constant:
$\mathcal{D}_1 = 2K / \pi$. -/
theorem dukeSide_one : dukeSide 1 = 2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi := by
  rw [dukeSide_apply, pow_one, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton, dukePoly_two_one, dukePoly_two_one, dukePoly_two_two, dukePoly_two_two,
    Real.multGamma_one, Real.multGamma_one, Real.multGamma_two, Real.multGamma_two]
  have hG14 : 0 < Real.barnesG (1 / 4) := Real.barnesG_pos (by norm_num)
  have hG34 : 0 < Real.barnesG (3 / 4) := Real.barnesG_pos (by norm_num)
  have hlog :
      Real.log ((Real.barnesG (1 / 4))⁻¹) - Real.log ((Real.barnesG (3 / 4))⁻¹) =
        Real.log (Real.barnesG (3 / 4) / Real.barnesG (1 / 4)) := by
    rw [Real.log_inv, Real.log_inv, Real.log_div hG34.ne' hG14.ne']
    ring
  rw [one_mul, one_mul, hlog, Real.log_barnesG_three_quarters_div_one_quarter]
  ring

/-- Catalan constant evaluation of $\beta'(-1)$ on `ℂ`: $\beta'(-1) = 2K/\pi$. -/
theorem deriv_betaLFunction_neg_one_eq_catalan :
    deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-1) =
      ((2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi : ℝ) : ℂ) := by
  have hre :
      (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-1)).re =
        2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi := by
    have h := dukeSide_eq_beta_deriv_add 1
    rw [show ((- (1 : ℕ) : ℂ)) = (-1 : ℂ) by norm_num] at h
    have hb1 :
        DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-1) = 0 := by
      simpa [Nat.cast_one] using DirichletCharacter.LFunction_chi4_neg_nat 1
    rw [hb1, Complex.zero_re, mul_zero, add_zero, dukeSide_one] at h
    exact h
  have him :
      (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-1)).im =
        0 := by
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    have hq : MulChar.IsQuadratic χ := ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      DirichletCharacter.deriv_LFunction_im_eq_zero_of_isQuadratic hq (-1)
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Real-part evaluation of $\beta'(-1)$: $\mathrm{Re}\,\beta'(-1) = 2K/\pi$. -/
theorem deriv_betaLFunction_neg_one_re_eq_catalan :
    (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-1)).re =
      2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi := by
  rw [deriv_betaLFunction_neg_one_eq_catalan, Complex.ofReal_re]

/-! ### Explicit base case `n = 1` -/

private lemma feCoeff_two_one :
    feCoeff 2 1 1 1 = 0 ∧ feCoeff 2 1 1 3 = 0 ∧
      feCoeff 2 1 2 1 = 1 ∧ feCoeff 2 1 2 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [feCoeff_pivot]

private lemma feCoeff_two_three :
    feCoeff 2 3 1 1 = 0 ∧ feCoeff 2 3 1 3 = 0 ∧
      feCoeff 2 3 2 1 = 0 ∧ feCoeff 2 3 2 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [feCoeff_pivot]

private lemma feCoeff_two_five :
    feCoeff 2 5 1 1 = -1 ∧ feCoeff 2 5 1 3 = 0 ∧
      feCoeff 2 5 2 1 = 1 ∧ feCoeff 2 5 2 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [feCoeff_step 1 (r := 5) (by decide), feCoeff_pivot]

private lemma feCoeff_two_seven :
    feCoeff 2 7 1 1 = 0 ∧ feCoeff 2 7 1 3 = -1 ∧
      feCoeff 2 7 2 1 = 0 ∧ feCoeff 2 7 2 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [feCoeff_step 1 (r := 7) (by decide), feCoeff_pivot]

private lemma eulerianT_one_zero : eulerianT 1 0 = 3 := by
  rw [eulerianT_succ_zero, eulerianT_zero_zero, mul_one]

private lemma eulerianT_one_one : eulerianT 1 1 = 1 :=
  eulerianT_self 1

/-- Base-case evaluation $E_{1, 1}(1) = -3$. -/
theorem expansionCoeff_one_one_one : expansionCoeff 1 1 1 = -3 := by
  rw [expansionCoeff_apply, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [eulerianT_one_zero, eulerianT_one_one, feCoeff_two_one, feCoeff_two_three,
    feCoeff_two_five, feCoeff_two_seven]

/-- Base-case evaluation $E_{1, 3}(1) = 1$. -/
theorem expansionCoeff_one_three_one : expansionCoeff 1 3 1 = 1 := by
  rw [expansionCoeff_apply, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [eulerianT_one_zero, eulerianT_one_one, feCoeff_two_one, feCoeff_two_three,
    feCoeff_two_five, feCoeff_two_seven]

/-- Base-case evaluation $E_{2, 1}(1) = 4$. -/
theorem expansionCoeff_two_one_one : expansionCoeff 2 1 1 = 4 := by
  rw [expansionCoeff_apply, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [eulerianT_one_zero, eulerianT_one_one, feCoeff_two_one, feCoeff_two_three,
    feCoeff_two_five, feCoeff_two_seven]

/-- Base-case evaluation $E_{2, 3}(1) = -4$. -/
theorem expansionCoeff_two_three_one : expansionCoeff 2 3 1 = -4 := by
  rw [expansionCoeff_apply, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [eulerianT_one_zero, eulerianT_one_one, feCoeff_two_one, feCoeff_two_three,
    feCoeff_two_five, feCoeff_two_seven]

/-- Complete $n = 1$ base case matching $E_{\ell, b}(1)$ against $4 P_{2, \ell}(1/4)$ and
$-4 P_{2, \ell}(3/4)$ for $\ell \in \{1, 2\}$. -/
theorem expansionCoeff_base_case :
    expansionCoeff 1 1 1 = -3 ∧ expansionCoeff 1 3 1 = 1 ∧
      expansionCoeff 2 1 1 = 4 ∧ expansionCoeff 2 3 1 = -4 ∧
      (∀ l ∈ Finset.Icc 1 2,
        (expansionCoeff l 1 1 : ℝ) = 4 * Real.dukePoly 2 l (1 / 4) ∧
          (expansionCoeff l 3 1 : ℝ) = -4 * Real.dukePoly 2 l (3 / 4)) := by
  refine ⟨expansionCoeff_one_one_one, expansionCoeff_one_three_one,
    expansionCoeff_two_one_one, expansionCoeff_two_three_one, ?_⟩
  intro l hl
  have hl12 : l = 1 ∨ l = 2 := by
    have := Finset.mem_Icc.mp hl
    omega
  rcases hl12 with rfl | rfl
  · constructor
    · rw [expansionCoeff_one_one_one, dukePoly_two_one]
      norm_num
    · rw [expansionCoeff_one_three_one, dukePoly_two_one]
      norm_num
  · constructor
    · rw [expansionCoeff_two_one_one, dukePoly_two_two]
      norm_num
    · rw [expansionCoeff_two_three_one, dukePoly_two_two]
      norm_num

/-! ### Eulerian--Duke binomial identities and full coefficient closure -/

private lemma sum_eulerianT_succ_mul_int (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (n + 2), (eulerianT (n + 1) k : ℤ) * f k =
      ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℤ) *
        ((4 * ((n : ℤ) - (j : ℤ)) + 1) * f (j + 1) + (4 * (j : ℤ) + 3) * f j) := by
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (eulerianT (n + 1) (k + 1) : ℤ) * f (k + 1) =
        (∑ j ∈ Finset.range (n + 1),
          (eulerianT n j : ℤ) * ((4 * ((n : ℤ) - (j : ℤ)) + 1) * f (j + 1))) +
        ∑ j ∈ Finset.range (n + 1),
          (eulerianT n (j + 1) : ℤ) * ((4 * (j : ℤ) + 7) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrec := eulerianT_succ_succ_intCast n j
    rw [hrec]
    ring
  have hshift :
      (eulerianT (n + 1) 0 : ℤ) * f 0 + ∑ j ∈ Finset.range (n + 1),
          (eulerianT n (j + 1) : ℤ) * ((4 * (j : ℤ) + 7) * f (j + 1)) =
        ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℤ) * ((4 * (j : ℤ) + 3) * f j) := by
    rw [eulerianT_succ_zero, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_range_succ,
      eulerianT_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero,
      show ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℤ) * ((4 * (j : ℤ) + 3) * f j) =
        (eulerianT n 0 : ℤ) * (3 * f 0) + ∑ j ∈ Finset.range n,
          (eulerianT n (j + 1) : ℤ) * ((4 * ((j + 1 : ℕ) : ℤ) + 3) * f (j + 1)) by
        rw [Finset.sum_range_succ']; simp [add_comm]]
    congr 1
    ring
  rw [hsplit, show ∀ a b c : ℤ, (a + b) + c = a + (c + b) by intros; ring, hshift,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma nat_mul_choose_absorption (x m : ℕ) :
    x * Nat.choose x m = m * Nat.choose x m + (m + 1) * Nat.choose x (m + 1) := by
  have h := Nat.choose_succ_right_eq x m
  by_cases hxm : m ≤ x
  · have hsum : m * Nat.choose x m + (x - m) * Nat.choose x m = x * Nat.choose x m := by
      rw [← add_mul, Nat.add_sub_cancel' hxm]
    linarith [h]
  · have hlt : x < m := Nat.lt_of_not_ge hxm
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
    simp

private lemma nat_sub_mul_choose_step (l' i : ℕ) (hi : i ≤ l') :
    (l' + 1 - i) * Nat.choose (l' + 1) i = (l' + 1) * Nat.choose l' i := by
  have h := Nat.add_one_mul_choose_eq l' (l' - i)
  rw [Nat.choose_symm hi] at h
  have hsym : Nat.choose (l' + 1) (l' - i + 1) = Nat.choose (l' + 1) i := by
    rw [← Nat.choose_symm (by omega : i ≤ l' + 1), show l' + 1 - i = l' - i + 1 by omega]
  rw [hsym, show l' - i + 1 = l' + 1 - i by omega] at h
  linarith [h]

private def dukeBinomRhs (c : ℤ) (n l : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 l,
    (Nat.choose (l - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - c) ^ n

private lemma dukeBinomRhs_step (c : ℤ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    dukeBinomRhs c (n + 1) l =
      (4 * (l : ℤ) - c) * dukeBinomRhs c n l +
        4 * ((l : ℤ) - 1) * dukeBinomRhs c n (l - 1) := by
  dsimp only [dukeBinomRhs]
  have hsplit :
      ∑ j ∈ Finset.Icc 1 l,
          (Nat.choose (l - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - c) ^ (n + 1) =
        (4 * (l : ℤ) - c) * ∑ j ∈ Finset.Icc 1 l,
            (Nat.choose (l - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - c) ^ n -
          4 * ∑ j ∈ Finset.Icc 1 l,
            ((l : ℤ) - (j : ℤ)) * (Nat.choose (l - 1) (j - 1) : ℤ) *
              (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - c) ^ n := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hsplit]
  rcases Nat.eq_or_lt_of_le hl with rfl | hl2
  · simp
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
    have hdiff_sum :
        ∑ j ∈ Finset.Icc 1 (l' + 2),
            (((l' + 2 : ℕ) : ℤ) - (j : ℤ)) * (Nat.choose (l' + 2 - 1) (j - 1) : ℤ) *
              (-1 : ℤ) ^ (j + (l' + 2)) * (4 * (j : ℤ) - c) ^ n =
          -(((l' : ℤ) + 1) * ∑ j ∈ Finset.Icc 1 (l' + 1),
            (Nat.choose (l' + 1 - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + (l' + 1)) *
              (4 * (j : ℤ) - c) ^ n) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ l' + 2), sub_self, zero_mul, zero_mul,
        zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ l' + 1 := (Finset.mem_Icc.mp hj).2
      have hch := congrArg (Nat.cast (R := ℤ))
        (nat_sub_mul_choose_step l' (j - 1) (by omega))
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j - 1 ≤ l' + 1),
        Nat.cast_sub hj1] at hch
      have hpow : (-1 : ℤ) ^ (j + (l' + 2)) = -((-1 : ℤ) ^ (j + (l' + 1))) := by
        rw [show j + (l' + 2) = j + (l' + 1) + 1 by omega, pow_succ]
        ring
      rw [show l' + 2 - 1 = l' + 1 by omega, show l' + 1 - 1 = l' by omega, hpow]
      push_cast at hch ⊢
      have hsub : (((l' : ℤ) + 2) - (j : ℤ)) * (Nat.choose (l' + 1) (j - 1) : ℤ) =
          ((l' : ℤ) + 1) * (Nat.choose l' (j - 1) : ℤ) := by
        linear_combination hch
      rw [show (((l' : ℤ) + 2) - (j : ℤ)) * (Nat.choose (l' + 1) (j - 1) : ℤ) *
            -((-1 : ℤ) ^ (j + (l' + 1))) * (4 * (j : ℤ) - c) ^ n =
          -(((l' : ℤ) + 1) * (Nat.choose l' (j - 1) : ℤ) *
              (-1 : ℤ) ^ (j + (l' + 1)) * (4 * (j : ℤ) - c) ^ n) by
        rw [mul_assoc, mul_assoc]
        linear_combination -((-1 : ℤ) ^ (j + (l' + 1))) * (4 * (j : ℤ) - c) ^ n * hsub]
      ring
    rw [hdiff_sum, show l' + 2 - 1 = l' + 1 by omega, Nat.add_sub_cancel]
    push_cast
    ring

private lemma dukeBinomRhs_zero_of_two_le (c : ℤ) {l : ℕ} (hl : 2 ≤ l) :
    dukeBinomRhs c 0 l = 0 := by
  dsimp only [dukeBinomRhs]
  have hreal :
      ((∑ j ∈ Finset.Icc 1 l,
          (Nat.choose (l - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - c) ^ 0 : ℤ) :
          ℝ) =
        (-1 : ℝ) ^ (1 + l) * Real.dukePoly 1 l ((c : ℝ) / 4) := by
    rw [Real.dukePoly_def, ite_eq_right_iff.mpr (by omega), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pow_zero, mul_one]
    have hpow : (-1 : ℝ) ^ (1 + l) * (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (j + l) := by
      rw [← pow_add, show 1 + l + (j + 1) = j + l + 2 by ring, pow_add]
      norm_num
    rw [← hpow]
    ring
  rw [Real.dukePoly_eq_zero_of_lt (by omega : 1 < l), mul_zero] at hreal
  exact Int.cast_eq_zero.mp hreal

private def lhsOne (n l : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (eulerianT n k : ℤ) * (if l ≤ n + 1 then (Nat.choose (n - k) (n + 1 - l) : ℤ) else 0)

private lemma lhsOne_step (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    lhsOne (n + 1) l =
      (4 * (l : ℤ) - 1) * lhsOne n l + 4 * ((l : ℤ) - 1) * lhsOne n (l - 1) := by
  by_cases hgt : n + 2 < l
  · have h1 : lhsOne (n + 1) l = 0 := by
      dsimp only [lhsOne]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    have h2 : lhsOne n l = 0 := by
      dsimp only [lhsOne]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    have h3 : lhsOne n (l - 1) = 0 := by
      dsimp only [lhsOne]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    rw [h1, h2, h3, mul_zero, mul_zero, add_zero]
  · have hle2 : l ≤ n + 2 := by omega
    rcases eq_or_lt_of_le hle2 with rfl | hlt2
    · have h1 : lhsOne (n + 1) (n + 2) = (4 : ℤ) ^ (n + 1) * ((n + 1).factorial : ℤ) := by
        dsimp only [lhsOne]
        have hs := congrArg (Nat.cast (R := ℤ)) (sum_eulerianT (n + 1))
        push_cast at hs
        convert hs using 2 with k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, Nat.choose_zero_right]
        simp
      have h2 : lhsOne n (n + 2) = 0 := by
        dsimp only [lhsOne]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      have h3 : lhsOne n (n + 1) = (4 : ℤ) ^ n * (n.factorial : ℤ) := by
        dsimp only [lhsOne]
        have hs := congrArg (Nat.cast (R := ℤ)) (sum_eulerianT n)
        push_cast at hs
        convert hs using 2 with k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, Nat.choose_zero_right]
        simp
      rw [show n + 2 - 1 = n + 1 by omega, h1, h2, h3, mul_zero, zero_add, Nat.factorial_succ]
      push_cast
      ring
    · have hln1 : l ≤ n + 1 := by omega
      set m : ℕ := n + 1 - l
      have hm1 : n + 2 - l = m + 1 := by omega
      have hL_eq :
          lhsOne (n + 1) l =
            ∑ k ∈ Finset.range (n + 2),
              (eulerianT (n + 1) k : ℤ) * (Nat.choose (n + 1 - k) (m + 1) : ℤ) := by
        dsimp only [lhsOne]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h), hm1]
      rw [hL_eq, sum_eulerianT_succ_mul_int n (fun k ↦ (Nat.choose (n + 1 - k) (m + 1) : ℤ))]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (eulerianT n j : ℤ) *
            ((4 * ((n : ℤ) - (j : ℤ)) + 1) * (Nat.choose (n + 1 - (j + 1)) (m + 1) : ℤ) +
              (4 * (j : ℤ) + 3) * (Nat.choose (n + 1 - j) (m + 1) : ℤ)) =
          (4 * (l : ℤ) - 1) * ((eulerianT n j : ℤ) * (Nat.choose (n - j) m : ℤ)) +
            4 * ((l : ℤ) - 1) * ((eulerianT n j : ℤ) * (Nat.choose (n - j) (m + 1) : ℤ)) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.succ_sub_succ, show n + 1 - j = (n - j) + 1 by omega,
          Nat.choose_succ_succ (n - j) m]
        have habs := congrArg (Nat.cast (R := ℤ)) (nat_mul_choose_absorption (n - j) m)
        push_cast at habs
        rw [Nat.cast_sub hjn] at habs
        have hm_int : (m : ℤ) = (n : ℤ) + 1 - (l : ℤ) := by
          dsimp only [m]
          rw [Nat.cast_sub hln1]
          push_cast
          ring
        push_cast
        linear_combination -(4 * (eulerianT n j : ℤ)) * habs -
          4 * (eulerianT n j : ℤ) * (Nat.choose (n - j) m : ℤ) * hm_int -
          4 * (eulerianT n j : ℤ) * (Nat.choose (n - j) (m + 1) : ℤ) * hm_int
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hA :
          ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℤ) * (Nat.choose (n - j) m : ℤ) =
            lhsOne n l := by
        dsimp only [lhsOne]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hln1 h)]
      have hB :
          4 * ((l : ℤ) - 1) * ∑ j ∈ Finset.range (n + 1),
              (eulerianT n j : ℤ) * (Nat.choose (n - j) (m + 1) : ℤ) =
            4 * ((l : ℤ) - 1) * lhsOne n (l - 1) := by
        rcases eq_or_lt_of_le hl with rfl | hl2
        · simp
        · congr 1
          dsimp only [lhsOne]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ite_eq_left_iff.mpr (by omega), show n + 1 - (l - 1) = m + 1 by omega]
      rw [hA, hB]

private def lhsThree (n l : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (eulerianT n k : ℤ) * (if l ≤ n + 1 then (Nat.choose k (n + 1 - l) : ℤ) else 0)

private lemma lhsThree_step (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    lhsThree (n + 1) l =
      (4 * (l : ℤ) - 3) * lhsThree n l + 4 * ((l : ℤ) - 1) * lhsThree n (l - 1) := by
  by_cases hgt : n + 2 < l
  · have h1 : lhsThree (n + 1) l = 0 := by
      dsimp only [lhsThree]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    have h2 : lhsThree n l = 0 := by
      dsimp only [lhsThree]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    have h3 : lhsThree n (l - 1) = 0 := by
      dsimp only [lhsThree]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    rw [h1, h2, h3, mul_zero, mul_zero, add_zero]
  · have hle2 : l ≤ n + 2 := by omega
    rcases eq_or_lt_of_le hle2 with rfl | hlt2
    · have h1 : lhsThree (n + 1) (n + 2) = (4 : ℤ) ^ (n + 1) * ((n + 1).factorial : ℤ) := by
        dsimp only [lhsThree]
        have hs := congrArg (Nat.cast (R := ℤ)) (sum_eulerianT (n + 1))
        push_cast at hs
        convert hs using 2 with k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, Nat.choose_zero_right]
        simp
      have h2 : lhsThree n (n + 2) = 0 := by
        dsimp only [lhsThree]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      have h3 : lhsThree n (n + 1) = (4 : ℤ) ^ n * (n.factorial : ℤ) := by
        dsimp only [lhsThree]
        have hs := congrArg (Nat.cast (R := ℤ)) (sum_eulerianT n)
        push_cast at hs
        convert hs using 2 with k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, Nat.choose_zero_right]
        simp
      rw [show n + 2 - 1 = n + 1 by omega, h1, h2, h3, mul_zero, zero_add, Nat.factorial_succ]
      push_cast
      ring
    · have hln1 : l ≤ n + 1 := by omega
      set m : ℕ := n + 1 - l
      have hm1 : n + 2 - l = m + 1 := by omega
      have hL_eq :
          lhsThree (n + 1) l =
            ∑ k ∈ Finset.range (n + 2),
              (eulerianT (n + 1) k : ℤ) * (Nat.choose k (m + 1) : ℤ) := by
        dsimp only [lhsThree]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h), hm1]
      rw [hL_eq, sum_eulerianT_succ_mul_int n (fun k ↦ (Nat.choose k (m + 1) : ℤ))]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (eulerianT n j : ℤ) *
            ((4 * ((n : ℤ) - (j : ℤ)) + 1) * (Nat.choose (j + 1) (m + 1) : ℤ) +
              (4 * (j : ℤ) + 3) * (Nat.choose j (m + 1) : ℤ)) =
          (4 * (l : ℤ) - 3) * ((eulerianT n j : ℤ) * (Nat.choose j m : ℤ)) +
            4 * ((l : ℤ) - 1) * ((eulerianT n j : ℤ) * (Nat.choose j (m + 1) : ℤ)) := by
        intro j _
        rw [Nat.choose_succ_succ j m]
        have habs := congrArg (Nat.cast (R := ℤ)) (nat_mul_choose_absorption j m)
        push_cast at habs
        have hm_int : (m : ℤ) = (n : ℤ) + 1 - (l : ℤ) := by
          dsimp only [m]
          rw [Nat.cast_sub hln1]
          push_cast
          ring
        push_cast
        linear_combination -(4 * (eulerianT n j : ℤ)) * habs -
          4 * (eulerianT n j : ℤ) * (Nat.choose j m : ℤ) * hm_int -
          4 * (eulerianT n j : ℤ) * (Nat.choose j (m + 1) : ℤ) * hm_int
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hA :
          ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℤ) * (Nat.choose j m : ℤ) =
            lhsThree n l := by
        dsimp only [lhsThree]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hln1 h)]
      have hB :
          4 * ((l : ℤ) - 1) * ∑ j ∈ Finset.range (n + 1),
              (eulerianT n j : ℤ) * (Nat.choose j (m + 1) : ℤ) =
            4 * ((l : ℤ) - 1) * lhsThree n (l - 1) := by
        rcases eq_or_lt_of_le hl with rfl | hl2
        · simp
        · congr 1
          dsimp only [lhsThree]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ite_eq_left_iff.mpr (by omega), show n + 1 - (l - 1) = m + 1 by omega]
      rw [hA, hB]

private lemma lhsOne_eq_dukeBinomRhs :
    ∀ (n l : ℕ), 1 ≤ l → lhsOne n l = dukeBinomRhs 1 n l
  | 0, l, hl => by
    rcases eq_or_lt_of_le hl with rfl | hl2
    · simp [lhsOne, dukeBinomRhs]
    · have hL : lhsOne 0 l = 0 := by
        dsimp only [lhsOne]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      rw [hL, dukeBinomRhs_zero_of_two_le 1 hl2]
  | n + 1, l, hl => by
    rw [lhsOne_step n hl, dukeBinomRhs_step 1 n hl]
    rcases eq_or_lt_of_le hl with rfl | hl2
    · rw [lhsOne_eq_dukeBinomRhs n 1 le_rfl]
      ring
    · rw [lhsOne_eq_dukeBinomRhs n l hl, lhsOne_eq_dukeBinomRhs n (l - 1) (by omega)]

private lemma lhsThree_eq_dukeBinomRhs :
    ∀ (n l : ℕ), 1 ≤ l → lhsThree n l = dukeBinomRhs 3 n l
  | 0, l, hl => by
    rcases eq_or_lt_of_le hl with rfl | hl2
    · simp [lhsThree, dukeBinomRhs]
    · have hL : lhsThree 0 l = 0 := by
        dsimp only [lhsThree]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      rw [hL, dukeBinomRhs_zero_of_two_le 3 hl2]
  | n + 1, l, hl => by
    rw [lhsThree_step n hl, dukeBinomRhs_step 3 n hl]
    rcases eq_or_lt_of_le hl with rfl | hl2
    · rw [lhsThree_eq_dukeBinomRhs n 1 le_rfl]
      ring
    · rw [lhsThree_eq_dukeBinomRhs n l hl, lhsThree_eq_dukeBinomRhs n (l - 1) (by omega)]

/-- First Eulerian--Duke binomial identity: for all `n : ℕ` and `1 ≤ l ≤ n + 1`,
$\sum_{k=0}^n T(n, k) \binom{n - k}{n + 1 - \ell} =
\sum_{j=1}^\ell \binom{\ell - 1}{j - 1} (-1)^{j + \ell} (4j - 1)^n$. -/
theorem eulerian_duke_binomial_one {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1),
        (eulerianT n k : ℤ) * (Nat.choose (n - k) (n + 1 - l) : ℤ) =
      ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - 1) ^ n := by
  have h := lhsOne_eq_dukeBinomRhs n l hl1
  dsimp only [lhsOne, dukeBinomRhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hln hnot)]

/-- Second Eulerian--Duke binomial identity: for all `n : ℕ` and `1 ≤ l ≤ n + 1`,
$\sum_{k=0}^n T(n, k) \binom{k}{n + 1 - \ell} =
\sum_{j=1}^\ell \binom{\ell - 1}{j - 1} (-1)^{j + \ell} (4j - 3)^n$. -/
theorem eulerian_duke_binomial_three {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1),
        (eulerianT n k : ℤ) * (Nat.choose k (n + 1 - l) : ℤ) =
      ∑ j ∈ Finset.Icc 1 l,
        (Nat.choose (l - 1) (j - 1) : ℤ) * (-1 : ℤ) ^ (j + l) * (4 * (j : ℤ) - 3) ^ n := by
  have h := lhsThree_eq_dukeBinomRhs n l hl1
  dsimp only [lhsThree, dukeBinomRhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hln hnot)]

/-- First coefficient closure identity: for `1 ≤ l ≤ n + 1`,
$E_{\ell, 1}(n) = 4^n P_{n+1, \ell}(1/4)$. -/
theorem expansionCoeff_eq_dukePoly_one {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) :
    (expansionCoeff l 1 n : ℝ) = (4 : ℝ) ^ n * Real.dukePoly (n + 1) l (1 / 4) := by
  have hbin := congrArg (Int.cast (R := ℝ)) (eulerian_duke_binomial_one hl1 hln)
  rw [expansionCoeff_one_eq_binomial hl1 hln, Int.cast_mul, hbin,
    dukePoly_def_eval (by omega : 1 ≤ n + 1) hl1, Nat.add_sub_cancel, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (-1 : ℝ) ^ (n + 1 - l) * (-1 : ℝ) ^ (j + l) = (-1 : ℝ) ^ (j + (n + 1)) := by
    rw [← pow_add, show n + 1 - l + (j + l) = j + (n + 1) by omega]
  have hfour : (4 : ℝ) ^ n * ((j : ℝ) - 1 / 4) ^ n = (4 * (j : ℝ) - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  calc (-1 : ℝ) ^ (n + 1 - l) *
        ((Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + l) * (4 * (j : ℝ) - 1) ^ n)
      = (Nat.choose (l - 1) (j - 1) : ℝ) * ((-1 : ℝ) ^ (n + 1 - l) * (-1 : ℝ) ^ (j + l)) *
          ((4 : ℝ) ^ n * ((j : ℝ) - 1 / 4) ^ n) := by rw [hfour]; ring
    _ = (4 : ℝ) ^ n *
          ((Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + (n + 1)) *
            ((j : ℝ) - 1 / 4) ^ n) := by rw [hpow]; ring

/-- Second coefficient closure identity: for `1 ≤ l ≤ n + 1`,
$E_{\ell, 3}(n) = -4^n P_{n+1, \ell}(3/4)$. -/
theorem expansionCoeff_eq_dukePoly_three {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) :
    (expansionCoeff l 3 n : ℝ) = -(4 : ℝ) ^ n * Real.dukePoly (n + 1) l (3 / 4) := by
  have hbin := congrArg (Int.cast (R := ℝ)) (eulerian_duke_binomial_three hl1 hln)
  rw [expansionCoeff_three_eq_binomial hl1 hln, Int.cast_mul, hbin,
    dukePoly_def_eval (by omega : 1 ≤ n + 1) hl1, Nat.add_sub_cancel, neg_mul, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (-1 : ℝ) ^ (n + 2 - l) * (-1 : ℝ) ^ (j + l) = -((-1 : ℝ) ^ (j + (n + 1))) := by
    rw [← pow_add, show n + 2 - l + (j + l) = (j + (n + 1)) + 1 by omega, pow_succ]
    ring
  have hfour : (4 : ℝ) ^ n * ((j : ℝ) - 3 / 4) ^ n = (4 * (j : ℝ) - 3) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  calc (-1 : ℝ) ^ (n + 2 - l) *
        ((Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + l) * (4 * (j : ℝ) - 3) ^ n)
      = (Nat.choose (l - 1) (j - 1) : ℝ) * ((-1 : ℝ) ^ (n + 2 - l) * (-1 : ℝ) ^ (j + l)) *
          ((4 : ℝ) ^ n * ((j : ℝ) - 3 / 4) ^ n) := by rw [hfour]; ring
    _ = -((4 : ℝ) ^ n *
          ((Nat.choose (l - 1) (j - 1) : ℝ) * (-1 : ℝ) ^ (j + (n + 1)) *
            ((j : ℝ) - 3 / 4) ^ n)) := by rw [hpow]; ring

/-- Closure of the finite gamma template with the Duke side for all `n : ℕ`:
$\mathcal{S}_n = \mathcal{D}_n$. -/
theorem finiteTemplate_eq_dukeSide (n : ℕ) : finiteTemplate n = dukeSide n := by
  rw [finiteTemplate_eq_expansionCoeff n, dukeSide_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hln : l ≤ n + 1 := (Finset.mem_Icc.mp hl).2
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
    expansionCoeff_eq_dukePoly_one hl1 hln,
    expansionCoeff_eq_dukePoly_three hl1 hln]
  norm_num
  ring

end Papers.arxiv_2608_29741
