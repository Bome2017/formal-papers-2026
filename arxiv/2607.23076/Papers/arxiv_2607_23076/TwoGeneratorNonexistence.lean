/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On the Frobenius Number of
   Quotients of Numerical Semigroups", arXiv:2607.23076, https://arxiv.org/abs/2607.23076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23076.Basic
public import Papers.arxiv_2607_23076.PolynomialDescriptions
public import Papers.arxiv_2607_23076.PolynomialSpecialization

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Nonexistence for Quotients of Two-Generator Numerical Semigroups

This module formalizes Sections 3 and 4 of Feihu Liu's *"On the Frobenius Number of Quotients
of Numerical Semigroups"* (`arXiv:2607.23076`), under standard Lean axioms:

1. **Explicit two-generator branch formula (Section 3)**:
   - `Papers.arxiv_2607_23076.twoGenBranchFrob`,
     `Papers.arxiv_2607_23076.twoGenBranchPhi`: branch expression and polynomial
     `(X_1 * X_2 - (k - 1) * X_1 - 2 * X_2) / p`.
   - `Papers.arxiv_2607_23076.prop_explicit_branch` (`prop:explicit-branch`): for `p > 2`,
     `2 ≤ k ≤ (p + 1) / 2`, and `p < a < b` with `gcd(a, b) = 1`, `a ≡ 1 [MOD p]`,
     `b ≡ p - k + 1 [MOD p]`, and `p - k < b / a < p - k + 1`, one has
     `(k - 1) * a + 2 * b < a * b`, `p ∣ a * b - (k - 1) * a - 2 * b`, and
     `g(⟨a, b⟩ / p) = (a * b - (k - 1) * a - 2 * b) / p`.
   - `Papers.arxiv_2607_23076.example_explicit_branch` (`ex:branch`): verification at
     `p = 5`, `k = 3`, `a = 11`, `b = 28` giving `g(⟨11, 28⟩) = 269`, `ω_5 = 39`, and
     `g(⟨11, 28⟩ / 5) = 46`.
2. **Dirichlet arithmetic approximation (Section 4.1)**:
   - `Papers.arxiv_2607_23076.exists_approx_paramSetA_seq` (`lem:approximation`): for a prime
     `p > 2`, `2 ≤ k ≤ (p + 1) / 2`, and `α ∈ (p - k, p - k + 1)`, construction of sequences
     `a_n, b_n : ℕ → ℕ` in `paramSetA` with `a_n ≡ 1 [MOD p]`, `b_n ≡ p - k + 1 [MOD p]`,
     `p - k < b_n / a_n < p - k + 1`, and `b_n / a_n → α`.
3. **Global four-variable polynomial nonexistence and corollaries (Section 4.2)**:
   - `Papers.arxiv_2607_23076.not_hasPolyRelation_twoGen` and
     `Papers.arxiv_2607_23076.no_poly_relation_twoGen` (`thm:main`): no nonzero polynomial
     `F ∈ ℂ[X_1, X_2, X_3, Y]` vanishes on `(a, b, p, g(⟨a, b⟩ / p))` over `paramSetA`.
   - `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_twoGen` and
     `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_twoGen_all`
     (`cor:finite-poly-intro`): nonexistence of finite polynomial descriptions over `paramSetA` and
     over all coprime `0 < a < b` and `0 < p < a`.
   - `Papers.arxiv_2607_23076.dense_affineZariski_twoGenGraph` (`cor:zariski`): Zariski
     density of the graph `{(a, b, p, g(⟨a, b⟩ / p)) : (a, b, p) ∈ paramSetA}` in `ℂ^4`.
   - `Papers.arxiv_2607_23076.not_hasFiniteRationalDescription_twoGen` (`cor:rational`):
     nonexistence of finite rational-function descriptions over `paramSetA`.

## Main declarations

- `Papers.arxiv_2607_23076.twoGenBranchFrob`,
  `Papers.arxiv_2607_23076.twoGenBranchFrob_def`,
  `Papers.arxiv_2607_23076.twoGenBranchPhi`,
  `Papers.arxiv_2607_23076.twoGenBranchPhi_def`,
  `Papers.arxiv_2607_23076.twoGenBranchPhi_injOn`,
  `Papers.arxiv_2607_23076.twoGenFrobFun`,
  `Papers.arxiv_2607_23076.twoGenFrobFun_def`,
  `Papers.arxiv_2607_23076.twoGenFrobFun_apply`,
  `Papers.arxiv_2607_23076.paramSetAFin`,
  `Papers.arxiv_2607_23076.paramSetAFin_def`,
  `Papers.arxiv_2607_23076.mem_paramSetAFin_iff`.
- `Papers.arxiv_2607_23076.prop_explicit_branch`,
  `Papers.arxiv_2607_23076.example_explicit_branch`.
- `Papers.arxiv_2607_23076.exists_approx_paramSetA_seq`.
- `Papers.arxiv_2607_23076.no_poly_relation_twoGen`,
  `Papers.arxiv_2607_23076.not_hasPolyRelation_twoGen`,
  `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_twoGen`,
  `Papers.arxiv_2607_23076.not_hasFinitePolyDescription_twoGen_all`,
  `Papers.arxiv_2607_23076.dense_affineZariski_twoGenGraph`,
  `Papers.arxiv_2607_23076.not_hasFiniteRationalDescription_twoGen`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`).

- `\label{prop:explicit-branch}`: `prop_explicit_branch`.
- `\label{ex:branch}`: `example_explicit_branch`.
- `\label{lem:approximation}`: `exists_approx_paramSetA_seq`.
- `\label{thm:main}`: `no_poly_relation_twoGen`, `not_hasPolyRelation_twoGen`.
- `\label{cor:finite-poly-intro}`: `not_hasFinitePolyDescription_twoGen`,
  `not_hasFinitePolyDescription_twoGen_all`.
- `\label{cor:zariski}`: `dense_affineZariski_twoGenGraph`.
- `\label{cor:rational}`: `not_hasFiniteRationalDescription_twoGen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23076

section DefinitionsAndAPI

/-- Exact branch expression `(a * b - (k - 1) * a - 2 * b) / p` for the Frobenius number
of `⟨a, b⟩ / p`. -/
def twoGenBranchFrob (a b p k : ℕ) : ℕ :=
  (a * b - (k - 1) * a - 2 * b) / p

/-- Definitional unfolding of `twoGenBranchFrob`. -/
theorem twoGenBranchFrob_def (a b p k : ℕ) :
    twoGenBranchFrob a b p k = (a * b - (k - 1) * a - 2 * b) / p := by
  rfl

/-- The two-variable polynomial `(X_1 * X_2 - (k - 1) * X_1 - 2 * X_2) / p` over `ℂ`. -/
noncomputable def twoGenBranchPhi (p k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((p : ℂ)⁻¹) *
    (MvPolynomial.X 0 * MvPolynomial.X 1 -
      MvPolynomial.C ((k - 1 : ℕ) : ℂ) * MvPolynomial.X 0 -
      MvPolynomial.C (2 : ℂ) * MvPolynomial.X 1)

/-- Definitional unfolding of `twoGenBranchPhi`. -/
theorem twoGenBranchPhi_def (p k : ℕ) :
    twoGenBranchPhi p k =
      MvPolynomial.C ((p : ℂ)⁻¹) *
        (MvPolynomial.X 0 * MvPolynomial.X 1 -
          MvPolynomial.C ((k - 1 : ℕ) : ℂ) * MvPolynomial.X 0 -
          MvPolynomial.C (2 : ℂ) * MvPolynomial.X 1) := by
  rfl

/-- The function `(a, b, p) ↦ g(⟨a, b⟩ / p)` viewed as a `ℂ`-valued function on `Fin 3 → ℕ`. -/
noncomputable def twoGenFrobFun : (Fin 3 → ℕ) → ℂ :=
  fun x ↦ (twoGenQuotFrob (x 0) (x 1) (x 2) : ℂ)

/-- Definitional unfolding of `twoGenFrobFun`. -/
theorem twoGenFrobFun_def :
    twoGenFrobFun = fun x ↦ (twoGenQuotFrob (x 0) (x 1) (x 2) : ℂ) := by
  rfl

/-- Evaluation of `twoGenFrobFun` at `x : Fin 3 → ℕ`. -/
@[simp]
theorem twoGenFrobFun_apply (x : Fin 3 → ℕ) :
    twoGenFrobFun x = (twoGenQuotFrob (x 0) (x 1) (x 2) : ℂ) := by
  rfl

/-- The parameter domain `paramSetA` embedded in `Fin 3 → ℕ`. -/
def paramSetAFin : Set (Fin 3 → ℕ) :=
  {x : Fin 3 → ℕ | (x 0, x 1, x 2) ∈ paramSetA}

/-- Definitional unfolding of `paramSetAFin`. -/
theorem paramSetAFin_def :
    paramSetAFin = {x : Fin 3 → ℕ | (x 0, x 1, x 2) ∈ paramSetA} := by
  rfl

/-- Membership characterization for `paramSetAFin`. -/
@[simp]
theorem mem_paramSetAFin_iff {x : Fin 3 → ℕ} :
    x ∈ paramSetAFin ↔ (x 0, x 1, x 2) ∈ paramSetA := by
  rfl

end DefinitionsAndAPI

section ExplicitBranch

private lemma eval_twoGenBranchPhi {p k a b : ℕ}
    (hle : (k - 1) * a + 2 * b ≤ a * b) :
    MvPolynomial.eval ![((a : ℝ) : ℂ), ((b : ℝ) : ℂ)] (twoGenBranchPhi p k) =
      (((a * b - (k - 1) * a - 2 * b : ℕ) : ℂ) / (p : ℂ)) := by
  rw [twoGenBranchPhi_def]
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_natCast]
  have hcast_sub : ((a * b - (k - 1) * a - 2 * b : ℕ) : ℂ) =
      (a : ℂ) * (b : ℂ) - ((k - 1 : ℕ) : ℂ) * (a : ℂ) - 2 * (b : ℂ) := by
    have hk_cast : ((k - 1 : ℕ) : ℂ) * (a : ℂ) = (((k - 1) * a : ℕ) : ℂ) := by
      push_cast; rfl
    have h2_cast : (2 : ℂ) * (b : ℂ) = ((2 * b : ℕ) : ℂ) := by push_cast; rfl
    have hmul_cast : (a : ℂ) * (b : ℂ) = ((a * b : ℕ) : ℂ) := by push_cast; rfl
    rw [hk_cast, h2_cast, hmul_cast]
    have h1 : (k - 1) * a ≤ a * b := le_trans (Nat.le_add_right _ _) hle
    have h2 : 2 * b ≤ a * b - (k - 1) * a := Nat.le_sub_of_add_le' hle
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
  rw [hcast_sub, div_eq_inv_mul]

private lemma branch_inequalities {p k a b : ℕ} (hp : 2 < p)
    (hk_lo : 2 ≤ k) (hk_hi : 2 * k ≤ p + 1)
    (hpa : p < a) (hab_lt : a < b)
    (hslope_lo : (p - k : ℝ) < (b : ℝ) / (a : ℝ))
    (hslope_hi : (b : ℝ) / (a : ℝ) < (p - k + 1 : ℝ)) :
    b < (p - k + 1) * a ∧ (p - k) * a < b ∧ (k - 1) * a + 2 * b < a * b := by
  have ha0_nat : 0 < a := by omega
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0_nat
  have hk_le : k ≤ p := by omega
  have hlt1 : b < (p - k + 1) * a := by
    have h1 : (b : ℝ) < ((p - k + 1 : ℕ) : ℝ) * (a : ℝ) := by
      have hreal : (b : ℝ) < ((p - k : ℝ) + 1) * (a : ℝ) := (div_lt_iff₀ ha0).mp hslope_hi
      have hcast : ((p - k + 1 : ℕ) : ℝ) = (p - k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_one]
      simpa [hcast] using hreal
    exact_mod_cast h1
  have hlt2 : (p - k) * a < b := by
    have h1 : ((p - k : ℕ) : ℝ) * (a : ℝ) < (b : ℝ) := by
      have hreal : (p - k : ℝ) * (a : ℝ) < (b : ℝ) := (lt_div_iff₀ ha0).mp hslope_lo
      rwa [Nat.cast_sub hk_le]
    exact_mod_cast h1
  have hmul_lt : (k - 1) * a + 2 * b < a * b := by
    have ha2 : 2 ≤ a := by omega
    have hdiff : (a - 2) * a < (a - 2) * b := Nat.mul_lt_mul_of_pos_left hab_lt (by omega)
    have hid1 : (k - 1) * a < (a - 2) * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    zify [hk_lo, ha2] at hdiff hid1 ⊢
    nlinarith
  exact ⟨hlt1, hlt2, hmul_lt⟩

private lemma residueMin_explicit_branch {p k a b : ℕ} (hp : 2 < p)
    (hk_lo : 2 ≤ k) (hk_hi : 2 * k ≤ p + 1)
    (hpa : p < a) (hab_lt : a < b) (hcop : a.Coprime b)
    (ha_mod : a ≡ 1 [MOD p]) (hb_mod : b ≡ p - k + 1 [MOD p])
    (hslope_lo : (p - k : ℝ) < (b : ℝ) / (a : ℝ))
    (hslope_hi : (b : ℝ) / (a : ℝ) < (p - k + 1 : ℝ)) :
    residueMin (AddSubmonoid.closure ({a, b} : Set ℕ)) p = (k - 2) * a + b := by
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  have hkp : k ≤ p := by omega
  obtain ⟨hlt1, hlt2, _⟩ :=
    branch_inequalities hp hk_lo hk_hi hpa hab_lt hslope_lo hslope_hi
  let S : AddSubmonoid ℕ := AddSubmonoid.closure ({a, b} : Set ℕ)
  let F : ℕ := S.numericalFrobenius.toNat
  have hF_eq : F = a * b - a - b := numericalFrobenius_toNat_closure_pair ha1 hb1 hcop
  let c : ℕ := (k - 2) * a + b
  have hc_mem : c ∈ S := by
    rw [AddSubmonoid.mem_closure_pair]
    exact ⟨k - 2, 1, by simp [c]⟩
  have ha_z : (a : ℤ) ≡ 1 [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr ha_mod
  have hb_z : (b : ℤ) ≡ 1 - (k : ℤ) [ZMOD (p : ℤ)] := by
    have hb_nat : (b : ℤ) ≡ ((p - k + 1 : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr hb_mod
    have hp_mod : ((p - k + 1 : ℕ) : ℤ) ≡ 1 - (k : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      zify [hkp]
      ring
    exact hb_nat.trans hp_mod
  have hF_z : (F : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
    have hF_int : (F : ℤ) = (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ) := by
      have hle : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
      rw [hF_eq]
      omega
    rw [hF_int]
    have hmul_ab := ha_z.mul hb_z
    have hsub1 := hmul_ab.sub ha_z
    have hsub2 := hsub1.sub hb_z
    refine hsub2.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨0, by ring⟩
  have hc_z : (c : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
    have hc_int : (c : ℤ) = ((k - 2 : ℕ) : ℤ) * (a : ℤ) + (b : ℤ) := by
      simp [c]
    rw [hc_int]
    have h1 := (Int.ModEq.refl ((k - 2 : ℕ) : ℤ)).mul ha_z
    have h2 := h1.add hb_z
    refine h2.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨0, ?_⟩
    zify [hk_lo]
    ring
  have hc_mod : c ≡ F [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    exact hc_z.trans hF_z.symm
  have hmin : ∀ s ∈ S, s ≡ F [MOD p] → c ≤ s := by
    intro s hs hs_mod
    by_contra! hs_lt
    rw [AddSubmonoid.mem_closure_pair] at hs
    rcases hs with ⟨u, v, rfl⟩
    simp only [smul_eq_mul] at hs_lt hs_mod
    have hs_z : ((u * a + v * b : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] :=
      (Int.natCast_modEq_iff.mpr hs_mod).trans hF_z
    have huv_z : (u : ℤ) - ((k : ℤ) - 1) * (v : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
      have hlhs : ((u * a + v * b : ℕ) : ℤ) ≡ (u : ℤ) + (v : ℤ) * (1 - (k : ℤ))
          [ZMOD (p : ℤ)] := by
        push_cast
        simpa only [mul_one] using
          ((Int.ModEq.refl (u : ℤ)).mul ha_z).add ((Int.ModEq.refl (v : ℤ)).mul hb_z)
      have hsame : (u : ℤ) + (v : ℤ) * (1 - (k : ℤ)) = (u : ℤ) - ((k : ℤ) - 1) * (v : ℤ) := by
        ring
      rw [hsame] at hlhs
      exact hlhs.symm.trans hs_z
    rcases v with _ | _ | v
    · simp only [Nat.cast_zero, mul_zero, sub_zero] at huv_z hs_lt
      have hu_dvd : (p : ℤ) ∣ -1 - (u : ℤ) := Int.modEq_iff_dvd.mp huv_z
      obtain ⟨t, ht⟩ := hu_dvd
      have hu_ge : p - 1 ≤ u := by
        have hpz : (0 : ℤ) < (p : ℤ) := by omega
        have htz : t ≤ -1 := by nlinarith
        have hpt : (p : ℤ) * t ≤ -(p : ℤ) := by nlinarith
        omega
      have hs_ge : (p - 1) * a ≤ u * a := Nat.mul_le_mul_right a hu_ge
      have hc_lt_pa : c < (p - 1) * a := by
        have hsum : (k - 2) + (p - k + 1) = p - 1 := by omega
        calc c = (k - 2) * a + b := rfl
          _ < (k - 2) * a + (p - k + 1) * a := Nat.add_lt_add_left hlt1 _
          _ = ((k - 2) + (p - k + 1)) * a := (add_mul _ _ _).symm
          _ = (p - 1) * a := by rw [hsum]
      omega
    · have hu_mod_z : (u : ℤ) ≡ (k - 2 : ℕ) [ZMOD (p : ℤ)] := by
        have hstep : (u : ℤ) - ((k : ℤ) - 1) * (1 : ℕ) ≡ -1 [ZMOD (p : ℤ)] := huv_z
        rw [Int.modEq_iff_dvd] at hstep ⊢
        obtain ⟨t, ht⟩ := hstep
        simp only [Nat.cast_one, mul_one] at ht
        refine ⟨t, ?_⟩
        zify [hk_lo]
        linarith
      have hu_mod : u ≡ k - 2 [MOD p] := Int.natCast_modEq_iff.mp hu_mod_z
      have hk2_lt : k - 2 < p := by omega
      have hu_ge : k - 2 ≤ u := by
        by_contra! hu_lt
        have heq : u % p = (k - 2) % p := hu_mod
        rw [Nat.mod_eq_of_lt (hu_lt.trans hk2_lt), Nat.mod_eq_of_lt hk2_lt] at heq
        omega
      have hle_c : c ≤ u * a + 1 * b := by
        have h1 : (k - 2) * a ≤ u * a := Nat.mul_le_mul_right a hu_ge
        omega
      omega
    · have hv2 : 2 ≤ v + 1 + 1 := by omega
      have h2b : 2 * b ≤ (v + 1 + 1) * b := Nat.mul_le_mul_right b hv2
      have hb_lt_ka : b < (k - 2) * a := by omega
      have hge_ka : (k - 2) * a < b := by
        have hk2_le : k - 2 < p - k := by omega
        exact lt_trans (Nat.mul_lt_mul_of_pos_right hk2_le (by omega)) hlt2
      omega
  exact residueMin_eq_of_mem_of_forall_le hc_mem hc_mod hmin

/-- **Explicit branch formula (`prop:explicit-branch`)**: let `p > 2`,
`2 ≤ k ≤ (p + 1) / 2`, and `a, b ∈ ℤ_{>0}` satisfy `p < a < b`, `gcd(a, b) = 1`,
`a ≡ 1 [MOD p]`, `b ≡ p - k + 1 [MOD p]`, and `p - k < b / a < p - k + 1`. Then
`(k - 1) * a + 2 * b < a * b`, `p ∣ a * b - (k - 1) * a - 2 * b`, and
`g(⟨a, b⟩ / p) = (a * b - (k - 1) * a - 2 * b) / p`. -/
theorem prop_explicit_branch {p k a b : ℕ} (hp : 2 < p)
    (hk_lo : 2 ≤ k) (hk_hi : 2 * k ≤ p + 1)
    (hpa : p < a) (hab_lt : a < b) (hcop : a.Coprime b)
    (ha_mod : a ≡ 1 [MOD p]) (hb_mod : b ≡ p - k + 1 [MOD p])
    (hslope_lo : (p - k : ℝ) < (b : ℝ) / (a : ℝ))
    (hslope_hi : (b : ℝ) / (a : ℝ) < (p - k + 1 : ℝ)) :
    (k - 1) * a + 2 * b < a * b ∧
      p ∣ a * b - (k - 1) * a - 2 * b ∧
      twoGenQuotFrob a b p = (a * b - (k - 1) * a - 2 * b) / p := by
  have hp0 : 0 < p := by omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  obtain ⟨_, _, hmul_lt⟩ :=
    branch_inequalities hp hk_lo hk_hi hpa hab_lt hslope_lo hslope_hi
  let S : AddSubmonoid ℕ := AddSubmonoid.closure ({a, b} : Set ℕ)
  let F : ℕ := S.numericalFrobenius.toNat
  have hF_eq : F = a * b - a - b := numericalFrobenius_toNat_closure_pair ha1 hb1 hcop
  have hsym : S.IsSymmetricNumerical := isSymmetricNumerical_closure_pair ha0 hb0 hcop
  have hne : S ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ) ∈ S := htop ▸ trivial
    rw [AddSubmonoid.mem_closure_pair] at h1
    rcases h1 with ⟨u, v, huv⟩
    simp only [smul_eq_mul] at huv
    rcases u with _ | u
    · rcases v with _ | v
      · simp at huv
      · have : b ≤ (v + 1) * b := Nat.le_mul_of_pos_left b (Nat.succ_pos v)
        omega
    · have : a ≤ (u + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos u)
      omega
  have hp_not : p ∉ S := by
    rw [AddSubmonoid.mem_closure_pair]
    rintro ⟨u, v, huv⟩
    simp only [smul_eq_mul] at huv
    rcases u with _ | u
    · rcases v with _ | v
      · simp at huv; omega
      · have : b ≤ (v + 1) * b := Nat.le_mul_of_pos_left b (Nat.succ_pos v)
        omega
    · have : a ≤ (u + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos u)
      omega
  have hq : quotientBy S p ≠ ⊤ := quotientBy_ne_top_of_notMem hp_not
  have hω : residueMin S p = (k - 2) * a + b :=
    residueMin_explicit_branch hp hk_lo hk_hi hpa hab_lt hcop ha_mod hb_mod hslope_lo hslope_hi
  have hsub_eq : F - residueMin S p = a * b - (k - 1) * a - 2 * b := by
    rw [hω, hF_eq]
    have hmul_sub : (k - 2) * a + a = (k - 1) * a := by
      have hk1 : k - 2 + 1 = k - 1 := by omega
      calc (k - 2) * a + a = (k - 2 + 1) * a := by rw [add_mul, one_mul]
        _ = (k - 1) * a := by rw [hk1]
    have hab_ge : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
    zify [hk_lo, hmul_sub, hab_ge]
    omega
  have hres := numericalFrobenius_quotientBy_eq hsym hne hp0 hq
  refine ⟨hmul_lt, ?_, ?_⟩
  · rw [← hsub_eq]
    exact hres.2.1
  · rw [twoGenQuotFrob_def]
    change (quotientBy S p).numericalFrobenius.toNat = _
    rw [hres.2.2, hsub_eq]

/-- **Example (`ex:branch`)**: for `p = 5`, `k = 3`, `a = 11`, `b = 28`, one has
`(11, 28, 5) ∈ 𝒜`, `g(⟨11, 28⟩) = 269`, `ω_5(⟨11, 28⟩) = 39`, and `g(⟨11, 28⟩ / 5) = 46`. -/
theorem example_explicit_branch :
    (11, 28, 5) ∈ paramSetA ∧
      (AddSubmonoid.closure ({11, 28} : Set ℕ)).numericalFrobenius.toNat = 269 ∧
      residueMin (AddSubmonoid.closure ({11, 28} : Set ℕ)) 5 = 39 ∧
      twoGenQuotFrob 11 28 5 = 46 := by
  have hmem : (11, 28, 5) ∈ paramSetA := by
    rw [mem_paramSetA_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, by decide, by norm_num⟩
  have hfrob : (AddSubmonoid.closure ({11, 28} : Set ℕ)).numericalFrobenius.toNat = 269 := by
    rw [numericalFrobenius_toNat_closure_pair (by norm_num) (by norm_num) (by decide)]
  have hres : residueMin (AddSubmonoid.closure ({11, 28} : Set ℕ)) 5 = 39 := by
    have hω := residueMin_explicit_branch (p := 5) (k := 3) (a := 11) (b := 28)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
    simpa using hω
  have hbr := prop_explicit_branch (p := 5) (k := 3) (a := 11) (b := 28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  exact ⟨hmem, hfrob, hres, hbr.2.2⟩

end ExplicitBranch

section Approximation

/-- **Dirichlet arithmetic approximation (`lem:approximation`)**: for a prime `p > 2`,
`2 ≤ k ≤ (p + 1) / 2`, and `α ∈ (p - k, p - k + 1)`, there exist sequences `(a_n)` and `(b_n)`
with `a_n` strictly increasing primes congruent to `1` modulo `p`, `b_n ≡ p - k + 1 [MOD p]`,
`(a_n, b_n, p) ∈ 𝒜`, `p - k < b_n / a_n < p - k + 1`, and `b_n / a_n → α`. -/
theorem exists_approx_paramSetA_seq {p k : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hk_lo : 2 ≤ k) (hk_hi : 2 * k ≤ p + 1) {α : ℝ}
    (hα_lo : (p - k : ℝ) < α) (hα_hi : α < (p - k + 1 : ℝ)) :
    ∃ a b : ℕ → ℕ,
      StrictMono a ∧
      (∀ n, Nat.Prime (a n) ∧ a n ≡ 1 [MOD p]) ∧
      (∀ n, b n ≡ p - k + 1 [MOD p]) ∧
      (∀ n, p < a n ∧ a n < b n ∧ Nat.Coprime (a n) (b n) ∧ ¬ p ∣ b n) ∧
      (∀ n, (p - k : ℝ) < (b n : ℝ) / (a n : ℝ) ∧
        (b n : ℝ) / (a n : ℝ) < (p - k + 1 : ℝ)) ∧
      Filter.Tendsto (fun n ↦ (b n : ℝ) / (a n : ℝ)) Filter.atTop (nhds α) ∧
      (∀ n, (a n, b n, p) ∈ paramSetA) := by
  have hinf := dirichlet_infinite_primes_modEq (by omega : 2 ≤ p) (Nat.coprime_one_left p)
  let nextPrime : ℕ → ℕ := fun M ↦ Classical.choose (hinf.exists_gt M)
  have hnext : ∀ M, (Nat.Prime (nextPrime M) ∧ nextPrime M ≡ 1 [MOD p]) ∧ M < nextPrime M :=
    fun M ↦ Classical.choose_spec (hinf.exists_gt M)
  let a₀ : ℕ → ℕ := Nat.rec (nextPrime p) (fun _ prev ↦ nextPrime prev)
  have ha₀_mono : StrictMono a₀ := strictMono_nat_of_lt_succ fun n ↦ (hnext (a₀ n)).2
  have ha₀_prime_mod : ∀ n, Nat.Prime (a₀ n) ∧ a₀ n ≡ 1 [MOD p] := by
    intro n
    cases n with
    | zero => exact (hnext p).1
    | succ m => exact (hnext (a₀ m)).1
  have ha₀_gt_p : ∀ n, p < a₀ n := fun n ↦
    lt_of_lt_of_le (hnext p).2 (ha₀_mono.monotone (Nat.zero_le n))
  have ha₀_top :
      Filter.Tendsto (fun n : ℕ ↦ (Nat.cast (a₀ n) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_ge B
    rw [Filter.eventually_atTop]
    refine ⟨M, fun n hn ↦ ?_⟩
    have hle : M ≤ a₀ n := hn.trans (ha₀_mono.id_le n)
    exact hM.trans (Nat.cast_le.mpr hle)
  let r : ℕ := p - k + 1
  have hkp : k ≤ p := by omega
  have hr_pos : 0 < r := by omega
  have hr_lt : r < p := by omega
  have hr_ndvd : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt hr_pos hr_lt
  let m : ℕ → ℤ := fun n : ℕ ↦ round ((α * (Nat.cast (a₀ n) : ℝ) - (r : ℝ)) / (p : ℝ))
  let bInt : ℕ → ℤ := fun n : ℕ ↦ (r : ℤ) + (p : ℤ) * m n
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha₀_pos : ∀ n : ℕ, (0 : ℝ) < (Nat.cast (a₀ n) : ℝ) := by
    intro n
    exact Nat.cast_pos.mpr (lt_trans (by omega : 0 < p) (ha₀_gt_p n))
  have herr : ∀ n : ℕ, |(bInt n : ℝ) - α * (Nat.cast (a₀ n) : ℝ)| ≤ (p : ℝ) / 2 := by
    intro n
    let x : ℝ := (α * (Nat.cast (a₀ n) : ℝ) - (r : ℝ)) / (p : ℝ)
    have hid : (bInt n : ℝ) - α * (Nat.cast (a₀ n) : ℝ) = (p : ℝ) * ((m n : ℝ) - x) := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      simp only [bInt, m, x]
      push_cast
      field_simp
      ring
    have habs : |(m n : ℝ) - x| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round x
    rw [hid, abs_mul, abs_of_pos hp_pos]
    calc (p : ℝ) * |(m n : ℝ) - x| ≤ (p : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left habs hp_pos.le
      _ = (p : ℝ) / 2 := by ring
  have hratio_err : ∀ n : ℕ,
      |(bInt n : ℝ) / (Nat.cast (a₀ n) : ℝ) - α| ≤ (p : ℝ) / 2 * (Nat.cast (a₀ n) : ℝ)⁻¹ := by
    intro n
    have ha_ne : (Nat.cast (a₀ n) : ℝ) ≠ 0 := (ha₀_pos n).ne'
    have hid : (bInt n : ℝ) / (Nat.cast (a₀ n) : ℝ) - α =
        ((bInt n : ℝ) - α * (Nat.cast (a₀ n) : ℝ)) / (Nat.cast (a₀ n) : ℝ) := by
      field_simp
    rw [hid, abs_div, abs_of_pos (ha₀_pos n), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (herr n) (inv_nonneg.mpr (ha₀_pos n).le)
  have hbound_tendsto : Filter.Tendsto (fun n : ℕ ↦ (p : ℝ) / 2 * (Nat.cast (a₀ n) : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (Nat.cast (a₀ n) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ha₀_top
    simpa using tendsto_const_nhds.mul hinv
  have hlim₀ : Filter.Tendsto (fun n : ℕ ↦ (Int.cast (bInt n) : ℝ) / (Nat.cast (a₀ n) : ℝ))
      Filter.atTop (nhds α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ hratio_err n) hbound_tendsto
  have hev_Ioo : ∀ᶠ n in Filter.atTop,
      (Int.cast (bInt n) : ℝ) / (Nat.cast (a₀ n) : ℝ) ∈ Set.Ioo (p - k : ℝ) (p - k + 1 : ℝ) :=
    hlim₀.eventually (Ioo_mem_nhds hα_lo hα_hi)
  rw [Filter.eventually_atTop] at hev_Ioo
  obtain ⟨N, hN⟩ := hev_Ioo
  let a : ℕ → ℕ := fun n ↦ a₀ (n + N)
  have hbInt_pos : ∀ n : ℕ, (Nat.cast (a n) : ℝ) < (bInt (n + N) : ℝ) := by
    intro n
    have hslope := (hN (n + N) (Nat.le_add_left N n)).1
    have h1 : (1 : ℝ) ≤ (p - k : ℝ) := by
      have : (1 : ℕ) + k ≤ p := by omega
      have hcast : ((1 + k : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast
      linarith
    have hgt1 : (1 : ℝ) < (bInt (n + N) : ℝ) / (Nat.cast (a n) : ℝ) := lt_of_le_of_lt h1 hslope
    exact (one_lt_div (ha₀_pos (n + N))).mp hgt1
  let b : ℕ → ℕ := fun n ↦ (bInt (n + N)).toNat
  have hb_coe : ∀ n, (b n : ℤ) = bInt (n + N) := by
    intro n
    have hpos_r : (0 : ℝ) < (bInt (n + N) : ℝ) := lt_trans (ha₀_pos (n + N)) (hbInt_pos n)
    have hnonneg : (0 : ℤ) ≤ bInt (n + N) := by exact_mod_cast hpos_r.le
    exact Int.toNat_of_nonneg hnonneg
  have hb_real : ∀ n : ℕ, (Nat.cast (b n) : ℝ) = (bInt (n + N) : ℝ) := by
    intro n
    rw [← Int.cast_natCast (R := ℝ), hb_coe n]
  have ha_mono : StrictMono a := fun m n hmn ↦ ha₀_mono (Nat.add_lt_add_right hmn N)
  have ha_pm : ∀ n, Nat.Prime (a n) ∧ a n ≡ 1 [MOD p] := fun n ↦ ha₀_prime_mod (n + N)
  have hb_mod : ∀ n, b n ≡ p - k + 1 [MOD p] := by
    intro n
    rw [← Int.natCast_modEq_iff, hb_coe n]
    change (r : ℤ) + (p : ℤ) * m (n + N) ≡ (r : ℤ) [ZMOD (p : ℤ)]
    rw [Int.modEq_iff_dvd]
    exact ⟨-(m (n + N)), by ring⟩
  have hslope : ∀ n : ℕ, (p - k : ℝ) < (Nat.cast (b n) : ℝ) / (Nat.cast (a n) : ℝ) ∧
      (Nat.cast (b n) : ℝ) / (Nat.cast (a n) : ℝ) < (p - k + 1 : ℝ) := by
    intro n
    rw [hb_real n]
    exact hN (n + N) (Nat.le_add_left N n)
  have hcond : ∀ n, p < a n ∧ a n < b n ∧ Nat.Coprime (a n) (b n) ∧ ¬ p ∣ b n := by
    intro n
    have hpa : p < a n := ha₀_gt_p (n + N)
    have hab : a n < b n := by
      have hr : (Nat.cast (a n) : ℝ) < (Nat.cast (b n) : ℝ) := by
        rw [hb_real n]
        exact hbInt_pos n
      exact_mod_cast hr
    have hndvd_p : ¬ p ∣ b n := by
      intro hdvd
      have h0 : b n ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
      have hr0 : r ≡ 0 [MOD p] := (hb_mod n).symm.trans h0
      exact hr_ndvd (Nat.modEq_zero_iff_dvd.mp hr0)
    have hcop : Nat.Coprime (a n) (b n) := by
      rw [(ha_pm n).1.coprime_iff_not_dvd]
      rintro ⟨q, hq⟩
      have hq_real : (Nat.cast (b n) : ℝ) / (Nat.cast (a n) : ℝ) = (q : ℝ) := by
        have ha_ne : (Nat.cast (a n) : ℝ) ≠ 0 := (ha₀_pos (n + N)).ne'
        have hq_r : (Nat.cast (b n) : ℝ) = (Nat.cast (a n) : ℝ) * (q : ℝ) := by
          exact_mod_cast hq
        rw [hq_r, mul_div_cancel_left₀ _ ha_ne]
      obtain ⟨hlo, hhi⟩ := hslope n
      rw [hq_real] at hlo hhi
      have hlo_n : p - k < q := by
        have h1 : ((p - k : ℕ) : ℝ) < (q : ℝ) := by rwa [Nat.cast_sub hkp]
        exact_mod_cast h1
      have hhi_n : q < p - k + 1 := by
        have h1 : (q : ℝ) < ((p - k + 1 : ℕ) : ℝ) := by
          have hcast : ((p - k + 1 : ℕ) : ℝ) = (p - k : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hkp, Nat.cast_one]
          simpa [hcast] using hhi
        exact_mod_cast h1
      omega
    exact ⟨hpa, hab, hcop, hndvd_p⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (Nat.cast (b n) : ℝ) / (Nat.cast (a n) : ℝ))
      Filter.atTop (nhds α) := by
    have hfun : (fun n : ℕ ↦ (Nat.cast (b n) : ℝ) / (Nat.cast (a n) : ℝ)) =
        (fun n : ℕ ↦ (Int.cast (bInt (n + N)) : ℝ) / (Nat.cast (a₀ (n + N)) : ℝ)) := by
      funext n
      rw [hb_real n]
    rw [hfun]
    exact hlim₀.comp (Filter.tendsto_add_atTop_nat N)
  have hmem : ∀ n, (a n, b n, p) ∈ paramSetA := by
    intro n
    obtain ⟨hpa, hab, hcop, hndvd⟩ := hcond n
    rw [mem_paramSetA_iff]
    exact ⟨hp2, hpa, hab, hp, (ha_pm n).1, hcop, hndvd⟩
  exact ⟨a, b, ha_mono, ha_pm, hb_mod, hcond, hslope, hlim, hmem⟩

end Approximation

section MainNonexistenceAndCorollaries

/-- For `p > 0`, the branch polynomials `twoGenBranchPhi p k` are pairwise distinct on `k ≥ 1`. -/
theorem twoGenBranchPhi_injOn {p : ℕ} (hp : 0 < p) :
    Set.InjOn (twoGenBranchPhi p) {k : ℕ | 1 ≤ k} := by
  intro k hk l hl heq
  have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) heq
  rw [twoGenBranchPhi_def, twoGenBranchPhi_def] at hev
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_sub, sub_zero, mul_one] at hev
  have hp_ne : ((p : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
  have hneg : -((k - 1 : ℕ) : ℂ) = -((l - 1 : ℕ) : ℂ) := mul_left_cancel₀ hp_ne hev
  have hcast : ((k - 1 : ℕ) : ℂ) = ((l - 1 : ℕ) : ℂ) := neg_inj.mp hneg
  have hnat : k - 1 = l - 1 := Nat.cast_injective hcast
  have hk1 : 1 ≤ k := hk
  have hl1 : 1 ≤ l := hl
  omega

/-- **Global four-variable nonexistence (`thm:main`, explicit witness form)**: for every nonzero
`F ∈ ℂ[X_1, X_2, X_3, Y]`, there exists `(a, b, p) ∈ 𝒜` such that
`F(a, b, p, g(⟨a, b⟩ / p)) ≠ 0`. -/
theorem no_poly_relation_twoGen (F : MvPolynomial (Fin 4) ℂ) (hF : F ≠ 0) :
    ∃ a b p : ℕ, (a, b, p) ∈ paramSetA ∧
      MvPolynomial.eval ![(a : ℂ), (b : ℂ), (p : ℂ), (twoGenQuotFrob a b p : ℂ)] F ≠ 0 := by
  by_contra! hall
  have hfinC : {q : ℂ | specCoord (2 : Fin 4) q F = 0}.Finite :=
    finite_specCoord_four_eq_zero hF
  have hfinN : {q : ℕ | specCoord (2 : Fin 4) (q : ℂ) F = 0}.Finite :=
    hfinC.preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfinN.bddAbove
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max M (2 * degLast F + 2) + 1)
  have hq_gt_M : M < q := by omega
  have hq2 : 2 < q := by omega
  have hdeg_lt : degLast F < (q - 1) / 2 := by omega
  let Hq : MvPolynomial (Fin 3) ℂ := specCoord (2 : Fin 4) (q : ℂ) F
  have hHq_ne : Hq ≠ 0 := by
    intro h0
    have hq_mem : q ∈ {r : ℕ | specCoord (2 : Fin 4) (r : ℂ) F = 0} := h0
    exact (not_le_of_gt hq_gt_M) (hM hq_mem)
  let K : Finset ℕ := Finset.Icc 2 ((q + 1) / 2)
  have hsubst_zero : ∀ k ∈ K, substLast (twoGenBranchPhi q k) Hq = 0 := by
    intro k hk
    have hk_lo : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ (q + 1) / 2 := (Finset.mem_Icc.mp hk).2
    have hk_hi : 2 * k ≤ q + 1 := by omega
    refine eq_zero_of_tendsto_slope_zero (a := (q - k : ℝ)) (b := (q - k + 1 : ℝ))
      (by linarith) (substLast (twoGenBranchPhi q k) Hq) fun α hα ↦ ?_
    obtain ⟨a, b, ha_mono, ha_pm, hb_mod, hcond, hslope, hlim, hmem⟩ :=
      exists_approx_paramSetA_seq hq_prime hq2 hk_lo hk_hi hα.1 hα.2
    refine ⟨fun n ↦ (a n : ℝ), fun n ↦ (b n : ℝ), ?_, hlim, fun n ↦ ?_⟩
    · rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨m0, hm0⟩ := exists_nat_ge B
      rw [Filter.eventually_atTop]
      refine ⟨m0, fun n hn ↦ ?_⟩
      exact hm0.trans (Nat.cast_le.mpr (hn.trans (ha_mono.id_le n)))
    · obtain ⟨hqa, hab, hcop, _⟩ := hcond n
      obtain ⟨hlon, hhin⟩ := hslope n
      have hbr := prop_explicit_branch hq2 hk_lo hk_hi hqa hab hcop (ha_pm n).2 (hb_mod n)
        hlon hhin
      have hphi_eq : MvPolynomial.eval ![(a n : ℂ), (b n : ℂ)] (twoGenBranchPhi q k) =
          (twoGenQuotFrob (a n) (b n) q : ℂ) := by
        have hev := eval_twoGenBranchPhi (p := q) (k := k) (a := a n) (b := b n) hbr.1.le
        simp only [Complex.ofReal_natCast] at hev
        rw [hev, hbr.2.2, Nat.cast_div hbr.2.1 (Nat.cast_ne_zero.mpr (by omega))]
      have hvec_snoc : Fin.snoc ![(a n : ℂ), (b n : ℂ)]
          (MvPolynomial.eval ![(a n : ℂ), (b n : ℂ)] (twoGenBranchPhi q k)) =
          ![(a n : ℂ), (b n : ℂ), (twoGenQuotFrob (a n) (b n) q : ℂ)] := by
        rw [hphi_eq]
        ext j
        fin_cases j <;> rfl
      have hvec_ins : Fin.insertNth (2 : Fin 4) (q : ℂ)
          ![(a n : ℂ), (b n : ℂ), (twoGenQuotFrob (a n) (b n) q : ℂ)] =
          ![(a n : ℂ), (b n : ℂ), (q : ℂ), (twoGenQuotFrob (a n) (b n) q : ℂ)] := by
        ext j
        fin_cases j <;> rfl
      simp only [Complex.ofReal_natCast]
      rw [eval_substLast, hvec_snoc]
      change MvPolynomial.eval _ (specCoord (2 : Fin 4) (q : ℂ) F) = 0
      rw [eval_specCoord, hvec_ins]
      exact hall (a n) (b n) q (hmem n)
  let s : Finset (MvPolynomial (Fin 2) ℂ) := K.image (twoGenBranchPhi q)
  have hs_inj : Set.InjOn (twoGenBranchPhi q) (K : Set ℕ) :=
    (twoGenBranchPhi_injOn (by omega : 0 < q)).mono fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1
      change 1 ≤ k
      omega
  have hs_card : s.card = K.card := Finset.card_image_of_injOn hs_inj
  have hK_card : K.card = (q - 1) / 2 := by
    simp only [K, Nat.card_Icc]
    omega
  have hs_roots : ∀ Φ ∈ s, substLast Φ Hq = 0 := by
    intro Φ hΦ
    rcases Finset.mem_image.mp hΦ with ⟨k, hk, rfl⟩
    exact hsubst_zero k hk
  have hle_deg := card_roots_substLast_le_degLast hHq_ne s hs_roots
  have hdeg_le : degLast Hq ≤ degLast F :=
    degLast_specCoord_castSucc_le (n := 2) (2 : Fin 3) (q : ℂ) F
  rw [hs_card, hK_card] at hle_deg
  omega

/-- **Global four-variable nonexistence (`thm:main`)**: `twoGenFrobFun` satisfies no nonzero
polynomial relation on `paramSetAFin`. -/
theorem not_hasPolyRelation_twoGen :
    ¬ HasPolyRelation paramSetAFin twoGenFrobFun := by
  rw [hasPolyRelation_iff]
  rintro ⟨F, hF, hall⟩
  obtain ⟨a, b, p, hmem, hne⟩ := no_poly_relation_twoGen F hF
  apply hne
  let x : Fin 3 → ℕ := ![a, b, p]
  have hx : x ∈ paramSetAFin := by
    rw [mem_paramSetAFin_iff]
    exact hmem
  have hval := hall x hx
  have hvec : Fin.snoc (fun i ↦ (x i : ℂ)) (twoGenFrobFun x) =
      ![(a : ℂ), (b : ℂ), (p : ℂ), (twoGenQuotFrob a b p : ℂ)] := by
    rw [twoGenFrobFun_apply]
    ext j
    fin_cases j <;> rfl
  rwa [hvec] at hval

/-- **No finite polynomial description on `𝒜` (`cor:finite-poly-intro`, part 1)**: no finite
collection of polynomials `f_1, …, f_m ∈ ℂ[X_1, X_2, X_3]` agrees with `g(⟨a, b⟩ / p)` on all of
`paramSetA`. -/
theorem not_hasFinitePolyDescription_twoGen :
    ¬ HasFinitePolyDescription paramSetAFin twoGenFrobFun :=
  fun h ↦ not_hasPolyRelation_twoGen (hasPolyRelation_of_hasFinitePolyDescription h)

/-- **No finite polynomial description on all coprime pairs (`cor:finite-poly-intro`, part 2)**:
no finite collection of polynomials agrees with `g(⟨a, b⟩ / p)` for all `0 < p < a < b` with
`gcd(a, b) = 1`. -/
theorem not_hasFinitePolyDescription_twoGen_all :
    ¬ HasFinitePolyDescription
      {x : Fin 3 → ℕ | 0 < x 2 ∧ x 2 < x 0 ∧ x 0 < x 1 ∧ Nat.Coprime (x 0) (x 1)}
      twoGenFrobFun := by
  intro h
  apply not_hasFinitePolyDescription_twoGen
  rw [hasFinitePolyDescription_iff] at h ⊢
  rcases h with ⟨m, f, hf⟩
  refine ⟨m, f, fun x hx ↦ hf x ?_⟩
  rw [mem_paramSetAFin_iff, mem_paramSetA_iff] at hx
  exact ⟨by omega, hx.2.1, hx.2.2.1, hx.2.2.2.2.2.1⟩

/-- **Zariski density (`cor:zariski`)**: the graph `{(a, b, p, g(⟨a, b⟩ / p)) : (a, b, p) ∈ 𝒜}`
is Zariski dense in `ℂ^4`. -/
theorem dense_affineZariski_twoGenGraph :
    @Dense (Fin 4 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 4))
      (graphSet paramSetAFin twoGenFrobFun) :=
  (dense_affineZariski_graphSet_iff paramSetAFin twoGenFrobFun).mpr not_hasPolyRelation_twoGen

/-- **No finite rational description (`cor:rational`)**: no finite collection of rational
functions `R_1, …, R_m ∈ ℂ(X_1, X_2, X_3)` agrees with `g(⟨a, b⟩ / p)` wherever defined across
all `(a, b, p) ∈ paramSetA`. -/
theorem not_hasFiniteRationalDescription_twoGen :
    ¬ HasFiniteRationalDescription paramSetAFin twoGenFrobFun :=
  fun h ↦ not_hasPolyRelation_twoGen (hasPolyRelation_of_hasFiniteRationalDescription h)

end MainNonexistenceAndCorollaries

end Papers.arxiv_2607_23076
