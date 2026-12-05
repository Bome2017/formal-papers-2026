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

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2607_23076.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Residue-Class Formula and Quasi-Polynomiality for `⟨a, a + 1⟩ / p`

This module formalizes Section 5.1 and Theorem 1.3 of Feihu Liu's *"On the Frobenius Number of
Quotients of Numerical Semigroups"* (`arXiv:2607.23076`), under standard Lean axioms:

1. **Least nonnegative residue and stopping index (`lem:stopping-index`, `def:IJ`)**:
   - `Papers.arxiv_2607_23076.remNat` (`rem_p(u)`),
     `Papers.arxiv_2607_23076.deltaResidue` (`δ_{p,r}(i)`),
     `Papers.arxiv_2607_23076.stoppingSet`.
   - `Papers.arxiv_2607_23076.stoppingSet_nonempty` (`lem:stopping-index`).
   - `Papers.arxiv_2607_23076.stopIndex` (`I_p(r)`),
     `Papers.arxiv_2607_23076.stopValue` (`J_p(r)`),
     and `Papers.arxiv_2607_23076.stopIndex_bounds` (`0 ≤ J_p(r) ≤ I_p(r) ≤ p - 1`).
2. **Exact residue-class formula (`thm:exact-formula`, `thm:intro-exact`)**:
   - `Papers.arxiv_2607_23076.consecutiveResidueMin_eq_stopIndex_mul_add`:
     `w(a, p) = I_p(r) * a + J_p(r)` for `a > p ≥ 2` and `r = a % p`.
   - `Papers.arxiv_2607_23076.consecutiveQuotFrob_exact_formula`:
     non-underflow, exact divisibility by `p`, and
     `G(a, p) = (a ^ 2 - (I_p(r) + 1) * a - (J_p(r) + 1)) / p`.
3. **Quadratic quasi-polynomiality (`def:quasipolynomial`, `cor:quasipolynomial`,
   `thm:intro-exact`)**:
   - `Papers.arxiv_2607_23076.branchPoly` (`P_{p;i,j}(X)`),
     `Papers.arxiv_2607_23076.residuePoly` (`P_{p,r}(X)`),
     `Papers.arxiv_2607_23076.IsQuasiPolynomialOn`.
   - `Papers.arxiv_2607_23076.cor_quasipolynomial` and
     `Papers.arxiv_2607_23076.thm_intro_exact`: connecting `G(a, p)` both to
     `IsQuasiPolynomialOn` on `{a | p < a}` and to the canonical
     `EventuallyIsQuasiPolynomialOfPeriod` and `minEventualQuasiPeriod ∣ p` from
     `PaperLib.Combinatorics.Enumerative.QuasiPolynomial`.
4. **Explicit `p = 5` calculation (`ex:p=5`)**:
   - `Papers.arxiv_2607_23076.example_p_eq_five`: verifies the full table of `(I_5(r), J_5(r))`
     for `r ∈ {0, 1, 2, 3, 4}` and `G(9, 5) = 7`.

## Main declarations

- `Papers.arxiv_2607_23076.remNat`, `Papers.arxiv_2607_23076.remNat_def`,
  `Papers.arxiv_2607_23076.remNat_lt`, `Papers.arxiv_2607_23076.remNat_coe_eq_emod`,
  `Papers.arxiv_2607_23076.remNat_modEq`, `Papers.arxiv_2607_23076.remNat_natCast`,
  `Papers.arxiv_2607_23076.remNat_eq_of_modEq_of_lt`.
- `Papers.arxiv_2607_23076.deltaResidue`, `Papers.arxiv_2607_23076.deltaResidue_def`,
  `Papers.arxiv_2607_23076.deltaResidue_lt`, `Papers.arxiv_2607_23076.deltaResidue_modEq`.
- `Papers.arxiv_2607_23076.stoppingSet`, `Papers.arxiv_2607_23076.stoppingSet_def`,
  `Papers.arxiv_2607_23076.mem_stoppingSet_iff`,
  `Papers.arxiv_2607_23076.stoppingSet_nonempty`.
- `Papers.arxiv_2607_23076.stopIndex`, `Papers.arxiv_2607_23076.stopIndex_def`,
  `Papers.arxiv_2607_23076.stopValue`, `Papers.arxiv_2607_23076.stopValue_def`,
  `Papers.arxiv_2607_23076.stopIndex_mem_stoppingSet`,
  `Papers.arxiv_2607_23076.stopIndex_le_pred`,
  `Papers.arxiv_2607_23076.stopValue_le_stopIndex`,
  `Papers.arxiv_2607_23076.stopIndex_bounds`,
  `Papers.arxiv_2607_23076.stopIndex_le_of_mem`,
  `Papers.arxiv_2607_23076.lt_deltaResidue_of_lt_stopIndex`,
  `Papers.arxiv_2607_23076.stopValue_modEq`,
  `Papers.arxiv_2607_23076.stopIndex_eq_of_spec`.
- `Papers.arxiv_2607_23076.consecutiveResidueMin_eq_stopIndex_mul_add`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob_exact_formula`.
- `Papers.arxiv_2607_23076.branchPoly`, `Papers.arxiv_2607_23076.branchPoly_def`,
  `Papers.arxiv_2607_23076.eval_branchPoly`, `Papers.arxiv_2607_23076.branchPoly_natDegree`,
  `Papers.arxiv_2607_23076.residuePoly`, `Papers.arxiv_2607_23076.residuePoly_def`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob_eq_eval_residuePoly`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob_eq_eval_residuePoly_of_modEq`.
- `Papers.arxiv_2607_23076.IsQuasiPolynomialOn`,
  `Papers.arxiv_2607_23076.isQuasiPolynomialOn_iff`,
  `Papers.arxiv_2607_23076.eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialOn`,
  `Papers.arxiv_2607_23076.cor_quasipolynomial`,
  `Papers.arxiv_2607_23076.thm_intro_exact`,
  `Papers.arxiv_2607_23076.example_p_eq_five`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`).

- `\label{lem:stopping-index}`: `stoppingSet_nonempty`.
- `\label{def:IJ}`, `\eqref{eq:def-I}`, `\eqref{eq:IJ-bounds}`: `stopIndex`, `stopValue`,
  `stopIndex_bounds`.
- `\label{thm:exact-formula}`, `\eqref{eq:G-exact}`:
  `consecutiveResidueMin_eq_stopIndex_mul_add`, `consecutiveQuotFrob_exact_formula`.
- `\label{def:quasipolynomial}`: `IsQuasiPolynomialOn`,
  `eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialOn`.
- `\label{cor:quasipolynomial}`: `branchPoly`, `residuePoly`, `cor_quasipolynomial`.
- `\label{thm:intro-exact}`: `thm_intro_exact`.
- `\label{ex:p=5}`: `example_p_eq_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23076

section StoppingIndexAndDelta

/-- The least nonnegative residue `rem_p(u) ∈ {0, 1, …, p - 1}` of `u : ℤ` modulo `p : ℕ`
(for `p ≥ 1`). -/
def remNat (p : ℕ) (u : ℤ) : ℕ :=
  (u % (p : ℤ)).toNat

/-- Definitional unfolding of `remNat`. -/
theorem remNat_def (p : ℕ) (u : ℤ) : remNat p u = (u % (p : ℤ)).toNat := by
  rfl

/-- For `0 < p`, casting `remNat p u` back to `ℤ` recovers `u % p`. -/
theorem remNat_coe_eq_emod {p : ℕ} (hp : 0 < p) (u : ℤ) :
    (remNat p u : ℤ) = u % (p : ℤ) := by
  rw [remNat_def]
  exact Int.toNat_of_nonneg (Int.emod_nonneg u (by omega))

/-- For `0 < p`, `remNat p u < p`. -/
theorem remNat_lt {p : ℕ} (hp : 0 < p) (u : ℤ) : remNat p u < p := by
  have hcoe := remNat_coe_eq_emod hp u
  have hlt : u % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos u (by omega)
  omega

/-- For `0 < p`, `remNat p u` is congruent to `u` modulo `p`. -/
theorem remNat_modEq {p : ℕ} (hp : 0 < p) (u : ℤ) :
    (remNat p u : ℤ) ≡ u [ZMOD (p : ℤ)] := by
  rw [remNat_coe_eq_emod hp u]
  exact Int.mod_modEq u (p : ℤ)

/-- On natural numbers `a : ℕ`, `remNat p (a : ℤ) = a % p`. -/
@[simp]
theorem remNat_natCast (p a : ℕ) : remNat p (a : ℤ) = a % p := by
  rw [remNat_def, ← Int.natCast_emod, Int.toNat_natCast]

/-- Uniqueness of the least nonnegative residue: if `v < p` and `(v : ℤ) ≡ u [ZMOD p]`,
then `remNat p u = v`. -/
theorem remNat_eq_of_modEq_of_lt {p v : ℕ} {u : ℤ} (hv : v < p)
    (hmod : (v : ℤ) ≡ u [ZMOD (p : ℤ)]) :
    remNat p u = v := by
  have hp : 0 < p := by omega
  have hcoe : (remNat p u : ℤ) = (v : ℤ) := by
    rw [remNat_coe_eq_emod hp u, show u % (p : ℤ) = (v : ℤ) % (p : ℤ) from hmod.symm]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact Int.ofNat.inj hcoe

/-- The residue function `δ_{p,r}(i) := rem_p(r^2 - r - 1 - i * r)` from Section 5.1. -/
def deltaResidue (p r i : ℕ) : ℕ :=
  remNat p ((r : ℤ) ^ 2 - (r : ℤ) - 1 - (i : ℤ) * (r : ℤ))

/-- Definitional unfolding of `deltaResidue`. -/
theorem deltaResidue_def (p r i : ℕ) :
    deltaResidue p r i = remNat p ((r : ℤ) ^ 2 - (r : ℤ) - 1 - (i : ℤ) * (r : ℤ)) := by
  rfl

/-- For `0 < p`, `deltaResidue p r i < p`. -/
theorem deltaResidue_lt {p : ℕ} (hp : 0 < p) (r i : ℕ) : deltaResidue p r i < p :=
  remNat_lt hp _

/-- For `0 < p`, `(deltaResidue p r i : ℤ) ≡ r^2 - r - 1 - i * r [ZMOD p]`. -/
theorem deltaResidue_modEq {p : ℕ} (hp : 0 < p) (r i : ℕ) :
    (deltaResidue p r i : ℤ) ≡ (r : ℤ) ^ 2 - (r : ℤ) - 1 - (i : ℤ) * (r : ℤ) [ZMOD (p : ℤ)] :=
  remNat_modEq hp _

/-- The candidate stopping set `{i ∈ {0, …, p - 1} : δ_{p,r}(i) ≤ i}`. -/
def stoppingSet (p r : ℕ) : Set ℕ :=
  {i : ℕ | i ≤ p - 1 ∧ deltaResidue p r i ≤ i}

/-- Definitional unfolding of `stoppingSet`. -/
theorem stoppingSet_def (p r : ℕ) :
    stoppingSet p r = {i : ℕ | i ≤ p - 1 ∧ deltaResidue p r i ≤ i} := by
  rfl

/-- Membership characterization for `stoppingSet`. -/
@[simp, grind =]
theorem mem_stoppingSet_iff {p r i : ℕ} :
    i ∈ stoppingSet p r ↔ i ≤ p - 1 ∧ deltaResidue p r i ≤ i :=
  Iff.rfl

/-- **Stopping-index existence (`lem:stopping-index`)**: for every `p ≥ 2` and `r : ℕ`,
`{i ∈ {0, …, p - 1} : δ_{p,r}(i) ≤ i}` is nonempty (witnessed by `i = p - 1`). -/
theorem stoppingSet_nonempty {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    (stoppingSet p r).Nonempty := by
  refine ⟨p - 1, le_rfl, ?_⟩
  have hlt := deltaResidue_lt (by omega : 0 < p) r (p - 1)
  omega

/-- The stopping index `I_p(r) := min {i ∈ {0, …, p - 1} : δ_{p,r}(i) ≤ i}` (`def:IJ`). -/
noncomputable def stopIndex (p r : ℕ) : ℕ :=
  sInf (stoppingSet p r)

/-- Definitional unfolding of `stopIndex`. -/
theorem stopIndex_def (p r : ℕ) : stopIndex p r = sInf (stoppingSet p r) := by
  rfl

/-- The stopping value `J_p(r) := δ_{p,r}(I_p(r))` (`def:IJ`). -/
noncomputable def stopValue (p r : ℕ) : ℕ :=
  deltaResidue p r (stopIndex p r)

/-- Definitional unfolding of `stopValue`. -/
theorem stopValue_def (p r : ℕ) : stopValue p r = deltaResidue p r (stopIndex p r) := by
  rfl

/-- For `p ≥ 2` and `r : ℕ`, `I_p(r)` belongs to `stoppingSet p r`. -/
theorem stopIndex_mem_stoppingSet {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    stopIndex p r ∈ stoppingSet p r :=
  Nat.sInf_mem (stoppingSet_nonempty hp r)

/-- For `p ≥ 2` and `r : ℕ`, `I_p(r) ≤ p - 1`. -/
theorem stopIndex_le_pred {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    stopIndex p r ≤ p - 1 :=
  (stopIndex_mem_stoppingSet hp r).1

/-- For `p ≥ 2` and `r : ℕ`, `J_p(r) ≤ I_p(r)`. -/
theorem stopValue_le_stopIndex {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    stopValue p r ≤ stopIndex p r :=
  (stopIndex_mem_stoppingSet hp r).2

/-- **Stopping bounds (`eq:IJ-bounds`)**: for `p ≥ 2` and `r : ℕ`,
`0 ≤ J_p(r) ≤ I_p(r) ≤ p - 1`. -/
theorem stopIndex_bounds {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    stopValue p r ≤ stopIndex p r ∧ stopIndex p r ≤ p - 1 :=
  ⟨stopValue_le_stopIndex hp r, stopIndex_le_pred hp r⟩

/-- Any `i ∈ stoppingSet p r` bounds `I_p(r)` from above. -/
theorem stopIndex_le_of_mem {p r i : ℕ} (hi : i ≤ p - 1) (hδ : deltaResidue p r i ≤ i) :
    stopIndex p r ≤ i :=
  Nat.sInf_le ⟨hi, hδ⟩

/-- Minimality of `I_p(r)`: if `i < I_p(r)`, then `i < δ_{p,r}(i)`. -/
theorem lt_deltaResidue_of_lt_stopIndex {p r i : ℕ} (hp : 2 ≤ p)
    (hi : i < stopIndex p r) :
    i < deltaResidue p r i := by
  by_contra! hle
  have hi_le : i ≤ p - 1 := le_trans hi.le (stopIndex_le_pred hp r)
  have hmin := stopIndex_le_of_mem hi_le hle
  omega

/-- Congruence defining `J_p(r)`: `I_p(r) * r + J_p(r) ≡ r^2 - r - 1 [ZMOD p]`. -/
theorem stopValue_modEq {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    (stopIndex p r : ℤ) * (r : ℤ) + (stopValue p r : ℤ) ≡
      (r : ℤ) ^ 2 - (r : ℤ) - 1 [ZMOD (p : ℤ)] := by
  have hδ := deltaResidue_modEq (by omega : 0 < p) r (stopIndex p r)
  rw [stopValue_def]
  have hadd := (Int.ModEq.refl ((stopIndex p r : ℤ) * (r : ℤ))).add hδ
  refine hadd.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨0, by ring⟩

/-- Characterization of `(I_p(r), J_p(r))` by admissibility and strict minimality. -/
theorem stopIndex_eq_of_spec {p r i : ℕ} (hp : 2 ≤ p) (hi : i ≤ p - 1)
    (hδ : deltaResidue p r i ≤ i) (hmin : ∀ k < i, k < deltaResidue p r k) :
    stopIndex p r = i ∧ stopValue p r = deltaResidue p r i := by
  have hI : stopIndex p r = i := by
    refine le_antisymm (stopIndex_le_of_mem hi hδ) ?_
    by_contra! hlt
    have := hmin (stopIndex p r) hlt
    have := stopValue_le_stopIndex hp r
    rw [stopValue_def] at this
    omega
  exact ⟨hI, by rw [stopValue_def, hI]⟩

end StoppingIndexAndDelta

section ExactFormula

/-- **Exact residue minimum (`thm:exact-formula`, first part)**: for `a > p ≥ 2` and `r = a % p`,
`w(a, p) = I_p(r) * a + J_p(r)`. -/
theorem consecutiveResidueMin_eq_stopIndex_mul_add {a p : ℕ} (hp : 2 ≤ p) (hpa : p < a) :
    consecutiveResidueMin a p = stopIndex p (a % p) * a + stopValue p (a % p) := by
  have ha : 2 ≤ a := by omega
  have hp0 : 0 < p := by omega
  set r : ℕ := a % p
  obtain ⟨hJI, hIp⟩ := stopIndex_bounds hp r
  let c : ℕ := stopIndex p r * a + stopValue p r
  have ha_mod_r : (a : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
    rw [Int.natCast_modEq_iff]
    exact (Nat.mod_modEq a p).symm
  have hFa_eq : (consecutiveSemigroup a).numericalFrobenius.toNat = a ^ 2 - a - 1 :=
    numericalFrobenius_toNat_consecutiveSemigroup ha
  have hFa_int : ((a ^ 2 - a - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 - (a : ℤ) - 1 := by
    have hge : a + 1 ≤ a ^ 2 := by nlinarith
    have h1 : a ≤ a ^ 2 := by omega
    have h2 : 1 ≤ a ^ 2 - a := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring
  have hFa_mod_r : ((a ^ 2 - a - 1 : ℕ) : ℤ) ≡ (r : ℤ) ^ 2 - (r : ℤ) - 1 [ZMOD (p : ℤ)] := by
    rw [hFa_int]
    exact (((ha_mod_r.pow 2).sub ha_mod_r).sub (Int.ModEq.refl 1))
  -- Step 1: c ∈ ⟨a, a + 1⟩
  have hc_mem : c ∈ consecutiveSemigroup a :=
    (mem_consecutiveSemigroup_mul_add_iff ha (by omega : stopValue p r < a)).mpr hJI
  -- Step 2: c ≡ F_a [MOD p]
  have hc_mod : c ≡ (consecutiveSemigroup a).numericalFrobenius.toNat [MOD p] := by
    rw [hFa_eq, ← Int.natCast_modEq_iff]
    have hc_int : (c : ℤ) = (stopIndex p r : ℤ) * (a : ℤ) + (stopValue p r : ℤ) := by
      simp [c]
    rw [hc_int]
    have h1 : (stopIndex p r : ℤ) * (a : ℤ) + (stopValue p r : ℤ) ≡
        (stopIndex p r : ℤ) * (r : ℤ) + (stopValue p r : ℤ) [ZMOD (p : ℤ)] :=
      ((Int.ModEq.refl (stopIndex p r : ℤ)).mul ha_mod_r).add (Int.ModEq.refl _)
    exact (h1.trans (stopValue_modEq hp r)).trans hFa_mod_r.symm
  -- Step 3: c ≤ s for every admissible s ∈ ⟨a, a + 1⟩ with s ≡ F_a [MOD p]
  have hc_min : ∀ s ∈ consecutiveSemigroup a,
      s ≡ (consecutiveSemigroup a).numericalFrobenius.toNat [MOD p] → c ≤ s := by
    intro s hs hs_mod
    rw [hFa_eq] at hs_mod
    let q : ℕ := s / a
    let v : ℕ := s % a
    have hs_eq : s = q * a + v := (Nat.div_add_mod s a).symm.trans (by rw [mul_comm])
    have hv_le_q : v ≤ q := (mem_consecutiveSemigroup_iff_div_mod ha s).mp hs
    have hs_mod_r : (q : ℤ) * (r : ℤ) + (v : ℤ) ≡
        (r : ℤ) ^ 2 - (r : ℤ) - 1 [ZMOD (p : ℤ)] := by
      have hs_z : (s : ℤ) ≡ (r : ℤ) ^ 2 - (r : ℤ) - 1 [ZMOD (p : ℤ)] :=
        (Int.natCast_modEq_iff.mpr hs_mod).trans hFa_mod_r
      have hqa : (q : ℤ) * (a : ℤ) + (v : ℤ) ≡ (q : ℤ) * (r : ℤ) + (v : ℤ) [ZMOD (p : ℤ)] :=
        ((Int.ModEq.refl (q : ℤ)).mul ha_mod_r).add (Int.ModEq.refl _)
      have hs_cast : (s : ℤ) = (q : ℤ) * (a : ℤ) + (v : ℤ) := by exact_mod_cast hs_eq
      rw [hs_cast] at hs_z
      exact hqa.symm.trans hs_z
    have hv_mod_delta : (v : ℤ) ≡
        (r : ℤ) ^ 2 - (r : ℤ) - 1 - (q : ℤ) * (r : ℤ) [ZMOD (p : ℤ)] := by
      have hsub := hs_mod_r.sub (Int.ModEq.refl ((q : ℤ) * (r : ℤ)))
      have h1 : (q : ℤ) * (r : ℤ) + (v : ℤ) - (q : ℤ) * (r : ℤ) = (v : ℤ) := by ring
      rwa [h1] at hsub
    rcases lt_trichotomy q (stopIndex p r) with hq_lt | hq_eq | hq_gt
    · -- Case q < I_p(r): impossible
      have hv_lt_p : v < p := by omega
      have hv_eq : deltaResidue p r q = v := by
        rw [deltaResidue_def]
        exact remNat_eq_of_modEq_of_lt hv_lt_p hv_mod_delta
      have hgt := lt_deltaResidue_of_lt_stopIndex hp hq_lt
      omega
    · -- Case q = I_p(r): s = c
      have hv_lt_p : v < p := by omega
      have hv_eq : deltaResidue p r q = v := by
        rw [deltaResidue_def]
        exact remNat_eq_of_modEq_of_lt hv_lt_p hv_mod_delta
      have hv_J : v = stopValue p r := by
        rw [stopValue_def, ← hq_eq, hv_eq]
      rw [hs_eq, hq_eq, hv_J]
    · -- Case q > I_p(r): c < (I_p(r) + 1) * a ≤ q * a ≤ s
      have hq1 : stopIndex p r + 1 ≤ q := hq_gt
      have hmul : (stopIndex p r + 1) * a ≤ q * a := Nat.mul_le_mul_right a hq1
      have hsplit : (stopIndex p r + 1) * a = stopIndex p r * a + a := by
        rw [add_mul, one_mul]
      have hJ_lt_a : stopValue p r < a := by omega
      omega
  rw [consecutiveResidueMin_def]
  exact residueMin_eq_of_mem_of_forall_le hc_mem hc_mod hc_min

/-- **Exact residue-class formula (`thm:exact-formula`, `eq:G-exact`)**: for `a > p ≥ 2` and
`r = a % p`, one has `w(a, p) = I_p(r) * a + J_p(r)`,
`(I_p(r) + 1) * a + (J_p(r) + 1) ≤ a ^ 2`,
`p ∣ a ^ 2 - (I_p(r) + 1) * a - (J_p(r) + 1)`, and
`G(a, p) = (a ^ 2 - (I_p(r) + 1) * a - (J_p(r) + 1)) / p`. -/
theorem consecutiveQuotFrob_exact_formula {a p : ℕ} (hp : 2 ≤ p) (hpa : p < a) :
    consecutiveResidueMin a p = stopIndex p (a % p) * a + stopValue p (a % p) ∧
      (stopIndex p (a % p) + 1) * a + (stopValue p (a % p) + 1) ≤ a ^ 2 ∧
      p ∣ a ^ 2 - (stopIndex p (a % p) + 1) * a - (stopValue p (a % p) + 1) ∧
      consecutiveQuotFrob a p =
        (a ^ 2 - (stopIndex p (a % p) + 1) * a - (stopValue p (a % p) + 1)) / p := by
  have hw := consecutiveResidueMin_eq_stopIndex_mul_add hp hpa
  obtain ⟨hw_le, hdvd, hG⟩ := consecutiveQuotFrob_eq_sub_div (by omega : 1 ≤ p) hpa
  rw [hw] at hw_le hdvd hG
  have hsq : a + 1 ≤ a ^ 2 := by nlinarith
  have hmul_eq : (stopIndex p (a % p) + 1) * a = stopIndex p (a % p) * a + a := by
    rw [add_mul, one_mul]
  have hbound : (stopIndex p (a % p) + 1) * a + (stopValue p (a % p) + 1) ≤ a ^ 2 := by
    omega
  have hsub_eq : a ^ 2 - a - 1 - (stopIndex p (a % p) * a + stopValue p (a % p)) =
      a ^ 2 - (stopIndex p (a % p) + 1) * a - (stopValue p (a % p) + 1) := by
    omega
  rw [hsub_eq] at hdvd hG
  exact ⟨hw, hbound, hdvd, hG⟩

end ExactFormula

section QuasiPolynomial

/-- The quadratic branch polynomial `P_{p;i,j}(X) := (X^2 - (i + 1) * X - (j + 1)) / p` in
`ℂ[X]`. -/
noncomputable def branchPoly (p i j : ℕ) : Polynomial ℂ :=
  Polynomial.C ((p : ℂ)⁻¹) *
    (Polynomial.X ^ 2 - Polynomial.C ((i + 1 : ℕ) : ℂ) * Polynomial.X -
      Polynomial.C ((j + 1 : ℕ) : ℂ))

/-- Definitional unfolding of `branchPoly`. -/
theorem branchPoly_def (p i j : ℕ) :
    branchPoly p i j =
      Polynomial.C ((p : ℂ)⁻¹) *
        (Polynomial.X ^ 2 - Polynomial.C ((i + 1 : ℕ) : ℂ) * Polynomial.X -
          Polynomial.C ((j + 1 : ℕ) : ℂ)) := by
  rfl

/-- Evaluation of `branchPoly p i j` at `z : ℂ`. -/
@[simp]
theorem eval_branchPoly (p i j : ℕ) (z : ℂ) :
    (branchPoly p i j).eval z =
      (z ^ 2 - ((i + 1 : ℕ) : ℂ) * z - ((j + 1 : ℕ) : ℂ)) / (p : ℂ) := by
  rw [branchPoly_def]
  simp [div_eq_inv_mul]

/-- For `0 < p`, `branchPoly p i j` is a quadratic polynomial (`natDegree = 2`). -/
theorem branchPoly_natDegree {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    (branchPoly p i j).natDegree = 2 := by
  have hp_ne : ((p : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
  rw [branchPoly_def, Polynomial.natDegree_C_mul hp_ne]
  have h1 : (Polynomial.X ^ 2 - Polynomial.C ((i + 1 : ℕ) : ℂ) * Polynomial.X :
      Polynomial ℂ).natDegree = 2 := by
    have hlt : (Polynomial.C ((i + 1 : ℕ) : ℂ) * Polynomial.X).natDegree <
        (Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by
      calc (Polynomial.C ((i + 1 : ℕ) : ℂ) * Polynomial.X).natDegree
          ≤ (Polynomial.C ((i + 1 : ℕ) : ℂ)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + 1 := by simp
        _ < (Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
    simp
  have h2 : (Polynomial.C ((j + 1 : ℕ) : ℂ) : Polynomial ℂ).natDegree <
      (Polynomial.X ^ 2 - Polynomial.C ((i + 1 : ℕ) : ℂ) * Polynomial.X :
        Polynomial ℂ).natDegree := by
    rw [h1]
    simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]

/-- The residue-class branch polynomial `P_{p,r}(X) := P_{p; I_p(r), J_p(r)}(X)`
(`cor:quasipolynomial`). -/
noncomputable def residuePoly (p r : ℕ) : Polynomial ℂ :=
  branchPoly p (stopIndex p r) (stopValue p r)

/-- Definitional unfolding of `residuePoly`. -/
theorem residuePoly_def (p r : ℕ) :
    residuePoly p r = branchPoly p (stopIndex p r) (stopValue p r) := by
  rfl

/-- Complex-valued evaluation of the exact formula: for `a > p ≥ 2`,
`(G(a, p) : ℂ) = P_{p, a % p}(a)`. -/
theorem consecutiveQuotFrob_eq_eval_residuePoly {a p : ℕ} (hp : 2 ≤ p) (hpa : p < a) :
    (consecutiveQuotFrob a p : ℂ) = (residuePoly p (a % p)).eval (a : ℂ) := by
  obtain ⟨_, hbound, hdvd, hG⟩ := consecutiveQuotFrob_exact_formula hp hpa
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hG, residuePoly_def, eval_branchPoly, Nat.cast_div hdvd hp_ne]
  congr 1
  have h1 : (stopIndex p (a % p) + 1) * a ≤ a ^ 2 := le_trans (Nat.le_add_right _ _) hbound
  have h2 : stopValue p (a % p) + 1 ≤ a ^ 2 - (stopIndex p (a % p) + 1) * a :=
    Nat.le_sub_of_add_le' hbound
  rw [Nat.cast_sub h2, Nat.cast_sub h1]
  push_cast
  ring

/-- Residue-class evaluation: for `a > p ≥ 2`, `r < p`, and `a ≡ r [MOD p]`,
`(G(a, p) : ℂ) = P_{p, r}(a)`. -/
theorem consecutiveQuotFrob_eq_eval_residuePoly_of_modEq {a p r : ℕ} (hp : 2 ≤ p) (hpa : p < a)
    (hr : r < p) (hmod : a ≡ r [MOD p]) :
    (consecutiveQuotFrob a p : ℂ) = (residuePoly p r).eval (a : ℂ) := by
  have har : a % p = r := by
    have h : a % p = r % p := hmod
    rwa [Nat.mod_eq_of_lt hr] at h
  rw [← har]
  exact consecutiveQuotFrob_eq_eval_residuePoly hp hpa

/-- A function `h : ℕ → R` is a *quasi-polynomial of period `p` on a range `S ⊆ ℕ`*
(`def:quasipolynomial`) if `0 < p` and there exist polynomials `Q_0, …, Q_{p - 1} ∈ R[X]`
such that `h(n) = Q_{n % p}(n)` for every `n ∈ S`. -/
def IsQuasiPolynomialOn (R : Type*) [Semiring R] (p : ℕ) (S : Set ℕ) (h : ℕ → R) : Prop :=
  ∃ hp : 0 < p, ∃ Q : Fin p → Polynomial R,
    ∀ n ∈ S, h n = (Q ⟨n % p, Nat.mod_lt n hp⟩).eval (n : R)

/-- Unfolding characterization of `IsQuasiPolynomialOn`. -/
theorem isQuasiPolynomialOn_iff (R : Type*) [Semiring R] (p : ℕ) (S : Set ℕ) (h : ℕ → R) :
    IsQuasiPolynomialOn R p S h ↔
      ∃ hp : 0 < p, ∃ Q : Fin p → Polynomial R,
        ∀ n ∈ S, h n = (Q ⟨n % p, Nat.mod_lt n hp⟩).eval (n : R) :=
  Iff.rfl

/-- Bridge to canonical `PaperLib.Combinatorics.Enumerative.QuasiPolynomial`:
`EventuallyIsQuasiPolynomialOfPeriod R p h` holds if and only if `h` is a quasi-polynomial of
period `p` on some tail `{n : ℕ | N ≤ n}`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_iff_exists_isQuasiPolynomialOn (R : Type*)
    [Semiring R] (p : ℕ) (h : ℕ → R) :
    EventuallyIsQuasiPolynomialOfPeriod R p h ↔
      ∃ N : ℕ, IsQuasiPolynomialOn R p {n : ℕ | N ≤ n} h := by
  constructor
  · rintro ⟨hp, N, Q, hQ⟩
    exact ⟨N, hp, Q, hQ⟩
  · rintro ⟨N, hp, Q, hQ⟩
    exact ⟨hp, N, Q, hQ⟩

/-- **Quasi-polynomiality of `G(a, p)` (`cor:quasipolynomial`)**: for fixed `p ≥ 2`,
1. `G(a, p) = P_{p, r}(a)` for every `a > p` and `r < p` with `a ≡ r [MOD p]`;
2. every branch polynomial `P_{p, r}` is quadratic (`natDegree = 2`);
3. `a ↦ G(a, p)` is a quasi-polynomial of period `p` on `{a | p < a}`;
4. `a ↦ G(a, p)` is eventually a quasi-polynomial of period `p`, and its minimal eventual period
   divides `p`. -/
theorem cor_quasipolynomial {p : ℕ} (hp : 2 ≤ p) :
    (∀ a : ℕ, p < a → ∀ r : ℕ, r < p → a ≡ r [MOD p] →
      (consecutiveQuotFrob a p : ℂ) = (residuePoly p r).eval (a : ℂ)) ∧
    (∀ r : ℕ, r < p → (residuePoly p r).natDegree = 2) ∧
    IsQuasiPolynomialOn ℂ p {a : ℕ | p < a} (fun a ↦ (consecutiveQuotFrob a p : ℂ)) ∧
    EventuallyIsQuasiPolynomialOfPeriod ℂ p (fun a ↦ (consecutiveQuotFrob a p : ℂ)) ∧
    minEventualQuasiPeriod ℂ (fun a ↦ (consecutiveQuotFrob a p : ℂ)) ∣ p := by
  have hp0 : 0 < p := by omega
  have heval : ∀ a : ℕ, p < a → ∀ r : ℕ, r < p → a ≡ r [MOD p] →
      (consecutiveQuotFrob a p : ℂ) = (residuePoly p r).eval (a : ℂ) :=
    fun _ ha _ hr hmod ↦ consecutiveQuotFrob_eq_eval_residuePoly_of_modEq hp ha hr hmod
  have hdeg : ∀ r : ℕ, r < p → (residuePoly p r).natDegree = 2 := fun r _ ↦
    branchPoly_natDegree hp0 (stopIndex p r) (stopValue p r)
  have hqp_on : IsQuasiPolynomialOn ℂ p {a : ℕ | p < a}
      (fun a ↦ (consecutiveQuotFrob a p : ℂ)) :=
    ⟨hp0, fun r ↦ residuePoly p r.val, fun a ha ↦
      consecutiveQuotFrob_eq_eval_residuePoly hp ha⟩
  have hqp_ev : EventuallyIsQuasiPolynomialOfPeriod ℂ p
      (fun a ↦ (consecutiveQuotFrob a p : ℂ)) :=
    ⟨hp0, p + 1, fun r ↦ residuePoly p r.val, fun a ha ↦
      consecutiveQuotFrob_eq_eval_residuePoly hp (by omega)⟩
  exact ⟨heval, hdeg, hqp_on, hqp_ev, minEventualQuasiPeriod_dvd_of_period hqp_ev⟩

/-- **Introduction exact formula and quasi-polynomiality (`thm:intro-exact`)**: combines the
exact residue-class formula `G(a, p) = (a^2 - (I_p(r) + 1)a - (J_p(r) + 1)) / p` for `a > p ≥ 2`
with quadratic quasi-polynomiality of period dividing `p` on `a > p`. -/
theorem thm_intro_exact {p : ℕ} (hp : 2 ≤ p) :
    (∀ a : ℕ, p < a →
      (stopIndex p (a % p) + 1) * a + (stopValue p (a % p) + 1) ≤ a ^ 2 ∧
      p ∣ a ^ 2 - (stopIndex p (a % p) + 1) * a - (stopValue p (a % p) + 1) ∧
      consecutiveQuotFrob a p =
        (a ^ 2 - (stopIndex p (a % p) + 1) * a - (stopValue p (a % p) + 1)) / p) ∧
    (∀ r : ℕ, r < p → (residuePoly p r).natDegree = 2) ∧
    IsQuasiPolynomialOn ℂ p {a : ℕ | p < a} (fun a ↦ (consecutiveQuotFrob a p : ℂ)) ∧
    minEventualQuasiPeriod ℂ (fun a ↦ (consecutiveQuotFrob a p : ℂ)) ∣ p := by
  have hcor := cor_quasipolynomial hp
  refine ⟨fun a ha ↦ ?_, hcor.2.1, hcor.2.2.1, hcor.2.2.2.2⟩
  have hex := consecutiveQuotFrob_exact_formula hp ha
  exact ⟨hex.2.1, hex.2.2.1, hex.2.2.2⟩

end QuasiPolynomial

section ExamplePEqFive

/-- **Example for `p = 5` (`ex:p=5`)**: verifies the complete residue-class table
`(I_5(r), J_5(r))` for `r ∈ {0, 1, 2, 3, 4}` and evaluates `G(9, 5) = 7` (i.e., `7` is the
Frobenius number of `⟨9, 10⟩ / 5`). -/
theorem example_p_eq_five :
    (stopIndex 5 0 = 4 ∧ stopValue 5 0 = 4) ∧
    (stopIndex 5 1 = 2 ∧ stopValue 5 1 = 2) ∧
    (stopIndex 5 2 = 2 ∧ stopValue 5 2 = 2) ∧
    (stopIndex 5 3 = 0 ∧ stopValue 5 3 = 0) ∧
    (stopIndex 5 4 = 4 ∧ stopValue 5 4 = 0) ∧
    consecutiveQuotFrob 9 5 = 7 ∧
    (quotientBy (consecutiveSemigroup 9) 5).numericalFrobenius = 7 := by
  have h0 : stopIndex 5 0 = 4 ∧ stopValue 5 0 = 4 :=
    stopIndex_eq_of_spec (by omega) (by omega) (by decide) (by decide)
  have h1 : stopIndex 5 1 = 2 ∧ stopValue 5 1 = 2 :=
    stopIndex_eq_of_spec (by omega) (by omega) (by decide) (by decide)
  have h2 : stopIndex 5 2 = 2 ∧ stopValue 5 2 = 2 :=
    stopIndex_eq_of_spec (by omega) (by omega) (by decide) (by decide)
  have h3 : stopIndex 5 3 = 0 ∧ stopValue 5 3 = 0 :=
    stopIndex_eq_of_spec (by omega) (by omega) (by decide) (by decide)
  have h4 : stopIndex 5 4 = 4 ∧ stopValue 5 4 = 0 :=
    stopIndex_eq_of_spec (by omega) (by omega) (by decide) (by decide)
  have hG95 : consecutiveQuotFrob 9 5 = 7 := by
    have hex := (consecutiveQuotFrob_exact_formula (a := 9) (p := 5) (by omega) (by omega)).2.2.2
    have hmod : 9 % 5 = 4 := by decide
    rw [hmod, h4.1, h4.2] at hex
    exact hex
  have hF95 : (quotientBy (consecutiveSemigroup 9) 5).numericalFrobenius = 7 := by
    have hcoe := consecutiveQuotFrob_coe_eq_numericalFrobenius (a := 9) (p := 5)
      (by omega) (by omega)
    rw [hG95] at hcoe
    exact hcoe.symm
  exact ⟨h0, h1, h2, h3, h4, hG95, hF95⟩

end ExamplePEqFive

end Papers.arxiv_2607_23076
