module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Kopparty, "Recovering polynomials over finite fields from noisy character values",
arXiv:2601.07137 (v1), https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.HasseDeriv
public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2601_07137.Preliminaries
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Sections 2.2, 2.3, 4 & Appendices B–C: Characters, Cores, Traces, and Dual-BCH Codes

Formalizes Sections 2.2–2.3 (`lines 498–568`) of Swastik Kopparty, *Recovering polynomials over
finite fields from noisy character values* (`arXiv:2601.07137v1`), together with the
trace-polynomial Hasse derivative degree bound from Section 4 (`lines 1213–1253`), the `m`-th power
residue character from Appendix B (`lines 2112–2121`), the small-characteristic trace setup from
Appendix C (`lines 2197–2205`), and the dual-BCH code from Section 1 (`lines 160–164`).

## Main declarations

* **Quadratic character & squarefree core (`Section 2.2`)**:
  - `Papers.arxiv_2601_07137.quadCharVal`
  - `Papers.arxiv_2601_07137.quadCharVal_def`
  - `Papers.arxiv_2601_07137.quadCharVal_eq_pow`
  - `Papers.arxiv_2601_07137.exists_eq_C_mul_squarefree_mul_sq`
  - `Papers.arxiv_2601_07137.exists_squarefree_hammingDist_quadChar_le`
* **Field trace & char-`2` odd-degree core (`Section 2.3`, `Section 4`, `Appendix C`)**:
  - `Papers.arxiv_2601_07137.fieldTracePoly`, `Papers.arxiv_2601_07137.fieldTraceVal`
  - `Papers.arxiv_2601_07137.fieldTraceVal_eq_algebraTrace`
  - `Papers.arxiv_2601_07137.exists_eq_C_add_odd_add_sq`
  - `Papers.arxiv_2601_07137.fieldTraceVal_comp_dichotomy_char_two`
  - `Papers.arxiv_2601_07137.natDegree_hasseDeriv_comp_fieldTracePoly_le`
  - `Papers.arxiv_2601_07137.dualBCHCode`
* **`m`-th power residue character (`Appendix B`)**:
  - `Papers.arxiv_2601_07137.powCharVal`, `Papers.arxiv_2601_07137.powCharVal_def`
  - `Papers.arxiv_2601_07137.exists_eq_C_mul_core_mul_pow`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 1 (lines 160–164): `dualBCHCode`.
* Section 2.2 (lines 498–529): `quadCharVal`, `exists_eq_C_mul_squarefree_mul_sq`,
  `exists_squarefree_hammingDist_quadChar_le`.
* Section 2.3 (lines 535–568): `fieldTracePoly`, `fieldTraceVal`, `exists_eq_C_add_odd_add_sq`,
  `fieldTraceVal_comp_dichotomy_char_two`.
* Section 4 (lines 1213–1253) & Appendix C (lines 2201–2205):
  `natDegree_hasseDeriv_comp_fieldTracePoly_le`.
* Appendix B (lines 2114–2121): `powCharVal`, `exists_eq_C_mul_core_mul_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset TauCeti

/-! ### Odd-characteristic quadratic character (`Section 2.2`) -/

section QuadraticChar

/-- The quadratic character of a finite field `F`, viewed as a function into `F` taking values
in `{0, 1, -1} ⊆ F`. -/
def quadCharVal (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) : F :=
  (quadraticChar F a : F)

/-- Definitional unfolding of `quadCharVal`. -/
theorem quadCharVal_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadCharVal F a = (quadraticChar F a : F) := by
  simp only [quadCharVal]

/-- `quadCharVal` evaluates to `0` at `0`. -/
@[simp]
theorem quadCharVal_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadCharVal F 0 = 0 := by
  simp [quadCharVal]

/-- `quadCharVal` evaluates to `1` at `1`. -/
@[simp]
theorem quadCharVal_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadCharVal F 1 = 1 := by
  simp [quadCharVal]

/-- `quadCharVal` is multiplicative. -/
@[simp]
theorem quadCharVal_mul (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a b : F) :
    quadCharVal F (a * b) = quadCharVal F a * quadCharVal F b := by
  rw [quadCharVal_def, map_mul, Int.cast_mul]
  rfl

/-- `quadCharVal` on a square `a ^ 2` is `0` if `a = 0` and `1` otherwise. -/
@[simp]
theorem quadCharVal_sq (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadCharVal F (a ^ 2) = if a = 0 then 0 else 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [quadCharVal, ha, quadraticChar_sq_one' ha]

/-- `quadCharVal` evaluates to `1` on `a ^ 2` for any nonzero `a : F`. -/
theorem quadCharVal_sq_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) : quadCharVal F (a ^ 2) = 1 := by
  simp [ha]

/-- Over a finite field `F` of odd characteristic, `quadCharVal F a = a ^ (Fintype.card F / 2)`
for every `a : F`. -/
theorem quadCharVal_eq_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    quadCharVal F a = a ^ (Fintype.card F / 2) :=
  quadraticChar_eq_pow_of_char_ne_two' hF a

/-- Every value of `quadCharVal F` lies in `{0, 1, -1}`. -/
theorem quadCharVal_mem_set (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadCharVal F a ∈ ({0, 1, -1} : Set F) := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [quadCharVal, h]

/-- For `a ≠ 0`, `(quadCharVal F a) ^ 2 = 1`. -/
theorem quadCharVal_sq_eq_one_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) : quadCharVal F a ^ 2 = 1 := by
  rw [quadCharVal_def, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]

/-- `quadCharVal F a = 0` if and only if `a = 0`. -/
@[simp]
theorem quadCharVal_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadCharVal F a = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [quadCharVal, h, ha]

/-- For `a ≠ 0`, `quadCharVal F a = 1 ∨ quadCharVal F a = -1`. -/
theorem quadCharVal_dichotomy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) : quadCharVal F a = 1 ∨ quadCharVal F a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h
  · exact Or.inl (by simp [quadCharVal, h])
  · exact Or.inr (by simp [quadCharVal, h])

/-- **Squarefree core decomposition**: every nonzero polynomial `g : F[X]` over a field `F` factors
as `g = C lam * gbar * h ^ 2` with `lam ≠ 0`, `gbar` monic and squarefree, `h` monic, and
`gbar.natDegree + 2 * h.natDegree = g.natDegree`. -/
theorem exists_eq_C_mul_squarefree_mul_sq {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0) :
    ∃ (lam : F) (gbar h : F[X]),
      lam ≠ 0 ∧ gbar.Monic ∧ Squarefree gbar ∧ h.Monic ∧
        g = C lam * gbar * h ^ 2 ∧ gbar.natDegree + 2 * h.natDegree = g.natDegree := by
  obtain ⟨b, a, hab, ha_sf⟩ := exists_sq_mul_squarefree g
  have ha0 : a ≠ 0 := fun h ↦ hg (by simpa [h] using hab.symm)
  have hb0 : b ≠ 0 := fun h ↦ hg (by simpa [h] using hab.symm)
  have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
  have hlb : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb0
  have ha_eq : C a.leadingCoeff * (C a.leadingCoeff⁻¹ * a) = a := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hla, C_1, one_mul]
  have hb_eq : C b.leadingCoeff * (C b.leadingCoeff⁻¹ * b) = b := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlb, C_1, one_mul]
  have hgbar_monic : (C a.leadingCoeff⁻¹ * a).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hla)
  have hh_monic : (C b.leadingCoeff⁻¹ * b).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlb)
  have hlam0 : a.leadingCoeff * b.leadingCoeff ^ 2 ≠ 0 := mul_ne_zero hla (pow_ne_zero 2 hlb)
  have hg_eq : g = C (a.leadingCoeff * b.leadingCoeff ^ 2) * (C a.leadingCoeff⁻¹ * a) *
      (C b.leadingCoeff⁻¹ * b) ^ 2 := by
    calc
      g = b ^ 2 * a := hab.symm
      _ = (C b.leadingCoeff * (C b.leadingCoeff⁻¹ * b)) ^ 2 *
            (C a.leadingCoeff * (C a.leadingCoeff⁻¹ * a)) := by rw [ha_eq, hb_eq]
      _ = C (a.leadingCoeff * b.leadingCoeff ^ 2) * (C a.leadingCoeff⁻¹ * a) *
            (C b.leadingCoeff⁻¹ * b) ^ 2 := by
        simp only [map_mul, map_pow]
        ring
  refine ⟨a.leadingCoeff * b.leadingCoeff ^ 2, C a.leadingCoeff⁻¹ * a, C b.leadingCoeff⁻¹ * b,
    hlam0, hgbar_monic, ?_, hh_monic, hg_eq, ?_⟩
  · have hu : IsUnit (C a.leadingCoeff⁻¹) := isUnit_C.mpr (inv_ne_zero hla).isUnit
    exact (associated_unit_mul_left a _ hu).squarefree_iff.mpr ha_sf
  · conv_rhs => rw [hg_eq]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hlam0) hgbar_monic.ne_zero)
      (pow_ne_zero 2 hh_monic.ne_zero), natDegree_C_mul hlam0, natDegree_pow]

/-- If `g = C lam * gbar * h ^ 2`, then `quadCharVal F (g.eval α)` agrees with
`quadCharVal F lam * quadCharVal F (gbar.eval α)` at every `α` where `h.eval α ≠ 0`. -/
theorem quadCharVal_comp_eq_of_eval_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g gbar h : F[X]} {lam : F} (hg : g = C lam * gbar * h ^ 2) {α : F} (hα : h.eval α ≠ 0) :
    quadCharVal F (g.eval α) = quadCharVal F lam * quadCharVal F (gbar.eval α) := by
  rw [hg]
  simp [quadCharVal_mul, quadCharVal_sq, hα]

/-- If `g = C lam * gbar * h ^ 2` with `h ≠ 0`, then `quadCharVal F (g.eval α)` agrees with
`quadCharVal F lam * quadCharVal F (gbar.eval α)` away from the roots of `h`, so their Hamming
distance is at most `h.natDegree`. -/
theorem hammingDist_quadChar_comp_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g gbar h : F[X]} {lam : F} (hh : h ≠ 0) (hg : g = C lam * gbar * h ^ 2) :
    hammingDist (fun α ↦ quadCharVal F (g.eval α))
      (fun α ↦ quadCharVal F lam * quadCharVal F (gbar.eval α)) ≤ h.natDegree := by
  rw [hammingDist_eq_card_filter_ne]
  have hsub : (Finset.univ.filter fun α ↦
      quadCharVal F (g.eval α) ≠ quadCharVal F lam * quadCharVal F (gbar.eval α)) ⊆
      h.roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, mem_roots hh, IsRoot.def]
    by_contra hne
    exact hα.2 (quadCharVal_comp_eq_of_eval_ne_zero hg hne)
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' h))

/-- When `g ≠ 0` and `g = C lam * gbar * h ^ 2`, the Hamming distance between
`α ↦ quadCharVal F (g.eval α)` and `α ↦ quadCharVal F lam * quadCharVal F (gbar.eval α)` is at most
`g.natDegree / 2`. -/
theorem hammingDist_quadChar_comp_le_natDegree_div_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {g gbar h : F[X]} {lam : F} (hg0 : g ≠ 0)
    (hg : g = C lam * gbar * h ^ 2) :
    hammingDist (fun α ↦ quadCharVal F (g.eval α))
      (fun α ↦ quadCharVal F lam * quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2 := by
  have hlam : lam ≠ 0 := fun h ↦ hg0 (by simp [hg, h])
  have hgbar : gbar ≠ 0 := fun h ↦ hg0 (by simp [hg, h])
  have hh : h ≠ 0 := fun h ↦ hg0 (by simp [hg, h])
  have hdeg : 2 * h.natDegree ≤ g.natDegree := by
    conv_rhs => rw [hg]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hlam) hgbar) (pow_ne_zero 2 hh),
      natDegree_pow]
    exact Nat.le_add_left _ _
  exact (hammingDist_quadChar_comp_le hh hg).trans
    ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega))

/-- For any nonzero `g : F[X]`, there exists a monic squarefree `gbar : F[X]` with
`gbar.natDegree ≤ g.natDegree` such that either `α ↦ quadCharVal F (g.eval α)` is within
Hamming distance `g.natDegree / 2` of `α ↦ quadCharVal F (gbar.eval α)` or within
`g.natDegree / 2` of `α ↦ -quadCharVal F (gbar.eval α)`. -/
theorem exists_squarefree_hammingDist_quadChar_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g : F[X]} (hg : g ≠ 0) :
    ∃ gbar : F[X], gbar.Monic ∧ Squarefree gbar ∧ gbar.natDegree ≤ g.natDegree ∧
      (hammingDist (fun α ↦ quadCharVal F (g.eval α))
          (fun α ↦ quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2 ∨
        hammingDist (fun α ↦ quadCharVal F (g.eval α))
          (fun α ↦ -quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2) := by
  obtain ⟨lam, gbar, h, hlam, hgbar_m, hgbar_sf, hh_m, hg_eq, hdeg⟩ :=
    exists_eq_C_mul_squarefree_mul_sq hg
  refine ⟨gbar, hgbar_m, hgbar_sf, by omega, ?_⟩
  have hdist := hammingDist_quadChar_comp_le_natDegree_div_two hg hg_eq
  rcases quadCharVal_dichotomy hlam with h1 | h1
  · left
    simpa [h1] using hdist
  · right
    simpa [h1] using hdist

end QuadraticChar

/-! ### Field trace in characteristic `p` and characteristic `2` (`Section 2.3`, `Section 4`,
`Appendix C`) -/

section FieldTrace

/-- The field trace polynomial `∑ i ∈ Finset.range b, X ^ (p ^ i) : F[X]`. -/
noncomputable def fieldTracePoly (F : Type*) [CommSemiring F] (p b : ℕ) : F[X] :=
  ∑ i ∈ Finset.range b, X ^ (p ^ i)

/-- Definitional unfolding of `fieldTracePoly`. -/
theorem fieldTracePoly_def (F : Type*) [CommSemiring F] (p b : ℕ) :
    fieldTracePoly F p b = ∑ i ∈ Finset.range b, X ^ (p ^ i) := by
  simp only [fieldTracePoly]

/-- The field trace evaluation `∑ i ∈ Finset.range b, a ^ (p ^ i) : F`. -/
def fieldTraceVal (F : Type*) [CommSemiring F] (p b : ℕ) (a : F) : F :=
  ∑ i ∈ Finset.range b, a ^ (p ^ i)

/-- Definitional unfolding of `fieldTraceVal`. -/
theorem fieldTraceVal_def (F : Type*) [CommSemiring F] (p b : ℕ) (a : F) :
    fieldTraceVal F p b a = ∑ i ∈ Finset.range b, a ^ (p ^ i) := by
  simp only [fieldTraceVal]

/-- Evaluating `fieldTracePoly F p b` at `a` gives `fieldTraceVal F p b a`. -/
@[simp]
theorem eval_fieldTracePoly (F : Type*) [CommSemiring F] (p b : ℕ) (a : F) :
    (fieldTracePoly F p b).eval a = fieldTraceVal F p b a := by
  simp only [fieldTracePoly, fieldTraceVal, ← coe_evalRingHom, map_sum, map_pow]
  simp only [coe_evalRingHom, eval_X]

/-- For `p ≠ 0`, `fieldTraceVal F p b 0 = 0`. -/
@[simp]
theorem fieldTraceVal_zero (F : Type*) [CommSemiring F] {p : ℕ} (hp : p ≠ 0) (b : ℕ) :
    fieldTraceVal F p b 0 = 0 := by
  simp [fieldTraceVal, zero_pow (pow_ne_zero _ hp)]

/-- In exponential characteristic `p`, `fieldTraceVal F p b` is additive. -/
theorem fieldTraceVal_add {F : Type*} [CommSemiring F] {p : ℕ} [ExpChar F p]
    (b : ℕ) (x y : F) :
    fieldTraceVal F p b (x + y) = fieldTraceVal F p b x + fieldTraceVal F p b y := by
  simp only [fieldTraceVal, add_pow_expChar_pow, Finset.sum_add_distrib]

/-- Over a finite field `F` with `ringChar F = p`, `fieldTraceVal F p b` is additive. -/
theorem fieldTraceVal_add_of_ringChar {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hF : ringChar F = p) (b : ℕ) (x y : F) :
    fieldTraceVal F p b (x + y) = fieldTraceVal F p b x + fieldTraceVal F p b y := by
  subst hF
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact fieldTraceVal_add b x y

/-- For a finite field `F` of prime characteristic `p` and cardinality `p ^ b`,
`fieldTraceVal F p b a` equals the image in `F` of `Algebra.trace (ZMod p) F a`. -/
theorem fieldTraceVal_eq_algebraTrace {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {b : ℕ} (hcard : Fintype.card F = p ^ b) (a : F) :
    fieldTraceVal F p b a = algebraMap (ZMod p) F (Algebra.trace (ZMod p) F a) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod]
  have hfin : Module.finrank (ZMod p) F = b := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [hcard, ZMod.card] at hpow
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow).symm
  rw [hfin, fieldTraceVal]

/-- Over a finite field `F` of cardinality `p ^ b`,
`fieldTraceVal F p b (a ^ p) = fieldTraceVal F p b a`. -/
theorem fieldTraceVal_pow_char {F : Type*} [Field F] [Fintype F] {p b : ℕ}
    (hcard : Fintype.card F = p ^ b) (a : F) :
    fieldTraceVal F p b (a ^ p) = fieldTraceVal F p b a := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [fieldTraceVal]
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.succ_pred_eq_of_pos hb).symm⟩
    simp only [fieldTraceVal, ← pow_mul]
    have hexp : ∀ i : ℕ, p * p ^ i = p ^ (i + 1) := fun i ↦ by rw [pow_succ']
    simp_rw [hexp]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one, ← hcard,
      FiniteField.pow_card, add_comm]

/-- Over a finite field `F` with `ringChar F = p` and `Fintype.card F = p ^ b`,
`fieldTraceVal F p b (a - a ^ p) = 0`. -/
theorem fieldTraceVal_sub_pow_char {F : Type*} [Field F] [Fintype F] {p b : ℕ}
    (hF : ringChar F = p) (hcard : Fintype.card F = p ^ b) (a : F) :
    fieldTraceVal F p b (a - a ^ p) = 0 := by
  subst hF
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hadd := fieldTraceVal_add (F := F) (p := ringChar F) b (a - a ^ ringChar F) (a ^ ringChar F)
  rw [sub_add_cancel, fieldTraceVal_pow_char hcard a] at hadd
  exact add_right_cancel (hadd.symm.trans (zero_add _).symm)

/-- Over a finite field `F` of characteristic `2` and cardinality `2 ^ b`,
`fieldTraceVal F 2 b (a + a ^ 2) = 0`. -/
theorem fieldTraceVal_add_pow_char {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b) (a : F) :
    fieldTraceVal F 2 b (a + a ^ 2) = 0 := by
  have : CharP F 2 := hF ▸ ringChar.charP F
  rw [fieldTraceVal_add_of_ringChar hF, fieldTraceVal_pow_char hcard a, CharTwo.add_self_eq_zero]

/-- For `p ≥ 2` and `b ≥ 1`, the degree of `fieldTracePoly F p b` over a nontrivial commutative
semiring `F` is `p ^ (b - 1)`. -/
theorem natDegree_fieldTracePoly {F : Type*} [CommSemiring F] [Nontrivial F]
    {p b : ℕ} (hp : 2 ≤ p) (hb : 1 ≤ b) :
    (fieldTracePoly F p b).natDegree = p ^ (b - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.succ_pred_eq_of_pos hb).symm⟩
  rw [fieldTracePoly, Finset.sum_range_succ, Nat.add_sub_cancel]
  have hdeg : (∑ i ∈ Finset.range k, (X ^ (p ^ i) : F[X])).degree <
      (X ^ (p ^ k) : F[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [degree_X_pow, Nat.cast_lt]
    exact Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hi)
  rw [natDegree_add_eq_right_of_degree_lt hdeg, natDegree_X_pow]

/-- For `p ≥ 2` and `b ≥ 1`, the leading coefficient of `fieldTracePoly F p b` over a nontrivial
commutative semiring `F` is `1`. -/
theorem leadingCoeff_fieldTracePoly {F : Type*} [CommSemiring F] [Nontrivial F]
    {p b : ℕ} (hp : 2 ≤ p) (hb : 1 ≤ b) :
    (fieldTracePoly F p b).leadingCoeff = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.succ_pred_eq_of_pos hb).symm⟩
  rw [fieldTracePoly, Finset.sum_range_succ]
  have hdeg : (∑ i ∈ Finset.range k, (X ^ (p ^ i) : F[X])).degree <
      (X ^ (p ^ k) : F[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [degree_X_pow, Nat.cast_lt]
    exact Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hi)
  rw [leadingCoeff_add_of_degree_lt hdeg, leadingCoeff_X_pow]

/-- For `p ≥ 2` and `b ≥ 1`, `fieldTracePoly F p b` is monic over any nontrivial commutative
semiring `F`. -/
theorem monic_fieldTracePoly {F : Type*} [CommSemiring F] [Nontrivial F]
    {p b : ℕ} (hp : 2 ≤ p) (hb : 1 ≤ b) :
    (fieldTracePoly F p b).Monic :=
  leadingCoeff_fieldTracePoly hp hb

/-- In characteristic `p`, `((fieldTracePoly F p b).comp g)` equals `∑ i ∈ range b, g ^ (p ^ i)`. -/
theorem fieldTracePoly_comp_eq_sum {F : Type*} [CommSemiring F] (p b : ℕ) (g : F[X]) :
    (fieldTracePoly F p b).comp g = ∑ i ∈ Finset.range b, g ^ (p ^ i) := by
  rw [fieldTracePoly_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [X_pow_comp]

/-- Degree and leading coefficient of `(fieldTracePoly F p b).comp g` for
`g.natDegree ≥ 1`, `p ≥ 2`, `b ≥ 1`. -/
theorem natDegree_and_leadingCoeff_fieldTracePoly_comp {F : Type*} [Field F] {p b : ℕ}
    (hp : 2 ≤ p) (hb : 1 ≤ b) {g : F[X]} (hgdeg : 1 ≤ g.natDegree) :
    ((fieldTracePoly F p b).comp g).natDegree = g.natDegree * p ^ (b - 1) ∧
      ((fieldTracePoly F p b).comp g).leadingCoeff = g.leadingCoeff ^ (p ^ (b - 1)) := by
  rw [natDegree_comp, natDegree_fieldTracePoly hp hb, leadingCoeff_comp (Nat.ne_of_gt hgdeg),
    leadingCoeff_fieldTracePoly hp hb, one_mul, natDegree_fieldTracePoly hp hb]
  exact ⟨mul_comm _ _, rfl⟩

/-- For a finite field `F` of prime characteristic `p` (`q = p ^ b`) and any `g : F[X]` with
`g.natDegree ≤ d` and `l ≥ 1`, the `l`-th Hasse derivative of `(fieldTracePoly F p b).comp g` has
degree at most `d * l`. -/
theorem natDegree_hasseDeriv_comp_fieldTracePoly_le {F : Type*} [Field F] {p : ℕ}
    [Fact p.Prime] [CharP F p] (b : ℕ) {g : F[X]} {d l : ℕ} (hd : g.natDegree ≤ d) (hl : 1 ≤ l) :
    (hasseDeriv l ((fieldTracePoly F p b).comp g)).natDegree ≤ d * l := by
  rw [fieldTracePoly_comp_eq_sum, map_sum]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
  dsimp only [Function.comp_def]
  by_cases hdiv : p ^ i ∣ l
  · rcases hdiv with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      rcases eq_zero_or_pos k with rfl | hpos
      · simp at hl
      · exact hpos
    rw [hasseDeriv_mul_pow_char_pow]
    refine natDegree_pow_le.trans ?_
    calc p ^ i * (hasseDeriv k g).natDegree
        ≤ p ^ i * (g.natDegree - k) := Nat.mul_le_mul_left _ (natDegree_hasseDeriv_le g k)
      _ ≤ p ^ i * d := Nat.mul_le_mul_left _ (by omega)
      _ ≤ p ^ i * (d * k) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d hk)
      _ = d * (p ^ i * k) := by ring
  · rw [hasseDeriv_pow_char_pow_eq_zero_of_not_dvd g hdiv, natDegree_zero]
    exact Nat.zero_le _

private lemma exists_eq_C_add_odd_add_sq_aux {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b) :
    ∀ (d : ℕ) (g : F[X]), g.natDegree ≤ d →
      ∃ (lam : F) (gbar h : F[X]),
        gbar.IsOdd ∧ h.coeff 0 = 0 ∧ g = C lam + gbar + h + h ^ 2 ∧
          gbar.natDegree ≤ g.natDegree ∧ 2 * h.natDegree ≤ g.natDegree
  | 0, g, hd => by
    have hdeg0 : g.natDegree = 0 := Nat.le_zero.mp hd
    refine ⟨g.coeff 0, 0, 0, IsOdd.zero, rfl, ?_, by simp, by simp⟩
    simpa [hdeg0] using eq_C_of_natDegree_eq_zero hdeg0
  | d + 1, g, hd => by
    rcases lt_or_eq_of_le hd with hlt | hdeg
    · exact exists_eq_C_add_odd_add_sq_aux hF hcard d g (Nat.lt_succ_iff.mp hlt)
    · have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
      have herase : g.eraseLead.natDegree ≤ d := by
        have := eraseLead_natDegree_le g
        omega
      rcases Nat.even_or_odd (d + 1) with ⟨k, hk⟩ | hodd
      · have hk_pos : 1 ≤ k := by omega
        have hb_pos : 1 ≤ b := by
          by_contra hb0
          have hb_eq : b = 0 := by omega
          have h1 : 1 < Fintype.card F := Fintype.one_lt_card
          rw [hcard, hb_eq, pow_zero] at h1
          exact absurd h1 (by decide)
        set a := g.leadingCoeff
        set s : F := a ^ (2 ^ (b - 1))
        have hs_sq : s ^ 2 = a := by
          dsimp [s]
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hb_pos, ← hcard, FiniteField.pow_card]
        set g' : F[X] := g.eraseLead + C s * X ^ k
        have hg'_deg : g'.natDegree ≤ d := by
          refine (natDegree_add_le _ _).trans (max_le herase ?_)
          exact (natDegree_C_mul_le s (X ^ k)).trans ((natDegree_X_pow_le k).trans (by omega))
        obtain ⟨lam, gbar, h', hgbar_odd, hh'_0, hg'_eq, hgbar_deg, hh'_deg⟩ :=
          exists_eq_C_add_odd_add_sq_aux hF hcard d g' hg'_deg
        have : CharP F 2 := hF ▸ ringChar.charP F
        refine ⟨lam, gbar, h' + C s * X ^ k, hgbar_odd, ?_, ?_,
          hgbar_deg.trans (hg'_deg.trans (by omega)), ?_⟩
        · rw [coeff_add, hh'_0, zero_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
            mul_zero]
        · have hsq_id : (h' + C s * X ^ k) ^ 2 = h' ^ 2 + C a * X ^ (d + 1) := by
            rw [add_pow_char, mul_pow, ← C_pow, hs_sq, ← pow_mul, show k * 2 = d + 1 by omega]
          have hsum_id : g' + C s * X ^ k = g.eraseLead := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          calc
            g = g.eraseLead + C a * X ^ (d + 1) := by
              conv_lhs => rw [← eraseLead_add_C_mul_X_pow g, hdeg]
            _ = (g' + C s * X ^ k) + C a * X ^ (d + 1) := by rw [hsum_id]
            _ = (C lam + gbar + h' + h' ^ 2) + C s * X ^ k + C a * X ^ (d + 1) := by rw [hg'_eq]
            _ = C lam + gbar + (h' + C s * X ^ k) + (h' ^ 2 + C a * X ^ (d + 1)) := by ring
            _ = C lam + gbar + (h' + C s * X ^ k) + (h' + C s * X ^ k) ^ 2 := by rw [hsq_id]
        · have hh_deg : (h' + C s * X ^ k).natDegree ≤ max h'.natDegree k :=
            (natDegree_add_le _ _).trans (max_le (le_max_left _ _)
              ((natDegree_C_mul_le s (X ^ k)).trans
                ((natDegree_X_pow_le k).trans (le_max_right _ _))))
          omega
      · obtain ⟨lam, gbar', h, hgbar'_odd, hh_0, herase_eq, hgbar'_deg, hh_deg⟩ :=
          exists_eq_C_add_odd_add_sq_aux hF hcard d g.eraseLead herase
        refine ⟨lam, gbar' + C g.leadingCoeff * X ^ (d + 1), h, ?_, hh_0, ?_, ?_,
          hh_deg.trans (herase.trans (by omega))⟩
        · rw [← smul_eq_C_mul]
          exact hgbar'_odd.add ((isOdd_X_pow_of_odd hodd).smul g.leadingCoeff)
        · calc
            g = g.eraseLead + C g.leadingCoeff * X ^ (d + 1) := by
              conv_lhs => rw [← eraseLead_add_C_mul_X_pow g, hdeg]
            _ = (C lam + gbar' + h + h ^ 2) + C g.leadingCoeff * X ^ (d + 1) := by
              rw [herase_eq]
            _ = C lam + (gbar' + C g.leadingCoeff * X ^ (d + 1)) + h + h ^ 2 := by ring
        · have hlead_deg : (C g.leadingCoeff * X ^ (d + 1)).natDegree ≤ d + 1 :=
            (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
          exact (natDegree_add_le _ _).trans
            (max_le (hgbar'_deg.trans (herase.trans (by omega))) (hlead_deg.trans (by omega)))

/-- **Characteristic-2 odd-degree core decomposition**: over a finite field `F` with
`ringChar F = 2` and `Fintype.card F = 2 ^ b`, every polynomial `g : F[X]` decomposes as
`g = C lam + gbar + h + h ^ 2`, where `lam : F`, `gbar` has only odd-degree monomials (`IsOdd`),
`h` has zero constant term, `gbar.natDegree ≤ g.natDegree`, and `2 * h.natDegree ≤ g.natDegree`. -/
theorem exists_eq_C_add_odd_add_sq {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b) (g : F[X]) :
    ∃ (lam : F) (gbar h : F[X]),
      gbar.IsOdd ∧ h.coeff 0 = 0 ∧ g = C lam + gbar + h + h ^ 2 ∧
        gbar.natDegree ≤ g.natDegree ∧ 2 * h.natDegree ≤ g.natDegree :=
  exists_eq_C_add_odd_add_sq_aux hF hcard g.natDegree g le_rfl

/-- In characteristic `2`, if `g = C lam + gbar + h + h ^ 2`, then
`fieldTraceVal F 2 b (g.eval α) = fieldTraceVal F 2 b lam + fieldTraceVal F 2 b (gbar.eval α)`
for every `α : F`. -/
theorem fieldTraceVal_comp_eq_char_two {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b)
    {g gbar h : F[X]} {lam : F} (hg : g = C lam + gbar + h + h ^ 2) :
    ∀ α : F, fieldTraceVal F 2 b (g.eval α) =
      fieldTraceVal F 2 b lam + fieldTraceVal F 2 b (gbar.eval α) := by
  intro α
  rw [hg]
  simp only [eval_add, eval_C, eval_pow]
  rw [add_assoc (lam + gbar.eval α), fieldTraceVal_add_of_ringChar hF,
    fieldTraceVal_add_of_ringChar hF, fieldTraceVal_add_pow_char hF hcard (h.eval α), add_zero]

/-- In characteristic `2`, if `g = C lam + gbar + h + h ^ 2`, then the function
`α ↦ fieldTraceVal F 2 b (g.eval α)` equals either `α ↦ fieldTraceVal F 2 b (gbar.eval α)` or
`α ↦ 1 + fieldTraceVal F 2 b (gbar.eval α)`. -/
theorem fieldTraceVal_comp_dichotomy_char_two {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b)
    {g gbar h : F[X]} {lam : F} (hg : g = C lam + gbar + h + h ^ 2) :
    (fun α ↦ fieldTraceVal F 2 b (g.eval α)) = (fun α ↦ fieldTraceVal F 2 b (gbar.eval α)) ∨
      (fun α ↦ fieldTraceVal F 2 b (g.eval α)) =
        (fun α ↦ 1 + fieldTraceVal F 2 b (gbar.eval α)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := hF ▸ ringChar.charP F
  have : Algebra (ZMod 2) F := ZMod.algebra F 2
  have htr : fieldTraceVal F 2 b lam = 0 ∨ fieldTraceVal F 2 b lam = 1 := by
    rw [fieldTraceVal_eq_algebraTrace hcard lam]
    generalize Algebra.trace (ZMod 2) F lam = t
    fin_cases t
    · left; exact map_zero _
    · right; exact map_one _
  rcases htr with h0 | h1
  · left
    ext α
    rw [fieldTraceVal_comp_eq_char_two hF hcard hg α, h0, zero_add]
  · right
    ext α
    rw [fieldTraceVal_comp_eq_char_two hF hcard hg α, h1]

/-- The dual-BCH code over `F₂` (viewed as `LinearCode (ZMod 2) F`) of degree parameter `d`:
words of the form `α ↦ Algebra.trace (ZMod 2) F (g.eval α)` as `g : F[X]` ranges over odd
polynomials of degree `≤ d`. -/
def dualBCHCode (F : Type*) [Field F] [Algebra (ZMod 2) F] (d : ℕ) :
    LinearCode (ZMod 2) F where
  carrier := {v : F → ZMod 2 | ∃ g : F[X], g.IsOdd ∧ g.natDegree ≤ d ∧
    v = fun α ↦ Algebra.trace (ZMod 2) F (g.eval α)}
  zero_mem' := ⟨0, IsOdd.zero, by simp, by ext α; simp⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁_odd, hg₁_deg, rfl⟩ ⟨g₂, hg₂_odd, hg₂_deg, rfl⟩
    refine ⟨g₁ + g₂, hg₁_odd.add hg₂_odd, (natDegree_add_le _ _).trans (max_le hg₁_deg hg₂_deg),
      ?_⟩
    ext α
    simp [map_add]
  smul_mem' := by
    rintro c _ ⟨g, hg_odd, hg_deg, rfl⟩
    refine ⟨C (algebraMap (ZMod 2) F c) * g, ?_, (natDegree_C_mul_le _ _).trans hg_deg, ?_⟩
    · rw [← smul_eq_C_mul]
      exact hg_odd.smul _
    · ext α
      simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C, ← Algebra.smul_def, map_smul]

/-- Characterization of membership in `dualBCHCode F d`. -/
@[simp]
theorem mem_dualBCHCode_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] (d : ℕ)
    (v : F → ZMod 2) :
    v ∈ dualBCHCode F d ↔ ∃ g : F[X], g.IsOdd ∧ g.natDegree ≤ d ∧
      v = fun α ↦ Algebra.trace (ZMod 2) F (g.eval α) :=
  Iff.rfl

end FieldTrace

/-! ### `m`-th power residue character (`Appendix B`) -/

section PowerResidueChar

/-- The `m`-th power residue character of a finite field `F` with `m ∣ Fintype.card F - 1`,
viewed as a function `F → F` defined by `a ↦ a ^ ((Fintype.card F - 1) / m)`. -/
def powCharVal (F : Type*) [Field F] [Fintype F] (m : ℕ) (a : F) : F :=
  a ^ ((Fintype.card F - 1) / m)

/-- Definitional unfolding of `powCharVal`. -/
theorem powCharVal_def (F : Type*) [Field F] [Fintype F] (m : ℕ) (a : F) :
    powCharVal F m a = a ^ ((Fintype.card F - 1) / m) := by
  simp only [powCharVal]

/-- `powCharVal` evaluates to `0` at `0` when `(Fintype.card F - 1) / m ≠ 0`. -/
@[simp]
theorem powCharVal_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : m ∣ Fintype.card F - 1) (hm0 : m ≠ 0) :
    powCharVal F m 0 = 0 := by
  have hpos : 0 < (Fintype.card F - 1) / m :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hm) (Nat.pos_of_ne_zero hm0)
  simp [powCharVal, zero_pow hpos.ne']

/-- `powCharVal` evaluates to `1` at `1`. -/
@[simp]
theorem powCharVal_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    powCharVal F m 1 = 1 := by
  simp [powCharVal]

/-- `powCharVal` is multiplicative. -/
@[simp]
theorem powCharVal_mul (F : Type*) [Field F] [Fintype F] (m : ℕ) (a b : F) :
    powCharVal F m (a * b) = powCharVal F m a * powCharVal F m b := by
  simp [powCharVal, mul_pow]

/-- Raising `powCharVal F m a` to the `m`-th power gives `1` for `a ≠ 0` when `m ∣ q - 1`. -/
theorem powCharVal_pow_eq_one {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : m ∣ Fintype.card F - 1) {a : F} (ha : a ≠ 0) :
    powCharVal F m a ^ m = 1 := by
  rw [powCharVal_def, ← pow_mul, Nat.div_mul_cancel hm, FiniteField.pow_card_sub_one_eq_one a ha]

/-- `powCharVal F m (a ^ m) = 1` for `a ≠ 0`. -/
theorem powCharVal_pow_self {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : m ∣ Fintype.card F - 1) {a : F} (ha : a ≠ 0) :
    powCharVal F m (a ^ m) = 1 := by
  rw [powCharVal_def, ← pow_mul, mul_comm m, pow_mul, ← powCharVal_def]
  exact powCharVal_pow_eq_one hm ha

/-- `powCharVal F m a = 0 ↔ a = 0` when `m ∣ q - 1` and `m ≠ 0`. -/
@[simp]
theorem powCharVal_eq_zero_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : m ∣ Fintype.card F - 1) (hm0 : m ≠ 0) (a : F) :
    powCharVal F m a = 0 ↔ a = 0 := by
  have hpos : 0 < (Fintype.card F - 1) / m :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hm) (Nat.pos_of_ne_zero hm0)
  simp [powCharVal, pow_eq_zero_iff hpos.ne']

private lemma exists_eq_C_mul_core_mul_pow_aux {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) :
    ∀ (n : ℕ) (g : F[X]), g ≠ 0 → g.natDegree ≤ n →
      ∃ (lam : F) (gbar h : F[X]),
        lam ≠ 0 ∧ gbar.Monic ∧ (∀ H : F[X], Irreducible H → ¬ H ^ m ∣ gbar) ∧
          h.Monic ∧ g = C lam * gbar * h ^ m ∧
          gbar.natDegree + m * h.natDegree = g.natDegree
  | n, g, hg0, hn => by
    classical
    by_cases hpow : ∃ H : F[X], Irreducible H ∧ H.Monic ∧ H ^ m ∣ g
    · obtain ⟨H, hHirr, hHmon, ⟨g', hg'⟩⟩ := hpow
      have hg'0 : g' ≠ 0 := fun h ↦ hg0 (by simp [hg', h])
      have hHdeg : 1 ≤ H.natDegree := by
        by_contra h0
        have hdeg0 : H.natDegree = 0 := by omega
        have hHu : IsUnit H := by
          rw [eq_C_of_natDegree_eq_zero hdeg0]
          exact isUnit_C.mpr (by
            have hc0 : H.coeff 0 ≠ 0 := by
              intro h0'
              exact hHirr.ne_zero (by simpa [h0'] using eq_C_of_natDegree_eq_zero hdeg0)
            exact hc0.isUnit)
        exact hHirr.not_isUnit hHu
      have hHpow_mon : (H ^ m).Monic := hHmon.pow m
      have hmul_deg : g.natDegree = g'.natDegree + m * H.natDegree := by
        rw [hg', hHpow_mon.natDegree_mul' hg'0, natDegree_pow, add_comm]
      have hlt : g'.natDegree < n := by
        have := Nat.mul_le_mul_left m hHdeg
        omega
      obtain ⟨lam, gbar, h', hlam, hgbar_m, hgbar_pow, hh'_m, hg'_eq, hdeg'⟩ :=
        exists_eq_C_mul_core_mul_pow_aux hm (n - 1) g' hg'0 (by omega)
      refine ⟨lam, gbar, h' * H, hlam, hgbar_m, hgbar_pow, hh'_m.mul hHmon, ?_, ?_⟩
      · calc
          g = H ^ m * (C lam * gbar * h' ^ m) := by rw [hg', hg'_eq]
          _ = C lam * gbar * (h' * H) ^ m := by rw [mul_pow]; ring
      · rw [natDegree_mul' (by
          rw [hh'_m.leadingCoeff, hHmon.leadingCoeff, mul_one]
          exact one_ne_zero), mul_add, ← add_assoc, hdeg', hmul_deg]
    · set lam := g.leadingCoeff
      have hlam0 : lam ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      set gbar := C lam⁻¹ * g
      have hgbar_m : gbar.Monic :=
        monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlam0)
      have hg_eq : g = C lam * gbar * 1 ^ m := by
        rw [one_pow, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlam0, C_1, one_mul]
      refine ⟨lam, gbar, 1, hlam0, hgbar_m, ?_, monic_one, hg_eq, ?_⟩
      · intro H hHirr hHdvd
        have hHm0 : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hHirr.ne_zero
        let H₁ := C H.leadingCoeff⁻¹ * H
        have hH₁m : H₁.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hHm0)
        have hH₁irr : Irreducible H₁ :=
          (associated_unit_mul_left H _ (isUnit_C.mpr (inv_ne_zero hHm0).isUnit)).symm.irreducible
            hHirr
        have hH₁dvd_H : H₁ ∣ H :=
          ⟨C H.leadingCoeff, by
            dsimp [H₁]
            rw [mul_comm (C H.leadingCoeff⁻¹ * H), ← mul_assoc, ← C_mul,
              mul_inv_cancel₀ hHm0, C_1, one_mul]⟩
        have hH₁dvd_g : H₁ ^ m ∣ g := by
          have hdvd_gbar : H₁ ^ m ∣ gbar := (pow_dvd_pow_of_dvd hH₁dvd_H m).trans hHdvd
          have hgbar_dvd_g : gbar ∣ g := ⟨C lam, by rw [hg_eq, one_pow, mul_one, mul_comm]⟩
          exact hdvd_gbar.trans hgbar_dvd_g
        exact hpow ⟨H₁, hH₁irr, hH₁m, hH₁dvd_g⟩
      · rw [natDegree_one, mul_zero, add_zero, natDegree_C_mul (inv_ne_zero hlam0)]

/-- **`m`-th power-free core decomposition**: for `1 ≤ m`, every nonzero polynomial `g : F[X]`
over a field `F` factors as `g = C lam * gbar * h ^ m` with `lam ≠ 0`, `gbar` monic and not
divisible by `H ^ m` for any irreducible `H`, `h` monic, and
`gbar.natDegree + m * h.natDegree = g.natDegree`. -/
theorem exists_eq_C_mul_core_mul_pow {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {g : F[X]} (hg : g ≠ 0) :
    ∃ (lam : F) (gbar h : F[X]),
      lam ≠ 0 ∧ gbar.Monic ∧ (∀ H : F[X], Irreducible H → ¬ H ^ m ∣ gbar) ∧
        h.Monic ∧ g = C lam * gbar * h ^ m ∧
        gbar.natDegree + m * h.natDegree = g.natDegree :=
  exists_eq_C_mul_core_mul_pow_aux hm g.natDegree g hg le_rfl

end PowerResidueChar

end Papers.arxiv_2601_07137
