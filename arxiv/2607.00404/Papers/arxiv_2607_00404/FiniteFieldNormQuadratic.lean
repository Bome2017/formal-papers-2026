module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.Galois.NormicTorus
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2607_00404.FiniteFieldNormCubic
public import Papers.arxiv_2607_00404.MatrixTwoSum

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Sums of Normalized Units in Quadratic Finite Field Extensions (2-Sum and Shifted Norms)

This module formalizes the quadratic trace-norm equations, the Artin–Schreier reducibility
criterion, the characterization of $U_{L/F} + U_{L/F}$, the quadratic $2$-sum classification,
the representations of $1$ as $u_1 + u_2$ and $0$ as $u_1 + u_2 + u_3$, and the Jacobsthal
character-sum count lemma from Section 3.3 of `arxiv.tex`
(lines 1140–1386) under standard Lean axioms.

## Main declarations

* `exists_root_artinSchreier_iff_trace_eq_zero`: Artin–Schreier reducibility criterion over a
  finite field of characteristic $p$.
* `exists_norm_sub_eq_iff_exists_trace_norm_eq`, `exists_norm_sub_eq_iff_odd`,
  `exists_norm_sub_eq_iff_even`: criteria for the shifted norm equation $N_{L/F}(b - u) = d$
  in a quadratic extension $[L : F] = 2$.
* `mem_normOneSet_add_iff_odd`, `mem_normOneSet_add_iff_even`: characterization of nonzero
  elements in $U_{L/F} + U_{L/F}$ in odd and even characteristic.
* `hasTwoSumProperty_pmNormOneSet_quadratic_iff`: a quadratic extension $L / F$ of finite fields
  has the $2$-sum property with respect to $U_{L/F}^\pm$ if and only if $|F| \in \{2, 3\}$.
* `natCard_normOneSubgroup_quadratic`, `exists_add_eq_one_pmNormOneSet_quadratic_iff`,
  `exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff`: $|U_{L/F}| = |F| + 1$ and the exact
  conditions on $|F|$ under which $1 \in U_{L/F}^\pm + U_{L/F}^\pm$ and
  $0 \in U_{L/F}^\pm + U_{L/F}^\pm + U_{L/F}^\pm$.
* `card_quadratic_diff_nonsquare_eq`: Jacobsthal character-sum cardinality formulas for
  $\{d \in F : (c + 1 - d)^2 - 4c = 0 \text{ or nonsquare}\}$ and
  $\{d \in F : d(d - 4) = 0 \text{ or nonsquare}\}$ in odd characteristic.

## Source correspondence

* Lemma `\label{lem:AS reducible}`: `exists_root_artinSchreier_iff_trace_eq_zero`.
* Lemma `\label{lem:U+U}`: `mem_normOneSet_add_iff_odd`, `mem_normOneSet_add_iff_even`.
* Proposition `\label{prop:quadratic 2-sum}`: `hasTwoSumProperty_pmNormOneSet_quadratic_iff`.
* Lemma `\label{lem:N(b-u)=d}`: `exists_norm_sub_eq_iff_exists_trace_norm_eq`,
  `exists_norm_sub_eq_iff_odd`, `exists_norm_sub_eq_iff_even`.
* Lemma `\label{lem:q=1 mod 6}`: `natCard_normOneSubgroup_quadratic`,
  `exists_add_eq_one_pmNormOneSet_quadratic_iff`,
  `exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff`.
* Lemma on lines 1347–1386: `card_quadratic_diff_nonsquare_eq`.
-/

public section

namespace Papers.arxiv_2607_00404

open Polynomial
open scoped IntermediateField

/-! ### 1. Artin–Schreier Reducibility and Quadratic Trace-Norm Helpers -/

section QuadraticHelpers

/-- Over a finite field `F` of prime characteristic `p`, the polynomial `X ^ p - X - a` has a
root in `F` if and only if `Algebra.trace (ZMod p) F a = 0`. -/
theorem exists_root_artinSchreier_iff_trace_eq_zero (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] (a : F) :
    (∃ x : F, x ^ p - x - a = 0) ↔ Algebra.trace (ZMod p) F a = 0 := by
  rw [FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := ZMod p) (L := F) a,
    Nat.card_zmod]
  simp only [sub_eq_zero]

private lemma isQuadraticExtension_of_finrank_eq_two {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hLF : Module.finrank F L = 2) : Algebra.IsQuadraticExtension F L where
  toFree := Module.Free.of_divisionRing F L
  finrank_eq_two' := hLF

private lemma norm_div {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L) {y : L}
    (hy : y ≠ 0) : Algebra.norm F (x / y) = Algebra.norm F x / Algebra.norm F y := by
  have hmul : Algebra.norm F y * Algebra.norm F y⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hy, map_one]
  exact eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one hmul)
    (by rw [← map_mul, div_mul_cancel₀ x hy])

private lemma norm_one_sub_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hLF : Module.finrank F L = 2) (w : L) :
    Algebra.norm F (1 - w) = 1 - Algebra.trace F L w + Algebra.norm F w := by
  have _ : Algebra.IsQuadraticExtension F L := isQuadraticExtension_of_finrank_eq_two hLF
  rw [show (1 - w : L) = algebraMap F L 1 + algebraMap F L (-1) * w by simp [sub_eq_add_neg],
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul]
  ring

private lemma norm_neg_of_finrank_eq_two {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hLF : Module.finrank F L = 2) (x : L) : Algebra.norm F (-x) = Algebra.norm F x := by
  rw [show (-x : L) = algebraMap F L (-1) * x by simp, map_mul, Algebra.norm_algebraMap, hLF]
  ring

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact absurd rfl hx; rfl]

private lemma charP_of_algebra_zmod {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] : CharP F p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p

private lemma ringChar_eq_prime_of_dvd_natCard {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card F) : ringChar F = p := by
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨k, hq_prime, hcard⟩ := FiniteField.card F (ringChar F)
  rw [← Nat.card_eq_fintype_card] at hcard
  have hp_dvd : p ∣ ringChar F := hp.dvd_of_dvd_pow (hcard ▸ hdvd)
  exact ((Nat.dvd_prime hq_prime).mp hp_dvd).resolve_left hp.ne_one |>.symm

private lemma exists_norm_eq_of_ne_zero {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] {c : F} (hc : c ≠ 0) : ∃ b : L, Algebra.norm F b = c := by
  obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective F L (Units.mk0 c hc)
  exact ⟨(u : L), by simpa [Units.ext_iff] using hu⟩

private lemma quadraticPoly_monic_and_natDegree {F : Type*} [Field F] (t c : F) :
    (X ^ 2 - C t * X + C c).Monic ∧ (X ^ 2 - C t * X + C c).natDegree = 2 := by
  set r : F[X] := -(C t * X) + C c
  have h1 : (-(C t * X)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    rw [degree_neg]; simpa using degree_C_mul_X_pow_le 1 t
  have hr_deg : r.degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    (degree_add_le _ _).trans
      (max_le h1 (degree_C_le.trans (WithBot.coe_le_coe.mpr (by decide))))
  have hr_lt : r.degree < ((2 : ℕ) : WithBot ℕ) :=
    hr_deg.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have hr_nat : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact (natDegree_lt_iff_degree_lt hr0).mpr hr_lt
  rw [show X ^ 2 - C t * X + C c = X ^ 2 + r by ring]
  exact ⟨monic_X_pow_add hr_lt, by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hr_nat),
      natDegree_X_pow]⟩

private lemma not_isRoot_of_irreducible_quadratic {F : Type*} [Field F] {P : F[X]}
    (hdeg : P.natDegree = 2) (hirr : Irreducible P) (r : F) : ¬ P.IsRoot r := fun hr ↦ by
  have hroots := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)).mp hirr
  have hmem := (Polynomial.mem_roots hirr.ne_zero).mpr hr
  rw [hroots] at hmem; simp at hmem

private lemma irreducible_charPoly_of_notMem_range {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hLF : Module.finrank F L = 2) {w : L} (hw : w ∉ Set.range (algebraMap F L)) :
    Irreducible (X ^ 2 - C (Algebra.trace F L w) * X + C (Algebra.norm F w)) := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hLF
  have _ : Algebra.IsQuadraticExtension F L := isQuadraticExtension_of_finrank_eq_two hLF
  let P : F[X] := X ^ 2 - C (Algebra.trace F L w) * X + C (Algebra.norm F w)
  have hsq_eq : w ^ 2 - algebraMap F L (Algebra.trace F L w) * w +
      algebraMap F L (Algebra.norm F w) = 0 := by
    simpa [Algebra.smul_def] using
      Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero (R := F) w
  have hw_int : IsIntegral F w := Algebra.IsIntegral.isIntegral w
  have hdeg_min : (minpoly F w).natDegree = 2 := by
    have hfin_bot : Module.finrank F F⟮w⟯ ≠ 1 := fun h1 ↦ hw <| IntermediateField.mem_bot.mp <|
      (IntermediateField.finrank_eq_one_iff.mp h1) ▸ IntermediateField.mem_adjoin_simple_self F w
    have hmul := Module.finrank_mul_finrank F F⟮w⟯ L
    rw [hLF] at hmul
    have hposF : 0 < Module.finrank F F⟮w⟯ := Module.finrank_pos
    have hle2 : Module.finrank F F⟮w⟯ ≤ 2 := Nat.le_of_dvd (by decide) ⟨_, hmul.symm⟩
    have hfin2 : Module.finrank F F⟮w⟯ = 2 := by omega
    rwa [IntermediateField.adjoin.finrank hw_int] at hfin2
  have haeval_P : aeval w P = 0 := by
    simp only [P, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
    exact hsq_eq
  have hmin_eq : minpoly F w = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hw_int)
      (quadraticPoly_monic_and_natDegree _ _).1
      (minpoly.dvd F w haeval_P)
      (by rw [(quadraticPoly_monic_and_natDegree _ _).2, hdeg_min])).symm
  have hirr := minpoly.irreducible hw_int
  rwa [hmin_eq] at hirr

private lemma exists_trace_norm_of_irreducible_quadratic {F L : Type*} [Field F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) {t c : F}
    (hirr : Irreducible (X ^ 2 - C t * X + C c)) :
    ∃ w : L, Algebra.trace F L w = t ∧ Algebra.norm F w = c := by
  have _ : Algebra.IsQuadraticExtension F L := isQuadraticExtension_of_finrank_eq_two hLF
  let P : F[X] := X ^ 2 - C t * X + C c
  have _ : Fact (Irreducible P) := ⟨hirr⟩
  have hdeg : P.natDegree = 2 := (quadraticPoly_monic_and_natDegree t c).2
  have hfin_adj : Module.finrank F (AdjoinRoot P) = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr.ne_zero,
      hdeg]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (L := L) (by rw [hfin_adj, hLF])
  let w : L := φ (AdjoinRoot.root P)
  have haeval : aeval w P = 0 := by
    dsimp only [w]; rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hnot : w ∉ Set.range (algebraMap F L) := fun ⟨r, hr⟩ ↦
    not_isRoot_of_irreducible_quadratic hdeg hirr r <| by
      rw [IsRoot.def]
      exact (algebraMap F L).injective (by
        simp only [P, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, map_add,
          map_sub, map_pow, map_mul, hr, map_zero]
        simpa [P] using haeval)
  have hquad : w ^ 2 + algebraMap F L (-t) * w + algebraMap F L c = 0 := by
    simpa [P, map_neg, sub_eq_add_neg] using haeval
  exact ⟨w, (by
      simpa using Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hnot hquad),
    Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hnot hquad⟩

private lemma hasNSumProperty_two_iff {R : Type*} [AddCommMonoid R] {S : Set R} :
    HasNSumProperty 2 S ↔ ∀ x : R, ∃ u₁ u₂, u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ + u₂ = x :=
  ⟨fun h x ↦ let ⟨f, hf, hs⟩ := h x; ⟨f 0, f 1, hf 0, hf 1, by simpa using hs⟩,
   fun h x ↦ let ⟨u₁, u₂, hu₁, hu₂, hs⟩ := h x;
     ⟨![u₁, u₂], fun i ↦ by fin_cases i <;> assumption, by simpa [Fin.sum_univ_two] using hs⟩⟩

end QuadraticHelpers

/-! ### 2. Trace-Norm Equations and `lem:U+U` / `lem:N(b-u)=d` -/

section NormSubAndTwoSum

private lemma exists_trace_norm_eq_iff_odd {F L : Type*} [Field F] [Field L]
    [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) (hodd : ringChar F ≠ 2)
    (t c : F) :
    (∃ w : L, Algebra.trace F L w = t ∧ Algebra.norm F w = c) ↔
      t ^ 2 - 4 * c = 0 ∨ ¬ IsSquare (t ^ 2 - 4 * c) := by
  have _ : Algebra.IsQuadraticExtension F L := isQuadraticExtension_of_finrank_eq_two hLF
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  constructor
  · rintro ⟨w, rfl, rfl⟩
    by_cases hw : w ∈ Set.range (algebraMap F L)
    · exact Or.inl (Algebra.IsQuadraticExtension.discrim_eq_zero_of_mem_range_algebraMap F L hw)
    · refine Or.inr fun ⟨s, hs⟩ ↦ not_isRoot_of_irreducible_quadratic
        (quadraticPoly_monic_and_natDegree _ _).2 (irreducible_charPoly_of_notMem_range hLF hw)
        ((Algebra.trace F L w + s) / 2) ?_
      rw [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C]
      have hid : ((Algebra.trace F L w + s) / 2) ^ 2 -
            Algebra.trace F L w * ((Algebra.trace F L w + s) / 2) + Algebra.norm F w =
          (s * s - (Algebra.trace F L w ^ 2 - 4 * Algebra.norm F w)) / 4 := by
        field_simp [h2, h4]; ring
      rw [hid, ← hs, sub_self, zero_div]
  · rintro (h0 | hns)
    · refine ⟨algebraMap F L (t / 2), ?_, ?_⟩
      · rw [Algebra.trace_algebraMap, hLF]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        exact mul_div_cancel₀ t h2
      · rw [Algebra.norm_algebraMap, hLF]
        exact sub_eq_zero.mp (by
          rw [show (t / 2) ^ 2 - c = (t ^ 2 - 4 * c) / 4 by field_simp [h2, h4]; ring, h0,
            zero_div])
    · refine exists_trace_norm_of_irreducible_quadratic hLF
        (irreducible_of_degree_le_three_of_not_isRoot
          (by rw [Finset.mem_Icc, (quadraticPoly_monic_and_natDegree t c).2]; decide)
          fun x hx ↦ hns ⟨2 * x - t, ?_⟩)
      rw [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C] at hx
      linear_combination -4 * hx

private lemma exists_trace_norm_eq_iff_even {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) [Algebra (ZMod 2) F] (t c : F) :
    (∃ w : L, Algebra.trace F L w = t ∧ Algebra.norm F w = c) ↔
      t = 0 ∨ Algebra.trace (ZMod 2) F (c / t ^ 2) = 1 := by
  have _ : CharP F 2 := charP_of_algebra_zmod (p := 2)
  have hchar : ringChar F = 2 := ringChar.eq F 2
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  constructor
  · rintro ⟨w, rfl, rfl⟩
    by_cases hw : w ∈ Set.range (algebraMap F L)
    · obtain ⟨r, rfl⟩ := hw
      left
      rw [Algebra.trace_algebraMap, hLF, show (2 • r : F) = 2 * r by simp [nsmul_eq_mul], h2,
        zero_mul]
    · right
      let P : F[X] := X ^ 2 - C (Algebra.trace F L w) * X + C (Algebra.norm F w)
      have hirr : Irreducible P := irreducible_charPoly_of_notMem_range hLF hw
      have hdeg : P.natDegree = 2 := (quadraticPoly_monic_and_natDegree _ _).2
      have ht0 : Algebra.trace F L w ≠ 0 := fun htr0 ↦ by
        obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hchar (Algebra.norm F w)
        apply not_isRoot_of_irreducible_quadratic hdeg hirr r
        rw [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C, htr0,
          zero_mul, sub_zero, hr]
        linear_combination (r * r) * h2
      refine zmod_two_eq_one_of_ne_zero fun htr0 ↦ ?_
      obtain ⟨y, hy⟩ := (exists_root_artinSchreier_iff_trace_eq_zero 2
        (Algebra.norm F w / (Algebra.trace F L w) ^ 2)).mpr htr0
      apply not_isRoot_of_irreducible_quadratic hdeg hirr (Algebra.trace F L w * y)
      rw [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C]
      have hid : (Algebra.trace F L w * y) ^ 2 -
            Algebra.trace F L w * (Algebra.trace F L w * y) + Algebra.norm F w =
          Algebra.trace F L w ^ 2 * (y ^ 2 - y - Algebra.norm F w / Algebra.trace F L w ^ 2) +
            2 * Algebra.norm F w := by field_simp [ht0]; ring
      rw [hid, hy, h2, mul_zero, zero_mul, add_zero]
  · rintro (rfl | htr1)
    · obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hchar c
      exact ⟨algebraMap F L r, by rw [Algebra.trace_algebraMap, hLF]; simp [nsmul_eq_mul, h2],
        by rw [Algebra.norm_algebraMap, hLF, sq, hr]⟩
    · have ht0 : t ≠ 0 := by
        rintro rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, map_zero]
          at htr1
        exact zero_ne_one htr1
      refine exists_trace_norm_of_irreducible_quadratic hLF
        (irreducible_of_degree_le_three_of_not_isRoot
          (by rw [Finset.mem_Icc, (quadraticPoly_monic_and_natDegree t c).2]; decide)
          fun x hx ↦ ?_)
      rw [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C] at hx
      have hroot : (x / t) ^ 2 - (x / t) - c / t ^ 2 = 0 := by
        have hid : ((x / t) ^ 2 - (x / t) - c / t ^ 2) * t ^ 2 =
            x ^ 2 - t * x + c - 2 * c := by field_simp [ht0]; ring
        rw [hx, h2, zero_mul, sub_zero] at hid
        exact (mul_eq_zero.mp hid).resolve_right (pow_ne_zero 2 ht0)
      have h0 := (exists_root_artinSchreier_iff_trace_eq_zero 2 (c / t ^ 2)).mp ⟨x / t, hroot⟩
      exact one_ne_zero (htr1 ▸ h0)

/-- In a quadratic field extension `L / F` (`[L : F] = 2`), for any nonzero `b : L` and any
`d : F`, there exists `u ∈ normOneSet F L` with `Algebra.norm F (b - u) = d` if and only if
there exists nonzero `w : L` with `Algebra.trace F L w = Algebra.norm F b + 1 - d` and
`Algebra.norm F w = Algebra.norm F b`. -/
theorem exists_norm_sub_eq_iff_exists_trace_norm_eq {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hLF : Module.finrank F L = 2) {b : L} (hb : b ≠ 0) (d : F) :
    (∃ u ∈ normOneSet F L, Algebra.norm F (b - u) = d) ↔
      ∃ w : L, w ≠ 0 ∧ Algebra.trace F L w = Algebra.norm F b + 1 - d ∧
        Algebra.norm F w = Algebra.norm F b := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hLF
  have hnb : Algebra.norm F b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  constructor
  · rintro ⟨u, hu, hbu⟩
    rw [mem_normOneSet] at hu
    have hu0 : u ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Algebra.norm_zero] at hu)
    refine ⟨b / u, div_ne_zero hb hu0, ?_, by rw [norm_div b hu0, hu, div_one]⟩
    have hsub : b - u = (-u) * (1 - b / u) := by field_simp [hu0]; ring
    have hnorm : d = 1 - Algebra.trace F L (b / u) + Algebra.norm F b := calc
      d = Algebra.norm F (b - u) := hbu.symm
      _ = Algebra.norm F (-u) * Algebra.norm F (1 - b / u) := by rw [hsub, map_mul]
      _ = 1 - Algebra.trace F L (b / u) + Algebra.norm F b := by
        rw [norm_neg_of_finrank_eq_two hLF, hu, one_mul, norm_one_sub_eq hLF, norm_div b hu0,
          hu, div_one]
    linear_combination hnorm
  · rintro ⟨w, hw0, htr, hnorm⟩
    have hbu_norm1 : Algebra.norm F (b / w) = 1 := by rw [norm_div b hw0, hnorm, div_self hnb]
    refine ⟨b / w, mem_normOneSet.mpr hbu_norm1, ?_⟩
    have hsub : b - b / w = (-(b / w)) * (1 - w) := by field_simp [hw0]; ring
    rw [hsub, map_mul, norm_neg_of_finrank_eq_two hLF, hbu_norm1, one_mul,
      norm_one_sub_eq hLF, htr, hnorm]
    ring

private lemma exists_norm_sub_eq_iff_exists_trace_norm_eq' {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hLF : Module.finrank F L = 2) {b : L} (hb : b ≠ 0) (d : F) :
    (∃ u ∈ normOneSet F L, Algebra.norm F (b - u) = d) ↔
      ∃ w : L, Algebra.trace F L w = Algebra.norm F b + 1 - d ∧
        Algebra.norm F w = Algebra.norm F b := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hLF
  have hnb : Algebra.norm F b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  rw [exists_norm_sub_eq_iff_exists_trace_norm_eq hLF hb d]
  exact ⟨fun ⟨w, _, h1, h2⟩ ↦ ⟨w, h1, h2⟩, fun ⟨w, h1, h2⟩ ↦
    ⟨w, fun h0 ↦ hnb (by rw [h0, Algebra.norm_zero] at h2; exact h2.symm), h1, h2⟩⟩

/-- In a quadratic extension `L / F` of finite fields of odd characteristic, for nonzero `b : L`
and `d : F`, there exists `u ∈ normOneSet F L` with `Algebra.norm F (b - u) = d` iff
`(c + 1 - d) ^ 2 - 4 * c = 0` or is a nonsquare in `F` (where `c = Algebra.norm F b`). -/
theorem exists_norm_sub_eq_iff_odd {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] (hLF : Module.finrank F L = 2) (hodd : ringChar F ≠ 2) {b : L} (hb : b ≠ 0)
    (d : F) :
    (∃ u ∈ normOneSet F L, Algebra.norm F (b - u) = d) ↔
      (Algebra.norm F b + 1 - d) ^ 2 - 4 * Algebra.norm F b = 0 ∨
        ¬ IsSquare ((Algebra.norm F b + 1 - d) ^ 2 - 4 * Algebra.norm F b) :=
  (exists_norm_sub_eq_iff_exists_trace_norm_eq' hLF hb d).trans
    (exists_trace_norm_eq_iff_odd hLF hodd _ _)

/-- In a quadratic extension `L / F` of finite fields of characteristic `2`, for nonzero `b : L`
and `d : F`, there exists `u ∈ normOneSet F L` with `Algebra.norm F (b - u) = d` iff
`c + 1 - d = 0` or `Algebra.trace (ZMod 2) F (c / (c + 1 - d) ^ 2) = 1`
(where `c = Algebra.norm F b`). -/
theorem exists_norm_sub_eq_iff_even {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : Module.finrank F L = 2) [Algebra (ZMod 2) F] {b : L} (hb : b ≠ 0)
    (d : F) :
    (∃ u ∈ normOneSet F L, Algebra.norm F (b - u) = d) ↔
      Algebra.norm F b + 1 - d = 0 ∨
        Algebra.trace (ZMod 2) F (Algebra.norm F b / (Algebra.norm F b + 1 - d) ^ 2) = 1 :=
  (exists_norm_sub_eq_iff_exists_trace_norm_eq' hLF hb d).trans
    (exists_trace_norm_eq_iff_even hLF _ _)

private lemma exists_add_eq_normOneSet_iff_exists_norm_sub_eq_one {F L : Type*} [Field F]
    [Field L] [Algebra F L] (b : L) :
    (∃ u v, u ∈ normOneSet F L ∧ v ∈ normOneSet F L ∧ u + v = b) ↔
      ∃ u ∈ normOneSet F L, Algebra.norm F (b - u) = 1 :=
  ⟨fun ⟨u, v, hu, hv, huv⟩ ↦
     ⟨u, hu, by rw [show b - u = v by linear_combination -huv]; exact mem_normOneSet.mp hv⟩,
   fun ⟨u, hu, hbu⟩ ↦ ⟨u, b - u, hu, mem_normOneSet.mpr hbu, by ring⟩⟩

/-- In a quadratic extension `L / F` of finite fields of odd characteristic, a nonzero element
`b : L` is a sum of two elements of `normOneSet F L` if and only if
`Algebra.norm F b * (Algebra.norm F b - 4)` is zero or a nonsquare in `F`. -/
theorem mem_normOneSet_add_iff_odd {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] (hLF : Module.finrank F L = 2) (hodd : ringChar F ≠ 2) {b : L}
    (hb : b ≠ 0) :
    (∃ u v, u ∈ normOneSet F L ∧ v ∈ normOneSet F L ∧ u + v = b) ↔
      Algebra.norm F b * (Algebra.norm F b - 4) = 0 ∨
        ¬ IsSquare (Algebra.norm F b * (Algebra.norm F b - 4)) := by
  rw [exists_add_eq_normOneSet_iff_exists_norm_sub_eq_one,
    exists_norm_sub_eq_iff_odd hLF hodd hb 1,
    show (Algebra.norm F b + 1 - 1) ^ 2 - 4 * Algebra.norm F b =
      Algebra.norm F b * (Algebra.norm F b - 4) by ring]

/-- In a quadratic extension `L / F` of finite fields of characteristic `2`, a nonzero element
`b : L` is a sum of two elements of `normOneSet F L` if and only if
`Algebra.trace (ZMod 2) F ((Algebra.norm F b)⁻¹) = 1`. -/
theorem mem_normOneSet_add_iff_even {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : Module.finrank F L = 2) [Algebra (ZMod 2) F] {b : L} (hb : b ≠ 0) :
    (∃ u v, u ∈ normOneSet F L ∧ v ∈ normOneSet F L ∧ u + v = b) ↔
      Algebra.trace (ZMod 2) F ((Algebra.norm F b)⁻¹) = 1 := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hLF
  have hnb : Algebra.norm F b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  rw [exists_add_eq_normOneSet_iff_exists_norm_sub_eq_one, exists_norm_sub_eq_iff_even hLF hb 1,
    show Algebra.norm F b + 1 - 1 = Algebra.norm F b by ring,
    show Algebra.norm F b / (Algebra.norm F b) ^ 2 = (Algebra.norm F b)⁻¹ by field_simp [hnb]]
  exact or_iff_right hnb

end NormSubAndTwoSum

/-! ### 3. Quadratic `2`-Sum Classification (`prop:quadratic 2-sum`) -/

section QuadraticTwoSum

private lemma ne_zero_eq_one_of_natCard_eq_two {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 2) {c : F} (hc : c ≠ 0) : c = 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have huniv : (Finset.univ : Finset F) = {0, 1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair zero_ne_one, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ c) with rfl | h1
  · exact absurd rfl hc
  · exact Finset.mem_singleton.mp h1

private lemma univ_eq_zero_one_two_of_natCard_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hcard : Nat.card F = 3) : (Finset.univ : Finset F) = {0, 1, 2} := by
  have hchar : ringChar F = 3 :=
    ringChar_eq_prime_of_dvd_natCard Nat.prime_three (hcard ▸ dvd_rfl)
  have _ : CharP F 3 := hchar ▸ ringChar.charP F
  have h21 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h : (1 : F) = 0)
  have h20 : (2 : F) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime F (by decide) (by decide)
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  have hcard_t : ({0, 1, 2} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h21.symm]
    simp [h20.symm]
  rw [hcard_t, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]

private lemma two_not_isSquare_of_natCard_eq_three {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 3) : ¬ IsSquare (2 : F) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 3 :=
    ringChar_eq_prime_of_dvd_natCard Nat.prime_three (hcard ▸ dvd_rfl)
  have _ : CharP F 3 := hchar ▸ ringChar.charP F
  have h21 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h : (1 : F) = 0)
  have h20 : (2 : F) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime F (by decide) (by decide)
  have h2_neg1 : (2 : F) = -1 := by
    have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
    linear_combination h3
  rintro ⟨x, hx⟩
  have hmem := univ_eq_zero_one_two_of_natCard_eq_three hcard ▸ Finset.mem_univ x
  rcases Finset.mem_insert.mp hmem with rfl | h12
  · exact h20 (by simpa using hx)
  · rcases Finset.mem_insert.mp h12 with rfl | h2
    · exact h21 (by simpa using hx)
    · rw [Finset.mem_singleton.mp h2, h2_neg1] at hx
      simp only [mul_neg, neg_mul, one_mul, neg_neg] at hx
      exact h21 (h2_neg1.trans hx)

/-- A quadratic extension `L / F` of finite fields has the `2`-sum property with respect to
`pmNormOneSet F L` if and only if `Nat.card F = 2 ∨ Nat.card F = 3`. -/
theorem hasTwoSumProperty_pmNormOneSet_quadratic_iff {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) :
    HasNSumProperty 2 (pmNormOneSet F L) ↔ Nat.card F = 2 ∨ Nat.card F = 3 := by
  have heven : Even (Module.finrank F L) := hLF ▸ ⟨1, rfl⟩
  rw [pmNormOneSet_eq_normOneSet_of_even_finrank heven, hasNSumProperty_two_iff]
  constructor
  · intro hsum
    by_contra hnot
    push Not at hnot
    have hq_ge : 4 ≤ Nat.card F := by have := Finite.one_lt_card (α := F); omega
    by_cases hchar : ringChar F = 2
    · have _ : CharP F 2 := hchar ▸ ringChar.charP F
      let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
      have hfin_ge : 2 ≤ Module.finrank (ZMod 2) F := by
        have hcard : Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
        by_contra hlt
        have hle1 : Module.finrank (ZMod 2) F ≤ 1 := by omega
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle1
        omega
      have hker_card : 1 < Nat.card (LinearMap.ker (Algebra.trace (ZMod 2) F)) := by
        rw [FiniteField.natCard_ker_trace, Nat.card_zmod]
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (Module.finrank (ZMod 2) F - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      have _ : Finite (LinearMap.ker (Algebra.trace (ZMod 2) F)) := Subtype.finite
      have _ : Nontrivial (LinearMap.ker (Algebra.trace (ZMod 2) F)) :=
        Finite.one_lt_card_iff_nontrivial.mp hker_card
      obtain ⟨⟨c₀, hc₀_ker⟩, hc₀_ne⟩ := exists_ne (0 : LinearMap.ker (Algebra.trace (ZMod 2) F))
      have hc₀0 : c₀ ≠ 0 := fun h0 ↦ hc₀_ne (Subtype.ext h0)
      obtain ⟨b, hb_norm⟩ := exists_norm_eq_of_ne_zero (L := L) (inv_ne_zero hc₀0)
      have hb0 : b ≠ 0 := fun h0 ↦
        inv_ne_zero hc₀0 (by rw [h0, Algebra.norm_zero] at hb_norm; exact hb_norm.symm)
      have htr1 := (mem_normOneSet_add_iff_even hLF hb0).mp (hsum b)
      rw [hb_norm, inv_inv, LinearMap.mem_ker.mp hc₀_ker] at htr1
      exact zero_ne_one htr1
    · have hodd_q : Odd (Nat.card F) := by
        have _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card, Nat.odd_iff]
        exact FiniteField.odd_card_of_char_ne_two hchar
      have h5 : 5 ≤ Nat.card F := by rcases hodd_q with ⟨k, hk⟩; omega
      have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
      classical
      have _ : Fintype F := Fintype.ofFinite F
      have hne_sdiff : (Finset.univ \ ({0, (2 : F)⁻¹, -((2 : F)⁻¹)} : Finset F)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, ← Nat.card_eq_fintype_card]
        have := Finset.card_le_three (a := (0 : F)) (b := (2 : F)⁻¹) (c := -((2 : F)⁻¹))
        omega
      obtain ⟨x, hx⟩ := hne_sdiff
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hx
      rcases hx with ⟨hx0, hx_half, hx_neg_half⟩
      set d : F := 1 - (2 * x) ^ 2
      have hdenom : d ≠ 0 := fun h0 ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination -h0 : (2 * x) ^ 2 = 1 ^ 2) with
          heq | heq
        · exact hx_half (by calc x = 2⁻¹ * (2 * x) := by field_simp [h2]
            _ = 2⁻¹ := by rw [heq, mul_one])
        · exact hx_neg_half (by calc x = 2⁻¹ * (2 * x) := by field_simp [h2]
            _ = -(2⁻¹) := by rw [heq]; ring)
      let c : F := 4 / d
      have hc4 : c ≠ 0 := div_ne_zero
        (by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hdenom
      obtain ⟨b, hb_norm⟩ := exists_norm_eq_of_ne_zero (L := L) hc4
      have hb0 : b ≠ 0 := fun h0 ↦
        hc4 (by rw [h0, Algebra.norm_zero] at hb_norm; exact hb_norm.symm)
      have hmem := (mem_normOneSet_add_iff_odd hLF hchar hb0).mp (hsum b)
      rw [hb_norm] at hmem
      have hid : c * (c - 4) = (8 * x / d) ^ 2 := by
        dsimp only [c]
        field_simp [hdenom]
        dsimp only [d]
        ring
      have hne_sq : c * (c - 4) ≠ 0 := by
        rw [hid]
        refine pow_ne_zero 2 (div_ne_zero ?_ hdenom)
        rw [show (8 : F) = 2 * 2 * 2 by norm_num]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) hx0
      exact hmem.elim hne_sq (· (by rw [hid, sq]; exact IsSquare.mul_self _))
  · intro h23 b
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨1, -1, one_mem_normOneSet,
        mem_normOneSet.mpr (by simp [norm_neg_of_finrank_eq_two hLF]), add_neg_cancel 1⟩
    · have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hLF
      rcases h23 with h2 | h3
      · have hchar : ringChar F = 2 :=
          ringChar_eq_prime_of_dvd_natCard Nat.prime_two (h2 ▸ dvd_rfl)
        have _ : CharP F 2 := hchar ▸ ringChar.charP F
        let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
        rw [mem_normOneSet_add_iff_even hLF hb]
        have hc1 := ne_zero_eq_one_of_natCard_eq_two h2 (Algebra.norm_ne_zero_iff.mpr hb)
        have hcard2 : 2 ^ Module.finrank (ZMod 2) F = 2 ^ 1 := calc
          2 ^ Module.finrank (ZMod 2) F = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) F := by
            rw [Nat.card_zmod]
          _ = Nat.card F := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)).symm
          _ = 2 ^ 1 := h2
        have hfin1 : Module.finrank (ZMod 2) F = 1 :=
          Nat.pow_right_injective (by decide : 1 < 2) hcard2
        rw [hc1, inv_one, ← map_one (algebraMap (ZMod 2) F), Algebra.trace_algebraMap, hfin1,
          one_smul]
      · have hchar : ringChar F = 3 :=
          ringChar_eq_prime_of_dvd_natCard Nat.prime_three (h3 ▸ dvd_rfl)
        have _ : CharP F 3 := hchar ▸ ringChar.charP F
        rw [mem_normOneSet_add_iff_odd hLF (by rw [hchar]; decide) hb]
        have hnb : Algebra.norm F b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
        classical
        have _ : Fintype F := Fintype.ofFinite F
        have hmem :=
          univ_eq_zero_one_two_of_natCard_eq_three h3 ▸ Finset.mem_univ (Algebra.norm F b)
        rcases Finset.mem_insert.mp hmem with h0 | h12
        · exact absurd h0 hnb
        · have h30 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
          rcases Finset.mem_insert.mp h12 with h1 | h2mem
          · exact Or.inl (by rw [h1]; linear_combination -h30)
          · right
            rw [show Algebra.norm F b * (Algebra.norm F b - 4) = 2 by
              rw [Finset.mem_singleton.mp h2mem]; linear_combination -2 * h30]
            exact two_not_isSquare_of_natCard_eq_three h3

end QuadraticTwoSum

/-! ### 4. Representations of `1` as `u₁ + u₂` and `0` as `u₁ + u₂ + u₃` (`lem:q=1 mod 6`) -/

section OneAndZeroSums

/-- In a quadratic extension `L / F` of finite fields (`[L : F] = 2`), the norm-one subgroup
`normOneSubgroup F L` has cardinality `Nat.card F + 1`. -/
theorem natCard_normOneSubgroup_quadratic {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : Module.finrank F L = 2) :
    Nat.card (normOneSubgroup F L) = Nat.card F + 1 := by
  have heq : normOneSubgroup F L ≃ {x : L // Algebra.norm F x = 1} :=
    { toFun := fun u ↦ ⟨((u : Lˣ) : L), mem_normOneSubgroup_iff.mp u.2⟩
      invFun := fun x ↦
        ⟨Units.mk0 x.1 (fun h ↦ zero_ne_one (by rw [← x.2, h, Algebra.norm_zero])),
          mem_normOneSubgroup_iff.mpr x.2⟩
      left_inv := fun u ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }
  rw [Nat.card_congr heq, FiniteField.natCard_norm_fiber_of_ne_zero (one_ne_zero : (1 : F) ≠ 0),
    Module.natCard_eq_pow_finrank (K := F) (V := L), hLF]
  set q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [hfac, Nat.mul_div_cancel _ (by omega)]

private lemma exists_orderOf_eq_of_isCyclic_dvd {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {d : ℕ} (hd : d ∣ Nat.card G) : ∃ x : G, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  rcases hd with ⟨k, hk⟩
  have hpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have := Nat.card_pos (α := G); rw [hk0, mul_zero] at hk; omega
  exact ⟨g ^ k, by
    rw [orderOf_pow, hord, hk, Nat.gcd_comm, Nat.gcd_mul_left_right d k,
      Nat.mul_div_cancel d hpos]⟩

private lemma odd_pow_two_mod_three {m : ℕ} (hm : Odd m) : 2 ^ m % 3 = 2 := by
  rcases hm with ⟨k, rfl⟩; rw [pow_add, pow_mul, pow_one]; norm_num [Nat.mul_mod, Nat.pow_mod]

private lemma even_pow_two_mod_three {m : ℕ} (hm : Even m) : 2 ^ m % 3 = 1 := by
  rcases hm with ⟨k, rfl⟩; rw [← two_mul, pow_mul]; norm_num [Nat.pow_mod]

private lemma coe_normOneSubgroup_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    (u : normOneSubgroup F L) (k : ℕ) :
    (((u ^ k : normOneSubgroup F L) : Lˣ) : L) = ((u : Lˣ) : L) ^ k := by simp

private lemma normOneSubgroup_eq_one_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    {u : normOneSubgroup F L} : u = 1 ↔ ((u : Lˣ) : L) = 1 :=
  ⟨fun h ↦ by simp [h], fun h ↦ Subtype.ext (Units.ext h)⟩

private lemma exists_add_eq_one_of_quad_eq_zero {F L : Type*} [Field F] [Field L] [Algebra F L]
    (u : normOneSubgroup F L) (hquad : ((u : Lˣ) : L) ^ 2 - ((u : Lˣ) : L) + 1 = 0) :
    ∃ u₁ u₂, u₁ ∈ normOneSet F L ∧ u₂ ∈ normOneSet F L ∧ u₁ + u₂ = 1 := by
  let ul : L := ((u : Lˣ) : L)
  let uinv : L := (((u⁻¹ : normOneSubgroup F L) : Lˣ) : L)
  refine ⟨ul, uinv, mem_normOneSet.mpr (mem_normOneSubgroup_iff.mp u.2),
    mem_normOneSet.mpr (mem_normOneSubgroup_iff.mp u⁻¹.2), ?_⟩
  have hmul : ul * uinv = 1 := by
    dsimp only [ul, uinv]; rw [← Units.val_mul]
    change (((u * u⁻¹ : normOneSubgroup F L) : Lˣ) : L) = 1
    rw [mul_inv_cancel, OneMemClass.coe_one, Units.val_one]
  apply mul_left_cancel₀ (u : Lˣ).ne_zero
  change ul * (ul + uinv) = ul * 1
  rw [mul_add, hmul, mul_one]; linear_combination hquad

/-- In a quadratic extension `L / F` of finite fields (`q := Nat.card F`), `1` is a sum of two
elements of `pmNormOneSet F L` if and only if `q % 3 = 0 ∨ q % 6 = 5 ∨ ∃ m, Odd m ∧ q = 2 ^ m`. -/
theorem exists_add_eq_one_pmNormOneSet_quadratic_iff {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) :
    (∃ u₁ u₂, u₁ ∈ pmNormOneSet F L ∧ u₂ ∈ pmNormOneSet F L ∧ u₁ + u₂ = 1) ↔
      Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m := by
  have heven : Even (Module.finrank F L) := hLF ▸ ⟨1, rfl⟩
  have _ : Algebra.IsQuadraticExtension F L := isQuadraticExtension_of_finrank_eq_two hLF
  rw [pmNormOneSet_eq_normOneSet_of_even_finrank heven]
  have hcardU : Nat.card (normOneSubgroup F L) = Nat.card F + 1 :=
    natCard_normOneSubgroup_quadratic hLF
  constructor
  · rintro ⟨u₁, u₂, hu₁, hu₂, hsum⟩
    have hnorm1 : Algebra.norm F u₁ = 1 := mem_normOneSet.mp hu₁
    have hnorm2 : Algebra.norm F u₂ = 1 := mem_normOneSet.mp hu₂
    have htr1 : Algebra.trace F L u₁ = 1 := by
      have h := norm_one_sub_eq hLF u₁
      rw [show 1 - u₁ = u₂ by linear_combination -hsum, hnorm2, hnorm1] at h
      linear_combination h
    have hsq : u₁ ^ 2 - u₁ + 1 = 0 := by
      have h := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero (R := F) u₁
      rwa [htr1, hnorm1, one_smul, map_one] at h
    have hu1_0 : u₁ ≠ 0 := fun h0 ↦
      zero_ne_one (by rw [h0, Algebra.norm_zero] at hnorm1; exact hnorm1)
    let u₁' : normOneSubgroup F L :=
      ⟨Units.mk0 u₁ hu1_0, mem_normOneSubgroup_iff.mpr hnorm1⟩
    have hu1'_val : ((u₁' : Lˣ) : L) = u₁ := rfl
    have hcube : u₁ ^ 3 = -1 := by
      have h : u₁ ^ 3 + 1 = (u₁ + 1) * (u₁ ^ 2 - u₁ + 1) := by ring
      rw [hsq, mul_zero] at h; linear_combination h
    have hpow6 : u₁' ^ 6 = 1 := by
      rw [normOneSubgroup_eq_one_iff, coe_normOneSubgroup_pow, hu1'_val,
        show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hcube, neg_one_sq]
    have hdvd6 : orderOf u₁' ∣ 6 := orderOf_dvd_of_pow_eq_one hpow6
    have hdvdq : orderOf u₁' ∣ Nat.card F + 1 := hcardU ▸ orderOf_dvd_natCard u₁'
    have _ : Fintype F := Fintype.ofFinite F
    obtain ⟨n, hp, hcardF⟩ := FiniteField.card F (ringChar F)
    have hq_eq : Nat.card F = ringChar F ^ (n : ℕ) := by
      rw [Nat.card_eq_fintype_card, hcardF]
    have hord_ne1 : orderOf u₁' ≠ 1 := fun h1 ↦ by
      have h1' : u₁ = 1 := hu1'_val ▸ (normOneSubgroup_eq_one_iff.mp (orderOf_eq_one_iff.mp h1))
      rw [h1'] at hsq; norm_num at hsq
    by_cases hp2 : ringChar F = 2
    · right; right
      refine ⟨n, ?_, hq_eq.trans (by rw [hp2])⟩
      have _ : CharP F 2 := hp2 ▸ ringChar.charP F
      have _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap F L).injective 2
      have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
      have hu1_cube_one : u₁' ^ 3 = 1 := by
        rw [normOneSubgroup_eq_one_iff, coe_normOneSubgroup_pow, hu1'_val, hcube]
        linear_combination -h2L
      have hord3 : orderOf u₁' = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (orderOf_dvd_of_pow_eq_one hu1_cube_one)).resolve_left hord_ne1
      rw [hord3, hq_eq, hp2] at hdvdq
      by_contra hnot_odd
      have hmod := even_pow_two_mod_three (Nat.not_odd_iff_even.mp hnot_odd)
      omega
    · by_cases hp3 : ringChar F = 3
      · exact Or.inl (by rw [hq_eq, hp3]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 n.2.ne'))
      · right; left
        have _ : CharP L (ringChar F) :=
          charP_of_injective_algebraMap (algebraMap F L).injective _
        have h2L : (2 : L) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq L (ringChar F)])
        have h3L : (3 : L) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime L (by decide) hp3
        have hord_ne2 : orderOf u₁' ≠ 2 := fun h2 ↦ by
          have h := congrArg (fun g : normOneSubgroup F L ↦ ((g : Lˣ) : L))
            (pow_orderOf_eq_one u₁')
          rw [h2, coe_normOneSubgroup_pow, hu1'_val, OneMemClass.coe_one, Units.val_one] at h
          rw [show u₁ = 2 by linear_combination h - hsq] at hsq
          exact h3L (by linear_combination hsq)
        have hord_ne3 : orderOf u₁' ≠ 3 := fun h3 ↦ by
          have h := congrArg (fun g : normOneSubgroup F L ↦ ((g : Lˣ) : L))
            (pow_orderOf_eq_one u₁')
          rw [h3, coe_normOneSubgroup_pow, hu1'_val, OneMemClass.coe_one, Units.val_one] at h
          exact h2L (by linear_combination hcube - h)
        have hord6 : orderOf u₁' = 6 := by
          have hle := Nat.le_of_dvd (by decide : 0 < 6) hdvd6
          interval_cases hord : orderOf u₁' <;> simp_all
        rw [hord6] at hdvdq; omega
  · rintro (h3 | h5 | ⟨m, hm, hq⟩)
    · have hchar : ringChar F = 3 :=
        ringChar_eq_prime_of_dvd_natCard Nat.prime_three (Nat.dvd_of_mod_eq_zero h3)
      have _ : CharP F 3 := hchar ▸ ringChar.charP F
      have _ : CharP L 3 := charP_of_injective_algebraMap (algebraMap F L).injective 3
      have h30 : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
      have hneg1 : (-1 : L) ∈ normOneSet F L :=
        mem_normOneSet.mpr (by simp [norm_neg_of_finrank_eq_two hLF])
      exact ⟨-1, -1, hneg1, hneg1, by linear_combination -h30⟩
    · obtain ⟨u, hu_ord⟩ := exists_orderOf_eq_of_isCyclic_dvd (G := normOneSubgroup F L)
        (d := 6) (by rw [hcardU]; omega)
      have hpow : ∀ k : ℕ,
          ((u : Lˣ) : L) ^ k = (((u ^ k : normOneSubgroup F L) : Lˣ) : L) :=
        fun k ↦ (coe_normOneSubgroup_pow u k).symm
      have hu6 : ((u : Lˣ) : L) ^ 6 = 1 := by rw [hpow, ← hu_ord, pow_orderOf_eq_one]; rfl
      have hu3 : ((u : Lˣ) : L) ^ 3 ≠ 1 := fun h ↦ by
        have hd := orderOf_dvd_of_pow_eq_one
          ((normOneSubgroup_eq_one_iff (u := u ^ 3)).mpr (by rw [coe_normOneSubgroup_pow, h]))
        rw [hu_ord] at hd; omega
      have hu2 : ((u : Lˣ) : L) ^ 2 ≠ 1 := fun h ↦ by
        have hd := orderOf_dvd_of_pow_eq_one
          ((normOneSubgroup_eq_one_iff (u := u ^ 2)).mpr (by rw [coe_normOneSubgroup_pow, h]))
        rw [hu_ord] at hd; omega
      have hu_add1 : ((u : Lˣ) : L) + 1 ≠ 0 := fun h ↦
        hu2 (by rw [eq_neg_of_add_eq_zero_left h, neg_one_sq])
      have hcube : ((u : Lˣ) : L) ^ 3 + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination hu6 :
          (((u : Lˣ) : L) ^ 3 - 1) * (((u : Lˣ) : L) ^ 3 + 1) = 0)).resolve_left
          (sub_ne_zero.mpr hu3)
      have hquad : ((u : Lˣ) : L) ^ 2 - ((u : Lˣ) : L) + 1 = 0 := (mul_eq_zero.mp
        (by linear_combination hcube : (((u : Lˣ) : L) + 1) *
          (((u : Lˣ) : L) ^ 2 - ((u : Lˣ) : L) + 1) = 0)).resolve_left hu_add1
      exact exists_add_eq_one_of_quad_eq_zero u hquad
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
        absurd hq (by rw [h0, pow_zero]; exact ne_of_gt Finite.one_lt_card)
      have hchar : ringChar F = 2 :=
        ringChar_eq_prime_of_dvd_natCard Nat.prime_two (hq ▸ dvd_pow_self 2 hm_pos.ne')
      have _ : CharP F 2 := hchar ▸ ringChar.charP F
      have _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap F L).injective 2
      have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
      have h3dvd : 3 ∣ Nat.card (normOneSubgroup F L) := by
        rw [hcardU, hq]; have := odd_pow_two_mod_three hm; omega
      obtain ⟨u, hu_ord⟩ := exists_orderOf_eq_of_isCyclic_dvd h3dvd
      have hu3 : ((u : Lˣ) : L) ^ 3 = 1 := by
        rw [← coe_normOneSubgroup_pow, ← hu_ord, pow_orderOf_eq_one]; rfl
      have hu1 : ((u : Lˣ) : L) ≠ 1 := fun h ↦ by
        rw [normOneSubgroup_eq_one_iff.mpr h, orderOf_one] at hu_ord; omega
      have hquad : ((u : Lˣ) : L) ^ 2 + ((u : Lˣ) : L) + 1 = 0 := (mul_eq_zero.mp
        (by linear_combination hu3 : (((u : Lˣ) : L) - 1) *
          (((u : Lˣ) : L) ^ 2 + ((u : Lˣ) : L) + 1) = 0)).resolve_left (sub_ne_zero.mpr hu1)
      exact exists_add_eq_one_of_quad_eq_zero u
        (by linear_combination hquad - ((u : Lˣ) : L) * h20)

/-- In a quadratic extension `L / F` of finite fields (`q := Nat.card F`), `0` is a sum of three
elements of `pmNormOneSet F L` if and only if `q % 3 = 0 ∨ q % 6 = 5 ∨ ∃ m, Odd m ∧ q = 2 ^ m`. -/
theorem exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 2) :
    (∃ u₁ u₂ u₃, u₁ ∈ pmNormOneSet F L ∧ u₂ ∈ pmNormOneSet F L ∧ u₃ ∈ pmNormOneSet F L ∧
        u₁ + u₂ + u₃ = 0) ↔
      Nat.card F % 3 = 0 ∨ Nat.card F % 6 = 5 ∨ ∃ m : ℕ, Odd m ∧ Nat.card F = 2 ^ m := by
  have heven : Even (Module.finrank F L) := hLF ▸ ⟨1, rfl⟩
  rw [← exists_add_eq_one_pmNormOneSet_quadratic_iff hLF,
    pmNormOneSet_eq_normOneSet_of_even_finrank heven]
  constructor
  · rintro ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hsum⟩
    rw [mem_normOneSet] at hu₁ hu₂ hu₃
    have hneg : Algebra.norm F (-u₃) = 1 := by rw [norm_neg_of_finrank_eq_two hLF, hu₃]
    have hneg0 : -u₃ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Algebra.norm_zero] at hneg)
    refine ⟨u₁ / (-u₃), u₂ / (-u₃), ?_, ?_, ?_⟩
    · rw [mem_normOneSet, norm_div u₁ hneg0, hu₁, hneg, div_one]
    · rw [mem_normOneSet, norm_div u₂ hneg0, hu₂, hneg, div_one]
    · rw [← add_div, show u₁ + u₂ = -u₃ by linear_combination hsum, div_self hneg0]
  · rintro ⟨u₁, u₂, hu₁, hu₂, hsum⟩
    exact ⟨u₁, u₂, -1, hu₁, hu₂,
      mem_normOneSet.mpr (by simp [norm_neg_of_finrank_eq_two hLF]), by linear_combination hsum⟩

end OneAndZeroSums

/-! ### 5. Jacobsthal Character-Sum Count Lemma -/

section JacobsthalCount

private lemma sum_quadraticChar_sq_sub_eq_neg_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {δ : F} (hδ : δ ≠ 0) :
    ∑ a : F, quadraticChar F (a ^ 2 - δ) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let S₁ : Finset (F × F) := Finset.univ.filter fun p : F × F ↦ p.1 ^ 2 - p.2 ^ 2 = δ
  let S₂ : Finset (F × F) := Finset.univ.filter fun p : F × F ↦ p.1 * p.2 = δ
  let U : Finset F := Finset.univ.erase (0 : F)
  have hS12 : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1 - p.2, p.1 + p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hp ⊢
        linear_combination hp)
      (fun p₁ _ p₂ _ h ↦ by
        have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := (Prod.ext_iff.mp h).1
        have h2' : p₁.1 + p₁.2 = p₂.1 + p₂.2 := (Prod.ext_iff.mp h).2
        ext <;> apply mul_left_cancel₀ h2 <;>
          [linear_combination h1 + h2'; linear_combination h2' - h1])
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hq
        exact ⟨((q.1 + q.2) / 2, (q.2 - q.1) / 2), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁]
          rw [show ((q.1 + q.2) / 2) ^ 2 - ((q.2 - q.1) / 2) ^ 2 = q.1 * q.2 by
            field_simp [h2]; ring, hq],
          by ext <;> field_simp [h2] <;> ring⟩)
  have hS2_U : S₂.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hp
        exact Finset.mem_erase.mpr ⟨fun h0 ↦ hδ (by rw [h0, zero_mul] at hp; exact hp.symm),
          Finset.mem_univ _⟩)
      (fun p₁ hp₁ p₂ hp₂ h1 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hp₁ hp₂
        have hp10 : p₁.1 ≠ 0 := fun h0 ↦ hδ (by rw [h0, zero_mul] at hp₁; exact hp₁.symm)
        ext
        · exact h1
        · exact mul_left_cancel₀ hp10 (hp₁.trans (hp₂.symm.trans (by rw [h1]))))
      (fun u hu ↦ ⟨(u, δ / u), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂]
        exact mul_div_cancel₀ δ (Finset.mem_erase.mp hu).1, rfl⟩)
  have hS1_fib : S₁.card = ∑ a : F, (Finset.univ.filter fun y : F ↦ y ^ 2 = a ^ 2 - δ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun p _ ↦ Finset.mem_univ p.1)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, S₁, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]
        linear_combination -hp.1)
      (fun p₁ hp₁ p₂ hp₂ h2' ↦ by
        simp only [Finset.mem_filter] at hp₁ hp₂
        ext <;> [exact hp₁.2.trans hp₂.2.symm; exact h2'])
      (fun y hy ↦ ⟨(a, y), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hy ⊢
        refine ⟨by linear_combination -hy, trivial⟩, rfl⟩)
  have hS1_int : (S₁.card : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [hS12, hS2_U, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Int.ofNat_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hfib_int : (S₁.card : ℤ) = ∑ a : F, (quadraticChar F (a ^ 2 - δ) + 1) := by
    rw [hS1_fib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show Finset.univ.filter (fun y : F ↦ y ^ 2 = a ^ 2 - δ) =
        {x : F | x ^ 2 = a ^ 2 - δ}.toFinset from by ext y; simp]
    exact quadraticChar_card_sqrts hF (a ^ 2 - δ)
  rw [hfib_int, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hS1_int
  linear_combination hS1_int

private lemma card_sq_sub_zero_or_not_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {δ : F} (hδ : δ ≠ 0) [Decidable (IsSquare δ)] :
    (Finset.univ.filter fun a : F ↦ a ^ 2 - δ = 0 ∨ ¬ IsSquare (a ^ 2 - δ)).card =
      if IsSquare δ then (Fintype.card F + 3) / 2 else (Fintype.card F + 1) / 2 := by
  let T : Finset F := Finset.univ.filter fun a : F ↦ a ^ 2 - δ = 0 ∨ ¬ IsSquare (a ^ 2 - δ)
  let Z : Finset F := Finset.univ.filter fun a : F ↦ a ^ 2 - δ = 0
  have hpt : ∀ a : F, (2 : ℤ) * (if a ∈ T then 1 else 0) =
      (1 - quadraticChar F (a ^ 2 - δ)) + (if a ∈ Z then 1 else 0) := fun a ↦ by
    by_cases h0 : a ^ 2 - δ = 0
    · simp [T, Z, h0]
    · have haZ : a ∉ Z := fun h ↦ h0 (Finset.mem_filter.mp h).2
      by_cases hsq : IsSquare (a ^ 2 - δ)
      · have haT : a ∉ T := fun h ↦ ((Finset.mem_filter.mp h).2).elim h0 (· hsq)
        simp [haT, haZ, (quadraticChar_one_iff_isSquare h0).mpr hsq]
      · have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr hsq⟩
        simp [haT, haZ, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
  have hsum : (2 : ℤ) * (T.card : ℤ) = (Fintype.card F : ℤ) + 1 + (Z.card : ℤ) := calc
    (2 : ℤ) * (T.card : ℤ) = ∑ a : F, (2 : ℤ) * (if a ∈ T then 1 else 0) := by
      rw [← Finset.mul_sum]; simp [T]
    _ = ∑ a : F, ((1 - quadraticChar F (a ^ 2 - δ)) + (if a ∈ Z then 1 else 0)) :=
      Finset.sum_congr rfl fun a _ ↦ hpt a
    _ = (Fintype.card F : ℤ) + 1 + (Z.card : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, sum_quadraticChar_sq_sub_eq_neg_one hF hδ, sub_neg_eq_add]
      simp [Z]
  have hT_nat : 2 * T.card = Fintype.card F + 1 + Z.card := by exact_mod_cast hsum
  have hZ_card : (Z.card : ℤ) = quadraticChar F δ + 1 := by
    rw [show Z = {a : F | a ^ 2 = δ}.toFinset from by ext a; simp [Z, sub_eq_zero]]
    exact quadraticChar_card_sqrts hF δ
  change T.card = _
  split_ifs with hsq
  · have hZ2 : Z.card = 2 := by
      rw [(quadraticChar_one_iff_isSquare hδ).mpr hsq] at hZ_card
      exact_mod_cast hZ_card
    omega
  · have hZ0 : Z.card = 0 := by
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq, neg_add_cancel] at hZ_card
      exact Nat.cast_eq_zero.mp hZ_card
    omega

/-- Jacobsthal-style count lemma for quadratic residues over a finite field `F` of odd
cardinality: for `c ≠ 0` in `F`, the number of `d ∈ F` with `(c + 1 - d) ^ 2 - 4 * c` zero or
nonsquare is `(Nat.card F + 3) / 2` if `IsSquare c` and `(Nat.card F + 1) / 2` otherwise, and
the number of `d ∈ F` with `d * (d - 4)` zero or nonsquare is `(Nat.card F + 3) / 2`. -/
theorem card_quadratic_diff_nonsquare_eq {F : Type*} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) {c : F} (hc : c ≠ 0) [Decidable (IsSquare c)] :
    Nat.card {d : F // (c + 1 - d) ^ 2 - 4 * c = 0 ∨
        ¬ IsSquare ((c + 1 - d) ^ 2 - 4 * c)} =
      (if IsSquare c then (Nat.card F + 3) / 2 else (Nat.card F + 1) / 2) ∧
      Nat.card {d : F // d * (d - 4) = 0 ∨ ¬ IsSquare (d * (d - 4))} =
        (Nat.card F + 3) / 2 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4_ne : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h4c_sq : IsSquare (4 * c) ↔ IsSquare c :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s / 2, by rw [div_mul_div_comm, ← hs]; field_simp [h2]; ring⟩,
     fun ⟨s, hs⟩ ↦ ⟨2 * s, by linear_combination 4 * hs⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  constructor
  · have hbij : Fintype.card {d : F // (c + 1 - d) ^ 2 - 4 * c = 0 ∨
        ¬ IsSquare ((c + 1 - d) ^ 2 - 4 * c)} =
        (Finset.univ.filter fun a : F ↦ a ^ 2 - 4 * c = 0 ∨ ¬ IsSquare (a ^ 2 - 4 * c)).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun d _ ↦ c + 1 - d) (fun d hd ↦ by simpa using hd)
        (fun _ _ _ _ h ↦ by linear_combination -h)
        (fun a ha ↦ ⟨c + 1 - a, by simpa [show c + 1 - (c + 1 - a) = a by ring] using ha,
          by ring⟩)
    rw [hbij, card_sq_sub_zero_or_not_isSquare hF (mul_ne_zero h4_ne hc)]
    split_ifs with h1 h2' h2'
    · rfl
    · exact absurd (h4c_sq.mp h1) h2'
    · exact absurd (h4c_sq.mpr h2') h1
    · rfl
  · have hbij : Fintype.card {d : F // d * (d - 4) = 0 ∨ ¬ IsSquare (d * (d - 4))} =
        (Finset.univ.filter fun a : F ↦ a ^ 2 - 4 = 0 ∨ ¬ IsSquare (a ^ 2 - 4)).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun d _ ↦ d - 2)
        (fun d hd ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          rwa [show (d - 2) ^ 2 - 4 = d * (d - 4) by ring])
        (fun _ _ _ _ h ↦ by linear_combination h)
        (fun a ha ↦ ⟨a + 2, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rwa [show (a + 2) * (a + 2 - 4) = a ^ 2 - 4 by ring], by ring⟩)
    rw [hbij, card_sq_sub_zero_or_not_isSquare hF h4_ne,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨2, by ring⟩ h)]

end JacobsthalCount

/-! ### 6. Concrete Quadratic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

local instance instFactPrimeFiveQuad : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenQuad : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Positive quadratic `2`-sum witness for `|F| = 2`: `GaloisField 2 2 / ZMod 2` has the
`2`-sum property with respect to `pmNormOneSet`. -/
theorem hasTwoSumProperty_pmNormOneSet_galoisField_two_two :
    HasNSumProperty 2 (pmNormOneSet (ZMod 2) (GaloisField 2 2)) :=
  (hasTwoSumProperty_pmNormOneSet_quadratic_iff (GaloisField.finrank 2 two_ne_zero)).mpr
    (Or.inl (Nat.card_zmod 2))

/-- Positive quadratic `2`-sum witness for `|F| = 3`: `GaloisField 3 2 / ZMod 3` has the
`2`-sum property with respect to `pmNormOneSet`. -/
theorem hasTwoSumProperty_pmNormOneSet_galoisField_three_two :
    HasNSumProperty 2 (pmNormOneSet (ZMod 3) (GaloisField 3 2)) :=
  (hasTwoSumProperty_pmNormOneSet_quadratic_iff (GaloisField.finrank 3 two_ne_zero)).mpr
    (Or.inr (Nat.card_zmod 3))

/-- Negative quadratic `2`-sum witness for `|F| = 5`: `GaloisField 5 2 / ZMod 5` does not have
the `2`-sum property with respect to `pmNormOneSet`. -/
theorem not_hasTwoSumProperty_pmNormOneSet_galoisField_five_two :
    ¬ HasNSumProperty 2 (pmNormOneSet (ZMod 5) (GaloisField 5 2)) := by
  rw [hasTwoSumProperty_pmNormOneSet_quadratic_iff (GaloisField.finrank 5 two_ne_zero),
    Nat.card_zmod]
  decide

/-- Positive and negative odd-characteristic `U + U` membership witnesses in
`GaloisField 5 2 / ZMod 5` exercising `mem_normOneSet_add_iff_odd`: `(2 : GaloisField 5 2)` lies
in `U + U`, whereas there exists a nonzero `b : GaloisField 5 2` of norm `2` not in `U + U`. -/
theorem exists_mem_and_notMem_normOneSet_add_galoisField_five_two :
    ((2 : GaloisField 5 2) ≠ 0 ∧
      ∃ u v, u ∈ normOneSet (ZMod 5) (GaloisField 5 2) ∧
        v ∈ normOneSet (ZMod 5) (GaloisField 5 2) ∧ u + v = (2 : GaloisField 5 2)) ∧
      ∃ b : GaloisField 5 2, b ≠ 0 ∧
        ¬ ∃ u v, u ∈ normOneSet (ZMod 5) (GaloisField 5 2) ∧
          v ∈ normOneSet (ZMod 5) (GaloisField 5 2) ∧ u + v = b := by
  have hfin : Module.finrank (ZMod 5) (GaloisField 5 2) = 2 := GaloisField.finrank 5 two_ne_zero
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2_ne : (2 : GaloisField 5 2) ≠ 0 := by
    have hmap : algebraMap (ZMod 5) (GaloisField 5 2) 2 = 2 := map_ofNat _ 2
    rw [← hmap, ← map_zero (algebraMap (ZMod 5) (GaloisField 5 2))]
    exact (algebraMap (ZMod 5) (GaloisField 5 2)).injective.ne (by decide : (2 : ZMod 5) ≠ 0)
  refine ⟨⟨h2_ne, ?_⟩, ?_⟩
  · rw [mem_normOneSet_add_iff_odd hfin hchar h2_ne]
    left
    have hnorm2 : Algebra.norm (ZMod 5) (2 : GaloisField 5 2) = 4 := by
      rw [show (2 : GaloisField 5 2) = algebraMap (ZMod 5) (GaloisField 5 2) 2 from
        (map_ofNat _ 2).symm, Algebra.norm_algebraMap, hfin]
      decide
    rw [hnorm2]; decide
  · obtain ⟨b, hb_norm⟩ := exists_norm_eq_of_ne_zero (L := GaloisField 5 2)
      (by decide : (2 : ZMod 5) ≠ 0)
    have hb0 : b ≠ 0 := fun h0 ↦
      (by decide : (2 : ZMod 5) ≠ 0) (by rw [← hb_norm, h0, Algebra.norm_zero])
    refine ⟨b, hb0, ?_⟩
    rw [mem_normOneSet_add_iff_odd hfin hchar hb0, hb_norm]
    rintro (h0 | hns)
    · revert h0; decide
    · exact hns ⟨1, by decide⟩

/-- Positive and negative characteristic-`2` `U + U` membership witnesses on
`𝔽₁₆ / 𝔽₄` (`GaloisField 2 4` over `frobeniusPow (ZMod 2) (GaloisField 2 4) 2`) exercising
`mem_normOneSet_add_iff_even`: `(1 : GaloisField 2 4)` is not in `U + U`, while some nonzero
element is in `U + U`. -/
theorem exists_mem_and_notMem_normOneSet_add_galoisField_four_over_four :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2
    ¬ (∃ u v, u ∈ normOneSet K (GaloisField 2 4) ∧ v ∈ normOneSet K (GaloisField 2 4) ∧
        u + v = 1) ∧
      ∃ b : GaloisField 2 4, b ≠ 0 ∧
        ∃ u v, u ∈ normOneSet K (GaloisField 2 4) ∧ v ∈ normOneSet K (GaloisField 2 4) ∧
          u + v = b := by
  intro K
  have hK_fin : Module.finrank (ZMod 2) K = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank 2 (by decide)]; decide)
  have hfin : Module.finrank K (GaloisField 2 4) = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 4)
    rw [hK_fin, GaloisField.finrank 2 (by decide)] at hmul
    omega
  refine ⟨?_, ?_⟩
  · rw [mem_normOneSet_add_iff_even hfin one_ne_zero, map_one, inv_one,
      ← map_one (algebraMap (ZMod 2) K), Algebra.trace_algebraMap, hK_fin]
    decide
  · obtain ⟨c, hc_tr⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := K) 1
    have hc0 : c ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hc_tr)
    obtain ⟨b, hb_norm⟩ := exists_norm_eq_of_ne_zero (L := GaloisField 2 4) (inv_ne_zero hc0)
    have hb0 : b ≠ 0 := fun h0 ↦
      inv_ne_zero hc0 (by rw [← hb_norm, h0, Algebra.norm_zero])
    exact ⟨b, hb0, (mem_normOneSet_add_iff_even hfin hb0).mpr (by rw [hb_norm, inv_inv, hc_tr])⟩

/-- Concrete witnesses for `exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff`: `0` is a sum of
three elements of `pmNormOneSet` in `GaloisField 5 2 / ZMod 5`, and is not in
`GaloisField 7 2 / ZMod 7`. -/
theorem three_sum_eq_zero_witnesses_five_and_seven :
    (∃ u₁ u₂ u₃, u₁ ∈ pmNormOneSet (ZMod 5) (GaloisField 5 2) ∧
        u₂ ∈ pmNormOneSet (ZMod 5) (GaloisField 5 2) ∧
        u₃ ∈ pmNormOneSet (ZMod 5) (GaloisField 5 2) ∧ u₁ + u₂ + u₃ = 0) ∧
      ¬ (∃ u₁ u₂ u₃, u₁ ∈ pmNormOneSet (ZMod 7) (GaloisField 7 2) ∧
          u₂ ∈ pmNormOneSet (ZMod 7) (GaloisField 7 2) ∧
          u₃ ∈ pmNormOneSet (ZMod 7) (GaloisField 7 2) ∧ u₁ + u₂ + u₃ = 0) := by
  constructor
  · rw [exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff (GaloisField.finrank 5 two_ne_zero),
      Nat.card_zmod]
    exact Or.inr (Or.inl rfl)
  · rw [exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff (GaloisField.finrank 7 two_ne_zero),
      Nat.card_zmod]
    rintro (h | h | ⟨m, _, hm⟩)
    · norm_num at h
    · norm_num at h
    · have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm; norm_num at hm
      have h27 : 2 ∣ 7 := hm ▸ dvd_pow_self 2 hm0
      omega

end Witnesses

end Papers.arxiv_2607_00404
