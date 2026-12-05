module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Polynomial Lattice Point Visibility

Formalizes the foundational definitions and basic API from
`main.tex` (`arXiv:2601.15877v1`), Section 1 and Section 3:
curve families over `ℚ`, polynomial lattice-point visibility, slope/integrality equivalences,
box density on `ℕ × ℕ`, polynomial gcd, the LCM criterion `lcmCrit`, and the counting function
`eCount`.

## Main declarations

- `Papers.arxiv_2601_15877.toRatPoly`, `Papers.arxiv_2601_15877.polyFromCoeffs`,
  `Papers.arxiv_2601_15877.quadraticPoly`, `Papers.arxiv_2601_15877.polyFamily`:
  canonical polynomial curve families on `Polynomial ℕ` and `Polynomial ℚ` (Definition 1.1).
- `Papers.arxiv_2601_15877.IsPolyVisible`, `Papers.arxiv_2601_15877.visibleSet`,
  `Papers.arxiv_2601_15877.quadraticVisibleSet`, `isPolyVisible_iff_slope_ne`,
  `isPolyVisible_iff_not_rat_int`, `isPolyVisible_iff_not_dvd`:
  polynomial visibility and transformed-slope / integrality equivalences (Definition 1.2).
- `Papers.arxiv_2601_15877.gridBox`, `Papers.arxiv_2601_15877.polyCount`,
  `Papers.arxiv_2601_15877.HasPolyDensity`, `Papers.arxiv_2601_15877.polyDensity`:
  asymptotic box density in `ℕ × ℕ` (Definition 1.3).
- `Papers.arxiv_2601_15877.polyGcd`, `polyGcd_eq_sSup`:
  polynomial gcd condition (Definition 3.1).
- `Papers.arxiv_2601_15877.lcmStep`, `Papers.arxiv_2601_15877.lcmCrit`,
  `Papers.arxiv_2601_15877.coprimeLcmSet`, `Papers.arxiv_2601_15877.eCount`:
  LCM visibility criterion and counting function (Definition 3.5).

## Source correspondence

- `main.tex:83–86`: `polyFamily`, `polyFromCoeffs` (Definition 1.1).
- `main.tex:87–88`, `294–302`: `IsPolyVisible`, `visibleSet`, `quadraticVisibleSet`,
  `isPolyVisible_iff_slope_ne`, `isPolyVisible_iff_not_rat_int`,
  `isPolyVisible_iff_not_dvd` (Definition 1.2 & slope equivalence).
- `main.tex:89–92`: `gridBox`, `polyCount`, `HasPolyDensity`, `polyDensity` (Definition 1.3).
- `main.tex:305–311`: `polyGcd`, `polyGcd_eq_sSup` (Definition 3.1).
- `main.tex:374–382`, `435`: `lcmStep`, `lcmCrit`, `coprimeLcmSet`, `eCount` (Definition 3.5).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Filter Polynomial
open scoped Topology

section PolynomialFamilies

/-- Cast a polynomial with natural-number coefficients to a polynomial over `ℚ`. -/
noncomputable def toRatPoly (P : ℕ[X]) : ℚ[X] :=
  P.map (algebraMap ℕ ℚ)

theorem toRatPoly_def (P : ℕ[X]) : toRatPoly P = P.map (algebraMap ℕ ℚ) := rfl

theorem toRatPoly_eval (P : ℕ[X]) (x : ℕ) :
    (toRatPoly P).eval (x : ℚ) = ((P.eval x : ℕ) : ℚ) := by
  rw [toRatPoly_def, eval_map, eval₂_eq_sum_range, eval_eq_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

@[simp]
theorem toRatPoly_eval_rat (P : ℕ[X]) (x : ℚ) :
    (toRatPoly P).eval x = P.eval₂ (algebraMap ℕ ℚ) x := by
  rw [toRatPoly_def, eval_map]

/-- Construct the polynomial `∑_{i=1}^n a_i x^i ∈ ℕ[X]` from a coefficient sequence. -/
noncomputable def polyFromCoeffs (a : ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.Icc 1 n, monomial i (a i)

theorem polyFromCoeffs_def (a : ℕ → ℕ) (n : ℕ) :
    polyFromCoeffs a n = ∑ i ∈ Finset.Icc 1 n, monomial i (a i) := rfl

theorem polyFromCoeffs_coeff_zero (a : ℕ → ℕ) (n : ℕ) :
    (polyFromCoeffs a n).coeff 0 = 0 := by
  rw [polyFromCoeffs_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact coeff_monomial_of_ne (a i) (by omega)

@[simp]
theorem polyFromCoeffs_coeff (a : ℕ → ℕ) (n k : ℕ) :
    (polyFromCoeffs a n).coeff k = if k ∈ Finset.Icc 1 n then a k else 0 := by
  rw [polyFromCoeffs_def, finsetSum_coeff]
  simp_rw [coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
      fun hnk ↦ absurd hk hnk]
    simp
  · exact Finset.sum_eq_zero fun i hi ↦ by
      have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      simp [hik]

theorem polyFromCoeffs_natDegree_eq {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (han : a n ≠ 0) :
    (polyFromCoeffs a n).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [polyFromCoeffs_coeff]
    have hnot : k ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    simp [hnot]
  · rw [polyFromCoeffs_coeff]
    have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    simp [hmem, han]

/-- Quadratic polynomial `p x^2 + q x` corresponding to `(p, q)`. -/
noncomputable def quadraticPoly (p q : ℕ) : ℕ[X] :=
  C q * X + C p * X ^ 2

theorem quadraticPoly_def (p q : ℕ) :
    quadraticPoly p q = C q * X + C p * X ^ 2 := rfl

@[simp]
theorem quadraticPoly_eval (p q x : ℕ) :
    (quadraticPoly p q).eval x = p * x ^ 2 + q * x := by
  rw [quadraticPoly_def, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_X, eval_pow, eval_X]
  ring

@[simp]
theorem quadraticPoly_coeff_zero (p q : ℕ) :
    (quadraticPoly p q).coeff 0 = 0 := by
  rw [quadraticPoly_def]
  simp [coeff_X_pow]

theorem quadraticPoly_natDegree_eq {p q : ℕ} (hp : 0 < p) :
    (quadraticPoly p q).natDegree = 2 := by
  rw [quadraticPoly_def, add_comm]
  have h1 : (C p * X ^ 2 : ℕ[X]).natDegree = 2 := by
    rw [C_mul_X_pow_eq_monomial, natDegree_monomial]
    simp [hp.ne']
  have h2 : (C q * X : ℕ[X]).natDegree ≤ 1 := by
    rw [C_mul_X_eq_monomial]
    exact natDegree_monomial_le q
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

/-- Family of rational multiples `x ↦ r * P(x)` (`r ∈ ℚ`, `r > 0`) associated to `P : ℕ[X]`. -/
def polyFamily (P : ℕ[X]) : Set (ℚ → ℚ) :=
  {f : ℚ → ℚ | ∃ q : ℚ, 0 < q ∧ f = fun x ↦ q * (toRatPoly P).eval x}

theorem polyFamily_def (P : ℕ[X]) :
    polyFamily P = {f : ℚ → ℚ | ∃ q : ℚ, 0 < q ∧ f = fun x ↦ q * (toRatPoly P).eval x} := rfl

@[simp]
theorem mem_polyFamily_iff {P : ℕ[X]} {f : ℚ → ℚ} :
    f ∈ polyFamily P ↔ ∃ q : ℚ, 0 < q ∧ f = fun x ↦ q * (toRatPoly P).eval x := Iff.rfl

theorem eval_pos_of_pos {P : ℕ[X]} (hP : P ≠ 0) {x : ℕ} (hx : 0 < x) :
    0 < P.eval x := by
  rw [eval_eq_sum_range]
  have hle : P.natDegree ∈ Finset.range (P.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hterm : 0 < P.coeff P.natDegree * x ^ P.natDegree :=
    Nat.mul_pos (Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP)) (Nat.pow_pos hx)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun i ↦ P.coeff i * x ^ i) (fun _ _ ↦ Nat.zero_le _) hle)

theorem eval_lt_eval_of_lt {P : ℕ[X]} (hdeg : 0 < P.natDegree) {t a : ℕ} (hta : t < a) :
    P.eval t < P.eval a := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  rw [eval_eq_sum_range, eval_eq_sum_range]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_)
    ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hta.le i)
  · exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hta hdeg.ne')
      (Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP))

theorem eval_le_eval_of_le {P : ℕ[X]} {t a : ℕ} (hta : t ≤ a) :
    P.eval t ≤ P.eval a := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hta i)

theorem eval_le_mul_pow {P : ℕ[X]} {a : ℕ} (ha : 1 ≤ a) :
    P.eval a ≤ P.eval 1 * a ^ P.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : P.coeff i * 1 ^ i = P.coeff i := by simp
  rw [h1]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha hi_le)

end PolynomialFamilies

section Visibility

/-- Visibility of `(a, b)` in the positive integer lattice along the curve family of `P`. -/
def IsPolyVisible (P : ℕ[X]) (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ ∃ f ∈ polyFamily P,
    f (a : ℚ) = (b : ℚ) ∧ ∀ t b' : ℕ, 0 < t → t < a → 0 < b' → f (t : ℚ) ≠ (b' : ℚ)

theorem isPolyVisible_def (P : ℕ[X]) (a b : ℕ) :
    IsPolyVisible P a b =
      (0 < a ∧ 0 < b ∧ ∃ f ∈ polyFamily P,
        f (a : ℚ) = (b : ℚ) ∧
          ∀ t b' : ℕ, 0 < t → t < a → 0 < b' → f (t : ℚ) ≠ (b' : ℚ)) := rfl

/-- Set of all `P`-visible positive integer lattice points `(a, b)`. -/
def visibleSet (P : ℕ[X]) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | IsPolyVisible P p.1 p.2}

theorem visibleSet_def (P : ℕ[X]) : visibleSet P = {p : ℕ × ℕ | IsPolyVisible P p.1 p.2} := rfl

@[simp]
theorem mem_visibleSet_iff {P : ℕ[X]} {p : ℕ × ℕ} :
    p ∈ visibleSet P ↔ IsPolyVisible P p.1 p.2 := Iff.rfl

/-- Set of all `mathcal{F}(p, q)`-visible positive integer lattice points for `p x^2 + q x`. -/
noncomputable def quadraticVisibleSet (p q : ℕ) : Set (ℕ × ℕ) :=
  visibleSet (quadraticPoly p q)

theorem quadraticVisibleSet_def (p q : ℕ) :
    quadraticVisibleSet p q = visibleSet (quadraticPoly p q) := rfl

@[simp]
theorem mem_quadraticVisibleSet_iff {p q : ℕ} {z : ℕ × ℕ} :
    z ∈ quadraticVisibleSet p q ↔ IsPolyVisible (quadraticPoly p q) z.1 z.2 := Iff.rfl

/-- Transformed-slope criterion for polynomial visibility (`main.tex:294–298`). -/
theorem isPolyVisible_iff_slope_ne {P : ℕ[X]} (hP : P ≠ 0) (a b : ℕ) :
    IsPolyVisible P a b ↔
      0 < a ∧ 0 < b ∧
        ∀ a' b' : ℕ, 0 < a' → a' < a → 0 < b' →
          (b' : ℚ) / ((P.eval a' : ℕ) : ℚ) ≠ (b : ℚ) / ((P.eval a : ℕ) : ℚ) := by
  constructor
  · rintro ⟨ha, hb, f, ⟨q, hq, rfl⟩, hfa, hno⟩
    refine ⟨ha, hb, fun a' b' ha' hlt hb' hdiv ↦ hno a' b' ha' hlt hb' ?_⟩
    have hPa : ((P.eval a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eval_pos_of_pos hP ha).ne'
    have hPa' : ((P.eval a' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eval_pos_of_pos hP ha').ne'
    simp only [toRatPoly_eval] at hfa ⊢
    have hq_eq : q = (b : ℚ) / ((P.eval a : ℕ) : ℚ) := (eq_div_iff hPa).mpr hfa
    rw [hq_eq, ← hdiv, div_mul_cancel₀ _ hPa']
  · rintro ⟨ha, hb, hslope⟩
    have hPa_pos : (0 : ℚ) < ((P.eval a : ℕ) : ℚ) := Nat.cast_pos.mpr (eval_pos_of_pos hP ha)
    refine ⟨ha, hb, fun x ↦ ((b : ℚ) / ((P.eval a : ℕ) : ℚ)) * (toRatPoly P).eval x,
      ⟨(b : ℚ) / ((P.eval a : ℕ) : ℚ), div_pos (Nat.cast_pos.mpr hb) hPa_pos, rfl⟩, ?_, ?_⟩
    · simp only [toRatPoly_eval]
      exact div_mul_cancel₀ _ hPa_pos.ne'
    · intro t b' ht hta hb' heq
      have hPt_ne : ((P.eval t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eval_pos_of_pos hP ht).ne'
      simp only [toRatPoly_eval] at heq
      exact hslope t b' ht hta hb' ((div_eq_iff hPt_ne).mpr heq.symm)

/-- Integrality criterion for polynomial visibility (`main.tex:299–302`). -/
theorem isPolyVisible_iff_not_rat_int {P : ℕ[X]} (hP : P ≠ 0) (a b : ℕ) :
    IsPolyVisible P a b ↔
      0 < a ∧ 0 < b ∧
        ∀ t : ℕ, 0 < t → t < a →
          ¬ ∃ m : ℤ, ((b * P.eval t : ℕ) : ℚ) / ((P.eval a : ℕ) : ℚ) = m := by
  rw [isPolyVisible_iff_slope_ne hP]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ⟨fun h t ht hta ⟨m, hm⟩ ↦ ?_,
    fun h t b' ht hta hb' hdiv ↦ h t ht hta ⟨(b' : ℤ), ?_⟩⟩
  · have hPa_pos : (0 : ℚ) < ((P.eval a : ℕ) : ℚ) := Nat.cast_pos.mpr (eval_pos_of_pos hP ha)
    have hPt_pos : (0 : ℚ) < ((P.eval t : ℕ) : ℚ) := Nat.cast_pos.mpr (eval_pos_of_pos hP ht)
    have hm_pos : 0 < m := by
      have hm_rat : (0 : ℚ) < (m : ℚ) := by
        rw [← hm]
        exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos hb (eval_pos_of_pos hP ht))) hPa_pos
      exact_mod_cast hm_rat
    refine h t m.toNat ht hta (by omega) ?_
    have hcast : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
    rw [hcast, ← hm, div_eq_div_iff hPt_pos.ne' hPa_pos.ne']
    push_cast
    rw [div_mul_cancel₀ _ hPa_pos.ne']
  · have hPa_ne : ((P.eval a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eval_pos_of_pos hP ha).ne'
    have hPt_ne : ((P.eval t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eval_pos_of_pos hP ht).ne'
    rw [div_eq_iff hPa_ne]
    have hmul := (div_eq_div_iff hPt_ne hPa_ne).mp hdiv
    push_cast at hmul ⊢
    linarith

/-- Divisibility criterion for polynomial visibility over `ℕ`. -/
theorem isPolyVisible_iff_not_dvd {P : ℕ[X]} (hP : P ≠ 0) (a b : ℕ) :
    IsPolyVisible P a b ↔
      0 < a ∧ 0 < b ∧ ∀ t : ℕ, 0 < t → t < a → ¬ (P.eval a ∣ b * P.eval t) := by
  rw [isPolyVisible_iff_not_rat_int hP]
  refine and_congr_right fun ha ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ not_congr ?_
  have hPa_pos : 0 < P.eval a := eval_pos_of_pos hP ha
  have hPa_ne : ((P.eval a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hPa_pos.ne'
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : 0 ≤ m := by
      have hm_rat : (0 : ℚ) ≤ (m : ℚ) := hm ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast hm_rat
    refine ⟨m.toNat, ?_⟩
    have hm_cast : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    have hq : ((b * P.eval t : ℕ) : ℚ) = ((P.eval a * m.toNat : ℕ) : ℚ) := by
      have hm' := (div_eq_iff hPa_ne).mp hm
      rw [Nat.cast_mul, Nat.cast_mul, hm_cast]
      push_cast at hm'
      linarith
    exact_mod_cast hq
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [div_eq_iff hPa_ne]
    exact_mod_cast (hk.trans (mul_comm _ _))

@[simp]
theorem isPolyVisible_one_left {P : ℕ[X]} (hP : P ≠ 0) {b : ℕ} (hb : 0 < b) :
    IsPolyVisible P 1 b := by
  rw [isPolyVisible_iff_not_dvd hP]
  exact ⟨Nat.one_pos, hb, fun t ht hlt ↦ by omega⟩

end Visibility

section Density

/-- The `N × N` positive integer grid box `{(a, b) | 1 ≤ a, b ≤ N}`. -/
def gridBox (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 N ×ˢ Finset.Icc 1 N

theorem gridBox_def (N : ℕ) : gridBox N = Finset.Icc 1 N ×ˢ Finset.Icc 1 N := rfl

@[simp]
theorem mem_gridBox_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ gridBox N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := by
  simp [gridBox_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Number of elements of `S ⊆ ℕ × ℕ` in the `N × N` grid box `gridBox N`. -/
noncomputable def polyCount (S : Set (ℕ × ℕ)) (N : ℕ) : ℕ := by
  classical
  exact ((gridBox N).filter (· ∈ S)).card

theorem polyCount_def (S : Set (ℕ × ℕ)) (N : ℕ) :
    polyCount S N = by classical exact ((gridBox N).filter (· ∈ S)).card := rfl

theorem polyCount_le_sq (S : Set (ℕ × ℕ)) (N : ℕ) : polyCount S N ≤ N ^ 2 := by
  classical
  calc ((gridBox N).filter (· ∈ S)).card
      ≤ (gridBox N).card := Finset.card_filter_le _ _
    _ = N ^ 2 := by
        rw [gridBox_def, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]

theorem polyCount_mono {S T : Set (ℕ × ℕ)} (hST : S ⊆ T) (N : ℕ) :
    polyCount S N ≤ polyCount T N := by
  classical
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hST hp.2⟩

theorem polyCount_eq_sum_filter (S : Set (ℕ × ℕ)) (N : ℕ) [∀ a b, Decidable ((a, b) ∈ S)] :
    polyCount S N =
      ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter fun b ↦ (a, b) ∈ S).card := by
  classical
  rw [polyCount_def, gridBox_def]
  simp only [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    split_ifs <;> simp_all

/-- Predicate asserting that `S ⊆ ℕ × ℕ` has asymptotic box density `d`. -/
def HasPolyDensity (S : Set (ℕ × ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (polyCount S N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 d)

theorem hasPolyDensity_def (S : Set (ℕ × ℕ)) (d : ℝ) :
    HasPolyDensity S d =
      Filter.Tendsto (fun N : ℕ ↦ (polyCount S N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 d) := rfl

theorem hasPolyDensity_unique {S : Set (ℕ × ℕ)} {d₁ d₂ : ℝ}
    (h₁ : HasPolyDensity S d₁) (h₂ : HasPolyDensity S d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Asymptotic box density of `S ⊆ ℕ × ℕ` (well-defined when `HasPolyDensity S d` holds). -/
noncomputable def polyDensity (S : Set (ℕ × ℕ)) : ℝ :=
  limUnder atTop fun N : ℕ ↦ (polyCount S N : ℝ) / (N : ℝ) ^ 2

theorem polyDensity_def (S : Set (ℕ × ℕ)) :
    polyDensity S = limUnder atTop fun N : ℕ ↦ (polyCount S N : ℝ) / (N : ℝ) ^ 2 := rfl

theorem HasPolyDensity.polyDensity_eq {S : Set (ℕ × ℕ)} {d : ℝ} (h : HasPolyDensity S d) :
    polyDensity S = d :=
  h.limUnder_eq

end Density

section GcdAndLcmCriteria

/-- Polynomial gcd condition `gcd_P(a, b) = gcd(P(a), b)` (Definition 3.1). -/
def polyGcd (P : ℕ[X]) (a b : ℕ) : ℕ :=
  Nat.gcd (P.eval a) b

theorem polyGcd_def (P : ℕ[X]) (a b : ℕ) : polyGcd P a b = Nat.gcd (P.eval a) b := rfl

theorem polyGcd_eq_sSup {P : ℕ[X]} {a b : ℕ} (hab : P.eval a ≠ 0 ∨ b ≠ 0) :
    polyGcd P a b = sSup {d : ℕ | d ∣ P.eval a ∧ d ∣ b} := by
  have hne : {d : ℕ | d ∣ P.eval a ∧ d ∣ b}.Nonempty := ⟨1, one_dvd _, one_dvd _⟩
  have hbdd : BddAbove {d : ℕ | d ∣ P.eval a ∧ d ∣ b} := by
    rcases hab with hPa | hb
    · exact ⟨P.eval a, fun d hd ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hPa) hd.1⟩
    · exact ⟨b, fun d hd ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd.2⟩
  refine le_antisymm ?_ ?_
  · exact le_csSup hbdd ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  · exact csSup_le hne fun d hd ↦
      Nat.le_of_dvd (Nat.gcd_pos_iff.mpr (hab.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero))
        (Nat.dvd_gcd hd.1 hd.2)

/-- Individual denominator `d_t = P(a) / gcd(P(a), P(t))` in Definition 3.5. -/
def lcmStep (P : ℕ[X]) (a t : ℕ) : ℕ :=
  P.eval a / Nat.gcd (P.eval a) (P.eval t)

theorem lcmStep_def (P : ℕ[X]) (a t : ℕ) :
    lcmStep P a t = P.eval a / Nat.gcd (P.eval a) (P.eval t) := rfl

theorem lcmStep_dvd_eval (P : ℕ[X]) (a t : ℕ) :
    lcmStep P a t ∣ P.eval a :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem lcmStep_pos {P : ℕ[X]} {a t : ℕ} (ha : 0 < P.eval a) :
    0 < lcmStep P a t := by
  rw [lcmStep_def]
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ ha)

theorem one_lt_lcmStep {P : ℕ[X]} {a t : ℕ} (ht : 0 < P.eval t) (hlt : P.eval t < P.eval a) :
    1 < lcmStep P a t := by
  have hg : Nat.gcd (P.eval a) (P.eval t) ≤ P.eval t :=
    Nat.le_of_dvd ht (Nat.gcd_dvd_right _ _)
  have hg_lt : Nat.gcd (P.eval a) (P.eval t) < P.eval a := lt_of_le_of_lt hg hlt
  have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (P.eval a) (P.eval t))
  rw [lcmStep_def]
  by_contra hle
  have hle1 : P.eval a / Nat.gcd (P.eval a) (P.eval t) ≤ 1 := by omega
  nlinarith

/-- LCM visibility modulus `L_P(a) = lcm {d_t : 1 ≤ t < a}` (Definition 3.5). -/
def lcmCrit (P : ℕ[X]) (a : ℕ) : ℕ :=
  (Finset.Ico 1 a).lcm (lcmStep P a)

theorem lcmCrit_def (P : ℕ[X]) (a : ℕ) :
    lcmCrit P a = (Finset.Ico 1 a).lcm (lcmStep P a) := rfl

@[simp]
theorem lcmCrit_zero (P : ℕ[X]) : lcmCrit P 0 = 1 := by
  simp [lcmCrit_def]

@[simp]
theorem lcmCrit_one (P : ℕ[X]) : lcmCrit P 1 = 1 := by
  simp [lcmCrit_def]

theorem lcmStep_dvd_lcmCrit {P : ℕ[X]} {a t : ℕ} (ht : 1 ≤ t) (hta : t < a) :
    lcmStep P a t ∣ lcmCrit P a :=
  Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨ht, hta⟩)

theorem lcmCrit_dvd_eval (P : ℕ[X]) (a : ℕ) :
    lcmCrit P a ∣ P.eval a := by
  rw [lcmCrit_def]
  exact Finset.lcm_dvd fun t _ ↦ lcmStep_dvd_eval P a t

theorem lcmCrit_pos {P : ℕ[X]} {a : ℕ} (hPa : 0 < P.eval a) :
    0 < lcmCrit P a :=
  Nat.pos_of_dvd_of_pos (lcmCrit_dvd_eval P a) hPa

theorem prime_dvd_lcmStep_iff {P : ℕ[X]} {a t p : ℕ} (hp : p.Prime)
    (ha : 0 < P.eval a) (ht : 0 < P.eval t) :
    p ∣ lcmStep P a t ↔ padicValNat p (P.eval t) < padicValNat p (P.eval a) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [lcmStep_def, Nat.padicValNat_def, Nat.padicValNat_def]
  have hdvd : Nat.gcd (P.eval a) (P.eval t) ∣ P.eval a := Nat.gcd_dvd_left _ _
  have hg_pos : 0 < Nat.gcd (P.eval a) (P.eval t) := Nat.gcd_pos_of_pos_left _ ha
  have hdiv_pos : 0 < P.eval a / Nat.gcd (P.eval a) (P.eval t) :=
    Nat.div_pos (Nat.le_of_dvd ha hdvd) hg_pos
  have hval := Nat.multiplicity_div_of_dvd (p := p) hdvd
  have hgcd_val : multiplicity p (Nat.gcd (P.eval a) (P.eval t)) =
      min (multiplicity p (P.eval a)) (multiplicity p (P.eval t)) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one ha.ne').mp
          ((pow_multiplicity_dvd p (Nat.gcd (P.eval a) (P.eval t))).trans
            (Nat.gcd_dvd_left _ _))
      · exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one ht.ne').mp
          ((pow_multiplicity_dvd p (Nat.gcd (P.eval a) (P.eval t))).trans
            (Nat.gcd_dvd_right _ _))
    · have hp_gcd : p ^ min (multiplicity p (P.eval a)) (multiplicity p (P.eval t)) ∣
          Nat.gcd (P.eval a) (P.eval t) :=
        Nat.dvd_gcd
          ((Nat.pow_dvd_pow p (min_le_left _ _)).trans (pow_multiplicity_dvd p (P.eval a)))
          ((Nat.pow_dvd_pow p (min_le_right _ _)).trans (pow_multiplicity_dvd p (P.eval t)))
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hg_pos.ne').mp hp_gcd
  have hlt_iff : 1 ≤ multiplicity p (P.eval a) -
      min (multiplicity p (P.eval a)) (multiplicity p (P.eval t)) ↔
      multiplicity p (P.eval t) < multiplicity p (P.eval a) := by omega
  rw [← hgcd_val, ← hval] at hlt_iff
  rw [← hlt_iff, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hdiv_pos.ne', pow_one]

private lemma prime_dvd_finset_lcm_iff {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) :
    p ∣ s.lcm f ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert x s hxs ih =>
    rw [Finset.lcm_insert]
    have hlcm : GCDMonoid.lcm (f x) (s.lcm f) = Nat.lcm (f x) (s.lcm f) := rfl
    rw [hlcm]
    have hdiv : p ∣ Nat.lcm (f x) (s.lcm f) ↔ p ∣ f x ∨ p ∣ s.lcm f := by
      constructor
      · intro h
        by_contra hnot
        have h1 : Nat.Coprime p (f x) := hp.coprime_iff_not_dvd.mpr fun hd ↦ hnot (Or.inl hd)
        have h2 : Nat.Coprime p (s.lcm f) := hp.coprime_iff_not_dvd.mpr fun hd ↦ hnot (Or.inr hd)
        have hcop : Nat.Coprime p (Nat.lcm (f x) (s.lcm f)) :=
          (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
        exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl h)
      · rintro (h | h)
        · exact h.trans (Nat.dvd_lcm_left _ _)
        · exact h.trans (Nat.dvd_lcm_right _ _)
    rw [hdiv, ih]
    simp

theorem prime_dvd_lcmCrit_iff {P : ℕ[X]} (hP : P ≠ 0) {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    p ∣ lcmCrit P a ↔
      ∃ t ∈ Finset.Ico 1 a, padicValNat p (P.eval t) < padicValNat p (P.eval a) := by
  rw [lcmCrit_def, prime_dvd_finset_lcm_iff _ _ hp]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, ?_⟩⟩
  · have ht_pos : 0 < t := (Finset.mem_Ico.mp ht).1
    exact (prime_dvd_lcmStep_iff hp (eval_pos_of_pos hP ha) (eval_pos_of_pos hP ht_pos)).mp h
  · have ht_pos : 0 < t := (Finset.mem_Ico.mp ht).1
    exact (prime_dvd_lcmStep_iff hp (eval_pos_of_pos hP ha) (eval_pos_of_pos hP ht_pos)).mpr h

/-- Pairs `(a, b)` in the positive quadrant satisfying `Nat.Coprime b (lcmCrit P a)`. -/
def coprimeLcmSet (P : ℕ[X]) : Set (ℕ × ℕ) :=
  {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧ Nat.Coprime q.2 (lcmCrit P q.1)}

theorem coprimeLcmSet_def (P : ℕ[X]) :
    coprimeLcmSet P = {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧ Nat.Coprime q.2 (lcmCrit P q.1)} := rfl

@[simp]
theorem mem_coprimeLcmSet_iff {P : ℕ[X]} {q : ℕ × ℕ} :
    q ∈ coprimeLcmSet P ↔ 0 < q.1 ∧ 0 < q.2 ∧ Nat.Coprime q.2 (lcmCrit P q.1) := Iff.rfl

/-- Counting function `E_P(N)` of pairs `(a, b) ∈ [1, N]^2` with `Nat.Coprime b (lcmCrit P a)`
(`main.tex:435`). -/
noncomputable def eCount (P : ℕ[X]) (N : ℕ) : ℕ :=
  polyCount (coprimeLcmSet P) N

theorem eCount_def (P : ℕ[X]) (N : ℕ) :
    eCount P N = polyCount (coprimeLcmSet P) N := rfl

theorem eCount_eq_sum (P : ℕ[X]) (N : ℕ) :
    eCount P N =
      ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter fun b ↦ Nat.Coprime b (lcmCrit P a)).card := by
  classical
  let instDec : ∀ a b, Decidable ((a, b) ∈ coprimeLcmSet P) := fun a b ↦ inferInstance
  rw [eCount_def, polyCount_eq_sum_filter (S := coprimeLcmSet P) N]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_coprimeLcmSet_iff]
  exact ⟨fun ⟨⟨hb1, hbN⟩, _, _, hcop⟩ ↦ ⟨⟨hb1, hbN⟩, hcop⟩,
    fun ⟨⟨hb1, hbN⟩, hcop⟩ ↦ ⟨⟨hb1, hbN⟩, ha_pos, hb1, hcop⟩⟩

end GcdAndLcmCriteria

end Papers.arxiv_2601_15877
