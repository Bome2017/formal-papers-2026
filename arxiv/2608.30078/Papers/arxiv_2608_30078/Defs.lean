module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.WeylEquidistribution
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.Liouville

/-!
# Core Definitions, Diophantine Bounds, and Character Sums

Foundational definitions and reusable APIs for the formalization of Khalid Younis,
*Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`):

* The additive character `e θ = exp (2πiθ)`, bridging directly to `AddCircle.charExp`.
* Non-Liouville numbers `IsNonLiouville` and equivalence with Mathlib's `¬ Liouville` and
  finiteness of `TauCeti.irrationalityExponent`, together with quantitative lower bounds on
  `‖k β‖_{ℝ/ℤ}` from an upper bound on `TauCeti.irrationalityExponent β`.
* Polynomial predicates (`NonLiouvillePoly`, `NotRatPoly`, `IsRatPoly`, `IsIntValuedPoly`,
  `HasIntClearingDen`) and finite geometric character sums modulo `q`.

## Main declarations

* `Papers.«arxiv-2608.30078».e`: additive exponential character $e(\theta) = e^{2\pi i \theta}$.
* `Papers.«arxiv-2608.30078».IsNonLiouville`: paper definition of non-Liouville real numbers,
  with `isNonLiouville_iff_not_liouville` and
  `exists_addCircle_norm_ge_of_irrationalityExponent_le`.
* `Papers.«arxiv-2608.30078».NonLiouvillePoly`, `NotRatPoly`, `IsRatPoly`, `IsIntValuedPoly`,
  `HasIntClearingDen`.
* `Papers.«arxiv-2608.30078».avg_e_mul_div_eq_ite`: finite orthogonality average modulo `q`.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 1 (Introduction, Notation, lines 73–74, 84, 135–136): `e`, `IsNonLiouville`,
    `NonLiouvillePoly`, `NotRatPoly`, `IsRatPoly`, `IsIntValuedPoly`.
  - Sections 3–7 (Diophantine lower bounds and orthogonality modulo `q`, lines 281, 452, 457,
    513, 615, 917): `exists_addCircle_norm_ge_of_irrationalityExponent_le`,
    `norm_addCircle_div_ge`, `avg_e_mul_div_eq_ite`.
-/

public section

open Filter Polynomial
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Additive Character `e` and Circle Distance Helpers -/

/-- The standard additive character $e(\theta) = e^{2\pi i \theta}$ on $\mathbb{R}$. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Definitional unfolding of `e`. -/
lemma e_def (x : ℝ) : e x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by rfl

/-- Bridge from `e` to `AddCircle.charExp`. -/
theorem e_eq_charExp (x : ℝ) : e x = AddCircle.charExp (x : AddCircle (1 : ℝ)) := by
  rw [e_def, AddCircle.charExp_def]

@[simp]
theorem e_zero : e 0 = 1 := by rw [e_eq_charExp]; simp

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e_def, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem e_neg (x : ℝ) : e (-x) = star (e x) := by
  rw [e_eq_charExp, e_eq_charExp, QuotientAddGroup.mk_neg, AddCircle.charExp_neg]

theorem e_sub (x y : ℝ) : e (x - y) = e x * star (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

theorem e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  have h : ((x + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    change (QuotientAddGroup.mk (x + (k : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by simp⟩
  simp only [e_eq_charExp, h]

@[simp]
theorem e_int (k : ℤ) : e (k : ℝ) = 1 := by
  simpa using e_add_int 0 k

@[simp]
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_charExp, AddCircle.norm_charExp]

theorem re_e (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  rw [e_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
      by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

theorem im_e (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  rw [e_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
      by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

theorem continuous_e : Continuous e := by
  have h : e = fun x : ℝ ↦ AddCircle.charExp (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) :=
    funext fun x ↦ e_eq_charExp x
  rw [h]
  exact AddCircle.continuous_charExp.comp continuous_quotient_mk'

theorem norm_e_sub_one_le (x : ℝ) :
    ‖e x - 1‖ ≤ 2 * Real.pi * ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [e_eq_charExp]
  exact AddCircle.norm_charExp_sub_one_le _

theorem norm_addCircle_le_abs (x : ℝ) : ‖(x : AddCircle (1 : ℝ))‖ ≤ |x| := by
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  simpa using round_le x 0

theorem norm_e_sub_one_le_abs (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| :=
  (norm_e_sub_one_le x).trans
    (mul_le_mul_of_nonneg_left (norm_addCircle_le_abs x) (by positivity))

theorem norm_e_sub_e_le_addCircle (x y : ℝ) :
    ‖e x - e y‖ ≤ 2 * Real.pi * ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le (x - y)

theorem norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| :=
  (norm_e_sub_e_le_addCircle x y).trans
    (mul_le_mul_of_nonneg_left (norm_addCircle_le_abs (x - y)) (by positivity))

/-- For any positive integer `q` and real `x`, `‖x‖_{ℝ/ℤ} / q ≤ ‖x / q‖_{ℝ/ℤ}`. -/
theorem norm_addCircle_div_ge {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    ‖(x : AddCircle (1 : ℝ))‖ / (q : ℝ) ≤ ‖((x / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hq0]
  have hx : (x : AddCircle (1 : ℝ)) = q • ((x / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hq0.ne']
  rw [hx]
  have hnsmul : ‖q • ((x / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (q : ℝ) * ‖((x / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
    simpa [nsmul_eq_mul] using
      norm_nsmul_le (n := q) (a := ((x / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  linarith

/-- Rounding extraction from the circle distance `‖x‖_{ℝ/ℤ}`. -/
theorem exists_int_sub_abs_eq_norm_addCircle (x : ℝ) :
    ∃ a : ℤ, |x - (a : ℝ)| = ‖(x : AddCircle (1 : ℝ))‖ := by
  refine ⟨round x, ?_⟩
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]

/-- Integer scaling inequality `‖(k : ℝ) * x‖_{ℝ/ℤ} ≤ |k| * ‖x‖_{ℝ/ℤ}`. -/
theorem norm_addCircle_int_mul_le (k : ℤ) (x : ℝ) :
    ‖(((k : ℝ) * x : ℝ) : AddCircle (1 : ℝ))‖ ≤ |(k : ℝ)| * ‖(x : AddCircle (1 : ℝ))‖ := by
  have h : (((k : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) = k • (x : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  rw [h]
  have h1 := norm_zsmul_le k (x : AddCircle (1 : ℝ))
  rwa [Int.norm_eq_abs] at h1

/-- Triangle inequality on `ℝ/ℤ` for real numbers. -/
theorem norm_addCircle_add_le (x y : ℝ) :
    ‖((x + y : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ‖(x : AddCircle (1 : ℝ))‖ + ‖(y : AddCircle (1 : ℝ))‖ := by
  rw [QuotientAddGroup.mk_add]
  exact norm_add_le _ _

private lemma norm_addCircle_neg (x : ℝ) :
    ‖((-x : ℝ) : AddCircle (1 : ℝ))‖ = ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [QuotientAddGroup.mk_neg, norm_neg]

theorem norm_addCircle_sub_le (x y : ℝ) :
    ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ‖(x : AddCircle (1 : ℝ))‖ + ‖(y : AddCircle (1 : ℝ))‖ := by
  rw [sub_eq_add_neg]
  exact (norm_addCircle_add_le x (-y)).trans_eq (by rw [norm_addCircle_neg])

theorem norm_addCircle_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖(x : AddCircle (1 : ℝ))‖ = |x| := by
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  have hle : |x - (round x : ℝ)| ≤ |x| := by simpa using round_le x 0
  have hge : |x| ≤ |x - (round x : ℝ)| := by
    by_cases h0 : round x = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        exact_mod_cast Int.one_le_abs h0
      have htri : |(round x : ℝ)| - |x| ≤ |x - (round x : ℝ)| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (round x : ℝ) x
      linarith
  exact le_antisymm hle hge

/-! ### Section 2: Non-Liouville Numbers and Irrationality Exponent Bounds -/

/-- A real number $\beta$ is *non-Liouville* if there exist $m > 0$ and $M \ge 1$ such that
$0 < |\beta - a/q| < m / q^M$ has no integer solutions with $q \ge 1$. -/
def IsNonLiouville (β : ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ M : ℝ, 1 ≤ M ∧
    ∀ (a : ℤ) (q : ℕ), 1 ≤ q → β ≠ (a : ℝ) / q → m / (q : ℝ) ^ M ≤ |β - (a : ℝ) / q|

/-- Definitional unfolding of `IsNonLiouville`. -/
lemma isNonLiouville_def (β : ℝ) :
    IsNonLiouville β =
      (∃ m : ℝ, 0 < m ∧ ∃ M : ℝ, 1 ≤ M ∧
        ∀ (a : ℤ) (q : ℕ), 1 ≤ q → β ≠ (a : ℝ) / q → m / (q : ℝ) ^ M ≤ |β - (a : ℝ) / q|) := by
  rfl

@[simp, grind =]
theorem isNonLiouville_iff (β : ℝ) :
    IsNonLiouville β ↔
      ∃ m : ℝ, 0 < m ∧ ∃ M : ℝ, 1 ≤ M ∧
        ∀ (a : ℤ) (q : ℕ), 1 ≤ q → β ≠ (a : ℝ) / q → m / (q : ℝ) ^ M ≤ |β - (a : ℝ) / q| := by
  exact Iff.rfl

/-- Every rational number is non-Liouville. -/
theorem isNonLiouville_rat (r : ℚ) : IsNonLiouville (r : ℝ) := by
  rw [isNonLiouville_iff]
  refine ⟨1 / (r.den : ℝ), by positivity, 1, le_rfl, fun a q hq hne ↦ ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hnum_ne : r.num * (q : ℤ) - a * (r.den : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [Rat.cast_def]
    have h0R : (r.num : ℝ) * (q : ℝ) - (a : ℝ) * (r.den : ℝ) = 0 := by exact_mod_cast h0
    field_simp [hd0.ne', hq0.ne']
    linarith
  have h1 : (1 : ℝ) ≤ |(r.num * (q : ℤ) - a * (r.den : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum_ne
  have heq : |(r : ℝ) - (a : ℝ) / q| =
      |(r.num * (q : ℤ) - a * (r.den : ℤ) : ℝ)| / ((r.den : ℝ) * (q : ℝ)) := by
    rw [Rat.cast_def, div_sub_div _ _ hd0.ne' hq0.ne', abs_div, abs_of_pos (mul_pos hd0 hq0)]
    congr 1; push_cast; ring_nf
  rw [heq, Real.rpow_one, div_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- `IsNonLiouville β` is equivalent to Mathlib's `¬ Liouville β`. -/
theorem isNonLiouville_iff_not_liouville (β : ℝ) : IsNonLiouville β ↔ ¬ Liouville β := by
  constructor
  · rw [isNonLiouville_iff]
    rintro ⟨m, hm, M, hM, hbound⟩ hL
    obtain ⟨K, hK⟩ := exists_nat_gt (max M (1 / m))
    have hKM : M ≤ (K : ℝ) := le_trans (le_max_left _ _) hK.le
    have hKm : 1 / m < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    obtain ⟨a, b, hb1, hne, hlt⟩ := hL (K + K)
    lift b to ℕ using (by omega : 0 ≤ b)
    have hb2 : 2 ≤ b := by omega
    have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
    have h1 := hbound a b (by omega) (by simpa using hne)
    have h2 : (1 : ℝ) / (b : ℝ) ^ (K + K) ≤ m / (b : ℝ) ^ M := by
      have hpow1 : (b : ℝ) ^ M ≤ (b : ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ b)) hKM
      have hpow2 : (K : ℝ) ≤ (b : ℝ) ^ K := by
        have h2K : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
        calc (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast h2K
          _ ≤ (b : ℝ) ^ K := pow_le_pow_left₀ zero_le_two (by exact_mod_cast hb2) K
      have hmK : 1 ≤ m * (b : ℝ) ^ K := by
        have h1m : 1 / m < (b : ℝ) ^ K := lt_of_lt_of_le hKm hpow2
        exact (div_lt_iff₀ hm).mp h1m |>.le |> fun h ↦ by linarith
      rw [div_le_div_iff₀ (pow_pos hb0 _) (Real.rpow_pos_of_pos hb0 _)]
      rw [one_mul, pow_add]
      calc (b : ℝ) ^ M ≤ (b : ℝ) ^ (K : ℝ) := hpow1
        _ = (b : ℝ) ^ K := Real.rpow_natCast _ _
        _ = 1 * (b : ℝ) ^ K := (one_mul _).symm
        _ ≤ (m * (b : ℝ) ^ K) * (b : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right hmK (by positivity)
        _ = m * ((b : ℝ) ^ K * (b : ℝ) ^ K) := by ring
    have hlt' : |β - (a : ℝ) / (b : ℝ)| < 1 / (b : ℝ) ^ (K + K) := by
      simpa using hlt
    linarith
  · intro hnotL
    by_cases hirr : Irrational β
    · rw [isNonLiouville_iff]
      simp only [Liouville, not_forall, not_exists, not_and, not_lt] at hnotL
      obtain ⟨n, hn⟩ := hnotL
      have hdpos : 0 < ‖(β : AddCircle (1 : ℝ))‖ := by
        by_contra h0
        have h0' : ‖(β : AddCircle (1 : ℝ))‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        obtain ⟨a, ha⟩ := exists_int_sub_abs_eq_norm_addCircle β
        rw [h0', abs_eq_zero, sub_eq_zero] at ha
        exact hirr ⟨a, ha.symm⟩
      refine ⟨min 1 ‖(β : AddCircle (1 : ℝ))‖, lt_min zero_lt_one hdpos, max 1 (n : ℝ),
        le_max_left _ _, fun a q hq hne ↦ ?_⟩
      by_cases hq1 : q = 1
      · subst hq1
        simp only [Nat.cast_one, Real.one_rpow, div_one]
        calc min 1 ‖(β : AddCircle (1 : ℝ))‖
          _ ≤ ‖(β : AddCircle (1 : ℝ))‖ := min_le_right _ _
          _ ≤ |β - (a : ℝ)| := by
              rw [AddCircle.norm_eq]
              simp only [inv_one, one_mul, mul_one]
              exact round_le β a
      · have hq2 : 1 < (q : ℤ) := by omega
        have hbd := hn a (q : ℤ) hq2 (by simpa using hne)
        have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hpow : (q : ℝ) ^ n ≤ (q : ℝ) ^ (max 1 (n : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hqR1 (le_max_right _ _)
        calc min 1 ‖(β : AddCircle (1 : ℝ))‖ / (q : ℝ) ^ (max 1 (n : ℝ))
          _ ≤ 1 / (q : ℝ) ^ (max 1 (n : ℝ)) :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ 1 / (q : ℝ) ^ n :=
              one_div_le_one_div_of_le (pow_pos (by positivity) _) hpow
          _ ≤ |β - (a : ℝ) / (q : ℝ)| := by simpa using hbd
    · rw [Irrational, not_not] at hirr
      obtain ⟨r, rfl⟩ := hirr
      exact isNonLiouville_rat r

/-- `IsNonLiouville β` is equivalent to `TauCeti.irrationalityExponent β ≠ ⊤`. -/
theorem isNonLiouville_iff_irrationalityExponent_ne_top (β : ℝ) :
    IsNonLiouville β ↔ TauCeti.irrationalityExponent β ≠ ⊤ := by
  rw [isNonLiouville_iff_not_liouville, ne_eq, TauCeti.irrationalityExponent_eq_top_iff]

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Every real algebraic number is non-Liouville. -/
theorem isNonLiouville_of_isAlgebraic {β : ℝ} (hβ : IsAlgebraic ℚ β) : IsNonLiouville β := by
  rw [isNonLiouville_iff_not_liouville]
  intro hL
  have htr : Transcendental ℤ β := hL.transcendental
  rw [Transcendental] at htr
  apply htr
  obtain ⟨p, hp0, hp⟩ := hβ
  let D : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (p.coeff i).pos.ne'
  have hmem (i : ℕ) : ∃ z : ℤ, (D : ℚ) * p.coeff i = z := by
    by_cases hi : i ∈ p.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (p.coeff j).den) hi
      refine ⟨(k : ℤ) * (p.coeff i).num, ?_⟩
      dsimp only [D]
      rw [hk, Nat.cast_mul, mul_comm ((p.coeff i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      push_cast; ring
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      exact ⟨0, by simp⟩
  choose c hc using hmem
  let q : Polynomial ℤ := ∑ i ∈ p.support, Polynomial.monomial i (c i)
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * p := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, coeff_finset_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hi h)]
      simpa using (hc i).symm
    · rw [Finset.sum_eq_zero (fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)])]
      simp [Polynomial.notMem_support_iff.mp hi]
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    rw [hq0, Polynomial.map_zero] at hq_map
    have hCD : Polynomial.C (D : ℚ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD0)
    exact hp0 ((mul_eq_zero.mp hq_map.symm).resolve_left hCD)
  · have hqR : q.map (Int.castRingHom ℝ) =
        (q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
      rw [Polynomial.map_map]; congr 1
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change (q.map (Int.castRingHom ℝ)).eval β = 0
    rw [hqR, hq_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul]
    have hp' : (p.map (algebraMap ℚ ℝ)).eval β = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hp
    rw [hp', mul_zero]

/-- Any real number whose square is rational has irrationality exponent at most `2`. -/
theorem irrationalityExponent_le_two_of_sq_rat {β : ℝ} (h : ∃ r : ℚ, β ^ 2 = r) :
    TauCeti.irrationalityExponent β ≤ 2 := by
  by_cases hirr : Irrational β
  · obtain ⟨r, hr⟩ := h
    have haeval : aeval (β : ℂ) (Polynomial.X ^ 2 - Polynomial.C r) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      have hcast : algebraMap ℚ ℂ r = ((r : ℝ) : ℂ) := by simp
      rw [hcast, ← hr]
      push_cast; ring
    have hX2_ne : (Polynomial.X ^ 2 - Polynomial.C r : Polynomial ℚ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
      simp at hc
    have halgC : IsAlgebraic ℚ (β : ℂ) := ⟨Polynomial.X ^ 2 - Polynomial.C r, hX2_ne, haeval⟩
    rw [TauCeti.irrationalityExponent_le_two_iff]
    intro p hp hL
    have hdeg : (minpoly ℚ (β : ℂ)).natDegree ≤ 2 := by
      have hdiv : minpoly ℚ (β : ℂ) ∣ (Polynomial.X ^ 2 - Polynomial.C r) :=
        minpoly.dvd ℚ (β : ℂ) haeval
      calc (minpoly ℚ (β : ℂ)).natDegree
        _ ≤ (Polynomial.X ^ 2 - Polynomial.C r : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_le_of_dvd hdiv hX2_ne
        _ ≤ 2 := by compute_degree!
    have hinf := hL.infinite_setOf_abs_sub_lt_rpow_neg (q := (p + 2) / 2) (by linarith)
    set C0 : ℝ := 2 ^ ((minpoly ℚ (β : ℂ)).natDegree - 1) *
      ((TauCeti.primitiveMinpoly (β : ℂ)).map (Int.castRingHom ℂ)).mahlerMeasure
    have hC0_pos : 0 < C0 := by
      have hprim := TauCeti.primitiveMinpoly_ne_zero (β : ℂ)
      have hmap : ((TauCeti.primitiveMinpoly (β : ℂ)).map (Int.castRingHom ℂ)) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hprim
      exact mul_pos (by positivity) (Polynomial.mahlerMeasure_pos_of_ne_zero hmap)
    have hB : ∃ N : ℕ, ∀ q : ℚ, N ≤ q.den → |β - q| < (q.den : ℝ) ^ (-((p + 2) / 2)) → False := by
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((C0 * (|β| + 2) ^ 2) ^ (2 / (p - 2)))
      refine ⟨max N0 2, fun q hqden hlt ↦ ?_⟩
      have hq1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
      have hqne : (q : ℂ) ≠ (β : ℂ) := by
        intro heq
        exact hirr ⟨q, by exact_mod_cast heq⟩
      have hliouv := IsAlgebraic.inv_le_norm_ratCast_sub halgC hqne
      have hnorm : ‖(q : ℂ) - (β : ℂ)‖ = |β - (q : ℝ)| := by
        rw [show (q : ℂ) - (β : ℂ) = (((q : ℝ) - β : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm] at hliouv
      have hq_abs : |(q : ℝ)| ≤ |β| + 1 := by
        have hlt1 : |β - (q : ℝ)| < 1 :=
          hlt.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith))
        have htri := abs_sub_abs_le_abs_sub (q : ℝ) β
        rw [abs_sub_comm] at htri
        linarith
      have hht : Height.mulHeight₁ q ≤ (|β| + 2) * (q.den : ℝ) := by
        rw [Rat.mulHeight₁_eq_max, Nat.cast_max, max_le_iff]
        refine ⟨?_, ?_⟩
        · have hnum : (q.num.natAbs : ℝ) = |(q : ℝ)| * (q.den : ℝ) := by
            rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den),
              div_mul_cancel₀ _ (by positivity), ← Int.cast_abs, ← Int.natCast_natAbs]
            simp
          rw [hnum]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · nlinarith [abs_nonneg β]
      have hht_pow : Height.mulHeight₁ q ^ (minpoly ℚ (β : ℂ)).natDegree ≤
          ((|β| + 2) * (q.den : ℝ)) ^ 2 := by
        have hht1 : 1 ≤ (|β| + 2) * (q.den : ℝ) := by nlinarith [abs_nonneg β]
        calc Height.mulHeight₁ q ^ (minpoly ℚ (β : ℂ)).natDegree
          _ ≤ ((|β| + 2) * (q.den : ℝ)) ^ (minpoly ℚ (β : ℂ)).natDegree :=
              pow_le_pow_left₀ (by positivity) hht _
          _ ≤ ((|β| + 2) * (q.den : ℝ)) ^ 2 := pow_le_pow_right₀ hht1 hdeg
      have hden_lb : (C0 * ((|β| + 2) * (q.den : ℝ)) ^ 2)⁻¹ ≤ |β - (q : ℝ)| := by
        refine le_trans ?_ hliouv
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hht_pow hC0_pos.le)
      have hcomb : (q.den : ℝ) ^ ((p - 2) / 2) < C0 * (|β| + 2) ^ 2 := by
        have hlt' : (C0 * ((|β| + 2) * (q.den : ℝ)) ^ 2)⁻¹ < (q.den : ℝ) ^ (-((p + 2) / 2)) :=
          lt_of_le_of_lt hden_lb hlt
        have hqpos : (0 : ℝ) < (q.den : ℝ) := by positivity
        rw [Real.rpow_neg hqpos.le,
          inv_lt_inv₀ (by positivity) (Real.rpow_pos_of_pos hqpos _)] at hlt'
        have hexp : (q.den : ℝ) ^ ((p + 2) / 2) =
            (q.den : ℝ) ^ ((p - 2) / 2) * (q.den : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (q.den : ℝ) 2, ← Real.rpow_add hqpos]
          congr 1; push_cast; ring
        rw [hexp, mul_pow, show C0 * ((|β| + 2) ^ 2 * (q.den : ℝ) ^ 2) =
          (C0 * (|β| + 2) ^ 2) * (q.den : ℝ) ^ 2 by ring] at hlt'
        exact lt_of_mul_lt_mul_right hlt' (by positivity)
      have hge : C0 * (|β| + 2) ^ 2 < (q.den : ℝ) ^ ((p - 2) / 2) := by
        have hqN0 : (C0 * (|β| + 2) ^ 2) ^ (2 / (p - 2)) < (q.den : ℝ) :=
          lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left _ _) hqden)
        have hexp_pos : 0 < (p - 2) / 2 := by linarith
        have hrpow := Real.rpow_lt_rpow (by positivity) hqN0 hexp_pos
        rwa [← Real.rpow_mul (by positivity),
          show (2 / (p - 2)) * ((p - 2) / 2) = 1 by field_simp, Real.rpow_one] at hrpow
      linarith
    obtain ⟨N, hN⟩ := hB
    obtain ⟨q, hq_lt, hq_den⟩ := TauCeti.exists_le_den_of_infinite hinf N
    exact hN q hq_den hq_lt
  · rw [Irrational, not_not] at hirr
    obtain ⟨r, rfl⟩ := hirr
    rw [TauCeti.irrationalityExponent_ratCast]
    exact one_le_two

/-- Every real number whose square is rational is non-Liouville. -/
theorem isNonLiouville_of_sq_rat {β : ℝ} (h : ∃ r : ℚ, β ^ 2 = r) : IsNonLiouville β := by
  rw [isNonLiouville_iff_irrationalityExponent_ne_top]
  exact ne_of_lt ((irrationalityExponent_le_two_of_sq_rat h).trans_lt ENNReal.ofNat_lt_top)

/-- Quantitative lower bound on `‖k β‖_{ℝ/ℤ}` from an upper bound on
`TauCeti.irrationalityExponent β`: for any `M > μ` where `irrationalityExponent β ≤ μ`,
there exists `c > 0` such that `c / |k|^(M - 1) ≤ ‖k β‖_{ℝ/ℤ}` for all `k ∈ ℤ \ {0}`. -/
theorem exists_addCircle_norm_ge_of_irrationalityExponent_le {β μ M : ℝ}
    (hβ : Irrational β) (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hM : μ < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℤ, k ≠ 0 →
      c / |(k : ℝ)| ^ (M - 1) ≤ ‖(((k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ := by
  have h2le : (2 : ℝ≥0∞) ≤ TauCeti.irrationalityExponent β :=
    (TauCeti.two_le_irrationalityExponent_iff β).mpr hβ
  have hμ_ge2 : 2 ≤ μ := by
    have h2' : ENNReal.ofReal 2 ≤ ENNReal.ofReal μ := by
      simpa using h2le.trans hμ
    exact (ENNReal.ofReal_le_ofReal_iff (by
      by_contra hneg
      have h0 : ENNReal.ofReal μ = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)
      rw [h0] at h2'
      norm_num at h2')).mp h2'
  have hnotL : ¬ LiouvilleWith M β := by
    intro hL
    have hle := (TauCeti.le_irrationalityExponent_of_liouvilleWith hL).trans hμ
    exact not_le_of_gt hM ((ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle)
  have hnot_freq :
      ¬ ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, β ≠ (m : ℝ) / n ∧ |β - (m : ℝ) / n| < 1 / (n : ℝ) ^ M :=
    fun hf ↦ hnotL ⟨1, hf⟩
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
  obtain ⟨N₀, hN₀⟩ := hnot_freq
  let S : Finset ℕ := Finset.Icc 1 (max N₀ 1)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (M - 1) * ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖
  have hf_pos (n : ℕ) (hn : n ∈ S) : 0 < f n := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdist_pos : 0 < ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ := by
      by_contra h0
      have h0' : ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ = 0 :=
        le_antisymm (not_lt.mp h0) (norm_nonneg _)
      obtain ⟨a, ha⟩ := exists_int_sub_abs_eq_norm_addCircle ((n : ℝ) * β)
      rw [h0', abs_eq_zero, sub_eq_zero] at ha
      exact hβ ⟨(a : ℚ) / (n : ℚ), by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hn0]; linarith⟩
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hdist_pos
  obtain ⟨n_min, hn_min_mem, hn_min⟩ := S.exists_min_image f hS_ne
  refine ⟨min 1 (f n_min), lt_min zero_lt_one (hf_pos n_min hn_min_mem), fun k hk ↦ ?_⟩
  let n : ℕ := k.natAbs
  have hn1 : 1 ≤ n := Int.natAbs_pos.mpr hk
  have hn_cast : |(k : ℝ)| = (n : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  have hdist_eq : ‖(((k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ =
      ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ := by
    rcases Int.natAbs_eq k with hpos | hneg
    · have hk_eq : (k : ℝ) = (n : ℝ) := by
        calc (k : ℝ) = ((n : ℤ) : ℝ) := congrArg ((↑) : ℤ → ℝ) hpos
          _ = (n : ℝ) := Int.cast_natCast n
      rw [hk_eq]
    · have hk_eq : (k : ℝ) = -(n : ℝ) := by
        calc (k : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) := congrArg ((↑) : ℤ → ℝ) hneg
          _ = -(n : ℝ) := by simp
      rw [hk_eq, neg_mul, norm_addCircle_neg]
  rw [hn_cast, hdist_eq, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  by_cases hnS : n ≤ max N₀ 1
  · have hmem : n ∈ S := Finset.mem_Icc.mpr ⟨hn1, hnS⟩
    calc min 1 (f n_min) ≤ f n_min := min_le_right _ _
      _ ≤ f n := hn_min n hmem
      _ = ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ * (n : ℝ) ^ (M - 1) := mul_comm _ _
  · have hn_ge : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_not_ge hnS)
    obtain ⟨a, ha⟩ := exists_int_sub_abs_eq_norm_addCircle ((n : ℝ) * β)
    have hnot := hN₀ n hn_ge
    push Not at hnot
    have hne : β ≠ (a : ℝ) / (n : ℝ) :=
      fun heq ↦ hβ ⟨(a : ℚ) / (n : ℚ), by push_cast; exact heq.symm⟩
    have hge : 1 / (n : ℝ) ^ M ≤ |β - (a : ℝ) / (n : ℝ)| := hnot a hne
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (n : ℝ) * (1 / (n : ℝ) ^ M) ≤ (n : ℝ) * |β - (a : ℝ) / (n : ℝ)| :=
      mul_le_mul_of_nonneg_left hge hn_pos.le
    have hlhs : (n : ℝ) * (1 / (n : ℝ) ^ M) = 1 / (n : ℝ) ^ (M - 1) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos M).ne']
    have hrhs : (n : ℝ) * |β - (a : ℝ) / (n : ℝ)| = |(n : ℝ) * β - (a : ℝ)| := by
      calc (n : ℝ) * |β - (a : ℝ) / (n : ℝ)|
        _ = |(n : ℝ)| * |β - (a : ℝ) / (n : ℝ)| := by rw [abs_of_pos hn_pos]
        _ = |(n : ℝ) * (β - (a : ℝ) / (n : ℝ))| := (abs_mul _ _).symm
        _ = |(n : ℝ) * β - (a : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne']
    have hmul : 1 / (n : ℝ) ^ (M - 1) ≤ ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ := by
      linarith
    have hmul' : (1 : ℝ) ≤ ‖(((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ * (n : ℝ) ^ (M - 1) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hmul
    exact (min_le_left _ _).trans hmul'

/-- Every non-Liouville real number admits a finite upper bound `μ ≥ 2` on its irrationality
exponent. -/
theorem exists_irrationalityExponent_le_of_not_liouville {β : ℝ} (hβ : ¬ Liouville β) :
    ∃ μ : ℝ, 2 ≤ μ ∧ TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ := by
  have hne : TauCeti.irrationalityExponent β ≠ ⊤ := by
    rwa [ne_eq, TauCeti.irrationalityExponent_eq_top_iff]
  refine ⟨max 2 (TauCeti.irrationalityExponent β).toReal, le_max_left _ _, ?_⟩
  calc TauCeti.irrationalityExponent β
    _ = ENNReal.ofReal (TauCeti.irrationalityExponent β).toReal := (ENNReal.ofReal_toReal hne).symm
    _ ≤ ENNReal.ofReal (max 2 (TauCeti.irrationalityExponent β).toReal) :=
        ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ### Section 3: Polynomial Predicates and Integer-Valued Rational Polynomials -/

/-- A real polynomial belongs to `L'[n]` iff every coefficient is non-Liouville. -/
def NonLiouvillePoly (R : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, ¬ Liouville (R.coeff k)

lemma nonLiouvillePoly_def (R : Polynomial ℝ) :
    NonLiouvillePoly R = ∀ k : ℕ, ¬ Liouville (R.coeff k) := by rfl

@[simp, grind =]
theorem nonLiouvillePoly_iff (R : Polynomial ℝ) :
    NonLiouvillePoly R ↔ ∀ k : ℕ, ¬ Liouville (R.coeff k) := by exact Iff.rfl

/-- A real polynomial belongs to `ℚ[n]` iff it is the cast of a rational polynomial. -/
def IsRatPoly (R : Polynomial ℝ) : Prop :=
  ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℝ) = R

lemma isRatPoly_def (R : Polynomial ℝ) :
    IsRatPoly R = ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℝ) = R := by rfl

@[simp, grind =]
theorem isRatPoly_iff (R : Polynomial ℝ) :
    IsRatPoly R ↔ ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℝ) = R := by exact Iff.rfl

theorem isRatPoly_iff_forall_rat_coeff (R : Polynomial ℝ) :
    IsRatPoly R ↔ ∀ k : ℕ, ∃ r : ℚ, R.coeff k = (r : ℝ) := by
  rw [isRatPoly_iff]
  constructor
  · rintro ⟨q, rfl⟩ k
    exact ⟨q.coeff k, by simp⟩
  · intro h
    choose r hr using h
    refine ⟨∑ k ∈ R.support, Polynomial.monomial k (r k), ?_⟩
    ext k
    rw [Polynomial.coeff_map, coeff_finset_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ R.support
    · rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h' ↦ absurd hk h')]
      simpa using (hr k).symm
    · rw [Finset.sum_eq_zero (fun j hj ↦ by simp [show j ≠ k from fun h' ↦ hk (h' ▸ hj)])]
      simp [Polynomial.notMem_support_iff.mp hk]

/-- A real polynomial is not in `ℚ[n]`. -/
def NotRatPoly (R : Polynomial ℝ) : Prop := ¬ IsRatPoly R

lemma notRatPoly_def (R : Polynomial ℝ) : NotRatPoly R = ¬ IsRatPoly R := by rfl

@[simp, grind =]
theorem notRatPoly_iff (R : Polynomial ℝ) : NotRatPoly R ↔ ¬ IsRatPoly R := by exact Iff.rfl

theorem notRatPoly_iff_exists_irrational_coeff (R : Polynomial ℝ) :
    NotRatPoly R ↔ ∃ k : ℕ, Irrational (R.coeff k) := by
  rw [notRatPoly_iff, isRatPoly_iff_forall_rat_coeff]
  push Not
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun ⟨r, hr⟩ ↦ hk r hr.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun r hr ↦ hk ⟨r, hr.symm⟩⟩

/-- Every rational polynomial has non-Liouville coefficients. -/
theorem IsRatPoly.nonLiouvillePoly {R : Polynomial ℝ} (h : IsRatPoly R) : NonLiouvillePoly R := by
  rw [isRatPoly_iff_forall_rat_coeff] at h
  rw [nonLiouvillePoly_iff]
  intro k
  obtain ⟨r, hr⟩ := h k
  rw [hr, ← isNonLiouville_iff_not_liouville]
  exact isNonLiouville_rat r

/-- A rational polynomial `P ∈ ℚ[X]` is integer-valued (`P : ℤ → ℤ`). -/
def IsIntValuedPoly (P : Polynomial ℚ) : Prop :=
  ∀ n : ℤ, ∃ m : ℤ, P.eval (n : ℚ) = (m : ℚ)

lemma isIntValuedPoly_def (P : Polynomial ℚ) :
    IsIntValuedPoly P = ∀ n : ℤ, ∃ m : ℤ, P.eval (n : ℚ) = (m : ℚ) := by rfl

@[simp, grind =]
theorem isIntValuedPoly_iff (P : Polynomial ℚ) :
    IsIntValuedPoly P ↔ ∀ n : ℤ, ∃ m : ℤ, P.eval (n : ℚ) = (m : ℚ) := by exact Iff.rfl

/-- The integer value of an integer-valued rational polynomial `P : ℤ → ℤ` at `n : ℤ`. -/
noncomputable def intValPoly (P : Polynomial ℚ) (hP : IsIntValuedPoly P) (n : ℤ) : ℤ :=
  Classical.choose (hP n)

@[simp]
theorem intValPoly_cast_rat {P : Polynomial ℚ} (hP : IsIntValuedPoly P) (n : ℤ) :
    (intValPoly P hP n : ℚ) = P.eval (n : ℚ) :=
  (Classical.choose_spec (hP n)).symm

@[simp]
theorem intValPoly_cast_real {P : Polynomial ℚ} (hP : IsIntValuedPoly P) (n : ℤ) :
    (intValPoly P hP n : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  have h1 : ((intValPoly P hP n : ℚ) : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) :=
    congrArg ((↑) : ℚ → ℝ) (intValPoly_cast_rat hP n)
  rw [show (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) by
    rw [show (n : ℝ) = algebraMap ℚ ℝ (n : ℚ) by simp, Polynomial.eval_map_algebraMap]
    simp [Polynomial.aeval_def]]
  simpa only [Rat.cast_intCast] using h1

/-- Positive integer `h` clears denominators of `P ∈ ℚ[X]`, i.e. `h P ∈ ℤ[X]`. -/
def HasIntClearingDen (h : ℕ) (P : Polynomial ℚ) : Prop :=
  1 ≤ h ∧ ∀ k : ℕ, ∃ m : ℤ, (h : ℚ) * P.coeff k = (m : ℚ)

lemma hasIntClearingDen_def (h : ℕ) (P : Polynomial ℚ) :
    HasIntClearingDen h P =
      (1 ≤ h ∧ ∀ k : ℕ, ∃ m : ℤ, (h : ℚ) * P.coeff k = (m : ℚ)) := by rfl

@[simp, grind =]
theorem hasIntClearingDen_iff (h : ℕ) (P : Polynomial ℚ) :
    HasIntClearingDen h P ↔
      1 ≤ h ∧ ∀ k : ℕ, ∃ m : ℤ, (h : ℚ) * P.coeff k = (m : ℚ) := by exact Iff.rfl

/-- Every rational polynomial admits a positive integer clearing denominator `h ≥ 1`. -/
theorem exists_hasIntClearingDen (P : Polynomial ℚ) : ∃ h : ℕ, HasIntClearingDen h P := by
  let h : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (P.coeff i).pos.ne'
  refine ⟨h, Nat.one_le_iff_ne_zero.mpr hh0, fun k ↦ ?_⟩
  by_cases hk : k ∈ P.support
  · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun i ↦ (P.coeff i).den) hk
    refine ⟨(r : ℤ) * (P.coeff k).num, ?_⟩
    dsimp only [h]
    rw [hr, Nat.cast_mul, mul_comm ((P.coeff k).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    push_cast; ring
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
    exact ⟨0, by simp⟩

/-- If `h P ∈ ℤ[X]` and `q ≥ 1`, then `P(n + hq) / q ≡ P(n) / q (mod 1)`. -/
theorem exists_int_sub_div_of_hasIntClearingDen {h q : ℕ} {P : Polynomial ℚ}
    (hh : HasIntClearingDen h P) (hq : 1 ≤ q) (n : ℤ) :
    ∃ m : ℤ,
      ((P.map (algebraMap ℚ ℝ)).eval ((n + (h * q : ℕ) : ℤ) : ℝ) -
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) / (q : ℝ) = (m : ℝ) := by
  choose c hc using hh.2
  have hdiff_rat : ∃ m : ℤ,
      P.eval ((n + (h * q : ℕ) : ℤ) : ℚ) - P.eval (n : ℚ) = (m : ℚ) * (q : ℚ) := by
    have hpow (k : ℕ) : ∃ d : ℤ,
        ((n + (h * q : ℕ) : ℤ) : ℚ) ^ k - (n : ℚ) ^ k = (d : ℚ) * (h : ℚ) * (q : ℚ) := by
      have hdiv : ((h * q : ℕ) : ℤ) ∣ (n + (h * q : ℕ) : ℤ) ^ k - n ^ k := by
        simpa using sub_dvd_pow_sub_pow (n + ((h * q : ℕ) : ℤ)) n k
      obtain ⟨d, hd⟩ := hdiv
      refine ⟨d, ?_⟩
      have hdQ : (((n + (h * q : ℕ) : ℤ) : ℚ) ^ k - (n : ℚ) ^ k) =
          (((h * q : ℕ) : ℤ) : ℚ) * (d : ℚ) := by exact_mod_cast hd
      rw [hdQ]; push_cast; ring
    choose d hd using hpow
    refine ⟨∑ k ∈ P.support, c k * d k, ?_⟩
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      ← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, hd k, show P.coeff k * ((d k : ℚ) * (h : ℚ) * (q : ℚ)) =
      ((h : ℚ) * P.coeff k) * (d k : ℚ) * (q : ℚ) by ring, hc k]
    push_cast; ring
  obtain ⟨m, hm⟩ := hdiff_rat
  refine ⟨m, ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmR : ((P.eval ((n + (h * q : ℕ) : ℤ) : ℚ) - P.eval (n : ℚ) : ℚ) : ℝ) =
      (m : ℝ) * (q : ℝ) := by exact_mod_cast hm
  have heval (z : ℤ) : (P.map (algebraMap ℚ ℝ)).eval (z : ℝ) = ((P.eval (z : ℚ) : ℚ) : ℝ) := by
    rw [show (z : ℝ) = algebraMap ℚ ℝ (z : ℚ) by simp, Polynomial.eval_map_algebraMap]
    simp [Polynomial.aeval_def]
  rw [heval, heval]
  rw [show ((P.eval ((n + (h * q : ℕ) : ℤ) : ℚ) : ℚ) : ℝ) - ((P.eval (n : ℚ) : ℚ) : ℝ) =
    ((P.eval ((n + (h * q : ℕ) : ℤ) : ℚ) - P.eval (n : ℚ) : ℚ) : ℝ) by push_cast; rfl,
    hmR, mul_div_cancel_right₀ _ hq0]

private lemma le_fold_max_init {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private lemma apply_le_fold_max {ι : Type*} {s : Finset ι} {b : ℝ} {f : ι → ℝ}
    {a : ι} (ha : a ∈ s) : f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Upper bound `μ ≥ 2` on the irrationality exponents of all coefficients of `R ∈ L'[n]`. -/
theorem exists_poly_irrationalityExponent_bound {R : Polynomial ℝ} (hR : NonLiouvillePoly R) :
    ∃ μ : ℝ, 2 ≤ μ ∧ ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ := by
  have hall (k : ℕ) : ∃ μ : ℝ, 2 ≤ μ ∧
      TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ :=
    exists_irrationalityExponent_le_of_not_liouville (hR k)
  choose μf hμf2 hμfle using hall
  let μ : ℝ := R.support.fold max 2 μf
  refine ⟨μ, le_fold_max_init R.support 2 μf, fun k ↦ ?_⟩
  by_cases hk : k ∈ R.support
  · exact (hμfle k).trans (ENNReal.ofReal_le_ofReal (apply_le_fold_max hk))
  · rw [Polynomial.notMem_support_iff.mp hk, show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp,
      TauCeti.irrationalityExponent_ratCast]
    have h2 : (2 : ℝ) ≤ μ := le_fold_max_init R.support 2 μf
    exact (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 by norm_num).trans (ENNReal.ofReal_le_ofReal h2)

/-! ### Section 4: Finite Orthogonality Character Sum Modulo `q` -/

/-- Orthogonality of additive characters modulo `q ≥ 1`:
`q⁻¹ ∑_{m = 0}^{q - 1} e(a m / q) = 1` if `q ∣ a`, and `0` otherwise. -/
theorem avg_e_mul_div_eq_ite {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ((q : ℂ)⁻¹) * ∑ m ∈ Finset.range q, e ((a : ℝ) * (m : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ a then 1 else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqR0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm (m : ℕ) : e (((q : ℤ) * k : ℤ) * (m : ℝ) / (q : ℝ)) = 1 := by
      have : (((q : ℤ) * k : ℤ) : ℝ) * (m : ℝ) / (q : ℝ) = ((k * (m : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hqR0]
      rw [this, e_int]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hq0]
  · set ω : ℂ := e ((a : ℝ) / (q : ℝ))
    have hω_pow (m : ℕ) : e ((a : ℝ) * (m : ℝ) / (q : ℝ)) = ω ^ m := by
      rw [show (a : ℝ) * (m : ℝ) / (q : ℝ) = (m : ℝ) * ((a : ℝ) / (q : ℝ)) by ring]
      simp only [e_def, ω, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      dsimp only [ω] at h1
      rw [e_eq_charExp] at h1
      have h0 : (((a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have hbd := AddCircle.four_mul_norm_le_norm_one_sub_charExp
          (((a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))
        rw [h1, sub_self, norm_zero] at hbd
        exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
      change (QuotientAddGroup.mk ((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) = 0 at h0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
      obtain ⟨k, hk⟩ := h0
      simp only [zsmul_eq_mul, mul_one] at hk
      have ha : (a : ℝ) = (q : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hqR0).mp hk.symm
        linarith
      exact hdvd ⟨k, by exact_mod_cast ha⟩
    have hω_q : ω ^ q = 1 := by
      rw [← hω_pow q, show (a : ℝ) * (q : ℝ) / (q : ℝ) = (a : ℝ) by field_simp [hqR0], e_int]
    simp_rw [hω_pow]
    rw [geom_sum_eq hω_ne_one, hω_q, sub_self, zero_div, mul_zero]

end Papers.arxiv_2608_30078
