module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2609_14064.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Genuine-carrier counterexamples demonstrating the exact boundary failures and typographical errors
identified in Kochrekar and Garge, *Matrices over non-commutative rings as sums of fifth and seventh
powers* (`arXiv:2609.14064`), together with joint non-vacuity checks over the strictly
non-commutative upper-triangular ring `Matrix.upperTriangularSubring (Fin 2) ℤ`.

## Main declarations

* `congMod3Subring`, `congMod3Subring_def`, `mem_congMod3Subring` — congruence subring
  `{(a, b) ∈ ℤ × ℤ | 3 ∣ a - b}` used for positive-coprime counterexamples.
* `upperTriSubring_noncomm`, `upperTriSubring_congMod3_noncomm` — strict non-commutativity
  witnesses for `Matrix.upperTriangularSubring (Fin 2) ℤ` and
  `Matrix.upperTriangularSubring (Fin 2) congMod3Subring`.
* `erratum_subgrouplem_int`, `erratum_subgrouplem_ut2` — refutation of `T_{p, n}` being an
  additive subgroup at `p = 2, n = 1` over `ℤ` and `Matrix.upperTriangularSubring (Fin 2) ℤ`.
* `erratum_coprimecor_int`, `erratum_coprimecor_ut2_int`, `erratum_coprimecor_pos_congMod3`,
  `erratum_coprimecor_pos_ut2` — refutation of the coprime-multiplier corollary at `p = 2, n = 1`,
  both with negative coprime integers over `ℤ` and `UT_2(ℤ)` and with positive coprime integers
  `(2, 3)` over `congMod3Subring` and `UT_2(congMod3Subring)`.
* `erratum_l7_deg_le_one_obstruction` — mod-2 obstruction proving `7 * X` in `ℤ[X]` cannot be a
  `ℤ`-linear combination of traces of `7`-th powers of `2 × 2` matrices with entries of
  degree `≤ 1`.
* `erratum_r52_formula_counterexample` — non-commutative `UT_2(ℤ)` witness refuting
  `C(x, x, x, z, y)` and confirming the corrected `C(x, x, x, y, z)` in `tr(A^5)`.
* `erratum_t74_sign_counterexample` — explicit `M_4(ℤ)` witness refuting the sign pattern
  `M₁⁷ + M₂⁷ - M₃⁷ - M₄⁷` (`LHS = 56 ≠ 0 = RHS`) and confirming `-M₁⁷ + M₂⁷ + M₃⁷ - M₄⁷`
  (`0 = 0`).
* `nonvacuity_matrix_ut2` — joint non-vacuity checks over `M_n(UT_2(ℤ))` for `2 ≤ n ≤ 4` and
  `k ∈ {5, 7}`.

## Source correspondence

* `waring-noncomm-final.tex` Lemma `\label{subgrouplem}` (lines 175–184), Corollary
  `\label{coprimecor}` (lines 185–188), Remark `\label{r52}` (lines 196–231), Lemma `\label{l7}`
  prose note (lines 392–396), and Theorem `\label{t74}` proof (lines 473–508).
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

section GenuineCarriers

private lemma isUpperTriangular_of_two {R : Type*} [Zero R] (a b c : R) :
    (Matrix.of ![![a, b], ![0, c]]).IsUpperTriangular := by
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp at hji ⊢

private def mkUT2 {R : Type*} [Ring R] (a b c : R) :
    Matrix.upperTriangularSubring (Fin 2) R :=
  ⟨Matrix.of ![![a, b], ![0, c]],
    Matrix.mem_upperTriangularSubring.mpr (isUpperTriangular_of_two a b c)⟩

private def ut2TopLeftHom (R : Type*) [Ring R] :
    Matrix.upperTriangularSubring (Fin 2) R →+* R where
  toFun M := M.1 0 0
  map_one' := rfl
  map_mul' A B := by
    change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
    have hB10 : B.1 1 0 = 0 :=
      (Matrix.mem_upperTriangularSubring.mp B.2) (by decide : (0 : Fin 2) < 1)
    rw [Matrix.mul_apply, Fin.sum_univ_two, hB10, mul_zero, add_zero]
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem tracePowerSubmonoid_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {n k : ℕ} (hk : k ≠ 0) {r : R} (hr : r ∈ tracePowerSubmonoid R n k) :
    f r ∈ tracePowerSubmonoid S n k := by
  rw [mem_tracePowerSubmonoid_iff_exists_sum hk] at hr ⊢
  rcases hr with ⟨m, M, hm, rfl⟩
  refine ⟨m, fun i ↦ (M i).map f, hm, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]

/-- The `2 × 2` upper-triangular integer matrix ring is strictly non-commutative. -/
theorem upperTriSubring_noncomm :
    ∃ x y : Matrix.upperTriangularSubring (Fin 2) ℤ, x * y ≠ y * x := by
  refine ⟨mkUT2 1 0 0, mkUT2 0 1 0, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix.upperTriangularSubring (Fin 2) ℤ ↦ M.1 0 1) h
  have hmul : (mkUT2 (1 : ℤ) 0 0 * mkUT2 0 1 0).1 0 1 = 1 := by
    simp [mkUT2]
  have hmul' : (mkUT2 (0 : ℤ) 1 0 * mkUT2 1 0 0).1 0 1 = 0 := by
    simp [mkUT2]
  omega

/-- Subring of `ℤ × ℤ` consisting of integer pairs `(a, b)` satisfying `3 ∣ a - b`. -/
def congMod3Subring : Subring (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | 3 ∣ p.1 - p.2}
  zero_mem' := ⟨0, rfl⟩
  one_mem' := ⟨0, rfl⟩
  add_mem' {a b} ha hb := by
    have h : (a.1 + b.1) - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) := by omega
    change 3 ∣ (a.1 + b.1) - (a.2 + b.2)
    rw [h]
    exact dvd_add ha hb
  neg_mem' {a} ha := by
    have h : (-a.1) - (-a.2) = -(a.1 - a.2) := by omega
    change 3 ∣ (-a.1) - (-a.2)
    rw [h]
    exact dvd_neg.mpr ha
  mul_mem' {a b} ha hb := by
    have h : a.1 * b.1 - a.2 * b.2 = (a.1 - a.2) * b.1 + a.2 * (b.1 - b.2) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    change 3 ∣ a.1 * b.1 - a.2 * b.2
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_left ha b.1) (dvd_mul_of_dvd_right hb a.2)

theorem congMod3Subring_def :
    (congMod3Subring : Set (ℤ × ℤ)) = {p | 3 ∣ p.1 - p.2} := by rfl

@[simp, grind =]
theorem mem_congMod3Subring {p : ℤ × ℤ} :
    p ∈ congMod3Subring ↔ 3 ∣ p.1 - p.2 := by rfl

/-- The `2 × 2` upper-triangular matrix ring over `congMod3Subring` is strictly
non-commutative. -/
theorem upperTriSubring_congMod3_noncomm :
    ∃ x y : Matrix.upperTriangularSubring (Fin 2) congMod3Subring, x * y ≠ y * x := by
  refine ⟨mkUT2 1 0 0, mkUT2 0 1 0, fun h ↦ ?_⟩
  have h01 := congrArg
    (fun M : Matrix.upperTriangularSubring (Fin 2) congMod3Subring ↦ (M.1 0 1).1.1) h
  have hmul : (mkUT2 (1 : congMod3Subring) 0 0 * mkUT2 0 1 0).1 0 1 = 1 := by
    simp [mkUT2]
  have hmul' : (mkUT2 (0 : congMod3Subring) 1 0 * mkUT2 1 0 0).1 0 1 = 0 := by
    simp [mkUT2]
  rw [hmul, hmul'] at h01
  simp at h01

end GenuineCarriers

section SubgroupAndCoprimeCounterexamples

private theorem nonneg_of_mem_tracePowerSubmonoid_one_two_int {z : ℤ}
    (hz : z ∈ tracePowerSubmonoid ℤ 1 2) : 0 ≤ z := by
  rw [mem_tracePowerSubmonoid_iff_exists_sum (by decide : 2 ≠ 0)] at hz
  rcases hz with ⟨m, M, _, rfl⟩
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.trace_fin_one, sq, Matrix.mul_apply, Fin.sum_univ_one]
  exact mul_self_nonneg (M i 0 0)

/-- Over `ℤ` at `p = 2, n = 1`, `1 ∈ T_{2, 1}` while `-1 ∉ T_{2, 1}`, so `T_{2, 1}` is not an
additive subgroup. -/
theorem erratum_subgrouplem_int :
    (1 : ℤ) ∈ tracePowerSubmonoid ℤ 1 2 ∧ (-1 : ℤ) ∉ tracePowerSubmonoid ℤ 1 2 := by
  constructor
  · have h1 : (((1 : Matrix (Fin 1) (Fin 1) ℤ) ^ 2).trace) = 1 := by simp
    rw [← h1]
    exact trace_pow_mem_tracePowerSubmonoid 1 2 1
  · intro hneg
    have hnn := nonneg_of_mem_tracePowerSubmonoid_one_two_int hneg
    omega

/-- Over the strictly non-commutative ring `Matrix.upperTriangularSubring (Fin 2) ℤ` at
`p = 2, n = 1`, `1 ∈ T_{2, 1}` while `-1 ∉ T_{2, 1}`. -/
theorem erratum_subgrouplem_ut2 :
    (1 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∈
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 ∧
      (-1 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∉
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 := by
  constructor
  · have h1 :
        (((1 : Matrix (Fin 1) (Fin 1) (Matrix.upperTriangularSubring (Fin 2) ℤ)) ^ 2).trace) =
          1 := by simp
    rw [← h1]
    exact trace_pow_mem_tracePowerSubmonoid 1 2 1
  · intro hneg
    have hmap := tracePowerSubmonoid_map (ut2TopLeftHom ℤ) (by decide : 2 ≠ 0) hneg
    have hval : ut2TopLeftHom ℤ (-1) = (-1 : ℤ) := by
      rw [map_neg, map_one]
    rw [hval] at hmap
    exact erratum_subgrouplem_int.2 hmap

private theorem two_mem_tracePowerSubmonoid_one_two_int :
    (2 : ℤ) ∈ tracePowerSubmonoid ℤ 1 2 := by
  have h1 := erratum_subgrouplem_int.1
  simpa using (tracePowerSubmonoid ℤ 1 2).add_mem h1 h1

private theorem three_mem_tracePowerSubmonoid_one_two_int :
    (3 : ℤ) ∈ tracePowerSubmonoid ℤ 1 2 := by
  have h1 := erratum_subgrouplem_int.1
  have h2 := two_mem_tracePowerSubmonoid_one_two_int
  simpa using (tracePowerSubmonoid ℤ 1 2).add_mem h2 h1

/-- Counterexample to the coprime-multiplier corollary over `ℤ` at `p = 2, n = 1` with negative
coprime integers `u = -2, v = -3` and `a = -1`. -/
theorem erratum_coprimecor_int :
    IsCoprime (-2 : ℤ) (-3) ∧
      (-2 : ℤ) • (-1 : ℤ) ∈ tracePowerSubmonoid ℤ 1 2 ∧
      (-3 : ℤ) • (-1 : ℤ) ∈ tracePowerSubmonoid ℤ 1 2 ∧
      (-1 : ℤ) ∉ tracePowerSubmonoid ℤ 1 2 := by
  refine ⟨⟨1, -1, by norm_num⟩, ?_, ?_, erratum_subgrouplem_int.2⟩
  · simpa using two_mem_tracePowerSubmonoid_one_two_int
  · simpa using three_mem_tracePowerSubmonoid_one_two_int

/-- Counterexample to the coprime-multiplier corollary over the non-commutative ring
`Matrix.upperTriangularSubring (Fin 2) ℤ` at `p = 2, n = 1` with `u = -2, v = -3`. -/
theorem erratum_coprimecor_ut2_int :
    IsCoprime (-2 : ℤ) (-3) ∧
      (-2 : ℤ) • (-1 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∈
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 ∧
      (-3 : ℤ) • (-1 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∈
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 ∧
      (-1 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∉
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 := by
  have h1 := erratum_subgrouplem_ut2.1
  have h2 : (2 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∈
      tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 := by
    simpa [one_add_one_eq_two] using
      (tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2).add_mem h1 h1
  have h3 : (3 : Matrix.upperTriangularSubring (Fin 2) ℤ) ∈
      tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2 := by
    have h21 : (2 : Matrix.upperTriangularSubring (Fin 2) ℤ) + 1 = 3 := by norm_num
    simpa [h21] using
      (tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) 1 2).add_mem h2 h1
  refine ⟨⟨1, -1, by norm_num⟩, ?_, ?_, erratum_subgrouplem_ut2.2⟩
  · simpa using h2
  · simpa using h3

private theorem sq_mem_tracePower_one_two {R : Type*} [Ring R] (x : R) :
    x ^ 2 ∈ tracePowerSubmonoid R 1 2 := by
  have h : (((Matrix.of fun (_ _ : Fin 1) ↦ x) ^ 2).trace) = x ^ 2 := by
    rw [Matrix.trace_fin_one, sq, Matrix.mul_apply, Fin.sum_univ_one]
    simp [sq]
  rw [← h]
  exact trace_pow_mem_tracePowerSubmonoid 1 2 (Matrix.of fun _ _ ↦ x)

private theorem not_mem_congMod3_one_seven (a : congMod3Subring) (ha : a.1 = (1, 7)) :
    a ∉ tracePowerSubmonoid congMod3Subring 1 2 := by
  intro hmem
  rw [mem_tracePowerSubmonoid_iff_exists_sum (by decide : 2 ≠ 0)] at hmem
  rcases hmem with ⟨m, f, _, hsum⟩
  let x : Fin m → ℤ := fun i ↦ (f i 0 0).1.1
  let y : Fin m → ℤ := fun i ↦ (f i 0 0).1.2
  have hdvd : ∀ i : Fin m, 3 ∣ x i - y i := fun i ↦
    mem_congMod3Subring.mp (f i 0 0).2
  have hval : a.1 = ∑ i : Fin m, ((f i 0 0).1.1 ^ 2, (f i 0 0).1.2 ^ 2) := by
    have hcoe := congrArg (fun z : congMod3Subring ↦ congMod3Subring.subtype z) hsum
    change a.1 = congMod3Subring.subtype (∑ i : Fin m, ((f i) ^ 2).trace) at hcoe
    rw [map_sum] at hcoe
    refine hcoe.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Matrix.trace_fin_one, sq, Matrix.mul_apply, Fin.sum_univ_one]
    ext <;> simp [sq]
  have hx : ∑ i : Fin m, x i ^ 2 = 1 := by
    have h1 := congrArg Prod.fst hval
    rw [ha, Prod.fst_sum] at h1
    exact h1.symm
  have hy : ∑ i : Fin m, y i ^ 2 = 7 := by
    have h2 := congrArg Prod.snd hval
    rw [ha, Prod.snd_sum] at h2
    exact h2.symm
  have hex : ∃ i₀ : Fin m, x i₀ ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin m, x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  rcases hex with ⟨i₀, hi₀⟩
  have hi₀_le : x i₀ ^ 2 ≤ 1 := by
    rw [← hx]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀)
  have hi₀_pos : 0 < x i₀ ^ 2 := lt_of_le_of_ne (sq_nonneg (x i₀)) (Ne.symm hi₀)
  have hi₀_eq : x i₀ ^ 2 = 1 := by omega
  have herase : ∑ j ∈ Finset.univ.erase i₀, x j ^ 2 = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ i₀)
    omega
  have hxj : ∀ j, j ≠ i₀ → x j = 0 := by
    intro j hj
    have hj_sq : x j ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k)).mp
      herase j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp hj_sq
  have hyj : ∀ j, j ≠ i₀ → y j ^ 2 = 0 := by
    intro j hj
    have h3 : 3 ∣ y j := by
      have hsub := hdvd j
      rw [hxj j hj, zero_sub, dvd_neg] at hsub
      exact hsub
    have h9 : (9 : ℤ) ∣ y j ^ 2 := by
      rcases h3 with ⟨k, hk⟩
      exact ⟨k ^ 2, by rw [hk]; ring⟩
    have hy_nonneg : 0 ≤ y j ^ 2 := sq_nonneg (y j)
    have hy_le : y j ^ 2 ≤ 7 := by
      rw [← hy]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) (Finset.mem_univ j)
    rcases h9 with ⟨q, hq⟩
    omega
  have hyi₀ : y i₀ ^ 2 = 7 := by
    rw [← hy]
    symm
    exact Finset.sum_eq_single i₀ (fun j _ hj ↦ hyj j hj) (fun h ↦ (h (Finset.mem_univ i₀)).elim)
  rcases le_or_gt (y i₀) 2 with h1 | h1
  · rcases le_or_gt (-2) (y i₀) with h2 | h2
    · interval_cases hval_y : y i₀ <;> simp_all
    · have h3 : 3 ≤ -y i₀ := by omega
      have h9 : 9 ≤ (-y i₀) * (-y i₀) := mul_le_mul h3 h3 (by omega) (by omega)
      have hsq : (-y i₀) * (-y i₀) = y i₀ ^ 2 := by ring
      omega
  · have h3 : 3 ≤ y i₀ := by omega
    have h9 : 9 ≤ y i₀ * y i₀ := mul_le_mul h3 h3 (by omega) (by omega)
    have hsq : y i₀ * y i₀ = y i₀ ^ 2 := by ring
    omega

/-- Positive-multiplier counterexample to `coprimecor` over the commutative ring
`congMod3Subring`: with `u = 2, v = 3` and `a = (1, 7)`, `2 • a ∈ T_{2, 1}` and
`3 • a ∈ T_{2, 1}`, yet `a ∉ T_{2, 1}`. -/
theorem erratum_coprimecor_pos_congMod3 :
    ∃ a : congMod3Subring, a.1 = (1, 7) ∧ IsCoprime (2 : ℤ) 3 ∧
      (2 : ℤ) • a ∈ tracePowerSubmonoid congMod3Subring 1 2 ∧
      (3 : ℤ) • a ∈ tracePowerSubmonoid congMod3Subring 1 2 ∧
      a ∉ tracePowerSubmonoid congMod3Subring 1 2 := by
  let a : congMod3Subring := ⟨(1, 7), ⟨-2, rfl⟩⟩
  let x₁ : congMod3Subring := ⟨(1, 1), ⟨0, rfl⟩⟩
  let x₂ : congMod3Subring := ⟨(-1, 2), ⟨-1, rfl⟩⟩
  let x₃ : congMod3Subring := ⟨(0, 3), ⟨-1, rfl⟩⟩
  let y₁ : congMod3Subring := ⟨(1, 4), ⟨-1, rfl⟩⟩
  let y₂ : congMod3Subring := ⟨(1, 1), ⟨0, rfl⟩⟩
  let y₃ : congMod3Subring := ⟨(1, -2), ⟨1, rfl⟩⟩
  have h2 : (2 : ℤ) • a = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
    rw [two_zsmul]
    apply Subtype.ext
    apply Prod.ext <;> norm_num [a, x₁, x₂, x₃, sq]
  have h3 : (3 : ℤ) • a = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 := by
    rw [show (3 : ℤ) • a = a + a + a by
      rw [show (3 : ℤ) = 2 + 1 from rfl, add_zsmul, two_zsmul, one_zsmul]]
    apply Subtype.ext
    apply Prod.ext <;> norm_num [a, y₁, y₂, y₃, sq]
  refine ⟨a, rfl, ⟨-1, 1, by norm_num⟩, ?_, ?_, not_mem_congMod3_one_seven a rfl⟩
  · rw [h2]
    exact (tracePowerSubmonoid congMod3Subring 1 2).add_mem
      ((tracePowerSubmonoid congMod3Subring 1 2).add_mem
        (sq_mem_tracePower_one_two x₁) (sq_mem_tracePower_one_two x₂))
      (sq_mem_tracePower_one_two x₃)
  · rw [h3]
    exact (tracePowerSubmonoid congMod3Subring 1 2).add_mem
      ((tracePowerSubmonoid congMod3Subring 1 2).add_mem
        (sq_mem_tracePower_one_two y₁) (sq_mem_tracePower_one_two y₂))
      (sq_mem_tracePower_one_two y₃)

/-- Positive-multiplier counterexample to `coprimecor` over the strictly non-commutative ring
`Matrix.upperTriangularSubring (Fin 2) congMod3Subring` with `u = 2, v = 3`. -/
theorem erratum_coprimecor_pos_ut2 :
    ∃ A : Matrix.upperTriangularSubring (Fin 2) congMod3Subring,
      A.1.map Subtype.val = Matrix.diagonal (fun _ ↦ (1, 7)) ∧ IsCoprime (2 : ℤ) 3 ∧
      (2 : ℤ) • A ∈
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) congMod3Subring) 1 2 ∧
      (3 : ℤ) • A ∈
        tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) congMod3Subring) 1 2 ∧
      A ∉ tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) congMod3Subring) 1 2 := by
  let a : congMod3Subring := ⟨(1, 7), ⟨-2, rfl⟩⟩
  let A : Matrix.upperTriangularSubring (Fin 2) congMod3Subring := mkUT2 a 0 a
  let x₁ : Matrix.upperTriangularSubring (Fin 2) congMod3Subring :=
    mkUT2 ⟨(1, 1), ⟨0, rfl⟩⟩ 0 ⟨(1, 1), ⟨0, rfl⟩⟩
  let x₂ : Matrix.upperTriangularSubring (Fin 2) congMod3Subring :=
    mkUT2 ⟨(-1, 2), ⟨-1, rfl⟩⟩ 0 ⟨(-1, 2), ⟨-1, rfl⟩⟩
  let x₃ : Matrix.upperTriangularSubring (Fin 2) congMod3Subring :=
    mkUT2 ⟨(0, 3), ⟨-1, rfl⟩⟩ 0 ⟨(0, 3), ⟨-1, rfl⟩⟩
  let y₁ : Matrix.upperTriangularSubring (Fin 2) congMod3Subring :=
    mkUT2 ⟨(1, 4), ⟨-1, rfl⟩⟩ 0 ⟨(1, 4), ⟨-1, rfl⟩⟩
  let y₂ : Matrix.upperTriangularSubring (Fin 2) congMod3Subring :=
    mkUT2 ⟨(1, 1), ⟨0, rfl⟩⟩ 0 ⟨(1, 1), ⟨0, rfl⟩⟩
  let y₃ : Matrix.upperTriangularSubring (Fin 2) congMod3Subring :=
    mkUT2 ⟨(1, -2), ⟨1, rfl⟩⟩ 0 ⟨(1, -2), ⟨1, rfl⟩⟩
  have hdiag : A.1.map Subtype.val = Matrix.diagonal (fun _ ↦ (1, 7)) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, mkUT2, a]
  have h2 : (2 : ℤ) • A = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
    rw [two_zsmul]
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Subtype.ext <;> apply Prod.ext <;>
      simp [A, x₁, x₂, x₃, mkUT2, a, sq]
  have h3 : (3 : ℤ) • A = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 := by
    rw [show (3 : ℤ) • A = A + A + A by
      rw [show (3 : ℤ) = 2 + 1 from rfl, add_zsmul, two_zsmul, one_zsmul]]
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Subtype.ext <;> apply Prod.ext <;>
      simp [A, y₁, y₂, y₃, mkUT2, a, sq]
  refine ⟨A, hdiag, ⟨-1, 1, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [h2]
    exact (tracePowerSubmonoid _ 1 2).add_mem
      ((tracePowerSubmonoid _ 1 2).add_mem
        (sq_mem_tracePower_one_two x₁) (sq_mem_tracePower_one_two x₂))
      (sq_mem_tracePower_one_two x₃)
  · rw [h3]
    exact (tracePowerSubmonoid _ 1 2).add_mem
      ((tracePowerSubmonoid _ 1 2).add_mem
        (sq_mem_tracePower_one_two y₁) (sq_mem_tracePower_one_two y₂))
      (sq_mem_tracePower_one_two y₃)
  · intro hmem
    have hmap := tracePowerSubmonoid_map (ut2TopLeftHom congMod3Subring) (by decide : 2 ≠ 0) hmem
    have hval : ut2TopLeftHom congMod3Subring A = a := rfl
    rw [hval] at hmap
    exact not_mem_congMod3_one_seven a rfl hmap

end SubgroupAndCoprimeCounterexamples

section L7Obstruction

private theorem zmod2_matrix_pow_seven_trace (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (A ^ 7).trace = A.trace := by
  have h : ∀ a b c d : ZMod 2,
      ((Matrix.of ![![a, b], ![c, d]]) ^ 7).trace = (Matrix.of ![![a, b], ![c, d]]).trace := by
    decide
  have hA : A = Matrix.of ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA]
  exact h (A 0 0) (A 0 1) (A 1 0) (A 1 1)

private theorem poly_eq_C_add_C_mul_X_of_natDegree_le_one {R : Type*} [Semiring R]
    {p : Polynomial R} (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp
      | succ k =>
          have hcoeff : p.coeff (k + 2) = 0 :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp (k + 2) (by omega)
          simp [hcoeff]

private theorem coeff_mul_linear_succ {R : Type*} [Semiring R] (p : Polynomial R) (k : ℕ)
    (hp : p.natDegree ≤ k) (u v : R) :
    (p * (Polynomial.C u + Polynomial.C v * Polynomial.X)).coeff (k + 1) = p.coeff k * v := by
  have hp1 : p.coeff (k + 1) = 0 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp (k + 1) (by omega)
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hp1, zero_mul, zero_add,
    ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]

private theorem pow_entry_natDegree_le_and_coeff {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) (Polynomial R))
    (hdeg : ∀ r s, (B r s).natDegree ≤ 1) :
    ∀ k : ℕ, ∀ r s,
      ((B ^ k) r s).natDegree ≤ k ∧
      ((B ^ k) r s).coeff k =
        ((Matrix.of fun i j ↦ (B i j).coeff 1) ^ k) r s := by
  intro k
  let B₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ (B i j).coeff 1
  induction k with
  | zero =>
      intro r s
      fin_cases r <;> fin_cases s <;> simp
  | succ k ih =>
      intro r s
      have hmul : (B ^ (k + 1)) r s = ∑ t : Fin 2, (B ^ k) r t * B t s := by
        rw [pow_succ, Matrix.mul_apply]
      have hterm_deg : ∀ t : Fin 2, ((B ^ k) r t * B t s).natDegree ≤ k + 1 := fun t ↦
        (Polynomial.natDegree_mul_le).trans (add_le_add (ih r t).1 (hdeg t s))
      have hdeg_sum : ((B ^ (k + 1)) r s).natDegree ≤ k + 1 := by
        rw [hmul, Fin.sum_univ_two]
        exact Polynomial.natDegree_add_le_of_degree_le (hterm_deg 0) (hterm_deg 1)
      have hcoeff_sum : ((B ^ (k + 1)) r s).coeff (k + 1) = (B₁ ^ (k + 1)) r s := by
        rw [hmul, Fin.sum_univ_two, Polynomial.coeff_add]
        have hc : ∀ t : Fin 2,
            ((B ^ k) r t * B t s).coeff (k + 1) = (B₁ ^ k) r t * B₁ t s := by
          intro t
          conv_lhs => rw [poly_eq_C_add_C_mul_X_of_natDegree_le_one (hdeg t s)]
          rw [coeff_mul_linear_succ _ k (ih r t).1, (ih r t).2]
          simp [B₁]
        rw [hc 0, hc 1, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      exact ⟨hdeg_sum, hcoeff_sum⟩

private theorem zmod2_linear_matrix_pow_seven_invariant
    (M : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) (hdeg : ∀ r s, (M r s).natDegree ≤ 1) :
    let φ : Polynomial ℤ →+* Polynomial (ZMod 2) := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    let q := φ ((M ^ 7).trace)
    q.eval 1 - q.eval 0 - q.coeff 7 = 0 := by
  intro φ q
  let B : Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 2)) := M.map φ
  have hBdeg : ∀ r s, (B r s).natDegree ≤ 1 := fun r s ↦
    Polynomial.natDegree_map_le.trans (hdeg r s)
  have hq : q = (B ^ 7).trace := by
    dsimp [q, B]
    rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  let B₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ (B i j).coeff 0
  let B₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ (B i j).coeff 1
  have hev0 : (B ^ 7).trace.eval 0 = (B₀ ^ 7).trace := by
    have hmap : B.map (Polynomial.evalRingHom (0 : ZMod 2)) = B₀ := by
      ext i j
      simp [B₀, Polynomial.coeff_zero_eq_eval_zero]
    rw [← Polynomial.coe_evalRingHom, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply,
      map_pow, RingHom.mapMatrix_apply, hmap]
  have hev1 : (B ^ 7).trace.eval 1 = ((B₀ + B₁) ^ 7).trace := by
    have hmap : B.map (Polynomial.evalRingHom (1 : ZMod 2)) = B₀ + B₁ := by
      ext i j
      have hlin := poly_eq_C_add_C_mul_X_of_natDegree_le_one (hBdeg i j)
      have heval := congrArg (Polynomial.eval (1 : ZMod 2)) hlin
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_one] at heval
      simpa [B₀, B₁] using heval
    rw [← Polynomial.coe_evalRingHom, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply,
      map_pow, RingHom.mapMatrix_apply, hmap]
  have hcoeff7 : (B ^ 7).trace.coeff 7 = (B₁ ^ 7).trace := by
    rw [Matrix.trace_fin_two, Polynomial.coeff_add]
    have h0 := (pow_entry_natDegree_le_and_coeff B hBdeg 7 0 0).2
    have h1 := (pow_entry_natDegree_le_and_coeff B hBdeg 7 1 1).2
    rw [h0, h1, Matrix.trace_fin_two]
  rw [hq, hev1, hev0, hcoeff7, zmod2_matrix_pow_seven_trace (B₀ + B₁),
    zmod2_matrix_pow_seven_trace B₀, zmod2_matrix_pow_seven_trace B₁, Matrix.trace_add]
  ring

/-- Mod-2 degree obstruction refuting the prose claim at Lemma `\label{l7}`: `7 * X` in `ℤ[X]`
cannot be represented as any `ℤ`-linear combination of traces of `7`-th powers of `2 × 2` matrices
over `ℤ[X]` whose entries all have degree at most `1`. -/
theorem erratum_l7_deg_le_one_obstruction {m : ℕ} (c : Fin m → ℤ)
    (M : Fin m → Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
    (hdeg : ∀ i r s, (M i r s).natDegree ≤ 1) :
    ∑ i : Fin m, c i • ((M i ^ 7).trace) ≠ 7 • Polynomial.X := by
  intro heq
  let φ : Polynomial ℤ →+* Polynomial (ZMod 2) := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  let L : Polynomial (ZMod 2) →+ ZMod 2 :=
    { toFun := fun p ↦ p.eval 1 - p.eval 0 - p.coeff 7
      map_zero' := by simp
      map_add' := fun p q ↦ by
        simp only [Polynomial.eval_add, Polynomial.coeff_add]
        ring }
  have hφ := congrArg (fun p ↦ L (φ p)) heq
  have hlhs : L (φ (∑ i : Fin m, c i • ((M i ^ 7).trace))) = 0 := by
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul]
    dsimp [L]
    rw [zmod2_linear_matrix_pow_seven_invariant (M i) (hdeg i), mul_zero]
  have hrhs : L (φ (7 • Polynomial.X)) = 1 := by
    have h7X : φ (7 • Polynomial.X) = Polynomial.X := by
      rw [map_nsmul]
      change 7 • (Polynomial.X.map (Int.castRingHom (ZMod 2))) = Polynomial.X
      rw [Polynomial.map_X, nsmul_eq_mul, ← Polynomial.C_eq_natCast,
        show ((7 : ℕ) : ZMod 2) = 1 from by decide, Polynomial.C_1, one_mul]
    rw [h7X]
    simp [L, Polynomial.coeff_X_of_ne_one (by decide : 7 ≠ 1)]
  rw [hlhs, hrhs] at hφ
  exact zero_ne_one hφ

end L7Obstruction

section R52AndT74Counterexamples

/-- Counterexample in `Matrix.upperTriangularSubring (Fin 2) ℤ` showing that Remark `\label{r52}`'s
displayed `C(x, x, x, z, y)` term in `tr(A^5)` is false in a non-commutative ring, whereas
replacing it by `C(x, x, x, y, z)` gives the exact value of `tr(A^5)`. -/
theorem erratum_r52_formula_counterexample :
    ∃ x y z w : Matrix.upperTriangularSubring (Fin 2) ℤ,
      (Matrix.of ![![x, y], ![z, w]] ^ 5).trace ≠
        x ^ 5 + w ^ 5 + cyclicSum ![x, y, z, y, z] + cyclicSum ![w, z, y, z, y] +
          cyclicSum ![x, x, x, z, y] + cyclicSum ![x, x, y, w, z] +
          cyclicSum ![x, y, w, w, z] + cyclicSum ![y, w, w, w, z] ∧
      (Matrix.of ![![x, y], ![z, w]] ^ 5).trace =
        x ^ 5 + w ^ 5 + cyclicSum ![x, y, z, y, z] + cyclicSum ![w, z, y, z, y] +
          cyclicSum ![x, x, x, y, z] + cyclicSum ![x, x, y, w, z] +
          cyclicSum ![x, y, w, w, z] + cyclicSum ![y, w, w, w, z] := by
  let x := mkUT2 (1 : ℤ) 0 0
  let y := mkUT2 (0 : ℤ) 1 0
  let z := mkUT2 (0 : ℤ) 0 1
  let w := (0 : Matrix.upperTriangularSubring (Fin 2) ℤ)
  have htr : (Matrix.of ![![x, y], ![z, w]] ^ 5).trace = mkUT2 (1 : ℤ) 1 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two, pow_succ, x, y, z, w, mkUT2]
  have hbad :
      x ^ 5 + w ^ 5 + cyclicSum ![x, y, z, y, z] + cyclicSum ![w, z, y, z, y] +
          cyclicSum ![x, x, x, z, y] + cyclicSum ![x, x, y, w, z] +
          cyclicSum ![x, y, w, w, z] + cyclicSum ![y, w, w, w, z] =
        mkUT2 (1 : ℤ) 0 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicSum_five, pow_succ, x, y, z, w, mkUT2]
  have hgood :
      x ^ 5 + w ^ 5 + cyclicSum ![x, y, z, y, z] + cyclicSum ![w, z, y, z, y] +
          cyclicSum ![x, x, x, y, z] + cyclicSum ![x, x, y, w, z] +
          cyclicSum ![x, y, w, w, z] + cyclicSum ![y, w, w, w, z] =
        mkUT2 (1 : ℤ) 1 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicSum_five, pow_succ, x, y, z, w, mkUT2]
  refine ⟨x, y, z, w, ?_, ?_⟩
  · rw [htr, hbad]
    intro h
    have h01 := congrArg (fun M : Matrix.upperTriangularSubring (Fin 2) ℤ ↦ M.1 0 1) h
    simp [mkUT2] at h01
  · rw [htr, hgood]

/-- Explicit `M_4(ℤ)` counterexample refuting the displayed sign combination
`tr(M₁^7 + M₂^7 - M₃^7 - M₄^7) = 4 (C(b,c,d,d,d,e,f) + C(a,b,c,d,e,f,g))` in the proof of
Theorem `\label{t74}` (`LHS = 56 ≠ 0 = RHS`), while confirming the sign-corrected combination
`tr(-M₁^7 + M₂^7 + M₃^7 - M₄^7) = 0` matches the RHS. -/
theorem erratum_t74_sign_counterexample :
    ∃ a b c d e f g : ℤ,
      let M1 : Matrix (Fin 4) (Fin 4) ℤ :=
        Matrix.of ![![0, a, 0, 0], ![g, 0, -b, 0], ![0, f, 0, c], ![0, 0, e, d]]
      let M2 : Matrix (Fin 4) (Fin 4) ℤ :=
        Matrix.of ![![0, a, 0, 0], ![g, 0, b, 0], ![0, f, 0, c], ![0, 0, e, d]]
      let M3 : Matrix (Fin 4) (Fin 4) ℤ :=
        Matrix.of ![![0, a, 0, 0], ![g, 0, -b, 0], ![0, f, 0, c], ![0, 0, -e, d]]
      let M4 : Matrix (Fin 4) (Fin 4) ℤ :=
        Matrix.of ![![0, a, 0, 0], ![g, 0, b, 0], ![0, f, 0, c], ![0, 0, -e, d]]
      let rhs := 4 • (cyclicSum ![b, c, d, d, d, e, f] + cyclicSum ![a, b, c, d, e, f, g])
      (M1 ^ 7 + M2 ^ 7 - M3 ^ 7 - M4 ^ 7).trace = 56 ∧
      rhs = 0 ∧
      (M1 ^ 7 + M2 ^ 7 - M3 ^ 7 - M4 ^ 7).trace ≠ rhs ∧
      (-M1 ^ 7 + M2 ^ 7 + M3 ^ 7 - M4 ^ 7).trace = rhs := by
  refine ⟨0, 0, 1, 1, 1, 0, 0, ?_⟩
  dsimp only
  have hrhs :
      (4 : ℕ) • (cyclicSum ![(0 : ℤ), 1, 1, 1, 1, 1, 0] +
        cyclicSum ![(0 : ℤ), 0, 1, 1, 1, 0, 0]) = 0 := by
    simp [cyclicSum_seven]
  have h1 : (Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1],
      ![0, 0, 1, 1]] ^ 7).trace = 29 := by
    decide
  have h3 : (Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1],
      ![0, 0, -1, 1]] ^ 7).trace = 1 := by
    decide
  have hlhs :
      (Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, -0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]] ^ 7 +
        Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]] ^ 7 -
        Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, -0, 0], ![0, 0, 0, 1], ![0, 0, -1, 1]] ^ 7 -
        Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 1]] ^ 7).trace =
          56 := by
    simp only [neg_zero, Matrix.trace_sub, Matrix.trace_add, h1, h3]
    norm_num
  have hcorr :
      (-Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, -0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]] ^ 7 +
        Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]] ^ 7 +
        Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, -0, 0], ![0, 0, 0, 1], ![0, 0, -1, 1]] ^ 7 -
        Matrix.of ![![(0 : ℤ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 1]] ^ 7).trace =
          0 := by
    simp only [neg_zero, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, h1, h3]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; decide, by rw [hcorr, hrhs]⟩

end R52AndT74Counterexamples

section NonVacuity

private lemma nonUnital_map_pow {A B : Type*} [Semiring A] [Semiring B] (f : A →ₙ+* B)
    (x : A) : ∀ k : ℕ, k ≠ 0 → f (x ^ k) = f x ^ k
  | 0, hk => (hk rfl).elim
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, map_mul, nonUnital_map_pow f x (k + 1) (Nat.succ_ne_zero k), ← pow_succ]

private theorem shear_pow (k : ℕ) :
    (Matrix.of ![![(1 : ℤ), 0], ![1, 1]] ^ k) = Matrix.of ![![1, 0], ![(k : ℤ), 1]] := by
  induction k with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem nonvacuity_ut2_pow_trace_ne_zero
    (C : Matrix (Fin 2) (Fin 2) (Matrix.upperTriangularSubring (Fin 2) ℤ))
    (hC : C.map (ut2TopLeftHom ℤ) = Matrix.of ![![1, 0], ![1, 1]]) (k : ℕ) :
    (C ^ k).trace ≠ 0 := by
  intro hzero
  have hmap :
      ut2TopLeftHom ℤ ((C ^ k).trace) = (Matrix.of ![![(1 : ℤ), 0], ![1, 1]] ^ k).trace := by
    rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hC]
  have h2 : (Matrix.of ![![(1 : ℤ), 0], ![1, 1]] ^ k).trace = 2 := by
    rw [shear_pow, Matrix.trace_fin_two]
    norm_num
  have hzero' := congrArg (ut2TopLeftHom ℤ) hzero
  rw [map_zero, hmap, h2] at hzero'
  omega

/-- Joint non-vacuity check on the strictly non-commutative ring
`Matrix.upperTriangularSubring (Fin 2) ℤ`: for every `n ∈ {2, 3, 4}`, there exist non-zero
matrices `A, B ∈ M_n(UT_2(ℤ))` with non-zero traces that are `5`-th and `7`-th powers whose traces
lie in `T_{5, n}` and `T_{7, n}`. -/
theorem nonvacuity_matrix_ut2 :
    (∃ x y : Matrix.upperTriangularSubring (Fin 2) ℤ, x * y ≠ y * x) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 4 →
      (∃ A : Matrix (Fin n) (Fin n) (Matrix.upperTriangularSubring (Fin 2) ℤ),
        A ≠ 0 ∧ A.trace ≠ 0 ∧ IsSumOfPowers 5 A ∧
          A.trace ∈ tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) n 5) ∧
      (∃ B : Matrix (Fin n) (Fin n) (Matrix.upperTriangularSubring (Fin 2) ℤ),
        B ≠ 0 ∧ B.trace ≠ 0 ∧ IsSumOfPowers 7 B ∧
          B.trace ∈ tracePowerSubmonoid (Matrix.upperTriangularSubring (Fin 2) ℤ) n 7)) := by
  refine ⟨upperTriSubring_noncomm, fun n hn _ ↦ ?_⟩
  let e00 := mkUT2 (1 : ℤ) 0 0
  let e01 := mkUT2 (0 : ℤ) 1 0
  let C : Matrix (Fin 2) (Fin 2) (Matrix.upperTriangularSubring (Fin 2) ℤ) :=
    Matrix.of ![![1, e01], ![e00, 1]]
  have hCmap : C.map (ut2TopLeftHom ℤ) = Matrix.of ![![1, 0], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hpow5 := (nonUnital_map_pow (embedTopLeft hn) C 5 (by decide)).symm
  have hpow7 := (nonUnital_map_pow (embedTopLeft hn) C 7 (by decide)).symm
  have h5tr : (embedTopLeft hn C ^ 5).trace ≠ 0 := by
    rw [hpow5, embedTopLeft_trace]
    exact nonvacuity_ut2_pow_trace_ne_zero C hCmap 5
  have h7tr : (embedTopLeft hn C ^ 7).trace ≠ 0 := by
    rw [hpow7, embedTopLeft_trace]
    exact nonvacuity_ut2_pow_trace_ne_zero C hCmap 7
  refine ⟨⟨embedTopLeft hn C ^ 5, fun h ↦ h5tr (by rw [h, Matrix.trace_zero]), h5tr,
      pow_isSumOfPowers 5 (embedTopLeft hn C),
      trace_pow_mem_tracePowerSubmonoid n 5 (embedTopLeft hn C)⟩,
    ⟨embedTopLeft hn C ^ 7, fun h ↦ h7tr (by rw [h, Matrix.trace_zero]), h7tr,
      pow_isSumOfPowers 7 (embedTopLeft hn C),
      trace_pow_mem_tracePowerSubmonoid n 7 (embedTopLeft hn C)⟩⟩

end NonVacuity

end

end Papers.arxiv_2609_14064
