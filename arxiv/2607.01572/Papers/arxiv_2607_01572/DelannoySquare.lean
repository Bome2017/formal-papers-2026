module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, Lijie Wang, "The Narayana
   transformation", arXiv:2607.01572, https://arxiv.org/abs/2607.01572v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01572.EulerianDelannoy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Riordan Arrays, Square of the Delannoy Triangle, and Conjecture on $A^2$ and $D^2$

Formalizes the second part of Section 4 of Jianxi Mao and Lijie Wang, *The Narayana transformation*
(`arXiv:2607.01572`): proper Riordan arrays and the Riordan-group multiplication formula, the
Riordan representations of the Delannoy triangle $D$ and its square $G = D^2$, the bivariate
generating function and four-term polynomial recurrence for the row generating polynomials $G_n(x)$
with initial values $G_0, G_1, G_2, G_3$, the Section 4 conjecture on $A^2$ and $D^2$, and concrete
real-rootedness witnesses for rows $0 \le n \le 3$ of both $A^2$ and $D^2$.

## Main declarations

- `riordanMatrix`, `IsProperRiordan`, `riordanMatrix_one_X`, `isProperRiordan_one_X`,
  `isLowerTriangular_riordanMatrix`, `isProperRiordan_triMul`, `triMul_riordanMatrix`.
- `delannoyRiordanG`, `delannoyRiordanF`, `delannoySquareRiordanG`, `delannoySquareRiordanF`,
  `delannoyTriangle_eq_riordanMatrix`, `delannoySquare_eq_riordanMatrix`.
- `hasBivarGenFun_delannoySquare`, `rowGenPoly_delannoySquare_initial`,
  `rowGenPoly_delannoySquare_recurrence`.
- `EulerianDelannoySquareConjecture`, `eulerianDelannoySquareConjecture_def`,
  `eulerianDelannoySquareConjecture_iff`,
  `isNonposRealRooted_eulerianSquare_and_delannoySquare_initial`.

## Source correspondence

- `MW-Narayana.tex` (`arXiv:2607.01572`, Section 4):
  - `L750-762` & `\eqref{FTRA}`: `riordanMatrix`, `IsProperRiordan`, `riordanMatrix_one_X`,
    `isProperRiordan_one_X`, `isProperRiordan_triMul`, `triMul_riordanMatrix`,
    `delannoyTriangle_eq_riordanMatrix`.
  - `L764-813`: `delannoySquare_eq_riordanMatrix`, `hasBivarGenFun_delannoySquare`,
    `rowGenPoly_delannoySquare_initial`, `rowGenPoly_delannoySquare_recurrence`.
  - Conjecture 4.1 (`L816-818`): `EulerianDelannoySquareConjecture`,
    `isNonposRealRooted_eulerianSquare_and_delannoySquare_initial`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial Matrix

namespace Papers.arxiv_2607_01572

/-! ### Riordan arrays and the Riordan multiplication formula -/

section RiordanArrays

/-- Infinite matrix of a Riordan pair `(g, f)` over `PowerSeries ℝ`, whose `k`-th column generating
function is `g * f ^ k`. -/
noncomputable def riordanMatrix (g f : PowerSeries ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦ PowerSeries.coeff n (g * f ^ k)

lemma riordanMatrix_def (g f : PowerSeries ℝ) (n k : ℕ) :
    riordanMatrix g f n k = PowerSeries.coeff n (g * f ^ k) := by rfl

/-- A Riordan pair `(g, f)` is *proper* if `g(0) ≠ 0`, `f(0) = 0`, and `f'(0) ≠ 0`. -/
def IsProperRiordan (g f : PowerSeries ℝ) : Prop :=
  PowerSeries.coeff 0 g ≠ 0 ∧ PowerSeries.coeff 0 f = 0 ∧ PowerSeries.coeff 1 f ≠ 0

lemma isProperRiordan_def (g f : PowerSeries ℝ) :
    IsProperRiordan g f =
      (PowerSeries.coeff 0 g ≠ 0 ∧ PowerSeries.coeff 0 f = 0 ∧ PowerSeries.coeff 1 f ≠ 0) := by
  rfl

@[simp] lemma isProperRiordan_iff (g f : PowerSeries ℝ) :
    IsProperRiordan g f ↔
      PowerSeries.coeff 0 g ≠ 0 ∧ PowerSeries.coeff 0 f = 0 ∧ PowerSeries.coeff 1 f ≠ 0 := Iff.rfl

/-- Characterization of `IsProperRiordan g f` via `constantCoeff` and `PowerSeries.derivative`. -/
lemma isProperRiordan_iff_derivative (g f : PowerSeries ℝ) :
    IsProperRiordan g f ↔
      PowerSeries.constantCoeff g ≠ 0 ∧ PowerSeries.constantCoeff f = 0 ∧
        PowerSeries.constantCoeff (PowerSeries.derivative f) ≠ 0 := by
  have h1 : PowerSeries.coeff 1 f = PowerSeries.constantCoeff (PowerSeries.derivative f) := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]
  rw [isProperRiordan_def, PowerSeries.coeff_zero_eq_constantCoeff, h1]

/-- The pair `(1, X)` represents the identity matrix as a Riordan array. -/
@[simp] theorem riordanMatrix_one_X : riordanMatrix 1 PowerSeries.X = 1 := by
  ext n k
  simp [riordanMatrix_def, PowerSeries.coeff_X_pow, Matrix.one_apply]

/-- The identity Riordan pair `(1, X)` is proper. -/
lemma isProperRiordan_one_X : IsProperRiordan 1 PowerSeries.X := by
  simp [IsProperRiordan]

private lemma coeff_mul_pow_eq_zero_of_lt {g f : PowerSeries ℝ} (hf : PowerSeries.coeff 0 f = 0)
    {k n : ℕ} (hnk : n < k) : PowerSeries.coeff n (g * f ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.mem_antidiagonal.mp hp
    rcases p with ⟨i, j⟩
    rcases j with _ | j
    · simp [hf]
    · have hik : i < k := by dsimp at hp_sum; omega
      rw [ih hik, zero_mul]

/-- Every Riordan matrix `(g, f)` with `f(0) = 0` is lower triangular. -/
lemma isLowerTriangular_riordanMatrix {g f : PowerSeries ℝ} (hf : PowerSeries.coeff 0 f = 0) :
    (riordanMatrix g f).IsLowerTriangular := fun _ _ hnk ↦ by
  rw [riordanMatrix_def]
  exact coeff_mul_pow_eq_zero_of_lt hf (OrderDual.toDual_lt_toDual.mp hnk)

/-- Proper Riordan arrays are closed under composition `(g, f) * (d, h) = (g * d(f), h(f))`. -/
theorem isProperRiordan_triMul {g f d h : PowerSeries ℝ}
    (hgf : IsProperRiordan g f) (hdh : IsProperRiordan d h) :
    IsProperRiordan (g * d.subst f) (h.subst f) := by
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hgf.2.1
  have hh0 : PowerSeries.constantCoeff h = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hdh.2.1
  have hf_sub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hd_const : PowerSeries.constantCoeff (d.subst f) = PowerSeries.coeff 0 d := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf0]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hh_const : PowerSeries.constantCoeff (h.subst f) = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf0]
    simp [hh0]
  have hc1 : PowerSeries.coeff 1 (h.subst f) =
      PowerSeries.coeff 1 h * PowerSeries.coeff 1 f := by
    have hder : PowerSeries.coeff 0 (PowerSeries.derivative (h.subst f)) =
        PowerSeries.constantCoeff ((PowerSeries.derivative h).subst f) *
          PowerSeries.constantCoeff (PowerSeries.derivative f) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.derivative_subst hf_sub, map_mul]
    simp only [PowerSeries.coeff_derivative, zero_add, Nat.cast_zero, mul_one] at hder
    rw [hder, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf0]
    simp [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hd_const,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact mul_ne_zero hgf.1 hdh.1
  · rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [hc1]; exact mul_ne_zero hdh.2.2 hgf.2.2

/-- **Riordan Array Multiplication Formula**: for any pairs `(g, f)` and `(d, h)` with
`f(0) = h(0) = 0`, `triMul (riordanMatrix g f) (riordanMatrix d h) = riordanMatrix (g * d(f))
(h(f))`. -/
theorem triMul_riordanMatrix {g f d h : PowerSeries ℝ}
    (hf : PowerSeries.coeff 0 f = 0) (hh : PowerSeries.coeff 0 h = 0) :
    triMul (riordanMatrix g f) (riordanMatrix d h) =
      riordanMatrix (g * d.subst f) (h.subst f) := by
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hf_sub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hsub_hom : ∀ p : PowerSeries ℝ, p.subst f = PowerSeries.substAlgHom hf_sub p := fun p ↦
    (congrFun (PowerSeries.coe_substAlgHom hf_sub) p).symm
  ext n k
  rw [riordanMatrix_def, triMul_apply]
  have hmul_sub : g * d.subst f * (h.subst f) ^ k = g * (d * h ^ k).subst f := by
    rw [mul_assoc]; congr 1
    rw [hsub_hom d, hsub_hom h, hsub_hom (d * h ^ k), ← map_pow, ← map_mul]
  rw [hmul_sub, PowerSeries.coeff_mul]
  set u : PowerSeries ℝ := d * h ^ k
  have hstep : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 (u.subst f) =
        ∑ i ∈ range (n + 1),
          PowerSeries.coeff p.1 g * (PowerSeries.coeff i u * PowerSeries.coeff p.2 (f ^ i)) := by
    intro p hp
    have hp_sum := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_subst' hf_sub]
    have hfin : (finsum fun i : ℕ ↦
          PowerSeries.coeff i u • PowerSeries.coeff p.2 (f ^ i)) =
        ∑ i ∈ range (n + 1), PowerSeries.coeff i u * PowerSeries.coeff p.2 (f ^ i) := by
      rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun i hi ↦ ?_]
      · rfl
      · rw [Function.mem_support] at hi
        by_contra hnot
        have hin : n < i := Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hnot)
        have hp2_lt : p.2 < i := by omega
        have hzero : PowerSeries.coeff p.2 ((1 : PowerSeries ℝ) * f ^ i) = 0 :=
          coeff_mul_pow_eq_zero_of_lt hf hp2_lt
        rw [one_mul] at hzero
        exact hi (by simp [hzero])
    rw [hfin, Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hreorg : (∑ i ∈ range (n + 1), ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 g * (PowerSeries.coeff i u * PowerSeries.coeff p.2 (f ^ i))) =
      ∑ i ∈ range (n + 1), PowerSeries.coeff n (g * f ^ i) * PowerSeries.coeff i u := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_mul (n := n) (φ := g) (ψ := f ^ i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hreorg]
  have hsub : Finset.Icc k n ⊆ range (n + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [riordanMatrix_def, riordanMatrix_def]
  · intro i hi hnot
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hik : i < k := by
      by_contra hge
      exact hnot (Finset.mem_Icc.mpr ⟨Nat.le_of_not_lt hge, hin⟩)
    rw [show PowerSeries.coeff i u = 0 from coeff_mul_pow_eq_zero_of_lt hh hik, mul_zero]

end RiordanArrays

/-! ### Riordan representations and bivariate generating function for `D` and `D^2` -/

section DelannoySquare

/-- Left generating series `1 / (1 - t)` of the Delannoy Riordan array `D`. -/
noncomputable def delannoyRiordanG : PowerSeries ℝ := ((1 : PowerSeries ℝ) - PowerSeries.X)⁻¹

lemma delannoyRiordanG_def :
    delannoyRiordanG = ((1 : PowerSeries ℝ) - PowerSeries.X)⁻¹ := by rfl

/-- Right generating series `t (1 + t) / (1 - t)` of the Delannoy Riordan array `D`. -/
noncomputable def delannoyRiordanF : PowerSeries ℝ :=
  PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) * ((1 : PowerSeries ℝ) - PowerSeries.X)⁻¹

lemma delannoyRiordanF_def :
    delannoyRiordanF =
      PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
        ((1 : PowerSeries ℝ) - PowerSeries.X)⁻¹ := by rfl

/-- Left generating series `1 / (1 - 2t - t^2)` of `D^2`. -/
noncomputable def delannoySquareRiordanG : PowerSeries ℝ :=
  ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)⁻¹

lemma delannoySquareRiordanG_def :
    delannoySquareRiordanG =
      ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)⁻¹ := by rfl

/-- Right generating series `t (1 + t)(1 + t^2) / ((1 - t)(1 - 2t - t^2))` of `D^2`. -/
noncomputable def delannoySquareRiordanF : PowerSeries ℝ :=
  PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
    ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) *
    (((1 : PowerSeries ℝ) - PowerSeries.X) *
      ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2))⁻¹

lemma delannoySquareRiordanF_def :
    delannoySquareRiordanF =
      PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
        ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) *
        (((1 : PowerSeries ℝ) - PowerSeries.X) *
          ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
            PowerSeries.X ^ 2))⁻¹ := by rfl

private lemma constantCoeff_one_sub_X_ne_zero :
    PowerSeries.constantCoeff ((1 : PowerSeries ℝ) - PowerSeries.X) ≠ 0 := by simp

private lemma constantCoeff_delannoyQuad_ne_zero :
    PowerSeries.constantCoeff
      ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2) ≠ 0 := by
  simp

private lemma one_sub_X_mul_delannoyRiordanG :
    ((1 : PowerSeries ℝ) - PowerSeries.X) * delannoyRiordanG = 1 :=
  PowerSeries.mul_inv_cancel _ constantCoeff_one_sub_X_ne_zero

private lemma one_sub_X_mul_delannoyRiordanF :
    ((1 : PowerSeries ℝ) - PowerSeries.X) * delannoyRiordanF =
      PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) := by
  rw [delannoyRiordanF_def]
  calc ((1 : PowerSeries ℝ) - PowerSeries.X) *
        (PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
          ((1 : PowerSeries ℝ) - PowerSeries.X)⁻¹)
      = PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
          (((1 : PowerSeries ℝ) - PowerSeries.X) *
            ((1 : PowerSeries ℝ) - PowerSeries.X)⁻¹) := by ring
    _ = PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) := by
          rw [PowerSeries.mul_inv_cancel _ constantCoeff_one_sub_X_ne_zero, mul_one]

/-- Constant term `delannoyRiordanG(0) = 1`. -/
@[simp] lemma delannoyRiordanG_coeff_zero : PowerSeries.coeff 0 delannoyRiordanG = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, delannoyRiordanG_def, PowerSeries.constantCoeff_inv]
  simp

/-- Constant term `delannoyRiordanF(0) = 0`. -/
@[simp] lemma delannoyRiordanF_coeff_zero : PowerSeries.coeff 0 delannoyRiordanF = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, delannoyRiordanF_def]
  simp

/-- Linear coefficient `[t^1] delannoyRiordanF = 1`. -/
@[simp] lemma delannoyRiordanF_coeff_one : PowerSeries.coeff 1 delannoyRiordanF = 1 := by
  have h := congr_arg (PowerSeries.coeff 1) one_sub_X_mul_delannoyRiordanF
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, delannoyRiordanF_coeff_zero,
    sub_zero, mul_add, mul_one, ← sq, map_add, PowerSeries.coeff_X,
    show PowerSeries.coeff 1 (PowerSeries.X ^ 2 : PowerSeries ℝ) = 0 from by
      rw [PowerSeries.coeff_X_pow]; norm_num,
    add_zero] at h
  exact h

/-- `delannoyRiordanG` and `delannoyRiordanF` form a proper Riordan pair. -/
lemma isProperRiordan_delannoy : IsProperRiordan delannoyRiordanG delannoyRiordanF :=
  ⟨by rw [delannoyRiordanG_coeff_zero]; exact one_ne_zero, delannoyRiordanF_coeff_zero,
    by rw [delannoyRiordanF_coeff_one]; exact one_ne_zero⟩

/-- The Delannoy triangle `D` is the Riordan array `(1 / (1 - t), t(1 + t) / (1 - t))`. -/
theorem delannoyTriangle_eq_riordanMatrix :
    delannoyTriangle = riordanMatrix delannoyRiordanG delannoyRiordanF := by
  ext n k
  rw [riordanMatrix_def]
  induction k generalizing n with
  | zero =>
    rw [pow_zero, mul_one, delannoyTriangle_zero_left]
    induction n with
    | zero => exact delannoyRiordanG_coeff_zero.symm
    | succ n ih =>
      have h := congr_arg (PowerSeries.coeff (n + 1)) one_sub_X_mul_delannoyRiordanG
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n)] at h
      linarith
  | succ k ih =>
    have hcol : ((1 : PowerSeries ℝ) - PowerSeries.X) *
          (delannoyRiordanG * delannoyRiordanF ^ (k + 1)) =
        (PowerSeries.X + PowerSeries.X ^ 2) * (delannoyRiordanG * delannoyRiordanF ^ k) := by
      calc ((1 : PowerSeries ℝ) - PowerSeries.X) *
            (delannoyRiordanG * delannoyRiordanF ^ (k + 1))
          = (delannoyRiordanG * delannoyRiordanF ^ k) *
              (((1 : PowerSeries ℝ) - PowerSeries.X) * delannoyRiordanF) := by
            rw [pow_succ]; ring
        _ = (delannoyRiordanG * delannoyRiordanF ^ k) *
              (PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X)) := by
            rw [one_sub_X_mul_delannoyRiordanF]
        _ = (PowerSeries.X + PowerSeries.X ^ 2) * (delannoyRiordanG * delannoyRiordanF ^ k) := by
            ring
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      rcases n with _ | _ | n
      · rw [delannoyTriangle_def, ite_eq_right (by omega),
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff (R := ℝ),
          delannoyRiordanF_coeff_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
      · have h := congr_arg (PowerSeries.coeff 1) hcol
        have hc0 : PowerSeries.coeff 0 (delannoyRiordanG * delannoyRiordanF ^ (k + 1)) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff (R := ℝ),
            delannoyRiordanF_coeff_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hc0, sub_zero,
          add_mul, map_add, PowerSeries.coeff_succ_X_mul,
          show PowerSeries.coeff 1
              (PowerSeries.X ^ 2 * (delannoyRiordanG * delannoyRiordanF ^ k)) = 0 from by
            rw [PowerSeries.coeff_X_pow_mul']; simp] at h
        rw [h, ← ih 0]
        rcases k with _ | k
        · simp
        · rw [delannoyTriangle_def, ite_eq_right (by omega),
            delannoyTriangle_def, ite_eq_right (by omega)]
          simp
      · have h := congr_arg (PowerSeries.coeff (n + 2)) hcol
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, add_mul, map_add,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul'] at h
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel] at h
        have hstep : PowerSeries.coeff (n + 2) (delannoyRiordanG * delannoyRiordanF ^ (k + 1)) =
            PowerSeries.coeff (n + 1) (delannoyRiordanG * delannoyRiordanF ^ (k + 1)) +
              PowerSeries.coeff (n + 1) (delannoyRiordanG * delannoyRiordanF ^ k) +
              PowerSeries.coeff n (delannoyRiordanG * delannoyRiordanF ^ k) := by
          linarith
        have hrec : delannoyTriangle (n + 1 + 1) (k + 1) =
            delannoyTriangle n k + delannoyTriangle (n + 1) k + delannoyTriangle (n + 1) (k + 1) :=
          delannoyTriangle_recurrence n k
        rw [hstep, hrec, ihn (n + 1) (Nat.lt_succ_self (n + 1)), ← ih (n + 1), ← ih n]
        ring

/-- Constant term `delannoySquareRiordanG(0) = 1`. -/
@[simp] lemma delannoySquareRiordanG_coeff_zero :
    PowerSeries.coeff 0 delannoySquareRiordanG = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, delannoySquareRiordanG_def,
    PowerSeries.constantCoeff_inv]
  simp

/-- Constant term `delannoySquareRiordanF(0) = 0`. -/
@[simp] lemma delannoySquareRiordanF_coeff_zero :
    PowerSeries.coeff 0 delannoySquareRiordanF = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, delannoySquareRiordanF_def]
  simp

/-- Linear coefficient `[t^1] delannoySquareRiordanF = 1`. -/
@[simp] lemma delannoySquareRiordanF_coeff_one :
    PowerSeries.coeff 1 delannoySquareRiordanF = 1 := by
  have hden : (((1 : PowerSeries ℝ) - PowerSeries.X) *
      ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)) *
        delannoySquareRiordanF =
      PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
        ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) := by
    rw [delannoySquareRiordanF_def]
    have hc : PowerSeries.constantCoeff (((1 : PowerSeries ℝ) - PowerSeries.X) *
        ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
          PowerSeries.X ^ 2)) ≠ 0 := by
      simp
    calc (((1 : PowerSeries ℝ) - PowerSeries.X) *
            ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)) *
          (PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
            ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) *
            (((1 : PowerSeries ℝ) - PowerSeries.X) *
              ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                PowerSeries.X ^ 2))⁻¹)
        = (PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
              ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2)) *
            ((((1 : PowerSeries ℝ) - PowerSeries.X) *
              ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                PowerSeries.X ^ 2)) *
              (((1 : PowerSeries ℝ) - PowerSeries.X) *
                ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                  PowerSeries.X ^ 2))⁻¹) := by
          ring
      _ = PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
            ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) := by
          rw [PowerSeries.mul_inv_cancel _ hc, mul_one]
  have h1 := congr_arg (PowerSeries.coeff 1) hden
  have hexp : (((1 : PowerSeries ℝ) - PowerSeries.X) *
        ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)) =
      (1 : PowerSeries ℝ) - PowerSeries.C (3 : ℝ) * PowerSeries.X +
        PowerSeries.X ^ 2 * ((1 : PowerSeries ℝ) + PowerSeries.X) := by
    simp only [map_ofNat]
    ring
  rw [hexp, add_mul, sub_mul, one_mul, map_add, map_sub,
    show PowerSeries.coeff 1 (PowerSeries.C (3 : ℝ) * PowerSeries.X * delannoySquareRiordanF) =
        0 by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        delannoySquareRiordanF_coeff_zero, mul_zero],
    show PowerSeries.coeff 1
        (PowerSeries.X ^ 2 * ((1 : PowerSeries ℝ) + PowerSeries.X) * delannoySquareRiordanF) = 0 by
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul']; simp,
    sub_zero, add_zero,
    show PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
          ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) =
        PowerSeries.X +
          PowerSeries.X ^ 2 * ((1 : PowerSeries ℝ) + PowerSeries.X + PowerSeries.X ^ 2) by
      ring,
    map_add, PowerSeries.coeff_X,
    show PowerSeries.coeff 1
        (PowerSeries.X ^ 2 * ((1 : PowerSeries ℝ) + PowerSeries.X + PowerSeries.X ^ 2)) = 0 by
      rw [PowerSeries.coeff_X_pow_mul']; simp,
    add_zero] at h1
  exact h1

/-- `G = D^2` is the Riordan array
`(1 / (1 - 2t - t^2), t(1 + t)(1 + t^2) / ((1 - t)(1 - 2t - t^2)))`. -/
theorem delannoySquare_eq_riordanMatrix :
    triPow delannoyTriangle 2 = riordanMatrix delannoySquareRiordanG delannoySquareRiordanF := by
  have hpow2 : triPow delannoyTriangle 2 = triMul delannoyTriangle delannoyTriangle := by
    rw [triPow_succ, triPow_succ, triPow_zero, one_triMul isLowerTriangular_delannoyTriangle]
  rw [hpow2, delannoyTriangle_eq_riordanMatrix,
    triMul_riordanMatrix delannoyRiordanF_coeff_zero delannoyRiordanF_coeff_zero]
  have hf0 : PowerSeries.constantCoeff delannoyRiordanF = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact delannoyRiordanF_coeff_zero
  have hf_sub : PowerSeries.HasSubst delannoyRiordanF :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hsub_hom : ∀ p : PowerSeries ℝ,
      p.subst delannoyRiordanF = PowerSeries.substAlgHom hf_sub p := fun p ↦
    (congrFun (PowerSeries.coe_substAlgHom hf_sub) p).symm
  have h1_sub : (1 - delannoyRiordanF) * delannoyRiordanG.subst delannoyRiordanF = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hf_sub) one_sub_X_mul_delannoyRiordanG
    simp only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X] at h
    rwa [← hsub_hom delannoyRiordanG] at h
  have h1f_eq : ((1 : PowerSeries ℝ) - PowerSeries.X) * (1 - delannoyRiordanF) =
      (1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [mul_sub, mul_one, one_sub_X_mul_delannoyRiordanF]
    simp only [map_ofNat]
    ring
  have hg_eq : delannoyRiordanG * delannoyRiordanG.subst delannoyRiordanF =
      delannoySquareRiordanG := by
    rw [delannoySquareRiordanG_def,
      ← one_mul ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
        PowerSeries.X ^ 2)⁻¹]
    refine (PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_delannoyQuad_ne_zero).mpr ?_
    calc (delannoyRiordanG * delannoyRiordanG.subst delannoyRiordanF) *
          ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)
        = (delannoyRiordanG * delannoyRiordanG.subst delannoyRiordanF) *
            (((1 : PowerSeries ℝ) - PowerSeries.X) * (1 - delannoyRiordanF)) := by rw [h1f_eq]
      _ = (((1 : PowerSeries ℝ) - PowerSeries.X) * delannoyRiordanG) *
            ((1 - delannoyRiordanF) * delannoyRiordanG.subst delannoyRiordanF) := by ring
      _ = 1 := by rw [one_sub_X_mul_delannoyRiordanG, h1_sub, mul_one]
  have hadd_f : ((1 : PowerSeries ℝ) - PowerSeries.X) * (1 + delannoyRiordanF) =
      (1 : PowerSeries ℝ) + PowerSeries.X ^ 2 := by
    rw [mul_add, mul_one, one_sub_X_mul_delannoyRiordanF]; ring
  have hf_sub_rel : delannoyRiordanF.subst delannoyRiordanF * (1 - delannoyRiordanF) =
      delannoyRiordanF * (1 + delannoyRiordanF) := by
    have h1 := congrArg (PowerSeries.substAlgHom hf_sub) one_sub_X_mul_delannoyRiordanF
    simp only [map_mul, map_sub, map_add, map_one, PowerSeries.substAlgHom_X] at h1
    rw [← hsub_hom delannoyRiordanF] at h1
    rwa [mul_comm] at h1
  have hden_ne : PowerSeries.constantCoeff (((1 : PowerSeries ℝ) - PowerSeries.X) *
      ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
        PowerSeries.X ^ 2)) ≠ 0 := by
    simp
  have hf_eq : delannoyRiordanF.subst delannoyRiordanF = delannoySquareRiordanF := by
    rw [delannoySquareRiordanF_def]
    refine (PowerSeries.eq_mul_inv_iff_mul_eq hden_ne).mpr ?_
    calc delannoyRiordanF.subst delannoyRiordanF *
          (((1 : PowerSeries ℝ) - PowerSeries.X) *
            ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2))
        = (delannoyRiordanF.subst delannoyRiordanF * (1 - delannoyRiordanF)) *
            ((1 : PowerSeries ℝ) - PowerSeries.X) * ((1 : PowerSeries ℝ) - PowerSeries.X) := by
          rw [← h1f_eq]; ring
      _ = (delannoyRiordanF * (1 + delannoyRiordanF)) *
            ((1 : PowerSeries ℝ) - PowerSeries.X) * ((1 : PowerSeries ℝ) - PowerSeries.X) := by
          rw [hf_sub_rel]
      _ = (((1 : PowerSeries ℝ) - PowerSeries.X) * delannoyRiordanF) *
            (((1 : PowerSeries ℝ) - PowerSeries.X) * (1 + delannoyRiordanF)) := by ring
      _ = PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
            ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) := by
          rw [one_sub_X_mul_delannoyRiordanF, hadd_f]
  rw [hg_eq, hf_eq]

/-- Bivariate generating function identity for `G = D^2`:
`(1 - (X + 3) t + (1 - X) t^2 + (1 - X) t^3 - X t^4) ∑ G_n(X) t^n = 1 - t` in `PowerSeries (ℝ[X])`.
-/
theorem hasBivarGenFun_delannoySquare :
    (1 - PowerSeries.C (Polynomial.X + Polynomial.C 3 : ℝ[X]) * PowerSeries.X +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 2 +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 3 -
        PowerSeries.C (Polynomial.X : ℝ[X]) * PowerSeries.X ^ 4) *
      PowerSeries.mk (fun n ↦ rowGenPoly (triPow delannoyTriangle 2) n) =
      1 - PowerSeries.X := by
  let φ : ℝ →+* ℝ[X] := Polynomial.C
  let g' : PowerSeries (ℝ[X]) := delannoySquareRiordanG.map φ
  let f' : PowerSeries (ℝ[X]) := delannoySquareRiordanF.map φ
  let F : PowerSeries (ℝ[X]) := PowerSeries.mk fun n ↦ rowGenPoly (triPow delannoyTriangle 2) n
  have hfG_lt : (riordanMatrix delannoySquareRiordanG delannoySquareRiordanF).IsLowerTriangular :=
    isLowerTriangular_riordanMatrix delannoySquareRiordanF_coeff_zero
  have hGF : (1 - PowerSeries.C (Polynomial.X : ℝ[X]) * f') * F = g' := by
    ext n k
    have hcoeff_prod : PowerSeries.coeff n ((1 - PowerSeries.C (Polynomial.X : ℝ[X]) * f') * F) =
        PowerSeries.coeff n F - Polynomial.X * ∑ i ∈ range (n + 1),
          Polynomial.C (PowerSeries.coeff i delannoySquareRiordanF) *
            PowerSeries.coeff (n - i) F := by
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          PowerSeries.coeff i f' * PowerSeries.coeff j F)]
      congr 1
    rw [hcoeff_prod, coeff_sub, PowerSeries.coeff_map]
    rcases k with _ | k
    · have hc0 : (Polynomial.X * ∑ i ∈ range (n + 1),
          Polynomial.C (PowerSeries.coeff i delannoySquareRiordanF) *
            PowerSeries.coeff (n - i) F).coeff 0 = 0 := by simp
      rw [hc0, sub_zero]
      have hF0 : (PowerSeries.coeff n F).coeff 0 =
          PowerSeries.coeff n delannoySquareRiordanG := by
        simp only [F, PowerSeries.coeff_mk]
        rw [delannoySquare_eq_riordanMatrix, coeff_rowGenPoly_of_isLowerTriangular hfG_lt,
          riordanMatrix_def, pow_zero, mul_one]
      rw [hF0]
      change _ = (Polynomial.C (PowerSeries.coeff n delannoySquareRiordanG)).coeff 0
      simp
    · rw [coeff_X_mul, finsetSum_coeff]
      have hsum_rhs : (∑ i ∈ range (n + 1),
            (Polynomial.C (PowerSeries.coeff i delannoySquareRiordanF) *
              PowerSeries.coeff (n - i) F).coeff k) =
          ∑ i ∈ range (n + 1),
            PowerSeries.coeff i delannoySquareRiordanF *
              PowerSeries.coeff (n - i) (delannoySquareRiordanG * delannoySquareRiordanF ^ k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_C_mul]
        congr 1
        simp only [F, PowerSeries.coeff_mk]
        rw [delannoySquare_eq_riordanMatrix, coeff_rowGenPoly_of_isLowerTriangular hfG_lt,
          riordanMatrix_def]
      have hF_k1 : (PowerSeries.coeff n F).coeff (k + 1) =
          ∑ i ∈ range (n + 1),
            PowerSeries.coeff i delannoySquareRiordanF *
              PowerSeries.coeff (n - i) (delannoySquareRiordanG * delannoySquareRiordanF ^ k) := by
        simp only [F, PowerSeries.coeff_mk]
        rw [delannoySquare_eq_riordanMatrix, coeff_rowGenPoly_of_isLowerTriangular hfG_lt,
          riordanMatrix_def, pow_succ, ← mul_assoc, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
            PowerSeries.coeff a (delannoySquareRiordanG * delannoySquareRiordanF ^ k) *
              PowerSeries.coeff b delannoySquareRiordanF),
          ← Finset.sum_range_reflect (fun i ↦
            PowerSeries.coeff i (delannoySquareRiordanG * delannoySquareRiordanF ^ k) *
              PowerSeries.coeff (n - i) delannoySquareRiordanF) (n + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hin, mul_comm]
      rw [hF_k1, hsum_rhs, sub_self]
      change (0 : ℝ) = (Polynomial.C (PowerSeries.coeff n delannoySquareRiordanG)).coeff (k + 1)
      simp
  let denom : PowerSeries ℝ := ((1 : PowerSeries ℝ) - PowerSeries.X) *
    ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)
  let denom' : PowerSeries (ℝ[X]) := denom.map φ
  have hden_g : denom * delannoySquareRiordanG = (1 : PowerSeries ℝ) - PowerSeries.X := by
    dsimp only [denom]
    rw [delannoySquareRiordanG_def]
    calc ((1 : PowerSeries ℝ) - PowerSeries.X) *
          ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2) *
          ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)⁻¹
        = ((1 : PowerSeries ℝ) - PowerSeries.X) *
            (((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2) *
              ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                PowerSeries.X ^ 2)⁻¹) := by
          ring
      _ = (1 : PowerSeries ℝ) - PowerSeries.X := by
          rw [PowerSeries.mul_inv_cancel _ constantCoeff_delannoyQuad_ne_zero, mul_one]
  have hden_f : denom * delannoySquareRiordanF =
      PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
        ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) := by
    dsimp only [denom]
    rw [delannoySquareRiordanF_def]
    have hc : PowerSeries.constantCoeff (((1 : PowerSeries ℝ) - PowerSeries.X) *
        ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
          PowerSeries.X ^ 2)) ≠ 0 := by
      simp
    calc (((1 : PowerSeries ℝ) - PowerSeries.X) *
            ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X - PowerSeries.X ^ 2)) *
          (PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
            ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) *
            (((1 : PowerSeries ℝ) - PowerSeries.X) *
              ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                PowerSeries.X ^ 2))⁻¹)
        = (PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
              ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2)) *
            ((((1 : PowerSeries ℝ) - PowerSeries.X) *
              ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                PowerSeries.X ^ 2)) *
              (((1 : PowerSeries ℝ) - PowerSeries.X) *
                ((1 : PowerSeries ℝ) - PowerSeries.C (2 : ℝ) * PowerSeries.X -
                  PowerSeries.X ^ 2))⁻¹) := by
          ring
      _ = PowerSeries.X * ((1 : PowerSeries ℝ) + PowerSeries.X) *
            ((1 : PowerSeries ℝ) + PowerSeries.X ^ 2) := by
          rw [PowerSeries.mul_inv_cancel _ hc, mul_one]
  have hden_g' : denom' * g' = (1 : PowerSeries (ℝ[X])) - PowerSeries.X := by
    have h := congrArg (PowerSeries.map φ) hden_g
    simpa only [denom', g', map_mul, map_sub, map_one, PowerSeries.map_X] using h
  have hden_f' : denom' * f' =
      PowerSeries.X * ((1 : PowerSeries (ℝ[X])) + PowerSeries.X) *
        ((1 : PowerSeries (ℝ[X])) + PowerSeries.X ^ 2) := by
    have h := congrArg (PowerSeries.map φ) hden_f
    simpa only [denom', f', map_mul, map_add, map_pow, map_one, PowerSeries.map_X] using h
  have hdenom'_eq : denom' =
      ((1 : PowerSeries (ℝ[X])) - PowerSeries.X) *
        ((1 : PowerSeries (ℝ[X])) - PowerSeries.C (2 : ℝ[X]) * PowerSeries.X -
          PowerSeries.X ^ 2) := by
    dsimp only [denom', denom]
    simp only [map_mul, map_sub, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_C]
    rfl
  have hQ_eq : denom' * (1 - PowerSeries.C (Polynomial.X : ℝ[X]) * f') =
      1 - PowerSeries.C (Polynomial.X + Polynomial.C 3 : ℝ[X]) * PowerSeries.X +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 2 +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 3 -
        PowerSeries.C (Polynomial.X : ℝ[X]) * PowerSeries.X ^ 4 := by
    rw [mul_sub, mul_one, mul_left_comm, hden_f', hdenom'_eq]
    simp only [map_add, map_sub, map_one, map_ofNat]
    ring
  calc (1 - PowerSeries.C (Polynomial.X + Polynomial.C 3 : ℝ[X]) * PowerSeries.X +
          PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 3 -
          PowerSeries.C (Polynomial.X : ℝ[X]) * PowerSeries.X ^ 4) * F
      = (denom' * (1 - PowerSeries.C (Polynomial.X : ℝ[X]) * f')) * F := by rw [← hQ_eq]
    _ = denom' * ((1 - PowerSeries.C (Polynomial.X : ℝ[X]) * f') * F) := by ring
    _ = denom' * g' := by rw [hGF]
    _ = 1 - PowerSeries.X := hden_g'

private lemma rowGenPoly_delannoySquare_coeff_relation (n : ℕ) :
    rowGenPoly (triPow delannoyTriangle 2) n -
        (if 1 ≤ n then (Polynomial.X + Polynomial.C 3) *
          rowGenPoly (triPow delannoyTriangle 2) (n - 1) else 0) +
        (if 2 ≤ n then (1 - Polynomial.X) *
          rowGenPoly (triPow delannoyTriangle 2) (n - 2) else 0) +
        (if 3 ≤ n then (1 - Polynomial.X) *
          rowGenPoly (triPow delannoyTriangle 2) (n - 3) else 0) -
        (if 4 ≤ n then Polynomial.X *
          rowGenPoly (triPow delannoyTriangle 2) (n - 4) else 0) =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
  let F : PowerSeries (ℝ[X]) := PowerSeries.mk fun m ↦ rowGenPoly (triPow delannoyTriangle 2) m
  have h := congr_arg (PowerSeries.coeff n) hasBivarGenFun_delannoySquare
  have hsub : (1 - PowerSeries.C (Polynomial.X + Polynomial.C 3 : ℝ[X]) * PowerSeries.X +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 2 +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * PowerSeries.X ^ 3 -
        PowerSeries.C (Polynomial.X : ℝ[X]) * PowerSeries.X ^ 4) * F =
      F - PowerSeries.C (Polynomial.X + Polynomial.C 3 : ℝ[X]) * (PowerSeries.X * F) +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * (PowerSeries.X ^ 2 * F) +
        PowerSeries.C (1 - Polynomial.X : ℝ[X]) * (PowerSeries.X ^ 3 * F) -
        PowerSeries.C (Polynomial.X : ℝ[X]) * (PowerSeries.X ^ 4 * F) := by ring
  rw [hsub] at h
  rw [map_sub, map_add, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h
  have hc1 : PowerSeries.coeff n (PowerSeries.X * F) =
      if 1 ≤ n then rowGenPoly (triPow delannoyTriangle 2) (n - 1) else 0 := by
    have heq : (PowerSeries.X : PowerSeries (ℝ[X])) =
        (PowerSeries.X : PowerSeries (ℝ[X])) ^ 1 := (pow_one _).symm
    rw [heq, PowerSeries.coeff_X_pow_mul']
    simp [F]
  have hc2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * F) =
      if 2 ≤ n then rowGenPoly (triPow delannoyTriangle 2) (n - 2) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp [F]
  have hc3 : PowerSeries.coeff n (PowerSeries.X ^ 3 * F) =
      if 3 ≤ n then rowGenPoly (triPow delannoyTriangle 2) (n - 3) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp [F]
  have hc4 : PowerSeries.coeff n (PowerSeries.X ^ 4 * F) =
      if 4 ≤ n then rowGenPoly (triPow delannoyTriangle 2) (n - 4) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp [F]
  have hc0 : PowerSeries.coeff n F = rowGenPoly (triPow delannoyTriangle 2) n := by simp [F]
  have hrhs : PowerSeries.coeff n (1 - PowerSeries.X : PowerSeries (ℝ[X])) =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases n with _ | _ | n <;> simp
  rw [hc0, hc1, hc2, hc3, hc4, hrhs] at h
  simp only [mul_ite, mul_zero] at h
  exact h

/-- Initial conditions `G_0, G_1, G_2, G_3` for the row generating polynomials of `D^2`. -/
theorem rowGenPoly_delannoySquare_initial :
    rowGenPoly (triPow delannoyTriangle 2) 0 = 1 ∧
      rowGenPoly (triPow delannoyTriangle 2) 1 = Polynomial.X + Polynomial.C 2 ∧
      rowGenPoly (triPow delannoyTriangle 2) 2 =
        Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 ∧
      rowGenPoly (triPow delannoyTriangle 2) 3 =
        Polynomial.X ^ 3 + Polynomial.C 10 * Polynomial.X ^ 2 +
          Polynomial.C 25 * Polynomial.X + Polynomial.C 12 := by
  have h0 : rowGenPoly (triPow delannoyTriangle 2) 0 = 1 := by
    simpa using rowGenPoly_delannoySquare_coeff_relation 0
  have h1 : rowGenPoly (triPow delannoyTriangle 2) 1 = Polynomial.X + Polynomial.C 2 := by
    have hr := rowGenPoly_delannoySquare_coeff_relation 1
    simp only [le_refl, ↓reduceIte, Nat.sub_self, h0, mul_one,
      ite_eq_right (by omega : ¬ 2 ≤ 1), ite_eq_right (by omega : ¬ 3 ≤ 1),
      ite_eq_right (by omega : ¬ 4 ≤ 1), ite_eq_right (by omega : (1 : ℕ) ≠ 0),
      add_zero, sub_zero] at hr
    calc rowGenPoly (triPow delannoyTriangle 2) 1
        = -1 + (Polynomial.X + Polynomial.C 3) := by linear_combination hr
      _ = Polynomial.X + Polynomial.C 2 := by simp only [map_ofNat]; ring
  have h2 : rowGenPoly (triPow delannoyTriangle 2) 2 =
      Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 := by
    have hr := rowGenPoly_delannoySquare_coeff_relation 2
    simp only [show 1 ≤ 2 by omega, ↓reduceIte, show 2 - 1 = 1 by rfl, h1,
      le_refl, Nat.sub_self, h0, mul_one,
      ite_eq_right (by omega : ¬ 3 ≤ 2), ite_eq_right (by omega : ¬ 4 ≤ 2),
      ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
      add_zero, sub_zero] at hr
    calc rowGenPoly (triPow delannoyTriangle 2) 2
        = (Polynomial.X + Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) -
            (1 - Polynomial.X) := by linear_combination hr
      _ = Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 := by
          simp only [map_ofNat]; ring
  have h3 : rowGenPoly (triPow delannoyTriangle 2) 3 =
      Polynomial.X ^ 3 + Polynomial.C 10 * Polynomial.X ^ 2 +
        Polynomial.C 25 * Polynomial.X + Polynomial.C 12 := by
    have hr := rowGenPoly_delannoySquare_coeff_relation 3
    simp only [show 1 ≤ 3 by omega, ↓reduceIte, show 3 - 1 = 2 by rfl, h2,
      show 2 ≤ 3 by omega, show 3 - 2 = 1 by rfl, h1,
      le_refl, Nat.sub_self, h0, mul_one,
      ite_eq_right (by omega : ¬ 4 ≤ 3),
      ite_eq_right (by omega : (3 : ℕ) ≠ 0), ite_eq_right (by omega : (3 : ℕ) ≠ 1),
      sub_zero] at hr
    calc rowGenPoly (triPow delannoyTriangle 2) 3
        = (Polynomial.X + Polynomial.C 3) *
              (Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5) -
            (1 - Polynomial.X) * (Polynomial.X + Polynomial.C 2) - (1 - Polynomial.X) := by
          linear_combination hr
      _ = Polynomial.X ^ 3 + Polynomial.C 10 * Polynomial.X ^ 2 +
            Polynomial.C 25 * Polynomial.X + Polynomial.C 12 := by
          simp only [map_ofNat]; ring
  exact ⟨h0, h1, h2, h3⟩

/-- Four-term polynomial recurrence for the row generating polynomials of `D^2` (`n ≥ 4`):
`G_n(X) = (X + 3) G_{n-1}(X) + (X - 1) G_{n-2}(X) + (X - 1) G_{n-3}(X) + X G_{n-4}(X)`. -/
theorem rowGenPoly_delannoySquare_recurrence {n : ℕ} (hn : 4 ≤ n) :
    rowGenPoly (triPow delannoyTriangle 2) n =
      (Polynomial.X + Polynomial.C 3) * rowGenPoly (triPow delannoyTriangle 2) (n - 1) +
        (Polynomial.X - 1) * rowGenPoly (triPow delannoyTriangle 2) (n - 2) +
        (Polynomial.X - 1) * rowGenPoly (triPow delannoyTriangle 2) (n - 3) +
        Polynomial.X * rowGenPoly (triPow delannoyTriangle 2) (n - 4) := by
  have h := rowGenPoly_delannoySquare_coeff_relation n
  simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, hn, ↓reduceIte,
    ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1)] at h
  linear_combination h

/-- Open conjecture: all row generating polynomials of the squares `A^2` and `D^2` of the Eulerian
and Delannoy triangles have only real nonpositive roots. -/
def EulerianDelannoySquareConjecture : Prop :=
  (∀ n : ℕ, (rowGenPoly (triPow eulerianTriangle 2) n).IsNonposRealRooted) ∧
    (∀ n : ℕ, (rowGenPoly (triPow delannoyTriangle 2) n).IsNonposRealRooted)

lemma eulerianDelannoySquareConjecture_def :
    EulerianDelannoySquareConjecture =
      ((∀ n : ℕ, (rowGenPoly (triPow eulerianTriangle 2) n).IsNonposRealRooted) ∧
        (∀ n : ℕ, (rowGenPoly (triPow delannoyTriangle 2) n).IsNonposRealRooted)) := by rfl

@[simp] lemma eulerianDelannoySquareConjecture_iff :
    EulerianDelannoySquareConjecture ↔
      (∀ n : ℕ, (rowGenPoly (triPow eulerianTriangle 2) n).IsNonposRealRooted) ∧
        (∀ n : ℕ, (rowGenPoly (triPow delannoyTriangle 2) n).IsNonposRealRooted) := Iff.rfl

/-- Concrete witnesses verifying the first four rows (`n = 0, 1, 2, 3`) of `A^2` and `D^2` are
nonpositive real-rooted. -/
theorem isNonposRealRooted_eulerianSquare_and_delannoySquare_initial :
    (∀ n ≤ 3, (rowGenPoly (triPow eulerianTriangle 2) n).IsNonposRealRooted) ∧
      (∀ n ≤ 3, (rowGenPoly (triPow delannoyTriangle 2) n).IsNonposRealRooted) := by
  have hD := rowGenPoly_delannoySquare_initial
  have hD0 : (rowGenPoly (triPow delannoyTriangle 2) 0).IsNonposRealRooted := by
    rw [hD.1]; exact map_one (Polynomial.C : ℝ →+* ℝ[X]) ▸ isNonposRealRooted_C_of_pos one_pos
  have hD1 : (rowGenPoly (triPow delannoyTriangle 2) 1).IsNonposRealRooted := by
    rw [hD.2.1]; exact isNonposRealRooted_X_add_C_of_nonneg (by norm_num)
  have hD2 : (rowGenPoly (triPow delannoyTriangle 2) 2).IsNonposRealRooted := by
    have hfac2 : rowGenPoly (triPow delannoyTriangle 2) 2 =
        (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 5) := by
      rw [hD.2.2.1]; simp only [map_ofNat, map_one]; ring
    rw [hfac2]
    exact isNonposRealRooted_mul (isNonposRealRooted_X_add_C_of_nonneg (by norm_num))
      (isNonposRealRooted_X_add_C_of_nonneg (by norm_num))
  have hD3 : (rowGenPoly (triPow delannoyTriangle 2) 3).IsNonposRealRooted := by
    set a : ℝ := (7 - Real.sqrt 33) / 2
    set b : ℝ := (7 + Real.sqrt 33) / 2
    have hsq33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have ha_nn : 0 ≤ a := by
      have hle : Real.sqrt 33 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp only [a]; linarith
    have hb_nn : 0 ≤ b := by
      have h0 : 0 ≤ Real.sqrt 33 := Real.sqrt_nonneg 33
      dsimp only [b]; linarith
    have hab_sum : a + b = 7 := by dsimp only [a, b]; ring
    have hab_prod : a * b = 4 := by dsimp only [a, b]; nlinarith [hsq33]
    rw [hD.2.2.2, show Polynomial.X ^ 3 + Polynomial.C 10 * Polynomial.X ^ 2 +
          Polynomial.C 25 * Polynomial.X + Polynomial.C 12 =
        (Polynomial.X + Polynomial.C 3) *
          ((Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b)) by
      have hquad : (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) =
          Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 4 := by
        have hfac : (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) =
            Polynomial.X ^ 2 + Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
          simp only [map_add, map_mul]; ring
        rw [hfac, hab_sum, hab_prod]
      rw [hquad]; simp only [map_ofNat]; ring]
    exact isNonposRealRooted_mul (isNonposRealRooted_X_add_C_of_nonneg (by norm_num))
      (isNonposRealRooted_mul (isNonposRealRooted_X_add_C_of_nonneg ha_nn)
        (isNonposRealRooted_X_add_C_of_nonneg hb_nn))
  have hA_pow : triPow eulerianTriangle 2 = triMul eulerianTriangle eulerianTriangle := by
    rw [triPow_succ, triPow_succ, triPow_zero, one_triMul isLowerTriangular_eulerianTriangle]
  have hA_init := rowGenPoly_eulerianTriangle_initial
  have hA_row : ∀ n, rowGenPoly (triPow eulerianTriangle 2) n =
      ∑ k ∈ range (n + 1), Polynomial.C (eulerianTriangle n k) * rowGenPoly eulerianTriangle k :=
    fun n ↦ by
      rw [hA_pow, rowGenPoly_triMul]
      have hdeg : (rowGenPoly eulerianTriangle n).natDegree ≤ n :=
        natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          rw [coeff_rowGenPoly, ite_eq_right (not_le.mpr hk)]
      rw [basisTransform_def]
      rw [Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hdeg)))
          fun k _ hnot ↦ by simp [notMem_support_iff.mp hnot]]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_rowGenPoly_of_isLowerTriangular isLowerTriangular_eulerianTriangle]
  have hA0 : (rowGenPoly (triPow eulerianTriangle 2) 0).IsNonposRealRooted := by
    rw [hA_row 0, Finset.sum_range_one, eulerianTriangle_zero_zero, hA_init.1, map_one, one_mul]
    exact map_one (Polynomial.C : ℝ →+* ℝ[X]) ▸ isNonposRealRooted_C_of_pos one_pos
  have hA1 : (rowGenPoly (triPow eulerianTriangle 2) 1).IsNonposRealRooted := by
    rw [hA_row 1, Finset.sum_range_succ, Finset.sum_range_one, eulerianTriangle_succ_zero,
      eulerianTriangle_succ_succ, Nat.eulerianNumber_zero_right, Nat.cast_one, hA_init.2.1]
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
    rw [← mul_one (Polynomial.X : ℝ[X])]
    exact isNonposRealRooted_X_mul (map_one (Polynomial.C : ℝ →+* ℝ[X]) ▸
      isNonposRealRooted_C_of_pos one_pos)
  have hA2 : (rowGenPoly (triPow eulerianTriangle 2) 2).IsNonposRealRooted := by
    rw [hA_row 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      eulerianTriangle_succ_zero, eulerianTriangle_succ_succ, eulerianTriangle_succ_succ,
      Nat.eulerianNumber_zero_right, Nat.eulerianNumber_pred (by omega : 1 ≤ 2),
      Nat.cast_one, hA_init.2.1, hA_init.2.2.1]
    have heq : (Polynomial.C 0 * rowGenPoly eulerianTriangle 0 +
          Polynomial.C 1 * Polynomial.X +
          Polynomial.C 1 * (Polynomial.X ^ 2 + Polynomial.X) : ℝ[X]) =
        Polynomial.X * (Polynomial.X + Polynomial.C 2) := by
      simp only [map_zero, map_one, map_ofNat]; ring
    rw [heq]
    exact isNonposRealRooted_X_mul (isNonposRealRooted_X_add_C_of_nonneg (by norm_num))
  have hA3 : (rowGenPoly (triPow eulerianTriangle 2) 3).IsNonposRealRooted := by
    have h30 : eulerianTriangle 3 0 = 0 := eulerianTriangle_succ_zero 2
    have h31 : eulerianTriangle 3 1 = 1 := by
      rw [eulerianTriangle_succ_succ, Nat.eulerianNumber_zero_right, Nat.cast_one]
    have h32 : eulerianTriangle 3 2 = 4 := by
      have he31 : Nat.eulerianNumber 3 1 = 4 := by
        rw [Nat.eulerianNumber_succ_succ, Nat.eulerianNumber_pred (by omega : 1 ≤ 2),
          Nat.eulerianNumber_zero_right]
      rw [eulerianTriangle_succ_succ, he31]; norm_num
    have h33 : eulerianTriangle 3 3 = 1 := by
      rw [eulerianTriangle_succ_succ, Nat.eulerianNumber_pred (by omega : 1 ≤ 3), Nat.cast_one]
    rw [hA_row 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h30, h31, h32, h33, hA_init.2.1, hA_init.2.2.1, hA_init.2.2.2]
    set a : ℝ := 4 - Real.sqrt 10
    set b : ℝ := 4 + Real.sqrt 10
    have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have ha_nn : 0 ≤ a := by
      have hlt : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp only [a]; linarith
    have hb_nn : 0 ≤ b := by
      have h0 : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
      dsimp only [b]; linarith
    have hab_sum : a + b = 8 := by dsimp only [a, b]; ring
    have hab_prod : a * b = 6 := by dsimp only [a, b]; nlinarith [hsq10]
    have hpoly : (Polynomial.C 0 * rowGenPoly eulerianTriangle 0 + Polynomial.C 1 * Polynomial.X +
          Polynomial.C 4 * (Polynomial.X ^ 2 + Polynomial.X) +
          Polynomial.C 1 *
            (Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.X) : ℝ[X]) =
        Polynomial.X * ((Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b)) := by
      have hquad : (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) =
          Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 6 := by
        have hfac : (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) =
            Polynomial.X ^ 2 + Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
          simp only [map_add, map_mul]; ring
        rw [hfac, hab_sum, hab_prod]
      rw [hquad]
      simp only [map_zero, map_one, map_ofNat]
      ring
    rw [hpoly]
    exact isNonposRealRooted_X_mul (isNonposRealRooted_mul
      (isNonposRealRooted_X_add_C_of_nonneg ha_nn)
      (isNonposRealRooted_X_add_C_of_nonneg hb_nn))
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rcases n with _ | _ | _ | _ | n <;> [exact hA0; exact hA1; exact hA2; exact hA3; omega]
  · rcases n with _ | _ | _ | _ | n <;> [exact hD0; exact hD1; exact hD2; exact hD3; omega]

end DelannoySquare

end Papers.arxiv_2607_01572
