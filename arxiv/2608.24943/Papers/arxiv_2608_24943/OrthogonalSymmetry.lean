module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Brezhnev, "A Note on the Measure of
   Vector and Pythagorean Theorem", arXiv:2608.24943 (v1), https://arxiv.org/abs/2608.24943.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24943.FunctionalEq
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Module

/-!
# Orthogonal Symmetry, Rotation Emergence, and Theorem 1

This module formalizes Steps `(II)` and `(III)` and **Theorem 1** of `arXiv:2608.24943v1`
(`QMP-arXiv.tex`, lines 695–720 and 890–1077):

1. For `p > 1`, invariance of `x ^ (2 * p) + y ^ (2 * p)` under a `2 × 2` linear coordinate
   transformation forces the matrix to be one of the 8 discrete signed permutation matrices,
   admitting no nontrivial rotations (`QMP-arXiv.tex:966-980`).
2. `𝔅`-invariance (`QMP-arXiv.tex:981-991`) uniquely selects `p = 1`, whose invariance group is
   the orthogonal group `O(2)` (`Matrix.orthogonalGroup (Fin 2) ℝ`) and whose orientation-preserving
   subgroup is `SO(2)` (`Matrix.specialOrthogonalGroup (Fin 2) ℝ`), realized by rotations
   `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`.
3. **Theorem 1**: On a 2-dimensional real vector space `V`, any `𝔅`-invariant quantitative
   measure `Q` with smooth ray profiles admits an orthogonal basis `(u, v)` with quadratic
   representation `Q (a • u + b • v) = Q u * (a ^ 2 + b ^ 2)`, orthogonal basis transitions in
   `O(2)` / `SO(2)`, and the gauge-invariant Pythagorean identity `a ^ 2 + b ^ 2 = c ^ 2` for
   right-angled triangles `a • u + b • v = c • w`.

## Main declarations

- `IsSignedPermMatrix2`: predicate characterizing the 8 signed permutation matrices of size `2 × 2`.
- `l2p_invariant_forces_signed_perm`: proof that `p ≥ 2` collapses coordinate changes to
  `IsSignedPermMatrix2`.
- `rotationMatrix2`: planar rotation matrix `R(θ)` in `SO(2)`.
- `l2_invariant_iff_mem_orthogonalGroup`: equivalence between invariance of `x ^ 2 + y ^ 2` and
  membership in `Matrix.orthogonalGroup (Fin 2) ℝ`.
- `IsBInvariantAlephPair`: existence of a nontrivial (non-signed-permutation) normalized admissible
  basis change (`𝔅`-invariance).
- `theorem1_pythagorean_representation` and `right_triangle_pythagorean_identity`: **Theorem 1**.

## Source correspondence

- `QMP-arXiv.tex`, lines 695–720: Theorem 1 statement.
- `QMP-arXiv.tex`, lines 890–991: Step `(II)`, elimination of `p > 1`, emergence of `p = 1`
  and `SO(2)` rotations.
- `QMP-arXiv.tex`, lines 995–1077: Step `(III)`, orthogonal bases, right-angled triangles, and
  gauge-invariant identity `a ^ 2 + b ^ 2 = c ^ 2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_24943

section MatrixInvariance

/-- Predicate characterizing the 8 signed permutation matrices in `Mat_{2 × 2}(ℝ)`:
diagonal matrices `diag(±1, ±1)` and anti-diagonal matrices `antidiag(±1, ±1)`
(`QMP-arXiv.tex:969-973`). -/
@[expose]
public def IsSignedPermMatrix2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ((M 0 0) ^ 2 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ (M 1 1) ^ 2 = 1) ∨
    (M 0 0 = 0 ∧ (M 0 1) ^ 2 = 1 ∧ (M 1 0) ^ 2 = 1 ∧ M 1 1 = 0)

@[simp]
public theorem isSignedPermMatrix2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSignedPermMatrix2 M ↔
      ((M 0 0) ^ 2 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ (M 1 1) ^ 2 = 1) ∨
        (M 0 0 = 0 ∧ (M 0 1) ^ 2 = 1 ∧ (M 1 0) ^ 2 = 1 ∧ M 1 1 = 0) :=
  Iff.rfl

/-- **Elimination of `p > 1` (`QMP-arXiv.tex:943-973`)**: If `p ≥ 2` and `M` preserves the
`2p`-power sum `x ^ (2 * p) + y ^ (2 * p)` for all `x, y ∈ ℝ`, then `M` must be a signed
permutation matrix (`IsSignedPermMatrix2 M`). -/
public theorem l2p_invariant_forces_signed_perm {p : ℕ} (hp : 2 ≤ p)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hinv : ∀ x y : ℝ, x ^ (2 * p) + y ^ (2 * p) =
      (M 0 0 * x + M 0 1 * y) ^ (2 * p) + (M 1 0 * x + M 1 1 * y) ^ (2 * p)) :
    IsSignedPermMatrix2 M := by
  set a : ℝ := M 0 0
  set b : ℝ := M 0 1
  set c : ℝ := M 1 0
  set d : ℝ := M 1 1
  have h10 : a ^ (2 * p) + c ^ (2 * p) = 1 := by
    have h := hinv 1 0
    simp only [mul_one, mul_zero, add_zero, one_pow] at h
    rw [zero_pow (by omega : 2 * p ≠ 0), add_zero] at h
    exact h.symm
  have h01 : b ^ (2 * p) + d ^ (2 * p) = 1 := by
    have h := hinv 0 1
    simp only [mul_zero, mul_one, zero_add, one_pow] at h
    rw [zero_pow (by omega : 2 * p ≠ 0), zero_add] at h
    exact h.symm
  let lhs : ℝ → ℝ := fun y ↦ 1 + y ^ (2 * p)
  let rhs : ℝ → ℝ := fun y ↦ (a + b * y) ^ (2 * p) + (c + d * y) ^ (2 * p)
  have heq_fun : lhs = rhs := by
    ext y
    have h := hinv 1 y
    simp only [mul_one, one_pow] at h
    exact h
  have h2p_ge : 4 ≤ 2 * p := by omega
  have hlhs_d1 : ∀ y : ℝ, HasDerivAt lhs ((2 * p : ℕ) * y ^ (2 * p - 1)) y := by
    intro y
    exact (hasDerivAt_pow (2 * p) y).const_add (1 : ℝ)
  have hlhs_d2 : HasDerivAt (fun y : ℝ ↦ ((2 * p : ℕ) : ℝ) * y ^ (2 * p - 1)) 0 0 := by
    have h1 := (hasDerivAt_pow (2 * p - 1) (0 : ℝ)).const_mul ((2 * p : ℕ) : ℝ)
    have hexp : 2 * p - 1 - 1 ≠ 0 := by omega
    rw [zero_pow hexp] at h1
    convert h1 using 1
    ring
  have hrhs_d1 : ∀ y : ℝ, HasDerivAt rhs
      (((2 * p : ℕ) : ℝ) * b * (a + b * y) ^ (2 * p - 1) +
        ((2 * p : ℕ) : ℝ) * d * (c + d * y) ^ (2 * p - 1)) y := by
    intro y
    have hlin1 : HasDerivAt (fun t : ℝ ↦ a + b * t) b y := by
      convert ((hasDerivAt_id y).const_mul b).const_add a using 1
      · rfl
      · exact (mul_one b).symm
    have hlin2 : HasDerivAt (fun t : ℝ ↦ c + d * t) d y := by
      convert ((hasDerivAt_id y).const_mul d).const_add c using 1
      · rfl
      · exact (mul_one d).symm
    have hp1 := hlin1.pow (2 * p)
    have hp2 := hlin2.pow (2 * p)
    convert hp1.fun_add hp2 using 1
    ring
  have hd1_eq : (fun y : ℝ ↦ ((2 * p : ℕ) : ℝ) * y ^ (2 * p - 1)) =
      (fun y : ℝ ↦ ((2 * p : ℕ) : ℝ) * b * (a + b * y) ^ (2 * p - 1) +
        ((2 * p : ℕ) : ℝ) * d * (c + d * y) ^ (2 * p - 1)) := by
    ext y
    have h1 := (hlhs_d1 y).deriv
    have h2 := (hrhs_d1 y).deriv
    rw [heq_fun] at h1
    exact h1.symm.trans h2
  have hrhs_d2 : HasDerivAt
      (fun y : ℝ ↦ ((2 * p : ℕ) : ℝ) * b * (a + b * y) ^ (2 * p - 1) +
        ((2 * p : ℕ) : ℝ) * d * (c + d * y) ^ (2 * p - 1))
      (((2 * p : ℕ) : ℝ) * ((2 * p - 1 : ℕ) : ℝ) *
        (a ^ (2 * p - 2) * b ^ 2 + c ^ (2 * p - 2) * d ^ 2)) 0 := by
    have hlin1 : HasDerivAt (fun t : ℝ ↦ a + b * t) b 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a using 1
      · rfl
      · exact (mul_one b).symm
    have hlin2 : HasDerivAt (fun t : ℝ ↦ c + d * t) d 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c using 1
      · rfl
      · exact (mul_one d).symm
    have hq1 := (hlin1.pow (2 * p - 1)).const_mul (((2 * p : ℕ) : ℝ) * b)
    have hq2 := (hlin2.pow (2 * p - 1)).const_mul (((2 * p : ℕ) : ℝ) * d)
    have hexp_sub : 2 * p - 1 - 1 = 2 * p - 2 := by omega
    rw [hexp_sub] at hq1 hq2
    convert hq1.fun_add hq2 using 1
    simp only [mul_zero, add_zero]
    ring
  have hd2_val : ((2 * p : ℕ) : ℝ) * ((2 * p - 1 : ℕ) : ℝ) *
      (a ^ (2 * p - 2) * b ^ 2 + c ^ (2 * p - 2) * d ^ 2) = 0 := by
    have h1 := hlhs_d2.deriv
    have h2 := hrhs_d2.deriv
    rw [hd1_eq] at h1
    exact h2.symm.trans h1
  have hcoeff_pos : (0 : ℝ) < ((2 * p : ℕ) : ℝ) * ((2 * p - 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (2 * p : ℕ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (2 * p - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos h1 h2
  have hsum_sq0 : a ^ (2 * p - 2) * b ^ 2 + c ^ (2 * p - 2) * d ^ 2 = 0 :=
    (mul_eq_zero.mp hd2_val).resolve_left hcoeff_pos.ne'
  have heven_sub : Even (2 * p - 2) := ⟨p - 1, by omega⟩
  have hterm1_nn : 0 ≤ a ^ (2 * p - 2) * b ^ 2 :=
    mul_nonneg (heven_sub.pow_nonneg a) (sq_nonneg b)
  have hterm2_nn : 0 ≤ c ^ (2 * p - 2) * d ^ 2 :=
    mul_nonneg (heven_sub.pow_nonneg c) (sq_nonneg d)
  have ht1 : a ^ (2 * p - 2) * b ^ 2 = 0 := le_antisymm (by linarith) hterm1_nn
  have ht2 : c ^ (2 * p - 2) * d ^ 2 = 0 := le_antisymm (by linarith) hterm2_nn
  have hab : a * b = 0 := by
    rcases mul_eq_zero.mp ht1 with ha | hb
    · rw [eq_zero_of_pow_eq_zero ha, zero_mul]
    · rw [eq_zero_of_pow_eq_zero hb, mul_zero]
  have hcd : c * d = 0 := by
    rcases mul_eq_zero.mp ht2 with hc | hd
    · rw [eq_zero_of_pow_eq_zero hc, zero_mul]
    · rw [eq_zero_of_pow_eq_zero hd, mul_zero]
  have hpow_one : ∀ x : ℝ, x ^ (2 * p) = 1 → x ^ 2 = 1 := by
    intro x hx
    have h1 : (x ^ 2) ^ p = 1 ^ p := by
      rw [← pow_mul, hx, one_pow]
    have hnn : 0 ≤ x ^ 2 := sq_nonneg x
    exact (pow_left_inj₀ hnn zero_le_one (by omega : p ≠ 0)).mp h1
  dsimp [IsSignedPermMatrix2]
  change (a ^ 2 = 1 ∧ b = 0 ∧ c = 0 ∧ d ^ 2 = 1) ∨ (a = 0 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ d = 0)
  rcases mul_eq_zero.mp hab with ha0 | hb0
  · right
    rw [ha0, zero_pow (by omega : 2 * p ≠ 0), zero_add] at h10
    have hc2 : c ^ 2 = 1 := hpow_one c h10
    have hc_ne : c ≠ 0 := by intro hc0; rw [hc0] at hc2; norm_num at hc2
    have hd0 : d = 0 := (mul_eq_zero.mp hcd).resolve_left hc_ne
    rw [hd0, zero_pow (by omega : 2 * p ≠ 0), add_zero] at h01
    exact ⟨ha0, hpow_one b h01, hc2, hd0⟩
  · left
    rw [hb0, zero_pow (by omega : 2 * p ≠ 0), zero_add] at h01
    have hd2 : d ^ 2 = 1 := hpow_one d h01
    have hd_ne : d ≠ 0 := by intro hd0; rw [hd0] at hd2; norm_num at hd2
    have hc0 : c = 0 := (mul_eq_zero.mp hcd).resolve_right hd_ne
    rw [hc0, zero_pow (by omega : 2 * p ≠ 0), add_zero] at h10
    exact ⟨hpow_one a h10, hb0, hc0, hd2⟩

/-- Planar rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]` (`QMP-arXiv.tex:985-988`). -/
@[expose]
public noncomputable def rotationMatrix2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

@[simp]
public theorem rotationMatrix2_zero_zero (θ : ℝ) : rotationMatrix2 θ 0 0 = Real.cos θ := rfl

@[simp]
public theorem rotationMatrix2_zero_one (θ : ℝ) : rotationMatrix2 θ 0 1 = -Real.sin θ := rfl

@[simp]
public theorem rotationMatrix2_one_zero (θ : ℝ) : rotationMatrix2 θ 1 0 = Real.sin θ := rfl

@[simp]
public theorem rotationMatrix2_one_one (θ : ℝ) : rotationMatrix2 θ 1 1 = Real.cos θ := rfl

/-- Any rotation with `sin θ ≠ 0` and `cos θ ≠ 0` is not a signed permutation matrix, ruling out
`p > 1` under `𝔅`-invariance (`QMP-arXiv.tex:974-981`). -/
public theorem no_nontrivial_rotation_isSignedPermMatrix2 {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) :
    ¬ IsSignedPermMatrix2 (rotationMatrix2 θ) := by
  simp only [IsSignedPermMatrix2, rotationMatrix2_zero_zero, rotationMatrix2_zero_one,
    rotationMatrix2_one_zero, rotationMatrix2_one_one, neg_eq_zero]
  rintro (⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩)
  · exact hsin h2
  · exact hcos h1

/-- **Characterization of `O(2)` (`QMP-arXiv.tex:964`)**: A `2 × 2` real matrix `M` preserves
the quadratic form `x ^ 2 + y ^ 2` iff `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
public theorem l2_invariant_iff_mem_orthogonalGroup (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x y : ℝ, x ^ 2 + y ^ 2 =
      (M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2) ↔
    M ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  constructor
  · intro hinv
    have h10 : (M 0 0) ^ 2 + (M 1 0) ^ 2 = 1 := by
      have h := hinv 1 0
      simpa using h.symm
    have h01 : (M 0 1) ^ 2 + (M 1 1) ^ 2 = 1 := by
      have h := hinv 0 1
      simpa using h.symm
    have h11 : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
      have h := hinv 1 1
      simp only [mul_one, one_pow] at h
      linarith
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
        ↓reduceIte]
      change M 0 0 * M 0 0 + M 1 0 * M 1 0 = 1
      linarith
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]
      exact h11
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
        Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte]
      linarith
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
        ↓reduceIte]
      change M 0 1 * M 0 1 + M 1 1 * M 1 1 = 1
      linarith
  · intro horth x y
    have h00 := congrFun (congrFun horth 0) 0
    have h01 := congrFun (congrFun horth 0) 1
    have h11 := congrFun (congrFun horth 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01 h11
    calc x ^ 2 + y ^ 2 = (M 0 0 * M 0 0 + M 1 0 * M 1 0) * x ^ 2 +
          2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) * x * y +
          (M 0 1 * M 0 1 + M 1 1 * M 1 1) * y ^ 2 := by
          rw [h00, h01, h11]
          ring
      _ = (M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2 := by ring

/-- Every planar rotation matrix `rotationMatrix2 θ` lies in `SO(2)`
(`Matrix.specialOrthogonalGroup (Fin 2) ℝ`). -/
public theorem rotationMatrix2_mem_specialOrthogonalGroup (θ : ℝ) :
    rotationMatrix2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, ← l2_invariant_iff_mem_orthogonalGroup]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · simp only [rotationMatrix2_zero_zero, rotationMatrix2_zero_one, rotationMatrix2_one_zero,
      rotationMatrix2_one_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    calc x ^ 2 + y ^ 2 = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x ^ 2 + y ^ 2) := by
          rw [hsc, one_mul]
      _ = (Real.cos θ * x + -Real.sin θ * y) ^ 2 + (Real.sin θ * x + Real.cos θ * y) ^ 2 := by
          ring
  · rw [Matrix.det_fin_two]
    simp only [rotationMatrix2_zero_zero, rotationMatrix2_zero_one, rotationMatrix2_one_zero,
      rotationMatrix2_one_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith

end MatrixInvariance

section Theorem1

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- **`𝔅`-invariance on `V` (`QMP-arXiv.tex:546-601, 890-991`)**: An admissible `ℵ`-pair `(u, v)`
admits at least one nontrivial (non-signed-permutation) normalized admissible `ℵ`-pair
`(u', v')` in its span with `Q u' = Q u` (e.g. a rotated orthogonal basis). -/
@[expose]
public def IsBInvariantAlephPair (Q : QuantitativeMeasure V) (u v : V) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
    ¬ IsSignedPermMatrix2 M ∧
    IsAdmissibleAlephPair Q (M 0 0 • u + M 1 0 • v) (M 0 1 • u + M 1 1 • v) ∧
    Q (M 0 0 • u + M 1 0 • v) = Q u

/-- **Theorem 1 (`QMP-arXiv.tex:696-720, 890-1077`)**: On a 2-dimensional real vector space `V`,
any `𝔅`-invariant quantitative measure `Q` with smooth ray profiles along an admissible `ℵ`-pair
`(u, v)` (`0 < Q u`) satisfies:
1. `(u, v)` is linearly independent (hence forms a basis of `V`).
2. `Q (a • u + b • v) = Q u * (a ^ 2 + b ^ 2)` for all `a, b ∈ ℝ` (eq. `(6)`).
3. Any normalized admissible `ℵ`-pair `(u', v')` (`Q u' = Q u`) related to `(u, v)` by a matrix
   `M` satisfies `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ` (`O(2)`). -/
public theorem theorem1_pythagorean_representation {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hBinv : IsBInvariantAlephPair Q u v) :
    LinearIndependent ℝ ![u, v] ∧
      (∀ a b : ℝ, Q (a • u + b • v) = Q u * (a ^ 2 + b ^ 2)) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        IsAdmissibleAlephPair Q (M 0 0 • u + M 1 0 • v) (M 0 1 • u + M 1 1 • v) →
        Q (M 0 0 • u + M 1 0 • v) = Q u →
        M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) := by
  have hlin : LinearIndependent ℝ ![u, v] :=
    linearIndependent_of_isAdmissibleAlephPair hadm hQu (hsmooth u).continuous
  obtain ⟨p, hp_pos, hp_rep⟩ := coord_representation_even_pow hadm hQu (hsmooth u)
  rcases hBinv with ⟨M₀, hM₀_not_perm, hadm₀, hQu₀⟩
  set u₀ : V := M₀ 0 0 • u + M₀ 1 0 • v
  set v₀ : V := M₀ 0 1 • u + M₀ 1 1 • v
  have hQu₀_pos : 0 < Q u₀ := hQu₀ ▸ hQu
  obtain ⟨p₀, hp₀_pos, hp₀_rep⟩ := coord_representation_even_pow hadm₀ hQu₀_pos (hsmooth u₀)
  have hcomb : ∀ x y : ℝ, x • u₀ + y • v₀ =
      (M₀ 0 0 * x + M₀ 0 1 * y) • u + (M₀ 1 0 * x + M₀ 1 1 * y) • v := by
    intro x y
    dsimp [u₀, v₀]
    module
  have hp_eq_p₀ : p = p₀ := by
    have h2 := hp₀_rep 1 0
    have hcomb10 := hcomb 1 0
    rw [hcomb10, hp_rep, hQu₀] at h2
    have hpow_sum : (M₀ 0 0) ^ (2 * p) + (M₀ 1 0) ^ (2 * p) = 1 := by
      have hcancel := mul_right_cancel₀ hQu.ne' h2
      simp only [mul_one, mul_zero, add_zero, one_pow,
        zero_pow (by omega : 2 * p₀ ≠ 0)] at hcancel
      exact hcancel
    have hxy : ∀ x y : ℝ, x ^ (2 * p₀) + y ^ (2 * p₀) =
        (M₀ 0 0 * x + M₀ 0 1 * y) ^ (2 * p) + (M₀ 1 0 * x + M₀ 1 1 * y) ^ (2 * p) := by
      intro x y
      have h := hp₀_rep x y
      rw [hcomb x y, hp_rep, hQu₀] at h
      exact (mul_right_cancel₀ hQu.ne' h).symm
    by_contra hp_ne
    have hdeg_eq : ∀ x : ℝ, x ^ (2 * p₀) =
        ((M₀ 0 0) ^ (2 * p) + (M₀ 1 0) ^ (2 * p)) * x ^ (2 * p) := by
      intro x
      have h := hxy x 0
      simp only [mul_zero, add_zero, zero_pow (by omega : 2 * p₀ ≠ 0)] at h
      calc x ^ (2 * p₀) = (M₀ 0 0 * x) ^ (2 * p) + (M₀ 1 0 * x) ^ (2 * p) := h
        _ = ((M₀ 0 0) ^ (2 * p) + (M₀ 1 0) ^ (2 * p)) * x ^ (2 * p) := by ring
    simp only [hpow_sum, one_mul] at hdeg_eq
    have h2' : (2 : ℝ) ^ (2 * p₀) = (2 : ℝ) ^ (2 * p) := hdeg_eq 2
    have hinj : 2 * p₀ = 2 * p :=
      (pow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp h2'
    omega
  have hp1 : p = 1 := by
    by_contra hp_ne1
    have hp_ge2 : 2 ≤ p := by omega
    have hinv_M₀ : ∀ x y : ℝ, x ^ (2 * p) + y ^ (2 * p) =
        (M₀ 0 0 * x + M₀ 0 1 * y) ^ (2 * p) + (M₀ 1 0 * x + M₀ 1 1 * y) ^ (2 * p) := by
      intro x y
      have h := hp₀_rep x y
      rw [hcomb x y, hp_rep, hQu₀, ← hp_eq_p₀] at h
      exact (mul_right_cancel₀ hQu.ne' h).symm
    exact hM₀_not_perm (l2p_invariant_forces_signed_perm hp_ge2 hinv_M₀)
  have hquad : ∀ a b : ℝ, Q (a • u + b • v) = Q u * (a ^ 2 + b ^ 2) := by
    intro a b
    rw [hp_rep a b, hp1]
    ring
  refine ⟨hlin, hquad, fun M hadmM hQuM ↦ ?_⟩
  set uM : V := M 0 0 • u + M 1 0 • v
  set vM : V := M 0 1 • u + M 1 1 • v
  have hQuM_pos : 0 < Q uM := hQuM ▸ hQu
  obtain ⟨pM, hpM_pos, hpM_rep⟩ := coord_representation_even_pow hadmM hQuM_pos (hsmooth uM)
  have hcombM : ∀ x y : ℝ, x • uM + y • vM =
      (M 0 0 * x + M 0 1 * y) • u + (M 1 0 * x + M 1 1 * y) • v := by
    intro x y
    dsimp [uM, vM]
    module
  have hpM1 : pM = 1 := by
    have h1 := hpM_rep 1 0
    rw [hcombM 1 0, hquad, hQuM] at h1
    have hsum1 : (M 0 0) ^ 2 + (M 1 0) ^ 2 = 1 := by
      have h1' : Q u * ((M 0 0) ^ 2 + (M 1 0) ^ 2) = Q u * 1 := by
        simpa [mul_one, mul_zero, add_zero, one_pow,
          zero_pow (by omega : 2 * pM ≠ 0)] using h1
      exact mul_left_cancel₀ hQu.ne' h1'
    have h2 := hpM_rep 2 0
    rw [hcombM 2 0, hquad, hQuM] at h2
    have h2' : Q u * (((M 0 0) ^ 2 + (M 1 0) ^ 2) * (2 : ℝ) ^ 2) = Q u * (2 : ℝ) ^ (2 * pM) := by
      have h2_simp := h2
      simp only [mul_zero, add_zero, zero_pow (by omega : 2 * pM ≠ 0)] at h2_simp
      calc Q u * (((M 0 0) ^ 2 + (M 1 0) ^ 2) * (2 : ℝ) ^ 2)
          = Q u * ((M 0 0 * 2) ^ 2 + (M 1 0 * 2) ^ 2) := by ring
        _ = (2 : ℝ) ^ (2 * pM) * Q u := h2_simp
        _ = Q u * (2 : ℝ) ^ (2 * pM) := by ring
    have hpow2 := mul_left_cancel₀ hQu.ne' h2'
    rw [hsum1, one_mul] at hpow2
    have hidx : 2 = 2 * pM :=
      (pow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp hpow2
    omega
  rw [← l2_invariant_iff_mem_orthogonalGroup]
  intro x y
  have h := hpM_rep x y
  rw [hcombM x y, hquad, hQuM, hpM1] at h
  have h' : Q u * ((M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2) =
      Q u * (x ^ 2 + y ^ 2) := by
    calc Q u * ((M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2)
        = (x ^ (2 * 1) + y ^ (2 * 1)) * Q u := h
      _ = Q u * (x ^ 2 + y ^ 2) := by ring
  exact (mul_left_cancel₀ hQu.ne' h').symm

/-- **Gauge-invariant Pythagorean identity (`QMP-arXiv.tex:710-714, 1038-1067`)**: For a right
triangle `a • u + b • v = c • w` where `(u, v)` is a `𝔅`-invariant admissible `ℵ`-pair and
`w` is normalized to the same gauge (`Q w = Q u`), `a ^ 2 + b ^ 2 = c ^ 2`. -/
public theorem right_triangle_pythagorean_identity {Q : QuantitativeMeasure V} {u v w : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ∀ z : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • z)))
    (hBinv : IsBInvariantAlephPair Q u v)
    (hQw : Q w = Q u)
    {a b c : ℝ} (htri : a • u + b • v = c • w) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  obtain ⟨_, hquad, _⟩ := theorem1_pythagorean_representation hadm hQu hsmooth hBinv
  rcases hadm.scalar_action with ⟨C, hC⟩
  have hQcw : Q (c • w) = c ^ 2 * Q u := by
    have h1 : Q (c • w) = C c (Q w) := hC c w
    have h2 : C c (Q w) = Q (c • u) := by rw [hQw, ← hC c u]
    have h3 : Q (c • u) = Q u * (c ^ 2 + 0 ^ 2) := by
      simpa using hquad c 0
    rw [h1, h2, h3]
    ring
  have hQlhs : Q (a • u + b • v) = Q u * (a ^ 2 + b ^ 2) := hquad a b
  rw [htri, hQcw] at hQlhs
  exact mul_left_cancel₀ hQu.ne' (by linarith)

end Theorem1

end Papers.arxiv_2608_24943
