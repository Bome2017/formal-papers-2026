module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.PolytopeCompounds
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hopf Fibration Rails, the $\mathrm{SO}(3)$ Double Cover, and Binary Lifts

This module builds on `Papers.«arxiv-2602.06095».PolytopeCompounds` to formalize the special
orthogonal groups $\mathrm{SO}(3)$ and $\mathrm{SO}(4)$, fixed-point-free left and right unit
quaternion actions on $S^3 \subset \mathbb{H}$, Hopf fibration great-circle rails and their
opposite handedness, the surjective two-to-one double cover $\mathrm{unitary}(\mathbb{H})
\twoheadrightarrow \mathrm{SO}(3)$ with kernel $\{\pm 1\}$, and binary lifts $G^*$ of cardinality
$2|G|$ under standard Lean axioms. Binary tetrahedral and octahedral groups ($T^* = V_{24}$,
$O^* = V_{48}$) and cyclic groups $C_n$ are formalized in `BinaryTetrahedral` and
`BinaryOctahedral`.

## Main declarations

* `Papers.«arxiv-2602.06095».specialOrthogonalGroup`, `Papers.«arxiv-2602.06095».SO3`,
  `Papers.«arxiv-2602.06095».SO4`, `Papers.«arxiv-2602.06095».leftMulSO4`,
  `Papers.«arxiv-2602.06095».rightMulSO4`: special orthogonal groups of Euclidean spaces and
  fixed-point-free left and right unit quaternion actions on $S^3$.
* `Papers.«arxiv-2602.06095».railQuat`, `Papers.«arxiv-2602.06095».hopfMap`,
  `Papers.«arxiv-2602.06095».railQuat_mul_orth`, `Papers.«arxiv-2602.06095».mul_railQuat_orth`,
  `Papers.«arxiv-2602.06095».railQuat_inv_mul_orth_mul`: circle subgroup parametrizations along
  unit imaginary axes, Hopf fibration invariance under right rail multiplication, opposite
  handedness of left versus right rail multiplication, and clockwise $2\theta$-conjugation.
* `Papers.«arxiv-2602.06095».imToEuclidean3`, `Papers.«arxiv-2602.06095».quatToSO3`,
  `Papers.«arxiv-2602.06095».quatConjRight`, `Papers.«arxiv-2602.06095».quatToSO3_surjective`,
  `Papers.«arxiv-2602.06095».binaryLift`, `Papers.«arxiv-2602.06095».card_binaryLift`: the
  surjective two-to-one double cover $\mathrm{unitary}(\mathbb{H}) \to \mathrm{SO}(3)$ with kernel
  $\{\pm 1\}$ and binary lifts $G^*$ of cardinality $2|G|$.

## Source correspondence

* `4DLO_bridges.tex`, lines 100, 213–226 in `arXiv:2602.06095v2`.
-/

public section

open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2602_06095

/-! ### Special Orthogonal Groups and Unit Quaternion Actions -/

/-- The special orthogonal group $\mathrm{SO}(V)$ of a finite-dimensional real inner product space,
consisting of linear isometric equivalences of determinant $1$. -/
noncomputable def specialOrthogonalGroup (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {g | LinearMap.det g.toLinearMap = 1}
  one_mem' := LinearMap.det_id
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change LinearMap.det (g₁.toLinearMap.comp g₂.toLinearMap) = 1
    rw [LinearMap.det_comp, h₁, h₂, mul_one]
  inv_mem' {g} h := by
    have hcomp : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by
      ext x; exact g.apply_symm_apply x
    have hdet := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, h, one_mul, LinearMap.det_id] at hdet
    exact hdet

@[simp, grind =] theorem mem_specialOrthogonalGroup_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {g : V ≃ₗᵢ[ℝ] V} :
    g ∈ specialOrthogonalGroup V ↔ LinearMap.det g.toLinearMap = 1 := by
  rfl

/-- The 3-dimensional special orthogonal group $\mathrm{SO}(3)$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable abbrev SO3 :
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))

/-- The 4-dimensional special orthogonal group $\mathrm{SO}(4)$ on $\mathbb{H}$. -/
noncomputable abbrev SO4 : Subgroup (ℍ ≃ₗᵢ[ℝ] ℍ) :=
  specialOrthogonalGroup ℍ

/-- A quaternion lies in `unitary ℍ` if and only if its Euclidean norm is `1`. -/
@[simp, grind =] theorem mem_unitary_quaternion_iff (q : ℍ) :
    q ∈ unitary ℍ ↔ ‖q‖ = 1 := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, and_self]
  constructor
  · intro h
    have hns : Quaternion.normSq q = 1 := by
      simpa using congrArg (fun x : ℍ => x.re) h
    rw [Quaternion.normSq_eq_norm_mul_self] at hns
    nlinarith [norm_nonneg q]
  · intro hn
    have hns : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hn, mul_one]
    rw [hns, Quaternion.coe_one]

theorem norm_coe_unitary (q : unitary ℍ) : ‖(q : ℍ)‖ = 1 :=
  (mem_unitary_quaternion_iff q.1).mp q.2

@[simp, grind =] theorem normSq_coe_unitary (q : unitary ℍ) : Quaternion.normSq (q : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_coe_unitary, mul_one]

private lemma coe_unitary_ne_zero (q : unitary ℍ) : (q : ℍ) ≠ 0 := by
  intro h; have hn := norm_coe_unitary q; simp [h] at hn

private lemma inv_coe_unitary (q : unitary ℍ) : (q : ℍ)⁻¹ = star (q : ℍ) := by
  rw [Quaternion.inv_def, normSq_coe_unitary, inv_one, one_smul]

@[simp, grind =] theorem coe_inv_unitary (q : unitary ℍ) :
    ((q⁻¹ : unitary ℍ) : ℍ) = star (q : ℍ) := by rfl

/-- Left multiplication by a unit quaternion `q` as a linear isometric equivalence of
$\mathbb{H}$. -/
noncomputable def leftMulIsom (q : unitary ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := (q : ℍ) * x
  map_add' x y := mul_add (q : ℍ) x y
  map_smul' c x := mul_smul_comm c (q : ℍ) x
  invFun x := star (q : ℍ) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Unitary.star_mul_self_of_mem q.2, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Unitary.mul_star_self_of_mem q.2, one_mul]
  norm_map' x := by change ‖(q : ℍ) * x‖ = ‖x‖; rw [norm_mul, norm_coe_unitary, one_mul]

/-- Right multiplication by a unit quaternion `q` as a linear isometric equivalence of
$\mathbb{H}$. -/
noncomputable def rightMulIsom (q : unitary ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := x * (q : ℍ)
  map_add' x y := add_mul x y (q : ℍ)
  map_smul' c x := smul_mul_assoc c x (q : ℍ)
  invFun x := x * star (q : ℍ)
  left_inv x := by dsimp only; rw [mul_assoc, Unitary.mul_star_self_of_mem q.2, mul_one]
  right_inv x := by dsimp only; rw [mul_assoc, Unitary.star_mul_self_of_mem q.2, mul_one]
  norm_map' x := by change ‖x * (q : ℍ)‖ = ‖x‖; rw [norm_mul, norm_coe_unitary, mul_one]

@[simp, grind =] theorem leftMulIsom_apply (q : unitary ℍ) (x : ℍ) :
    leftMulIsom q x = (q : ℍ) * x := by rfl

@[simp, grind =] theorem rightMulIsom_apply (q : unitary ℍ) (x : ℍ) :
    rightMulIsom q x = x * (q : ℍ) := by rfl

private lemma det_leftMulIsom (q : unitary ℍ) :
    LinearMap.det (leftMulIsom q).toLinearMap = 1 := by
  let b := QuaternionAlgebra.basisOneIJK (-1 : ℝ) (0 : ℝ) (-1 : ℝ)
  rw [← LinearMap.det_toMatrix b]
  set r := (q : ℍ).re; set x := (q : ℍ).imI; set y := (q : ℍ).imJ; set z := (q : ℍ).imK
  have hMeq : LinearMap.toMatrix b b (leftMulIsom q).toLinearMap =
      !![r, -x, -y, -z; x, r, -z, y; y, z, r, -x; z, -y, x, r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, r, x, y, z, LinearMap.toMatrix_apply, QuaternionAlgebra.basisOneIJK]
  have hns : r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', r, x, y, z] using normSq_coe_unitary q
  rw [hMeq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  dsimp [Fin.succAbove]
  norm_num
  calc
    _ = (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hns]; norm_num

private lemma det_rightMulIsom (q : unitary ℍ) :
    LinearMap.det (rightMulIsom q).toLinearMap = 1 := by
  let b := QuaternionAlgebra.basisOneIJK (-1 : ℝ) (0 : ℝ) (-1 : ℝ)
  rw [← LinearMap.det_toMatrix b]
  set r := (q : ℍ).re; set x := (q : ℍ).imI; set y := (q : ℍ).imJ; set z := (q : ℍ).imK
  have hMeq : LinearMap.toMatrix b b (rightMulIsom q).toLinearMap =
      !![r, -x, -y, -z; x, r, z, -y; y, -z, r, x; z, y, -x, r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, r, x, y, z, LinearMap.toMatrix_apply, QuaternionAlgebra.basisOneIJK]
  have hns : r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', r, x, y, z] using normSq_coe_unitary q
  rw [hMeq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  dsimp [Fin.succAbove]
  norm_num
  calc
    _ = (r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hns]; norm_num

/-- Group homomorphism embedding `unitary ℍ` into `SO4` via left multiplication $x \mapsto q x$. -/
noncomputable def leftMulSO4 : unitary ℍ →* SO4 where
  toFun q := ⟨leftMulIsom q, det_leftMulIsom q⟩
  map_one' := by apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x; simp
  map_mul' q₁ q₂ := by apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x; simp [mul_assoc]

/-- Group homomorphism embedding `(unitary ℍ)ᵐᵒᵖ` into `SO4` via right multiplication
$x \mapsto x q$. -/
noncomputable def rightMulSO4 : (unitary ℍ)ᵐᵒᵖ →* SO4 where
  toFun q := ⟨rightMulIsom (MulOpposite.unop q), det_rightMulIsom (MulOpposite.unop q)⟩
  map_one' := by apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x; simp
  map_mul' q₁ q₂ := by apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x; simp [mul_assoc]

@[simp, grind =] theorem coe_leftMulSO4_apply (q : unitary ℍ) (x : ℍ) :
    ((leftMulSO4 q : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x = (q : ℍ) * x := by rfl

@[simp, grind =] theorem coe_rightMulSO4_apply (q : unitary ℍ) (x : ℍ) :
    ((rightMulSO4 (MulOpposite.op q) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x = x * (q : ℍ) := by rfl

/-- Left multiplication on $S^3$ by a non-identity unit quaternion has no fixed points. -/
theorem leftMul_ne_self_of_ne_one {q : unitary ℍ} (hq : q ≠ 1) {x : ℍ}
    (hx : x ∈ Metric.sphere (0 : ℍ) 1) : (q : ℍ) * x ≠ x := by
  have hx0 : x ≠ 0 := by
    intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx; norm_num at hx
  intro heq
  apply hq; apply Subtype.ext
  exact mul_right_cancel₀ hx0 (by simpa using heq)

/-- Right multiplication on $S^3$ by a non-identity unit quaternion has no fixed points. -/
theorem rightMul_ne_self_of_ne_one {q : unitary ℍ} (hq : q ≠ 1) {x : ℍ}
    (hx : x ∈ Metric.sphere (0 : ℍ) 1) : x * (q : ℍ) ≠ x := by
  have hx0 : x ≠ 0 := by
    intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx; norm_num at hx
  intro heq
  apply hq; apply Subtype.ext
  exact mul_left_cancel₀ hx0 (by simpa using heq)

/-! ### Hopf Fibration Rails and Opposite Handedness -/

/-- The unit quaternion $\cos \theta + \sin \theta \, u \in \mathrm{unitary}(\mathbb{H})$ on the
great-circle rail through $1$ and a unit imaginary quaternion $u$. -/
noncomputable def railQuat (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (θ : ℝ) :
    unitary ℍ :=
  ⟨Real.cos θ • (1 : ℍ) + Real.sin θ • u, by
    rw [mem_unitary_quaternion_iff]
    have horth : ⟪(1 : ℍ), u⟫_ℝ = 0 := by rw [Quaternion.inner_def, one_mul, Quaternion.re_star,
      hu_re]
    have hsq : ‖Real.cos θ • (1 : ℍ) + Real.sin θ • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_one, hu_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero,
        add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos θ • (1 : ℍ) + Real.sin θ • u)]⟩

@[simp, grind =] theorem coe_railQuat (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (θ : ℝ) :
    ((railQuat u hu_re hu_norm θ : unitary ℍ) : ℍ) = Real.cos θ • (1 : ℍ) + Real.sin θ • u := by
  rfl

theorem re_railQuat (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (θ : ℝ) :
    ((railQuat u hu_re hu_norm θ : unitary ℍ) : ℍ).re = Real.cos θ := by
  simp [hu_re]

@[simp, grind =] theorem railQuat_zero (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) :
    railQuat u hu_re hu_norm 0 = 1 := by
  apply Subtype.ext; simp

/-- `railQuat` is an additive-to-multiplicative circle homomorphism $\mathbb{R} \to
\mathrm{unitary}(\mathbb{H})$. -/
theorem railQuat_add (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (θ₁ θ₂ : ℝ) :
    railQuat u hu_re hu_norm (θ₁ + θ₂) =
      railQuat u hu_re hu_norm θ₁ * railQuat u hu_re hu_norm θ₂ := by
  have husq : u * u = -1 := by
    rw [← sq]
    exact (sq_eq_neg_one_iff_re_eq_zero_and_norm_eq_one u).mpr ⟨hu_re, hu_norm⟩
  apply Subtype.ext
  change Real.cos (θ₁ + θ₂) • (1 : ℍ) + Real.sin (θ₁ + θ₂) • u =
    (Real.cos θ₁ • (1 : ℍ) + Real.sin θ₁ • u) * (Real.cos θ₂ • (1 : ℍ) + Real.sin θ₂ • u)
  rw [Real.cos_add, Real.sin_add, add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, one_mul, mul_one, husq, smul_neg, sub_smul, add_smul]
  abel

@[simp, grind =] theorem railQuat_neg (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (θ : ℝ) :
    railQuat u hu_re hu_norm (-θ) = (railQuat u hu_re hu_norm θ)⁻¹ := by
  apply mul_left_cancel (a := railQuat u hu_re hu_norm θ)
  rw [← railQuat_add, add_neg_cancel, railQuat_zero, mul_inv_cancel]

theorem railQuat_natMul (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (n : ℕ) (θ : ℝ) :
    railQuat u hu_re hu_norm ((n : ℝ) * θ) = (railQuat u hu_re hu_norm θ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, railQuat_add, ih, pow_succ]

@[simp, grind =] theorem railQuat_pi (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) :
    railQuat u hu_re hu_norm Real.pi = -1 := by
  apply Subtype.ext
  change Real.cos Real.pi • (1 : ℍ) + Real.sin Real.pi • u = (-1 : ℍ)
  simp

@[simp, grind =] theorem railQuat_two_pi (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) :
    railQuat u hu_re hu_norm (2 * Real.pi) = 1 := by
  apply Subtype.ext
  change Real.cos (2 * Real.pi) • (1 : ℍ) + Real.sin (2 * Real.pi) • u = (1 : ℍ)
  simp

/-- The Hopf fibration map $x \mapsto x u \overline{x}$ associated to an axis $u \in \mathbb{H}$. -/
def hopfMap (u x : ℍ) : ℍ := x * u * star x

theorem hopfMap_def (u x : ℍ) : hopfMap u x = x * u * star x := by rfl

/-- For any purely imaginary $u$, `hopfMap u x` is purely imaginary for every $x \in \mathbb{H}$. -/
@[simp, grind =] theorem re_hopfMap_of_re_eq_zero {u : ℍ} (hu_re : u.re = 0) (x : ℍ) :
    (hopfMap u x).re = 0 := by
  have hsu : star u = -u := by
    rw [star_eq_two_mul_re_sub, hu_re, mul_zero, Quaternion.coe_zero, zero_sub]
  have hs : star (hopfMap u x) = -hopfMap u x := by
    simp [hopfMap, star_mul, hsu, mul_assoc]
  have hre := congrArg (fun q : ℍ => q.re) hs
  simp only [Quaternion.re_star, Quaternion.re_neg] at hre
  linarith

/-- For unit $u$ and $x \in S^3$, `hopfMap u x` lies on the unit 2-sphere (`‖hopfMap u x‖ = 1`). -/
theorem norm_hopfMap_of_mem_sphere {u x : ℍ} (hu_norm : ‖u‖ = 1)
    (hx : x ∈ Metric.sphere (0 : ℍ) 1) : ‖hopfMap u x‖ = 1 := by
  have hxn : ‖x‖ = 1 := by simpa using hx
  rw [hopfMap, norm_mul, norm_mul, Quaternion.norm_star, hxn, hu_norm, mul_one, mul_one]

/-- Right multiplication by `railQuat u` preserves every fiber of `hopfMap u`, sliding $S^3$ along
its Hopf great-circle rails. -/
theorem hopfMap_mul_railQuat {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    (x : ℍ) (θ : ℝ) :
    hopfMap u (x * (railQuat u hu_re hu_norm θ : ℍ)) = hopfMap u x := by
  set r := railQuat u hu_re hu_norm θ
  have hcomm : (r : ℍ) * u = u * (r : ℍ) := by
    simp only [r, coe_railQuat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  calc
    hopfMap u (x * (r : ℍ))
        = x * ((r : ℍ) * u * star (r : ℍ)) * star x := by simp [hopfMap, star_mul, mul_assoc]
    _ = x * (u * ((r : ℍ) * star (r : ℍ))) * star x := by rw [hcomm, mul_assoc u]
    _ = hopfMap u x := by rw [Unitary.mul_star_self_of_mem r.2, mul_one]; rfl

/-- Orthogonal unit imaginary quaternions anticommute (`w * u = -(u * w)`) and have unit imaginary
cross-product `u * w` orthogonal to both `u` and `w`. -/
theorem orth_imaginary_mul_props {u w : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    (hw_re : w.re = 0) (hw_norm : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) :
    (u * w).re = 0 ∧ ‖u * w‖ = 1 ∧ ⟪w, u * w⟫_ℝ = 0 ∧ w * u = -(u * w) := by
  have hsu : star u = -u := by
    rw [star_eq_two_mul_re_sub, hu_re, mul_zero, Quaternion.coe_zero, zero_sub]
  have hsw : star w = -w := by
    rw [star_eq_two_mul_re_sub, hw_re, mul_zero, Quaternion.coe_zero, zero_sub]
  have hre : (u * w).re = 0 := by
    have hip : (u * star w).re = 0 := by rwa [← Quaternion.inner_def]
    rw [hsw, mul_neg, Quaternion.re_neg] at hip
    linarith
  have hnorm : ‖u * w‖ = 1 := by rw [norm_mul, hu_norm, hw_norm, mul_one]
  have hanti : w * u = -(u * w) := by
    have hsuw : star (u * w) = -(u * w) := by
      rw [star_eq_two_mul_re_sub, hre, mul_zero, Quaternion.coe_zero, zero_sub]
    calc
      w * u = (-w) * (-u) := by simp
      _ = star w * star u := by rw [hsw, hsu]
      _ = star (u * w) := (star_mul u w).symm
      _ = -(u * w) := hsuw
  have hw_orth : ⟪w, u * w⟫_ℝ = 0 := by
    have hwsq : w * w = -1 := by
      rw [← sq]; exact (sq_eq_neg_one_iff_re_eq_zero_and_norm_eq_one w).mpr ⟨hw_re, hw_norm⟩
    rw [Quaternion.inner_def, star_mul, hsw, hsu]
    have hprod : w * (-w * -u) = -u := by
      calc
        w * (-w * -u) = (w * w) * u := by simp [mul_assoc]
        _ = -u := by rw [hwsq, neg_one_mul]
    rw [hprod, Quaternion.re_neg, hu_re, neg_zero]
  exact ⟨hre, hnorm, hw_orth, hanti⟩

/-- Left multiplication by `railQuat u` rotates the plane $\mathrm{span}\{w, u w\}$
counter-clockwise by $\theta$. -/
theorem railQuat_mul_orth {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (w : ℍ) (θ : ℝ) :
    (railQuat u hu_re hu_norm θ : ℍ) * w = Real.cos θ • w + Real.sin θ • (u * w) := by
  rw [coe_railQuat, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- Right multiplication by `railQuat u` rotates the orthogonal plane $\mathrm{span}\{w, u w\}$
clockwise by $\theta$ (opposite handedness to left multiplication). -/
theorem mul_railQuat_orth {u w : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (hw_re : w.re = 0)
    (hw_norm : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) (θ : ℝ) :
    w * (railQuat u hu_re hu_norm θ : ℍ) = Real.cos θ • w - Real.sin θ • (u * w) := by
  have hanti := (orth_imaginary_mul_props hu_re hu_norm hw_re hw_norm huw).2.2.2
  rw [coe_railQuat, mul_add, mul_smul_comm, mul_smul_comm, mul_one, hanti, smul_neg,
    sub_eq_add_neg]

/-- Right-handed conjugation $w \mapsto r^{-1} w r$ by $r = \cos \theta + \sin \theta \, u$ fixes
$1$ and $u$ while rotating the orthogonal plane $\mathrm{span}\{w, u w\}$ clockwise by $2\theta$. -/
theorem railQuat_inv_mul_orth_mul {u w : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    (hw_re : w.re = 0) (hw_norm : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) (θ : ℝ) :
    (railQuat u hu_re hu_norm θ : ℍ)⁻¹ * w * (railQuat u hu_re hu_norm θ : ℍ) =
      Real.cos (2 * θ) • w - Real.sin (2 * θ) • (u * w) := by
  obtain ⟨huw_re, huw_norm, _, hanti⟩ := orth_imaginary_mul_props hu_re hu_norm hw_re hw_norm huw
  have husq : u * u = -1 := by
    rw [← sq]; exact (sq_eq_neg_one_iff_re_eq_zero_and_norm_eq_one u).mpr ⟨hu_re, hu_norm⟩
  have hu_orth_uw : ⟪u, u * w⟫_ℝ = 0 := by
    have hsw : star w = -w := by
      rw [star_eq_two_mul_re_sub, hw_re, mul_zero, Quaternion.coe_zero, zero_sub]
    have hsu : star u = -u := by
      rw [star_eq_two_mul_re_sub, hu_re, mul_zero, Quaternion.coe_zero, zero_sub]
    rw [Quaternion.inner_def, star_mul, hsw, hsu]
    have hp : u * (-w * -u) = w := by
      calc
        u * (-w * -u) = u * (w * u) := by simp
        _ = -(u * u * w) := by rw [hanti]; simp [mul_assoc]
        _ = w := by rw [husq]; simp
    rw [hp, hw_re]
  have huw_mul_u : u * (u * w) = -w := by rw [← mul_assoc, husq, neg_one_mul]
  have hinv : ((railQuat u hu_re hu_norm θ : ℍ)⁻¹) =
      (railQuat u hu_re hu_norm (-θ) : ℍ) := by
    rw [railQuat_neg, coe_inv_unitary, inv_coe_unitary]
  rw [hinv, railQuat_mul_orth hu_re hu_norm w (-θ), Real.cos_neg, Real.sin_neg,
    add_mul, smul_mul_assoc, smul_mul_assoc,
    mul_railQuat_orth hu_re hu_norm hw_re hw_norm huw θ,
    mul_railQuat_orth hu_re hu_norm huw_re huw_norm hu_orth_uw θ,
    huw_mul_u, smul_neg, sub_neg_eq_add]
  have hcos2 : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
    rw [two_mul, Real.cos_add]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
    rw [two_mul, Real.sin_add]; ring
  rw [hcos2, hsin2]
  ext <;> simp <;> ring

/-- Right-handed conjugation by `railQuat u` fixes `1` and the axis `u`. -/
theorem railQuat_inv_mul_axis_mul {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    (θ : ℝ) :
    (railQuat u hu_re hu_norm θ : ℍ)⁻¹ * u * (railQuat u hu_re hu_norm θ : ℍ) = u := by
  set r := railQuat u hu_re hu_norm θ
  have hcomm : u * (r : ℍ) = (r : ℍ) * u := by
    simp only [r, coe_railQuat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel₀ (coe_unitary_ne_zero r), one_mul]

/-- For $\theta \in [0, \pi]$, the conjugation rotation angle $2\theta$ equals
$2 \arccos(\mathrm{re}(r))$. -/
theorem two_mul_arccos_re_railQuat {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    2 * Real.arccos ((railQuat u hu_re hu_norm θ : ℍ).re) = 2 * θ := by
  rw [re_railQuat, Real.arccos_cos hθ.1 hθ.2]

/-! ### Surjective Double Cover `unitary ℍ →* SO3` and Binary Lifts -/

/-- The 3-dimensional real subspace of purely imaginary quaternions $\{q \in \mathbb{H} \mid
\mathrm{re}(q) = 0\}$. -/
def imaginaryQuaternions : Submodule ℝ ℍ :=
  LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ))

@[simp, grind =] theorem mem_imaginaryQuaternions_iff (q : ℍ) :
    q ∈ imaginaryQuaternions ↔ q.re = 0 := by
  rfl

/-- Linear isometric equivalence identifying purely imaginary quaternions with
`EuclideanSpace ℝ (Fin 3)` via $(\mathbf{i}, \mathbf{j}, \mathbf{k}) \mapsto (e_0, e_1, e_2)$. -/
noncomputable def imToEuclidean3 : imaginaryQuaternions ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[(q : ℍ).imI, (q : ℍ).imJ, (q : ℍ).imK]
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c q := by ext i; fin_cases i <;> rfl
  invFun v := ⟨⟨0, v 0, v 1, v 2⟩, rfl⟩
  left_inv q := by
    apply Subtype.ext
    ext
    · exact q.2.symm
    · rfl
    · rfl
    · rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  norm_map' q := by
    change ‖(!₂[(q : ℍ).imI, (q : ℍ).imJ, (q : ℍ).imK] : EuclideanSpace ℝ (Fin 3))‖ = ‖(q : ℍ)‖
    have hq0 : (q : ℍ).re = 0 := q.2
    have hns : ‖(q : ℍ)‖ ^ 2 = Quaternion.normSq (q : ℍ) := by
      rw [sq, Quaternion.normSq_eq_norm_mul_self]
    have hsq : ‖(!₂[(q : ℍ).imI, (q : ℍ).imJ, (q : ℍ).imK] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        ‖(q : ℍ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hns, Quaternion.normSq_def', hq0]
      simp
    nlinarith [norm_nonneg (!₂[(q : ℍ).imI, (q : ℍ).imJ, (q : ℍ).imK] : EuclideanSpace ℝ (Fin 3)),
      norm_nonneg (q : ℍ)]

@[simp, grind =] theorem imToEuclidean3_apply (q : imaginaryQuaternions) :
    imToEuclidean3 q = !₂[(q : ℍ).imI, (q : ℍ).imJ, (q : ℍ).imK] := by rfl

@[simp, grind =] theorem coe_imToEuclidean3_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) = ⟨0, v 0, v 1, v 2⟩ := by rfl

private noncomputable def imagConjIsom (r : unitary ℍ) :
    imaginaryQuaternions ≃ₗᵢ[ℝ] imaginaryQuaternions where
  toFun q := ⟨(r : ℍ) * (q : ℍ) * star (r : ℍ), re_hopfMap_of_re_eq_zero q.2 (r : ℍ)⟩
  map_add' p q := by apply Subtype.ext; dsimp; rw [mul_add, add_mul]
  map_smul' c q := by apply Subtype.ext; dsimp; rw [mul_smul_comm, smul_mul_assoc]
  invFun q :=
    ⟨star (r : ℍ) * (q : ℍ) * (r : ℍ), by
      have h := re_hopfMap_of_re_eq_zero q.2 (star (r : ℍ))
      simpa [hopfMap] using h⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    rw [mul_assoc (star (r : ℍ)) _ (r : ℍ), mul_assoc ((r : ℍ) * (q : ℍ)),
      Unitary.star_mul_self_of_mem r.2, mul_one, ← mul_assoc (star (r : ℍ)),
      Unitary.star_mul_self_of_mem r.2, one_mul]
  right_inv q := by
    apply Subtype.ext; dsimp only
    rw [mul_assoc (r : ℍ) _ (star (r : ℍ)), mul_assoc (star (r : ℍ) * (q : ℍ)),
      Unitary.mul_star_self_of_mem r.2, mul_one, ← mul_assoc (r : ℍ),
      Unitary.mul_star_self_of_mem r.2, one_mul]
  norm_map' q := by
    change ‖(r : ℍ) * (q : ℍ) * star (r : ℍ)‖ = ‖(q : ℍ)‖
    rw [norm_mul, norm_mul, Quaternion.norm_star, norm_coe_unitary, one_mul, mul_one]

/-- Left-conjugation action $x \mapsto r x \overline{r}$ of `r : unitary ℍ` transported to an
isometry of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def quatConjIsom3D (r : unitary ℍ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  imToEuclidean3.symm.trans ((imagConjIsom r).trans imToEuclidean3)

theorem coe_imToEuclidean3_symm_quatConjIsom3D (r : unitary ℍ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ((imToEuclidean3.symm (quatConjIsom3D r v) : imaginaryQuaternions) : ℍ) =
      (r : ℍ) * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) * star (r : ℍ) := by
  simp only [quatConjIsom3D, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

private lemma det_quatConjIsom3D (r : unitary ℍ) :
    LinearMap.det (quatConjIsom3D r).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  set w := (r : ℍ).re; set x := (r : ℍ).imI; set y := (r : ℍ).imJ; set z := (r : ℍ).imK
  have hMeq : LinearMap.toMatrix b b (quatConjIsom3D r).toLinearMap =
      !![w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - w * z), 2 * (x * z + w * y);
         2 * (x * y + w * z), w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - w * x);
         2 * (x * z - w * y), 2 * (y * z + w * x), w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [b, w, x, y, z, quatConjIsom3D, imagConjIsom, LinearMap.toMatrix_apply,
          EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
        ring
  have hns : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', w, x, y, z] using normSq_coe_unitary r
  rw [hMeq, Matrix.det_fin_three]
  norm_num
  calc
    _ = (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 3 := by ring
    _ = 1 := by rw [hns]; norm_num

/-- The canonical double-cover group homomorphism $\mathrm{unitary}(\mathbb{H}) \to \mathrm{SO}(3)$
induced by $x \mapsto r x \overline{r}$ on purely imaginary quaternions. -/
noncomputable def quatToSO3 : unitary ℍ →* SO3 where
  toFun r := ⟨quatConjIsom3D r, det_quatConjIsom3D r⟩
  map_one' := by
    apply Subtype.ext; apply LinearIsometryEquiv.ext; intro v
    have h := coe_imToEuclidean3_symm_quatConjIsom3D 1 v
    simp only [Submonoid.coe_one, star_one, one_mul, mul_one] at h
    exact imToEuclidean3.symm.injective (Subtype.ext h)
  map_mul' r₁ r₂ := by
    apply Subtype.ext; apply LinearIsometryEquiv.ext; intro v
    have h12 := coe_imToEuclidean3_symm_quatConjIsom3D (r₁ * r₂) v
    have h2 := coe_imToEuclidean3_symm_quatConjIsom3D r₂ v
    have h1 := coe_imToEuclidean3_symm_quatConjIsom3D r₁ (quatConjIsom3D r₂ v)
    rw [h2] at h1
    have heq : ((imToEuclidean3.symm (quatConjIsom3D (r₁ * r₂) v) : imaginaryQuaternions) : ℍ) =
        ((imToEuclidean3.symm (quatConjIsom3D r₁ (quatConjIsom3D r₂ v)) :
          imaginaryQuaternions) : ℍ) := by
      rw [h12, h1]; simp [star_mul, mul_assoc]
    exact imToEuclidean3.symm.injective (Subtype.ext heq)

/-- Right-conjugation 3D rotation $x \mapsto r^{-1} x r$ associated to `r : unitary ℍ`, equal to
`quatToSO3 r⁻¹`. -/
noncomputable def quatConjRight (r : unitary ℍ) : SO3 :=
  quatToSO3 r⁻¹

theorem quatConjRight_def (r : unitary ℍ) : quatConjRight r = quatToSO3 r⁻¹ := by rfl

@[simp, grind =] theorem coe_quatToSO3 (r : unitary ℍ) :
    (quatToSO3 r).1 = quatConjIsom3D r := by rfl

@[simp, grind =] theorem quatConjRight_eq_inv_quatToSO3 (r : unitary ℍ) :
    quatConjRight r = (quatToSO3 r)⁻¹ := map_inv quatToSO3 r

theorem orderOf_quatConjRight (r : unitary ℍ) :
    orderOf (quatConjRight r) = orderOf (quatToSO3 r) := by
  rw [quatConjRight_eq_inv_quatToSO3, orderOf_inv]

/-- Action of `quatConjRight r` on purely imaginary quaternions as $x \mapsto r^{-1} x r$. -/
theorem coe_imToEuclidean3_symm_quatConjRight (r : unitary ℍ) (v : EuclideanSpace ℝ (Fin 3)) :
    ((imToEuclidean3.symm ((quatConjRight r).1 v) : imaginaryQuaternions) : ℍ) =
      (r : ℍ)⁻¹ * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) * (r : ℍ) := by
  rw [quatConjRight_def, coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D,
    coe_inv_unitary, inv_coe_unitary, star_star]

/-- The kernel of `quatToSO3` consists precisely of $\pm 1$. -/
theorem quatToSO3_eq_one_iff (r : unitary ℍ) :
    quatToSO3 r = 1 ↔ (r : ℍ) = 1 ∨ (r : ℍ) = -1 := by
  constructor
  · intro h
    have happ (v : EuclideanSpace ℝ (Fin 3)) :
        (r : ℍ) * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) =
          ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) * (r : ℍ) := by
      have hv : quatConjIsom3D r v = v := by
        simpa using congrArg (fun g : SO3 => g.1 v) h
      have hc := coe_imToEuclidean3_symm_quatConjIsom3D r v
      rw [hv] at hc
      calc
        (r : ℍ) * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ)
            = ((r : ℍ) * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) * star (r : ℍ)) *
                (r : ℍ) := by
                  rw [mul_assoc _ (star (r : ℍ)), Unitary.star_mul_self_of_mem r.2, mul_one]
        _ = ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) * (r : ℍ) := by rw [← hc]
    have hci := happ !₂[1, 0, 0]
    have hcj := happ !₂[0, 1, 0]
    have hj0 : (r : ℍ).imJ = 0 := by
      have hk := congrArg (fun q : ℍ => q.imK) hci
      simp at hk; linarith
    have hk0 : (r : ℍ).imK = 0 := by
      have hj := congrArg (fun q : ℍ => q.imJ) hci
      simp at hj; linarith
    have hi0 : (r : ℍ).imI = 0 := by
      have hk := congrArg (fun q : ℍ => q.imK) hcj
      simp at hk; linarith
    have hre2 : (r : ℍ).re ^ 2 = 1 := by
      have hns := normSq_coe_unitary r
      rw [Quaternion.normSq_def', hi0, hj0, hk0] at hns
      linarith
    rcases sq_eq_one_iff.mp hre2 with hre | hre
    · left; ext <;> simp [hre, hi0, hj0, hk0]
    · right; ext <;> simp [hre, hi0, hj0, hk0]
  · rintro (h | h)
    · have hr : r = 1 := Subtype.ext h
      rw [hr, map_one]
    · apply Subtype.ext; apply LinearIsometryEquiv.ext; intro v
      have hc := coe_imToEuclidean3_symm_quatConjIsom3D r v
      have hr_conj : (r : ℍ) * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) *
          star (r : ℍ) = ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) := by
        rw [h]; simp
      rw [hr_conj] at hc
      exact imToEuclidean3.symm.injective (Subtype.ext hc)

@[simp, grind =] theorem quatToSO3_neg (r : unitary ℍ) : quatToSO3 (-r) = quatToSO3 r := by
  have hneg1 : quatToSO3 (-1) = 1 := (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
  have hmul : (-1 : unitary ℍ) * r = -r := neg_one_mul r
  rw [← hmul, map_mul, hneg1, one_mul]

theorem quatConjRight_neg (r : unitary ℍ) :
    quatConjRight (-r) = quatConjRight r := by
  have hinv : (-r)⁻¹ = -r⁻¹ := by
    apply mul_left_cancel (a := -r)
    rw [mul_inv_cancel, neg_mul_neg, mul_inv_cancel]
  rw [quatConjRight_def, hinv, quatToSO3_neg, ← quatConjRight_def]

/-- Two-to-one fiber property of `quatToSO3`: two unit quaternions induce the same 3D rotation if
and only if they are equal or antipodal. -/
theorem quatToSO3_eq_iff (r₁ r₂ : unitary ℍ) :
    quatToSO3 r₁ = quatToSO3 r₂ ↔ r₁ = r₂ ∨ r₁ = -r₂ := by
  constructor
  · intro h
    have h1 : quatToSO3 (r₁ * r₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    rcases (quatToSO3_eq_one_iff (r₁ * r₂⁻¹)).mp h1 with hp | hm
    · left
      have heq : r₁ * r₂⁻¹ = 1 := Subtype.ext hp
      exact mul_inv_eq_one.mp heq
    · right
      have heq : r₁ * r₂⁻¹ = -1 := Subtype.ext hm
      calc
        r₁ = (r₁ * r₂⁻¹) * r₂ := by simp
        _ = -r₂ := by rw [heq, neg_one_mul]
  · rintro (rfl | rfl)
    · rfl
    · exact quatToSO3_neg r₂

/-- Two-to-one fiber property of `quatConjRight`. -/
theorem quatConjRight_eq_iff (r₁ r₂ : unitary ℍ) :
    quatConjRight r₁ = quatConjRight r₂ ↔ r₁ = r₂ ∨ r₁ = -r₂ := by
  rw [quatConjRight_eq_inv_quatToSO3, quatConjRight_eq_inv_quatToSO3, inv_inj, quatToSO3_eq_iff]

theorem quatConjRight_eq_one_iff (r : unitary ℍ) :
    quatConjRight r = 1 ↔ (r : ℍ) = 1 ∨ (r : ℍ) = -1 := by
  rw [quatConjRight_eq_inv_quatToSO3, inv_eq_one, quatToSO3_eq_one_iff]

private lemma imag_conj_formula {u x : ℍ} (hu : u.re = 0) (hu1 : Quaternion.normSq u = 1)
    (hx : x.re = 0) :
    u * x * star u = (2 * ⟪u, x⟫_ℝ) • u - x := by
  have hns : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def', hu] at hu1; linarith
  rw [Quaternion.inner_def]
  ext
  · simp [hu, hx]; ring
  · simp [hu, hx]; linear_combination -x.imI * hns
  · simp [hu, hx]; linear_combination -x.imJ * hns
  · simp [hu, hx]; linear_combination -x.imK * hns

/-- The double-cover homomorphism `quatToSO3 : unitary ℍ →* SO3` is surjective. -/
theorem quatToSO3_surjective : Function.Surjective quatToSO3 := by
  intro g
  let e0 : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e0]
    nlinarith [norm_nonneg e0]
  let v := g.1 e0
  have hv_norm : ‖v‖ = 1 := by simp [v, he0_norm]
  let vq : imaginaryQuaternions := imToEuclidean3.symm v
  have hvq_norm : ‖(vq : ℍ)‖ = 1 := by
    change ‖(imToEuclidean3.symm v : imaginaryQuaternions)‖ = 1
    rw [LinearIsometryEquiv.norm_map, hv_norm]
  have hr1_exists : ∃ r₁ : unitary ℍ, (quatToSO3 r₁).1 e0 = v := by
    have he0_symm : ((imToEuclidean3.symm e0 : imaginaryQuaternions) : ℍ) = qi := by
      ext <;> simp [e0]
    by_cases hneg : (vq : ℍ) = -qi
    · refine ⟨⟨qj, (mem_unitary_quaternion_iff qj).mpr norm_qj⟩, ?_⟩
      apply imToEuclidean3.symm.injective; apply Subtype.ext
      rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D, he0_symm, star_qj]
      change qj * qi * -qj = (vq : ℍ)
      rw [hneg]; ext <;> simp
    · have hsum_ne : qi + (vq : ℍ) ≠ 0 := fun h0 => hneg (eq_neg_of_add_eq_zero_right h0)
      let c := ‖qi + (vq : ℍ)‖
      have hc_pos : 0 < c := norm_pos_iff.mpr hsum_ne
      let u : ℍ := c⁻¹ • (qi + (vq : ℍ))
      have hvq0 : (vq : ℍ).re = 0 := vq.2
      have hu_re : u.re = 0 := by simp [u, hvq0]
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt hc_pos),
          inv_mul_cancel₀ (ne_of_gt hc_pos)]
      have hu_ns : Quaternion.normSq u = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hu_norm, mul_one]
      refine ⟨⟨u, (mem_unitary_quaternion_iff u).mpr hu_norm⟩, ?_⟩
      apply imToEuclidean3.symm.injective; apply Subtype.ext
      rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D, he0_symm,
        imag_conj_formula hu_re hu_ns re_qi]
      have hc_sq : c ^ 2 = 2 * (1 + ⟪qi, (vq : ℍ)⟫_ℝ) := by
        rw [norm_add_sq_real, norm_qi, hvq_norm]; ring
      have hip_u : 2 * ⟪u, qi⟫_ℝ = c := by
        have h1 : ⟪qi + (vq : ℍ), qi⟫_ℝ = 1 + ⟪qi, (vq : ℍ)⟫_ℝ := by
          rw [inner_add_left, real_inner_self_eq_norm_mul_norm, norm_qi, mul_one, real_inner_comm]
        rw [show ⟪u, qi⟫_ℝ = c⁻¹ * ⟪qi + (vq : ℍ), qi⟫_ℝ from real_inner_smul_left _ _ _, h1]
        apply mul_left_cancel₀ (ne_of_gt hc_pos)
        calc
          c * (2 * (c⁻¹ * (1 + ⟪qi, (vq : ℍ)⟫_ℝ)))
              = (c * c⁻¹) * (2 * (1 + ⟪qi, (vq : ℍ)⟫_ℝ)) := by ring
          _ = c ^ 2 := by rw [mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul, hc_sq]
          _ = c * c := sq c
      rw [hip_u, smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
      abel
  obtain ⟨r₁, hr₁⟩ := hr1_exists
  let h : SO3 := (quatToSO3 r₁)⁻¹ * g
  have hh_e0 : h.1 e0 = e0 := by
    have hmul : (quatToSO3 r₁ * h).1 e0 = v := by simp [h, v]
    exact (quatToSO3 r₁).1.injective (hmul.trans hr₁.symm)
  set he1 := h.1 e1
  set he2 := h.1 e2
  have he1_0 : he1 0 = 0 := by
    have hip : ⟪he1, e0⟫_ℝ = 0 := by
      rw [← hh_e0, LinearIsometryEquiv.inner_map_map]
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e1, e0]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hip
    simpa [e0] using hip
  have he2_0 : he2 0 = 0 := by
    have hip : ⟪he2, e0⟫_ℝ = 0 := by
      rw [← hh_e0, LinearIsometryEquiv.inner_map_map]
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e2, e0]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hip
    simpa [e0] using hip
  set a := he1 1; set b := he1 2; set c := he2 1; set d := he2 2
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hn : ‖he1‖ ^ 2 = ‖e1‖ ^ 2 := by simp [he1]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three] at hn
    simp [he1_0, e1] at hn
    linarith
  have hacbd : a * c + b * d = 0 := by
    have hip : ⟪he1, he2⟫_ℝ = 0 := by
      rw [LinearIsometryEquiv.inner_map_map, PiLp.inner_apply, Fin.sum_univ_three]
      simp [e1, e2]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hip
    simp only [RCLike.inner_apply, conj_trivial, he1_0, he2_0, mul_zero, zero_add] at hip
    linarith
  have hadbc : a * d - b * c = 1 := by
    let bf := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hdet : LinearMap.det h.1.toLinearMap = 1 := h.2
    rw [← LinearMap.det_toMatrix bf, Matrix.det_fin_three] at hdet
    have hbf0 : bf 0 = e0 := by ext i; fin_cases i <;> simp [bf, e0, EuclideanSpace.basisFun_apply]
    have hbf1 : bf 1 = e1 := by ext i; fin_cases i <;> simp [bf, e1, EuclideanSpace.basisFun_apply]
    have hbf2 : bf 2 = e2 := by ext i; fin_cases i <;> simp [bf, e2, EuclideanSpace.basisFun_apply]
    have hM (i j : Fin 3) :
        LinearMap.toMatrix bf bf h.1.toLinearMap i j = h.1 (bf j) i := by
      simp [bf, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    simp only [hM, hbf0, hbf1, hbf2, hh_e0] at hdet
    change e0 0 * a * d - e0 0 * c * b - he1 0 * e0 1 * d + he1 0 * c * e0 2 +
        he2 0 * e0 1 * b - he2 0 * a * e0 2 = 1 at hdet
    rw [he1_0, he2_0] at hdet
    simp [e0] at hdet
    linarith
  have hc_eq : c = -b := by linear_combination a * hacbd - b * hadbc - c * hab
  have hd_eq : d = a := by linear_combination b * hacbd + a * hadbc - d * hab
  have hr2_exists : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ x ^ 2 - y ^ 2 = a ∧ 2 * x * y = b := by
    by_cases ha : a = -1
    · refine ⟨0, 1, by norm_num, by linarith, ?_⟩
      have hb0 : b ^ 2 = 0 := by rw [ha] at hab; linarith
      have hb : b = 0 := sq_eq_zero_iff.mp hb0
      simp [hb]
    · have ha_gt : 0 < 1 + a := by
        have hle : -1 ≤ a := by nlinarith [sq_nonneg b]
        exact lt_of_le_of_ne (by linarith) (fun h0 => ha (by linarith))
      let x := Real.sqrt ((1 + a) / 2)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
      have hx_sq : x ^ 2 = (1 + a) / 2 := Real.sq_sqrt (by positivity)
      let y := b / (2 * x)
      have h2xy : 2 * x * y = b := by
        dsimp [y]; field_simp [ne_of_gt hx_pos]
      have hy_sq : y ^ 2 = (1 - a) / 2 := by
        have h4 : 4 * x ^ 2 * y ^ 2 = b ^ 2 := by linear_combination (2 * x * y + b) * h2xy
        rw [hx_sq] at h4
        have h4' : (1 + a) * (2 * y ^ 2) = (1 + a) * (1 - a) := by
          linear_combination h4 + hab
        have h2y := mul_left_cancel₀ (ne_of_gt ha_gt) h4'
        linarith
      exact ⟨x, y, by linarith, by linarith, h2xy⟩
  obtain ⟨x, y, hxy1, hxy_a, hxy_b⟩ := hr2_exists
  let r₂ : unitary ℍ := ⟨⟨x, y, 0, 0⟩, by
    rw [mem_unitary_quaternion_iff]
    have hns : Quaternion.normSq (⟨x, y, 0, 0⟩ : ℍ) = 1 := by
      rw [Quaternion.normSq_def']; dsimp; linarith
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hns, Real.sqrt_one]⟩
  have hr2_eq_h : quatToSO3 r₂ = h := by
    have hbasis (j : Fin 3) :
        (quatToSO3 r₂).1 (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        h.1 (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
      fin_cases j
      · change (quatToSO3 r₂).1 (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
          h.1 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        have hb : (EuclideanSpace.basisFun (Fin 3) ℝ 0) = e0 := by
          ext i; fin_cases i <;> simp [e0, EuclideanSpace.basisFun_apply]
        rw [hb, hh_e0]
        apply imToEuclidean3.symm.injective; apply Subtype.ext
        rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D]
        ext <;> simp [r₂, e0] <;> linarith
      · change (quatToSO3 r₂).1 (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
          h.1 (EuclideanSpace.basisFun (Fin 3) ℝ 1)
        have hb : (EuclideanSpace.basisFun (Fin 3) ℝ 1) = e1 := by
          ext i; fin_cases i <;> simp [e1, EuclideanSpace.basisFun_apply]
        rw [hb]
        apply imToEuclidean3.symm.injective; apply Subtype.ext
        rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D]
        ext
        · simp [r₂, e1]
        · simpa [r₂, e1] using he1_0.symm
        · simp [r₂, e1]; linear_combination hxy_a
        · simp [r₂, e1]; linear_combination hxy_b
      · change (quatToSO3 r₂).1 (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
          h.1 (EuclideanSpace.basisFun (Fin 3) ℝ 2)
        have hb : (EuclideanSpace.basisFun (Fin 3) ℝ 2) = e2 := by
          ext i; fin_cases i <;> simp [e2, EuclideanSpace.basisFun_apply]
        rw [hb]
        apply imToEuclidean3.symm.injective; apply Subtype.ext
        rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D]
        ext
        · simp [r₂, e2]
        · simpa [r₂, e2] using he2_0.symm
        · simp [r₂, e2]; linear_combination -hxy_b - hc_eq
        · simp [r₂, e2]; linear_combination hxy_a - hd_eq
    apply Subtype.ext; apply LinearIsometryEquiv.ext; intro w
    have hlin : (quatToSO3 r₂).1.toLinearMap = h.1.toLinearMap :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext hbasis
    exact LinearMap.congr_fun hlin w
  refine ⟨r₁ * r₂, ?_⟩
  rw [map_mul, hr2_eq_h]
  simp [h]

/-- The right-conjugation map `quatConjRight : unitary ℍ → SO3` is surjective. -/
theorem quatConjRight_surjective : Function.Surjective quatConjRight := by
  intro g
  obtain ⟨r, hr⟩ := quatToSO3_surjective g
  exact ⟨r⁻¹, by rw [quatConjRight_def, inv_inv, hr]⟩

/-- The binary lift $G^* \le \mathrm{unitary}(\mathbb{H})$ of a 3D rotation subgroup
$G \le \mathrm{SO}(3)$. -/
noncomputable def binaryLift (G : Subgroup SO3) : Subgroup (unitary ℍ) :=
  G.comap quatToSO3

@[simp, grind =] theorem mem_binaryLift_iff {G : Subgroup SO3} {r : unitary ℍ} :
    r ∈ binaryLift G ↔ quatToSO3 r ∈ G := by
  rfl

/-- Membership in `binaryLift G` is equivalently characterized by `quatConjRight r ∈ G`. -/
theorem mem_binaryLift_iff_quatConjRight {G : Subgroup SO3} {r : unitary ℍ} :
    r ∈ binaryLift G ↔ quatConjRight r ∈ G := by
  rw [mem_binaryLift_iff, quatConjRight_eq_inv_quatToSO3, Subgroup.inv_mem_iff]

theorem neg_one_mem_binaryLift (G : Subgroup SO3) :
    (-1 : unitary ℍ) ∈ binaryLift G := by
  rw [mem_binaryLift_iff]
  have h : quatToSO3 (-1) = 1 := (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
  rw [h]; exact G.one_mem

theorem neg_mem_binaryLift_iff {G : Subgroup SO3} {r : unitary ℍ} :
    -r ∈ binaryLift G ↔ r ∈ binaryLift G := by
  rw [mem_binaryLift_iff, quatToSO3_neg, ← mem_binaryLift_iff]

/-- Every binary lift `binaryLift G` has cardinality exactly $2 |G|$. -/
theorem card_binaryLift (G : Subgroup SO3) :
    Nat.card (binaryLift G) = 2 * Nat.card G := by
  classical
  let φ : binaryLift G →* G :=
    (quatToSO3.comp (binaryLift G).subtype).codRestrict G fun x => x.2
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨r, rfl⟩ := quatToSO3_surjective g
    exact ⟨⟨r, hg⟩, rfl⟩
  have h1_ne_neg1 : (1 : ℍ) ≠ -1 := by
    intro hc; have hre := congrArg (fun q : ℍ => q.re) hc; norm_num at hre
  let negOneKer : φ.ker :=
    ⟨⟨-1, neg_one_mem_binaryLift G⟩, by
      apply Subtype.ext
      exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)⟩
  have hker_equiv : φ.ker ≃ Bool :=
    { toFun := fun x => decide ((x.1.1 : ℍ) = -1)
      invFun := fun b => if b then negOneKer else 1
      left_inv := fun x => by
        dsimp only
        have hx : quatToSO3 x.1 = 1 := congrArg Subtype.val x.2
        rcases (quatToSO3_eq_one_iff x.1).mp hx with h1 | hm1
        · have hne : (x.1.1 : ℍ) ≠ -1 := by rw [h1]; exact h1_ne_neg1
          have hd : decide ((x.1.1 : ℍ) = -1) = false := decide_eq_false hne
          rw [hd]; dsimp
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact h1.symm
        · have hd : decide ((x.1.1 : ℍ) = -1) = true := decide_eq_true hm1
          rw [hd]; dsimp [negOneKer]
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact hm1.symm
      right_inv := fun b => by
        cases b
        · dsimp
          exact decide_eq_false h1_ne_neg1
        · dsimp [negOneKer]
          exact decide_eq_true rfl }
  have hcard_ker : Nat.card φ.ker = 2 := by
    rw [Nat.card_congr hker_equiv]; simp
  have hcard_quot : Nat.card (binaryLift G ⧸ φ.ker) = Nat.card G :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hcard_quot, hcard_ker, mul_comm]

instance finite_binaryLift (G : Subgroup SO3) [Finite G] : Finite (binaryLift G) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  exact Nat.finite_of_card_ne_zero (by rw [card_binaryLift]; omega)

/-- Right multiplication by any $q \in G^*$ maps $1 \mapsto q$, preserves $G^*$ as a set, and acts
without fixed points when $q \neq 1$. -/
theorem binaryLift_rightMul_properties {G : Subgroup SO3} {q : unitary ℍ}
    (hq : q ∈ binaryLift G) :
    (1 : unitary ℍ) * q = q ∧
      (· * q) '' (binaryLift G : Set (unitary ℍ)) = (binaryLift G : Set (unitary ℍ)) ∧
      (q ≠ 1 → ∀ x ∈ binaryLift G, x * q ≠ x) := by
  refine ⟨one_mul q, ?_, fun hne x _ heq => hne (mul_left_cancel (heq.trans (mul_one x).symm))⟩
  ext y
  simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (binaryLift G).mul_mem hx hq,
    fun hy => ⟨y * q⁻¹, (binaryLift G).mul_mem hy ((binaryLift G).inv_mem hq), by simp⟩⟩

end Papers.arxiv_2602_06095
